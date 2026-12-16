-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0139
public import DZ436.P0129
public import DZ436.P0149
public import DZ436.P0144
public import DZ436.P0131
public import DZ436.P0062
public import DZ436.P0005
public import DZ436.P0130
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicZHatRigidity
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Prime-power detection for the rational cyclotomic `ZHat`-Artin map

Prime-power reductions of the genuine cyclotomic character detect the
full rational cyclotomic automorphism.  Restricting that automorphism
through actual finite cyclotomic levels then detects every finite
coordinate of the rational cyclotomic `ZHat`-extension.
-/

open scoped Classical NumberField IsMulCommutative
open NumberField ClassFormation

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

/-- If all prime-power character reductions of the full cyclotomic
global Artin symbol have square one, then the corresponding Artin symbol
in the actual rational `ZHat`-extension has square one. -/
theorem
    rationalCyclotomicZHatGlobalArtin_sq_eq_one_of_character_reductions
    (a : IdeleGroup ℚ)
    (h :
      ∀ (p : Nat.Primes) (k : ℕ),
        Units.map (PadicInt.toZModPow k).toMonoidHom
              (KummerTheory.rationalCyclotomicCharacterPrimeProduct
                (infiniteGlobalArtinMonoidHom
                  ℚ KummerTheory.rationalCyclotomicField a) p) ^ 2 =
          1) :
    rationalCyclotomicZHatGlobalArtin a ^ 2 = 1 := by
  let σ :
      KummerTheory.rationalCyclotomicField ≃ₐ[ℚ]
        KummerTheory.rationalCyclotomicField :=
    infiniteGlobalArtinMonoidHom
      ℚ KummerTheory.rationalCyclotomicField a
  have hσ : σ ^ 2 = 1 :=
    rationalCyclotomicAutomorphism_sq_eq_one_of_character_reductions
      σ h
  rw [rationalCyclotomicZHatGlobalArtin_eq_fullRestriction]
  change (rationalCyclotomicFullRestrictionToZHat σ) ^ 2 = 1
  rw [← map_pow, hσ, map_one]
/-- Prime-power square-one identities force the rational cyclotomic
idele value itself to be trivial.  Torsion-freeness of `ZHat` removes
the residual order-two ambiguity. -/
theorem
    rationalCyclotomicZHatIdeleValue_eq_one_of_character_reductions
    (a : IdeleGroup ℚ)
    (h :
      ∀ (p : Nat.Primes) (k : ℕ),
        Units.map (PadicInt.toZModPow k).toMonoidHom
              (KummerTheory.rationalCyclotomicCharacterPrimeProduct
                (infiniteGlobalArtinMonoidHom
                  ℚ KummerTheory.rationalCyclotomicField a) p) ^ 2 =
          1) :
    rationalCyclotomicZHatIdeleValue a = 1 := by
  have hArtin :
      rationalCyclotomicZHatGlobalArtin a ^ 2 = 1 :=
    rationalCyclotomicZHatGlobalArtin_sq_eq_one_of_character_reductions
      a h
  have hValue :
      rationalCyclotomicZHatIdeleValue a ^ 2 = 1 := by
    rw [rationalCyclotomicZHatIdeleValue_apply,
      ← map_pow, hArtin, map_one]
  exact sq_eq_one.mp hValue

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicPrincipalProduct
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# The rational cyclotomic principal-idele product formula

The ramified local factor at `p` is the direct `p`-adic unit character.
Every other finite local factor is the inverse Frobenius power prescribed
by the rational prime factorization.  Their product is the image of the
rational sign and therefore has square one.  Prime-power detection in the
torsion-free rational `ZHat`-extension removes this final sign ambiguity
and proves that every rational principal idele has trivial value.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

local instance rationalCyclotomicPrincipalProductPrimePowerNumberField
    (p : Nat.Primes) (k : ℕ) :
    NumberField (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  KummerTheory.rationalCyclotomicLevel_numberField
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicPrincipalProductPrimePowerFiniteDimensional
    (p : Nat.Primes) (k : ℕ) :
    FiniteDimensional ℚ (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  rationalCyclotomicPrincipalPrimeLevelFiniteDimensional
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicPrincipalProductPrimePowerIsAbelianGalois
    (p : Nat.Primes) (k : ℕ) :
    IsAbelianGalois ℚ (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  rationalCyclotomicLevelIsAbelianGalois
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

noncomputable local instance
    rationalCyclotomicPrincipalProductLevelFiniteDimensional
    (m : ℕ+) :
    FiniteDimensional ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
  rationalCyclotomicPrincipalPrimeLevelFiniteDimensional m

noncomputable local instance
    rationalCyclotomicPrincipalProductLevelIsAbelianGalois
    (m : ℕ+) :
    IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
  rationalCyclotomicPrincipalPrimeLevelIsAbelianGalois m

/-- The finite product of the genuine chosen local Artin characters of a
rational principal idele is the reduction of its rational sign. -/
theorem rationalCyclotomicPrincipalFinitePlaceProduct_eq_sign
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.1 ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L :=
              KummerTheory.rationalCyclotomicLevel
                ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x)))) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
  exact
    (rationalCyclotomicPrincipalFinitePlaceCharacter_prime_mul_factorizationProduct
      p k x).symm.trans
      ((congrArg (fun u => u * _)
        (rationalCyclotomicPrincipalFinitePlaceCharacter_at_prime
          p k x)).trans
        (rationalPrimeUnitCharacter_mul_principalAwayFactorizationProduct_eq_sign
          p k x))

/-- At every prime-power cyclotomic coordinate, the global Artin
character of the finite part of a rational principal idele is exactly the
reduced rational sign. -/
theorem
    rationalCyclotomicGlobalArtin_character_toZModPow_principalFinitePart_eq_sign
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (KummerTheory.rationalCyclotomicCharacterPrimeProduct
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField
            (rationalIdeleFinitePart
              (IdeleGroup.principalIdele ℚ x))) p) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
  exact
    (rationalCyclotomicGlobalArtin_character_toZModPow_finitePart_eq_finprod
      (IdeleGroup.principalIdele ℚ x) p k).trans
      (rationalCyclotomicPrincipalFinitePlaceProduct_eq_sign p k x)

/-- Every prime-power reduction of the finite principal cyclotomic
character has square one. -/
theorem
    rationalCyclotomicGlobalArtin_character_toZModPow_principalFinitePart_sq
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
          (KummerTheory.rationalCyclotomicCharacterPrimeProduct
            (infiniteGlobalArtinMonoidHom
              ℚ KummerTheory.rationalCyclotomicField
              (rationalIdeleFinitePart
                (IdeleGroup.principalIdele ℚ x))) p) ^ 2 =
      1 := by
  exact
    (congrArg (fun u => u ^ 2)
      (rationalCyclotomicGlobalArtin_character_toZModPow_principalFinitePart_eq_sign
        p k x)).trans
      (rationalSignPadicUnit_toZModPow_sq x p k)

/-- The finite part of every rational principal idele has trivial value
in the actual rational cyclotomic `ZHat`-extension. -/
theorem rationalCyclotomicZHatIdeleValue_principalFinitePart_eq_one
    (x : ℚˣ) :
    rationalCyclotomicZHatIdeleValue
        (rationalIdeleFinitePart
          (IdeleGroup.principalIdele ℚ x)) =
      1 := by
  apply
    rationalCyclotomicZHatIdeleValue_eq_one_of_character_reductions
  intro p k
  exact
    rationalCyclotomicGlobalArtin_character_toZModPow_principalFinitePart_sq
      p k x

/-- The rational cyclotomic value kills every rational principal idele. -/
@[simp]
theorem rationalCyclotomicZHatIdeleValue_principalIdele_eq_one
    (x : ℚˣ) :
    rationalCyclotomicZHatIdeleValue
        (IdeleGroup.principalIdele ℚ x) =
      1 := by
  exact
    (rationalCyclotomicZHatIdeleValue_principalIdele_eq_finitePart x).trans
      (rationalCyclotomicZHatIdeleValue_principalFinitePart_eq_one x)

/-- The normalized cyclotomic `ZHat`-valuation kills principal ideles over
every number field.  This is the unconditional principal-idele endpoint
needed for descent to the idele class group. -/
@[simp]
theorem normalizedCyclotomicZHatIdeleValue_principalIdele_eq_zero
    (K : Type) [Field K] [NumberField K] (x : Kˣ) :
    normalizedCyclotomicZHatIdeleValue K
        (Additive.ofMul
          (IdeleGroup.principalIdele K x)) =
      0 := by
  exact
    (normalizedCyclotomicZHatIdeleValue_principalIdele_eq_zero_iff_finitePart
      K x).2
      (rationalCyclotomicZHatIdeleValue_principalFinitePart_eq_one
        (Units.map (Algebra.norm ℚ) x))

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicIdeleClassValuation
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# The cyclotomic valuation on idele classes

The cyclotomic idele value is trivial on principal ideles, so it descends
to the ordinary idele class group.  Its restriction to the compact
norm-one idele class group still has dense image in `ZHat`; compactness
therefore upgrades density to surjectivity.

For a number field `K`, the defining normalization gives the exact
identity

`f_K v_K(c) = v_ℚ(N_{K/ℚ} c)`.

Surjectivity of `v_K` then identifies the image of the actual
idele-class norm with `f_K ZHat`.  For the actual fixed field attached
to a finite abstract field, the already constructed cyclotomic
base-change theorem identifies `f_K` with the residue degree.  This
supplies the norm-range field of the concrete henselian valuation data.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open KummerTheory

/-- Fix the canonical source-group dictionary before constructing the value maps
and their additive ranges. -/
@[instance_reducible]
 noncomputable def cyclotomicValuationIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

attribute [local instance] cyclotomicValuationIdeleClassCommGroup

/-- Lift a continuous multiplicative map through a quotient group once its
defining normal subgroup is contained in the kernel.  Keeping the quotient-map
argument here avoids repeating the same large continuity elaboration for the
rational and number-field cyclotomic values. -/
 noncomputable def ideleClassContinuousQuotientLift
    {A B : Type*} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B]
    (N : Subgroup A) [N.Normal] (f : A →ₜ* B)
    (hN : N ≤ f.toMonoidHom.ker) : (A ⧸ N) →ₜ* B := by
  let φ : (A ⧸ N) →* B := QuotientGroup.lift N f.toMonoidHom hN
  have hcomp :
      Continuous (fun a : A => φ (QuotientGroup.mk' N a)) := by
    refine f.continuous_toFun.congr (fun a => ?_)
    change f.toMonoidHom a = φ (QuotientGroup.mk' N a)
    exact (QuotientGroup.lift_mk N hN a).symm
  exact
    { toMonoidHom := φ
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk
          (G := A) (N := N)).continuous_iff.2 hcomp }

@[simp]
private theorem ideleClassContinuousQuotientLift_mk
    {A B : Type*} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B]
    (N : Subgroup A) [N.Normal] (f : A →ₜ* B)
    (hN : N ≤ f.toMonoidHom.ker) (a : A) :
    ideleClassContinuousQuotientLift N f hN
        (QuotientGroup.mk' N a) =
      f a := by
  change QuotientGroup.lift N f.toMonoidHom hN
      (QuotientGroup.mk' N a) = f a
  exact QuotientGroup.lift_mk N hN a

/-- Principal rational ideles lie in the kernel of the cyclotomic value. -/
 theorem rationalCyclotomicZHatIdeleValue_principalSubgroup_le_ker :
    IdeleGroup.principalSubgroup ℚ ≤
      rationalCyclotomicZHatIdeleValue.toMonoidHom.ker := by
  rintro _ ⟨x, rfl⟩
  exact rationalCyclotomicZHatIdeleValue_principalIdele_eq_one x

/-- The rational cyclotomic value descended continuously through
`C_ℚ = I_ℚ / ℚˣ`. -/
noncomputable def rationalCyclotomicZHatIdeleClassValueContinuousMul :
    IdeleClassGroup ℚ →ₜ* Multiplicative ZHat :=
  ideleClassContinuousQuotientLift
    (IdeleGroup.principalSubgroup ℚ)
    rationalCyclotomicZHatIdeleValue
    rationalCyclotomicZHatIdeleValue_principalSubgroup_le_ker

/-- Evaluation of the descended rational value on an idele class
represented by an idele. -/
@[simp]
theorem rationalCyclotomicZHatIdeleClassValueContinuousMul_mk
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleClassValueContinuousMul
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup ℚ) a) =
      rationalCyclotomicZHatIdeleValue a :=
  ideleClassContinuousQuotientLift_mk
    (IdeleGroup.principalSubgroup ℚ)
    rationalCyclotomicZHatIdeleValue
    rationalCyclotomicZHatIdeleValue_principalSubgroup_le_ker a

/-- The rational cyclotomic value on idele classes, in continuous
additive notation. -/
noncomputable def rationalCyclotomicZHatIdeleClassValueContinuous :
    Additive (IdeleClassGroup ℚ) →ₜ+ ZHat where
  __ := MonoidHom.toAdditiveLeft
    rationalCyclotomicZHatIdeleClassValueContinuousMul.toMonoidHom
  continuous_toFun := continuous_toAdd.comp
    (rationalCyclotomicZHatIdeleClassValueContinuousMul.continuous_toFun.comp
      continuous_toMul)

/-- Evaluation of the additive rational class value on a representative. -/
@[simp]
theorem rationalCyclotomicZHatIdeleClassValueContinuous_mk
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup ℚ) a)) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue a) := by
  change
    Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleClassValueContinuousMul
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup ℚ) a)) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue a)
  rw [rationalCyclotomicZHatIdeleClassValueContinuousMul_mk]

variable (K : Type) [Field K] [NumberField K]

/-- Principal ideles lie in the kernel of the normalized cyclotomic value. -/
 theorem
    normalizedCyclotomicZHatIdeleValue_principalSubgroup_le_ker :
    IdeleGroup.principalSubgroup K ≤
      (normalizedCyclotomicZHatIdeleValueContinuousMul K).toMonoidHom.ker := by
  rintro _ ⟨x, rfl⟩
  change
    normalizedCyclotomicZHatIdeleValue K
        (Additive.ofMul (IdeleGroup.principalIdele K x)) =
      0
  exact normalizedCyclotomicZHatIdeleValue_principalIdele_eq_zero K x

/-- The normalized cyclotomic value descended continuously through
`C_K = I_K / Kˣ`. -/
noncomputable def normalizedCyclotomicZHatIdeleClassValueContinuousMul :
    IdeleClassGroup K →ₜ* Multiplicative ZHat :=
  ideleClassContinuousQuotientLift
    (IdeleGroup.principalSubgroup K)
    (normalizedCyclotomicZHatIdeleValueContinuousMul K)
    (normalizedCyclotomicZHatIdeleValue_principalSubgroup_le_ker K)

/-- Evaluation of the normalized class value on an idele representative. -/
@[simp]
theorem normalizedCyclotomicZHatIdeleClassValueContinuousMul_mk
    (a : IdeleGroup K) :
    normalizedCyclotomicZHatIdeleClassValueContinuousMul K
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      Multiplicative.ofAdd
        (normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul a)) := by
  exact
    ideleClassContinuousQuotientLift_mk
      (IdeleGroup.principalSubgroup K)
      (normalizedCyclotomicZHatIdeleValueContinuousMul K)
      (normalizedCyclotomicZHatIdeleValue_principalSubgroup_le_ker K) a

/-- The normalized cyclotomic value on idele classes, in continuous
additive notation. -/
noncomputable def normalizedCyclotomicZHatIdeleClassValueContinuous :
    Additive (IdeleClassGroup K) →ₜ+ ZHat where
  __ := MonoidHom.toAdditiveLeft
    (normalizedCyclotomicZHatIdeleClassValueContinuousMul K).toMonoidHom
  continuous_toFun := continuous_toAdd.comp
    ((normalizedCyclotomicZHatIdeleClassValueContinuousMul K).continuous_toFun.comp
      continuous_toMul)

/-- Evaluation of the normalized additive class value on a representative. -/
@[simp]
theorem normalizedCyclotomicZHatIdeleClassValueContinuous_mk
    (a : IdeleGroup K) :
    normalizedCyclotomicZHatIdeleClassValueContinuous K
        (Additive.ofMul
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      normalizedCyclotomicZHatIdeleValue K
        (Additive.ofMul a) := by
  change
    Multiplicative.toAdd
        (normalizedCyclotomicZHatIdeleClassValueContinuousMul K
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      normalizedCyclotomicZHatIdeleValue K
        (Additive.ofMul a)
  rw [normalizedCyclotomicZHatIdeleClassValueContinuousMul_mk]
  rfl

/-- The chosen local-factor product on the actual cyclotomic
`ZHat`-compositum kills every principal idele.  This is the
number-field form of the cyclotomic principal-idele formula: after restricting
to the rational
cyclotomic factor, norm--restriction turns the assertion into the
rational principal-idele product formula, and that restriction is
injective. -/
@[simp]
theorem
    infiniteGlobalArtinMonoidHom_numberFieldCyclotomicZHatCompositum_principalIdele
    (x : Kˣ) :
    infiniteGlobalArtinMonoidHom K
        (numberFieldCyclotomicZHatCompositum K)
        (IdeleGroup.principalIdele K x) =
      1 := by
  apply numberFieldCyclotomicZHatCompositumRestriction_injective K
  rw [
    numberFieldCyclotomicZHatCompositumRestriction_infiniteGlobalArtinMonoidHom,
    IdeleGroup.norm_principalIdele]
  apply rationalCyclotomicZHatFieldGalEquivZHat.injective
  simpa only [
    rationalCyclotomicZHatIdeleValue_apply,
    map_one] using
    (rationalCyclotomicZHatIdeleValue_principalIdele_eq_one
      (Units.map (Algebra.norm ℚ) x))

/-- The genuine infinite Artin map of the cyclotomic
`ZHat`-compositum, descended to the idele class group. -/
noncomputable def
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom :
    IdeleClassGroup K →*
      Gal(numberFieldCyclotomicZHatCompositum K / K) :=
  QuotientGroup.lift
    (IdeleGroup.principalSubgroup K)
    (infiniteGlobalArtinMonoidHom K
      (numberFieldCyclotomicZHatCompositum K)).toMonoidHom
    (by
      rintro _ ⟨x, rfl⟩
      exact
        infiniteGlobalArtinMonoidHom_numberFieldCyclotomicZHatCompositum_principalIdele
          K x)

/-- Evaluation of the descended compositum Artin map on an idele
representative. -/
@[simp]
theorem
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom_mk
    (a : IdeleGroup K) :
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom K
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      infiniteGlobalArtinMonoidHom K
        (numberFieldCyclotomicZHatCompositum K) a := by
  rw [numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom]
  exact QuotientGroup.lift_mk _ _ _

/-- In the rational cyclotomic Galois coordinate, the genuine
idele-class Artin symbol over `K` is exactly `f_K` times the normalized
cyclotomic valuation. -/
theorem
    numberFieldCyclotomicZHatCompositumIdeleClassArtin_coordinate
    (c : IdeleClassGroup K) :
    Multiplicative.toAdd
        (rationalCyclotomicZHatFieldGalEquivZHat
          (numberFieldCyclotomicZHatCompositumRestriction K
            (numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom
              K c))) =
      cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul c) := by
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K) c
  rw [
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom_mk,
    numberFieldCyclotomicZHatCompositumRestriction_infiniteGlobalArtinMonoidHom,
    normalizedCyclotomicZHatIdeleClassValueContinuous_mk]
  change
    cyclotomicZHatNormComposite K (Additive.ofMul a) =
      cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleValue K (Additive.ofMul a)
  exact
    (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue
      K (Additive.ofMul a)).symm

/-- The kernel of the genuine Artin map to the cyclotomic
`ZHat`-compositum is the zero fibre of the normalized cyclotomic
idele-class valuation. -/
@[simp]
theorem
    numberFieldCyclotomicZHatCompositumIdeleClassArtin_eq_one_iff
    (c : IdeleClassGroup K) :
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom K c =
        1 ↔
      normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul c) =
        0 := by
  constructor
  · intro hc
    have hcoordinate :=
      numberFieldCyclotomicZHatCompositumIdeleClassArtin_coordinate K c
    rw [hc] at hcoordinate
    have hcoordinate' :
        0 =
        cyclotomicZHatIntersectionDegree K •
          normalizedCyclotomicZHatIdeleClassValueContinuous K
            (Additive.ofMul c) := by
      simpa only [map_one, toAdd_one] using hcoordinate
    apply
      zHatMulNat_injective
        (cyclotomicZHatIntersectionDegree_pos K)
    change
      cyclotomicZHatIntersectionDegree K •
          normalizedCyclotomicZHatIdeleClassValueContinuous K
            (Additive.ofMul c) =
        cyclotomicZHatIntersectionDegree K • (0 : ZHat)
    simpa only [smul_zero] using hcoordinate'.symm
  · intro hc
    apply numberFieldCyclotomicZHatCompositumRestriction_injective K
    apply rationalCyclotomicZHatFieldGalEquivZHat.injective
    apply Multiplicative.ext
    have hcoordinate :=
      numberFieldCyclotomicZHatCompositumIdeleClassArtin_coordinate K c
    rw [hc, smul_zero] at hcoordinate
    simpa only [map_one, toAdd_one] using hcoordinate

/-- Use the rational algebra structure expected by the imported finite-layer
API throughout this block.  Fixing it before the first finite-layer binder
keeps the parameter and every restriction target definitionally aligned. -/
noncomputable local instance
    cyclotomicIdeleClassValuation_rationalCyclotomicZHatFieldAlgebra :
    Algebra ℚ rationalCyclotomicZHatField :=
  DivisionRing.toRatAlgebra

/-- The canonical number-field structure used by every finite-layer
idele-class declaration below.  Keeping this witness opaque prevents the
module-finiteness construction from being rebuilt along distinct paths. -/
 theorem
    numberFieldCyclotomicZHatFiniteLayerNumberField
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    NumberField
      (numberFieldCyclotomicZHatFiniteLayerInCompositum K E) :=
  NumberField.of_module_finite K
    (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)

attribute [local instance]
  numberFieldCyclotomicZHatFiniteLayerNumberField

 structure NumberFieldCyclotomicZHatFiniteLayerArtinData
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    Type where
  toMonoidHom :
    IdeleGroup K →*
      Gal(numberFieldCyclotomicZHatFiniteLayerInCompositum K E / K)
  principal (x : Kˣ) :
    toMonoidHom (IdeleGroup.principalIdele K x) = 1
  restriction (a : IdeleGroup K) :
    AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
        (infiniteGlobalArtinMonoidHom K
          (numberFieldCyclotomicZHatCompositum K) a) =
      toMonoidHom a

set_option maxHeartbeats 2500000 in
 theorem
    rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_principalIdele
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (x : Kˣ) :
    globalArtinMonoidHom
        (K := K)
        (L :=
          numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
        (IdeleGroup.principalIdele K x) =
      1 := by
  have hprojection :
      AlgEquiv.restrictNormalHom
          (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
          (infiniteGlobalArtinMonoidHom K
            (numberFieldCyclotomicZHatCompositum K)
            (IdeleGroup.principalIdele K x)) =
        globalArtinMonoidHom
          (K := K)
          (L :=
            numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
          (IdeleGroup.principalIdele K x) :=
    restrictNormalHom_infiniteGlobalArtinMonoidHom
      K (numberFieldCyclotomicZHatCompositum K)
      (IdeleGroup.principalIdele K x)
      (numberFieldCyclotomicZHatFiniteGaloisLayerInCompositum K E)
  rw [← hprojection,
    infiniteGlobalArtinMonoidHom_numberFieldCyclotomicZHatCompositum_principalIdele,
    map_one]

set_option maxHeartbeats 2500000 in
 theorem
    rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_restriction
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (a : IdeleGroup K) :
    AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
        (infiniteGlobalArtinMonoidHom K
          (numberFieldCyclotomicZHatCompositum K) a) =
      globalArtinMonoidHom
        (K := K)
        (L :=
          numberFieldCyclotomicZHatFiniteLayerInCompositum K E) a :=
  restrictNormalHom_infiniteGlobalArtinMonoidHom
    K (numberFieldCyclotomicZHatCompositum K) a
    (numberFieldCyclotomicZHatFiniteGaloisLayerInCompositum K E)

 noncomputable def
    numberFieldCyclotomicZHatFiniteLayerArtinData
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    NumberFieldCyclotomicZHatFiniteLayerArtinData K E where
  toMonoidHom :=
    globalArtinMonoidHom
      (K := K)
      (L := numberFieldCyclotomicZHatFiniteLayerInCompositum K E)
  principal :=
    rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_principalIdele
      K E
  restriction :=
    rawGlobalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_restriction
      K E

/-- The chosen finite-layer global Artin map, kept opaque so every descended
idele-class declaration shares the same dependent instance data. -/
noncomputable def
    numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IdeleGroup K →*
      Gal(numberFieldCyclotomicZHatFiniteLayerInCompositum K E / K) :=
  (numberFieldCyclotomicZHatFiniteLayerArtinData K E).toMonoidHom

/-- Every finite cyclotomic layer over a number field inherits the
principal-idele product formula from the full cyclotomic
`ZHat`-compositum. -/
@[simp]
theorem
    globalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_principalIdele
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (x : Kˣ) :
    numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E
        (IdeleGroup.principalIdele K x) =
      1 := by
  exact
    (numberFieldCyclotomicZHatFiniteLayerArtinData K E).principal x

 theorem
    numberFieldCyclotomicZHatFiniteLayer_principalSubgroup_le_ker
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IdeleGroup.principalSubgroup K ≤
      (numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E).ker := by
  rintro _ ⟨x, rfl⟩
  exact
    globalArtinMonoidHom_numberFieldCyclotomicZHatFiniteLayer_principalIdele
      K E x

/-- The actual chosen-local-factor Artin map of a finite cyclotomic
layer, descended through `C_K = I_K / Kˣ`. -/
noncomputable def
    numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    IdeleClassGroup K →*
      Gal(numberFieldCyclotomicZHatFiniteLayerInCompositum K E / K) := by
  exact
    QuotientGroup.lift
      (IdeleGroup.principalSubgroup K)
      (numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E)
      (numberFieldCyclotomicZHatFiniteLayer_principalSubgroup_le_ker K E)

/-- Evaluation of the descended finite-layer Artin map on an idele
representative. -/
@[simp]
theorem
    numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom_mk
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (a : IdeleGroup K) :
    numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom K E
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      numberFieldCyclotomicZHatFiniteLayerGlobalArtinMonoidHom K E a := by
  rw [numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom]
  exact
    QuotientGroup.lift_mk
      (IdeleGroup.principalSubgroup K)
      (numberFieldCyclotomicZHatFiniteLayer_principalSubgroup_le_ker K E)
      a

/-- Restriction of the descended Artin map of the full cyclotomic
compositum to a finite cyclotomic layer is the descended finite-layer
chosen-local-factor Artin map. -/
theorem
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom_restrict
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    (AlgEquiv.restrictNormalHom
        (numberFieldCyclotomicZHatFiniteLayerInCompositum K E)).comp
        (numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom K) =
      numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom K E := by
  apply MonoidHom.ext
  intro c
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K) c
  rw [
    MonoidHom.comp_apply,
    numberFieldCyclotomicZHatCompositumIdeleClassArtinMonoidHom_mk,
    numberFieldCyclotomicZHatFiniteLayerIdeleClassArtinMonoidHom_mk]
  exact
    (numberFieldCyclotomicZHatFiniteLayerArtinData K E).restriction a

/-- The descended rational class value has dense image already on the
compact norm-one idele class group. -/
theorem
    rationalCyclotomicZHatIdeleClassValue_normOne_denseRange :
    DenseRange
      (fun c : IdeleClassGroup.normOneSubgroup (K := ℚ) =>
        rationalCyclotomicZHatIdeleClassValueContinuous
          (Additive.ofMul (c : IdeleClassGroup ℚ))) := by
  have hToAdd :
      Function.Surjective
        (Multiplicative.toAdd :
          Multiplicative ZHat → ZHat) :=
    fun z => ⟨Multiplicative.ofAdd z, rfl⟩
  have hidele :
      DenseRange
        (fun b : IdeleGroup.normOneSubgroup (K := ℚ) =>
          Multiplicative.toAdd
            (rationalCyclotomicZHatIdeleValue
              (b : IdeleGroup ℚ))) :=
    hToAdd.denseRange.comp
      rationalCyclotomicZHatIdeleValue_normOne_denseRange
      continuous_toAdd
  apply hidele.mono
  rintro z ⟨b, rfl⟩
  let c : IdeleClassGroup.normOneSubgroup (K := ℚ) :=
    ⟨QuotientGroup.mk'
        (IdeleGroup.principalSubgroup ℚ)
        (b : IdeleGroup ℚ),
      (IdeleClassGroup.mk_mem_normOneSubgroup_iff
        (b : IdeleGroup ℚ)).2 b.2⟩
  refine ⟨c, ?_⟩
  simp only [c,
    rationalCyclotomicZHatIdeleClassValueContinuous_mk]

/-- Compactness upgrades the dense rational norm-one image to
surjectivity. -/
theorem
    rationalCyclotomicZHatIdeleClassValue_normOne_surjective :
    Function.Surjective
      (fun c : IdeleClassGroup.normOneSubgroup (K := ℚ) =>
        rationalCyclotomicZHatIdeleClassValueContinuous
          (Additive.ofMul (c : IdeleClassGroup ℚ))) := by
  let f :=
    fun c : IdeleClassGroup.normOneSubgroup (K := ℚ) =>
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul (c : IdeleClassGroup ℚ))
  have hf : Continuous f := by
    exact
      (rationalCyclotomicZHatIdeleClassValueContinuous.continuous_toFun).comp
        (continuous_ofMul.comp continuous_subtype_val)
  have hclosed : IsClosed (Set.range f) :=
    (isCompact_range hf).isClosed
  have hdense : DenseRange f := by
    simpa only [f] using
      rationalCyclotomicZHatIdeleClassValue_normOne_denseRange
  intro z
  have hz : z ∈ closure (Set.range f) := by
    rw [hdense.closure_range]
    trivial
  rwa [hclosed.closure_eq] at hz

/-- The rational cyclotomic idele-class value is surjective. -/
theorem rationalCyclotomicZHatIdeleClassValue_surjective :
    Function.Surjective
      rationalCyclotomicZHatIdeleClassValueContinuous := by
  intro z
  obtain ⟨c, hc⟩ :=
    rationalCyclotomicZHatIdeleClassValue_normOne_surjective z
  exact ⟨Additive.ofMul (c : IdeleClassGroup ℚ), hc⟩

/-- The normalized class value has dense image already on the compact
norm-one idele class group. -/
theorem normalizedCyclotomicZHatIdeleClassValue_normOne_denseRange :
    DenseRange
      (fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
        normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul (c : IdeleClassGroup K))) := by
  apply
    (normalizedCyclotomicZHatIdeleValue_normOne_denseRange K).mono
  rintro z ⟨b, rfl⟩
  let c : IdeleClassGroup.normOneSubgroup (K := K) :=
    ⟨QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (b : IdeleGroup K),
      (IdeleClassGroup.mk_mem_normOneSubgroup_iff
        (b : IdeleGroup K)).2 b.2⟩
  refine ⟨c, ?_⟩
  simp only [c,
    normalizedCyclotomicZHatIdeleClassValueContinuous_mk]

/-- Compactness upgrades the dense normalized norm-one image to
surjectivity. -/
theorem normalizedCyclotomicZHatIdeleClassValue_normOne_surjective :
    Function.Surjective
      (fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
        normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul (c : IdeleClassGroup K))) := by
  let f :=
    fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
      normalizedCyclotomicZHatIdeleClassValueContinuous K
        (Additive.ofMul (c : IdeleClassGroup K))
  have hf : Continuous f := by
    exact
      (normalizedCyclotomicZHatIdeleClassValueContinuous K).continuous_toFun.comp
        (continuous_ofMul.comp continuous_subtype_val)
  have hclosed : IsClosed (Set.range f) :=
    (isCompact_range hf).isClosed
  have hdense : Dense (Set.range f) := by
    change DenseRange f
    simpa only [f] using
      (normalizedCyclotomicZHatIdeleClassValue_normOne_denseRange K)
  intro z
  have hz : z ∈ closure (Set.range f) := by
    rw [hdense.closure_eq]
    trivial
  rwa [hclosed.closure_eq] at hz

/-- The normalized cyclotomic idele-class value is surjective. -/
theorem normalizedCyclotomicZHatIdeleClassValue_surjective :
    Function.Surjective
      (normalizedCyclotomicZHatIdeleClassValueContinuous K) := by
  intro z
  obtain ⟨c, hc⟩ :=
    normalizedCyclotomicZHatIdeleClassValue_normOne_surjective K z
  exact ⟨Additive.ofMul (c : IdeleClassGroup K), hc⟩

/-- The normalized cyclotomic class value has full value group. -/
@[simp]
theorem normalizedCyclotomicZHatIdeleClassValue_range :
    (normalizedCyclotomicZHatIdeleClassValueContinuous K).toAddMonoidHom.range =
      (⊤ : AddSubgroup ZHat) :=
  AddMonoidHom.range_eq_top_of_surjective
    (normalizedCyclotomicZHatIdeleClassValueContinuous K).toAddMonoidHom
    (normalizedCyclotomicZHatIdeleClassValue_surjective K)

/-- The rational cyclotomic class value has full value group. -/
@[simp]
theorem rationalCyclotomicZHatIdeleClassValue_range :
    rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom.range =
      (⊤ : AddSubgroup ZHat) :=
  AddMonoidHom.range_eq_top_of_surjective
    rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom
    rationalCyclotomicZHatIdeleClassValue_surjective

/-- The defining normalized-value identity after descent to idele
classes:

`f_K v_K(c) = v_ℚ(N_{K/ℚ} c)`. -/
theorem
    cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
    (c : Additive (IdeleClassGroup K)) :
    cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleClassValueContinuous K c =
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          (_root_.ideleClassNorm ℚ K
            (Additive.toMul c))) := by
  obtain ⟨a, ha⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K) (Additive.toMul c)
  have hc :
      c =
        Additive.ofMul
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a) := by
    apply Additive.ext
    exact ha.symm
  rw [hc, normalizedCyclotomicZHatIdeleClassValueContinuous_mk,
    toMul_ofMul,
    _root_.ideleClassNorm_mk,
    rationalCyclotomicZHatIdeleClassValueContinuous_mk]
  simpa only [cyclotomicZHatNormComposite_apply] using
    (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue
      K (Additive.ofMul a))

/-- The rational cyclotomic value after the actual class norm
`N_{K/ℚ} : C_K → C_ℚ`. -/
noncomputable def rationalCyclotomicZHatIdeleClassNormComposite :
    Additive (IdeleClassGroup K) →+ ZHat :=
  (rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom).comp
      (MonoidHom.toAdditive (_root_.ideleClassNorm ℚ K))

/-- Evaluation of the rational class-norm composite. -/
@[simp]
theorem rationalCyclotomicZHatIdeleClassNormComposite_apply
    (c : Additive (IdeleClassGroup K)) :
    rationalCyclotomicZHatIdeleClassNormComposite K c =
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          (_root_.ideleClassNorm ℚ K
            (Additive.toMul c))) :=
  rfl

/-- Exact image of the actual idele-class norm under the rational
cyclotomic value. -/
theorem rationalCyclotomicZHatIdeleClassNormComposite_range :
    (rationalCyclotomicZHatIdeleClassNormComposite K).range =
      nsmulImage (⊤ : AddSubgroup ZHat)
        (cyclotomicZHatIntersectionDegree K) := by
  ext z
  constructor
  · rintro ⟨c, rfl⟩
    rw [mem_nsmulImage_iff]
    refine
      ⟨normalizedCyclotomicZHatIdeleClassValueContinuous K c,
        AddSubgroup.mem_top _, ?_⟩
    simpa only [
      rationalCyclotomicZHatIdeleClassNormComposite_apply] using
      (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
        K c)
  · rw [mem_nsmulImage_iff]
    rintro ⟨x, _hx, hx⟩
    obtain ⟨c, hc⟩ :=
      normalizedCyclotomicZHatIdeleClassValue_surjective K x
    refine ⟨c, ?_⟩
    calc
      rationalCyclotomicZHatIdeleClassNormComposite K c =
          cyclotomicZHatIntersectionDegree K •
            normalizedCyclotomicZHatIdeleClassValueContinuous K c := by
        simpa only [
          rationalCyclotomicZHatIdeleClassNormComposite_apply] using
          (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
            K c).symm
      _ =
          cyclotomicZHatIntersectionDegree K • x := by
        rw [hc]
      _ = z := hx

/-- Restriction of the normalized class value to the compact norm-one
idele class group. -/
noncomputable def normalizedCyclotomicZHatNormOneIdeleClassValue :
    Additive (IdeleClassGroup.normOneSubgroup (K := K)) →+ ZHat :=
  ((normalizedCyclotomicZHatIdeleClassValueContinuous K).toAddMonoidHom).comp
      (MonoidHom.toAdditive
        (IdeleClassGroup.normOneSubgroup (K := K)).subtype)

/-- The normalized norm-one class value remains surjective. -/
theorem normalizedCyclotomicZHatNormOneIdeleClassValue_surjective :
    Function.Surjective
      (normalizedCyclotomicZHatNormOneIdeleClassValue K) := by
  intro z
  obtain ⟨c, hc⟩ :=
    normalizedCyclotomicZHatIdeleClassValue_normOne_surjective K z
  refine ⟨Additive.ofMul c, ?_⟩
  change
    normalizedCyclotomicZHatIdeleClassValueContinuous K
        (Additive.ofMul (c : IdeleClassGroup K)) =
      z
  exact hc

/-- The rational class value composed with the actual class norm,
restricted to norm-one idele classes.  The codomain restriction in
`normOneNorm` is supplied by preservation of the absolute idele norm. -/
noncomputable def rationalCyclotomicZHatNormOneIdeleClassNormComposite :
    Additive (IdeleClassGroup.normOneSubgroup (K := K)) →+ ZHat :=
  (rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom).comp
      (MonoidHom.toAdditive
        ((IdeleClassGroup.normOneSubgroup (K := ℚ)).subtype.comp
          (IdeleClassGroup.normOneNorm ℚ K)))

/-- The normalized identity restricted to the actual norm-one class
norm. -/
theorem
    cyclotomicZHatIntersectionDegree_nsmul_normalizedNormOneIdeleClassValue
    (c : Additive
      (IdeleClassGroup.normOneSubgroup (K := K))) :
    cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatNormOneIdeleClassValue K c =
      rationalCyclotomicZHatNormOneIdeleClassNormComposite K c := by
  change
    cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleClassValueContinuous K
          (Additive.ofMul
            ((Additive.toMul c :
                IdeleClassGroup.normOneSubgroup (K := K)) :
              IdeleClassGroup K)) =
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          ((IdeleClassGroup.normOneNorm ℚ K
              (Additive.toMul c) :
            IdeleClassGroup.normOneSubgroup (K := ℚ)) :
            IdeleClassGroup ℚ))
  rw [IdeleClassGroup.normOneNorm_apply]
  exact
    cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
      K
      (Additive.ofMul
        ((Additive.toMul c :
            IdeleClassGroup.normOneSubgroup (K := K)) :
          IdeleClassGroup K))

/-- The exact cyclotomic image of the actual class norm is already
attained on norm-one idele classes. -/
theorem
    rationalCyclotomicZHatNormOneIdeleClassNormComposite_range :
    (rationalCyclotomicZHatNormOneIdeleClassNormComposite K).range =
      nsmulImage (⊤ : AddSubgroup ZHat)
        (cyclotomicZHatIntersectionDegree K) := by
  ext z
  constructor
  · rintro ⟨c, rfl⟩
    rw [mem_nsmulImage_iff]
    refine
      ⟨normalizedCyclotomicZHatNormOneIdeleClassValue K c,
        AddSubgroup.mem_top _, ?_⟩
    exact
      cyclotomicZHatIntersectionDegree_nsmul_normalizedNormOneIdeleClassValue
        K c
  · rw [mem_nsmulImage_iff]
    rintro ⟨x, _hx, hx⟩
    obtain ⟨c, hc⟩ :=
      normalizedCyclotomicZHatNormOneIdeleClassValue_surjective K x
    refine ⟨c, ?_⟩
    calc
      rationalCyclotomicZHatNormOneIdeleClassNormComposite K c =
          cyclotomicZHatIntersectionDegree K •
            normalizedCyclotomicZHatNormOneIdeleClassValue K c :=
        (cyclotomicZHatIntersectionDegree_nsmul_normalizedNormOneIdeleClassValue
          K c).symm
      _ =
          cyclotomicZHatIntersectionDegree K • x := by
        rw [hc]
      _ = z := hx

/-- The rational cyclotomic class valuation transported to the
distinguished base fixed part of the absolute idele-class
representation. -/
noncomputable def rationalCyclotomicZHatValuation :
    KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (ClassFormation.baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) →+
      ZHat :=
  (rationalCyclotomicZHatIdeleClassValueContinuous.toAddMonoidHom).comp
      rationalIdeleClassEquivBaseFixed.symm.toAddMonoidHom

/-- The transported rational cyclotomic valuation is surjective. -/
theorem rationalCyclotomicZHatValuation_surjective :
    Function.Surjective rationalCyclotomicZHatValuation := by
  intro z
  obtain ⟨c, hc⟩ :=
    rationalCyclotomicZHatIdeleClassValue_surjective z
  refine ⟨rationalIdeleClassEquivBaseFixed c, ?_⟩
  change
    rationalCyclotomicZHatIdeleClassValueContinuous
        (rationalIdeleClassEquivBaseFixed.symm
          (rationalIdeleClassEquivBaseFixed c)) =
      z
  rw [rationalIdeleClassEquivBaseFixed.symm_apply_apply]
  exact hc

/-- The value group of the transported rational valuation is all of
`ZHat`. -/
@[simp]
theorem rationalCyclotomicZHatValuation_range :
    rationalCyclotomicZHatValuation.range =
      (⊤ : AddSubgroup ZHat) :=
  AddMonoidHom.range_eq_top_of_surjective
    rationalCyclotomicZHatValuation
    rationalCyclotomicZHatValuation_surjective

/-- Every integral profinite value belongs to the transported rational
cyclotomic valuation range. -/
theorem rationalCyclotomicZHatValuation_integer_mem_range
    (m : ℤ) :
    (Int.castRingHom ZHat) m ∈
      rationalCyclotomicZHatValuation.range := by
  rw [rationalCyclotomicZHatValuation_range]
  exact AddSubgroup.mem_top _

/-- The canonical quotient map for the transported rational cyclotomic
valuation is bijective at every positive level. -/
theorem
    rationalCyclotomicZHatValuation_canonicalValueQuotientMap_bijective
    (n : ℕ) (hn : 0 < n) :
    Function.Bijective
      (canonicalValueQuotientMap
        rationalCyclotomicZHatValuation.range n hn) := by
  rw [rationalCyclotomicZHatValuation_range]
  exact canonicalValueQuotientMap_top_bijective n hn

section AbstractFixedFieldNormRange

variable
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))

local instance rationalCyclotomicFiniteAbstractFieldQuotientFinite :
    Finite
      ((ClassFormation.baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (ClassFormation.baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H.field (ClassFormation.le_baseField H.field)) :=
  H.finite

theorem rationalAbstractFixedFieldFiniteDimensional :
    FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field) :=
  LocalClassFieldTheory.abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) H.field H.finite

theorem rationalAbstractFixedFieldNumberField :
    NumberField
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field) := by
  let : FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field) :=
    rationalAbstractFixedFieldFiniteDimensional H
  exact NumberField.of_module_finite ℚ
    (LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field)

/-- For the actual number field fixed by a finite abstract field, the
actual idele-class norm has cyclotomic image equal to the
residue-degree multiples of `ZHat`. -/
theorem
    rationalCyclotomicZHatIdeleClassNormComposite_abstractFixedField_range :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    let : FiniteDimensional ℚ F :=
      rationalAbstractFixedFieldFiniteDimensional H
    let : NumberField F :=
      rationalAbstractFixedFieldNumberField H
    (rationalCyclotomicZHatIdeleClassNormComposite F).range =
      nsmulImage (⊤ : AddSubgroup ZHat)
        (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
  intro F hfinite hnumberField
  clear hfinite
  have hdegree :=
    cyclotomicZHatIntersectionDegree_abstractFixedField_eq_residueDegree H
  rw [rationalCyclotomicZHatIdeleClassNormComposite_range]
  exact
    congrArg
      (fun n : ℕ => nsmulImage (⊤ : AddSubgroup ZHat) n)
      hdegree

/-- Exact norm-range identity after transport from the actual
fixed-field idele class group to the abstract fixed part. -/
theorem rationalCyclotomicZHatValuation_normToBase_range :
    (rationalCyclotomicZHatValuation.comp
      (normToBase rationalIdeleClassRepresentation H.field)).range =
      nsmulImage rationalCyclotomicZHatValuation.range
        (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : NumberField F :=
    rationalAbstractFixedFieldNumberField H
  let eF :=
    rationalAbstractFixedFieldIdeleClassEquivFixed H.field
  have heval
      (c : Additive (IdeleClassGroup F)) :
      (rationalCyclotomicZHatValuation.comp
          (normToBase rationalIdeleClassRepresentation H.field))
          (eF c) =
        rationalCyclotomicZHatIdeleClassNormComposite F c := by
    change
      rationalCyclotomicZHatIdeleClassValueContinuous
          (rationalIdeleClassEquivBaseFixed.symm
            (normToBase rationalIdeleClassRepresentation H.field
              (eF c))) =
        rationalCyclotomicZHatIdeleClassValueContinuous
          (Additive.ofMul
            (_root_.ideleClassNorm ℚ F
              (Additive.toMul c)))
    exact congrArg
      rationalCyclotomicZHatIdeleClassValueContinuous
      (rationalAbstractFixedFieldNormToBase_eq_ordinaryIdeleClassNorm
        H c)
  have htransport :
      (rationalCyclotomicZHatValuation.comp
        (normToBase rationalIdeleClassRepresentation H.field)).range =
        (rationalCyclotomicZHatIdeleClassNormComposite F).range := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨c, rfl⟩ := eF.surjective a
      exact ⟨c, (heval c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨eF c, heval c⟩
  calc
    (rationalCyclotomicZHatValuation.comp
        (normToBase rationalIdeleClassRepresentation H.field)).range =
        (rationalCyclotomicZHatIdeleClassNormComposite F).range :=
      htransport
    _ =
        nsmulImage (⊤ : AddSubgroup ZHat)
          (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
      simpa only [F] using
        (rationalCyclotomicZHatIdeleClassNormComposite_abstractFixedField_range
          H)
    _ =
        nsmulImage rationalCyclotomicZHatValuation.range
          (H.residueDegree rationalCyclotomicDegreeData : ℕ) := by
      rw [rationalCyclotomicZHatValuation_range]

end AbstractFixedFieldNormRange

/-- The concrete henselian valuation data on the absolute rational
idele-class representation, with cyclotomic degree data. -/
noncomputable def rationalCyclotomicIdeleClassValuationData :
    ValuationData
      rationalCyclotomicDegreeData
      rationalIdeleClassRepresentation where
  toAddMonoidHom :=
    rationalCyclotomicZHatValuation
  integers_mem :=
    rationalCyclotomicZHatValuation_integer_mem_range
  canonical_value_quotient_bijective :=
    rationalCyclotomicZHatValuation_canonicalValueQuotientMap_bijective
  norm_range := by
    intro H
    exact rationalCyclotomicZHatValuation_normToBase_range H

/-- Transporting an actual fixed-field idele class into the rational
absolute representation and then taking the base norm gives its
ordinary idele-class norm cyclotomic value. -/
theorem rationalCyclotomicZHatValuation_normToBase_fixed_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (c : Additive
      (IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))) :
    rationalCyclotomicZHatValuation
        (normToBase rationalIdeleClassRepresentation H.field
          (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c)) =
      rationalCyclotomicZHatIdeleClassNormComposite
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field) c := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : NumberField F :=
    rationalAbstractFixedFieldNumberField H
  change
    rationalCyclotomicZHatIdeleClassValueContinuous
        (rationalIdeleClassEquivBaseFixed.symm
          (normToBase rationalIdeleClassRepresentation H.field
            (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c))) =
      rationalCyclotomicZHatIdeleClassValueContinuous
        (Additive.ofMul
          (_root_.ideleClassNorm ℚ F
            (Additive.toMul c)))
  exact congrArg
    rationalCyclotomicZHatIdeleClassValueContinuous
    (rationalAbstractFixedFieldNormToBase_eq_ordinaryIdeleClassNorm
      H c)

/-- Under the genuine fixed-field idele-class comparison, the
valuation used by abstract reciprocity is exactly the normalized
cyclotomic idele-class value of that fixed field. -/
@[simp]
theorem
    rationalCyclotomicIdeleClassValuationData_valuationAt_fixed_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (c : Additive
      (IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))) :
    ((rationalCyclotomicIdeleClassValuationData.valuationAt H
        (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c) :
          rationalCyclotomicIdeleClassValuationData.valueGroup) :
        ZHat) =
      normalizedCyclotomicZHatIdeleClassValueContinuous
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field) c := by
  have hdegree :=
    cyclotomicZHatIntersectionDegree_abstractFixedField_eq_residueDegree
      H
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let : NumberField F :=
    rationalAbstractFixedFieldNumberField H
  apply
    zHatMulNat_injective
      (H.residueDegree rationalCyclotomicDegreeData).pos
  calc
    (H.residueDegree rationalCyclotomicDegreeData : ℕ) •
          ((rationalCyclotomicIdeleClassValuationData.valuationAt H
              (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c) :
                rationalCyclotomicIdeleClassValuationData.valueGroup) :
            ZHat) =
        rationalCyclotomicIdeleClassValuationData.normCompositeAt H
          (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c) := by
      exact
        rationalCyclotomicIdeleClassValuationData.residueDegree_nsmul_dividedAt
          H
          (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c)
    _ =
        rationalCyclotomicZHatIdeleClassNormComposite F c :=
      rationalCyclotomicZHatValuation_normToBase_fixed_apply H c
    _ =
        cyclotomicZHatIntersectionDegree F •
          normalizedCyclotomicZHatIdeleClassValueContinuous F c := by
      simpa only [
        rationalCyclotomicZHatIdeleClassNormComposite_apply] using
        (cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleClassValue
          F c).symm
    _ =
        (H.residueDegree rationalCyclotomicDegreeData : ℕ) •
          normalizedCyclotomicZHatIdeleClassValueContinuous F c := by
      exact
        congrArg
          (fun n : ℕ =>
            n • normalizedCyclotomicZHatIdeleClassValueContinuous F c)
          hdegree

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ComplexificationArtin.RationalComplexification
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# The rational cyclotomic complexification

This module realizes the quadratic complexification as the fourth-root
cyclotomic field and proves the rational principal-idele Artin formula.
-/

open scoped BigOperators Classical IsMulCommutative NumberField
open NumberField IsDedekindDomain
open IdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

/-- The rational prime used to realize the quadratic complexification
as the fourth-root cyclotomic field. -/
def rationalComplexificationPrime : Nat.Primes :=
  ⟨2, Nat.prime_two⟩

/-- The cyclotomic level `4` used for the rational complexification. -/
abbrev rationalComplexificationCyclotomicOrder : ℕ+ :=
  ⟨rationalComplexificationPrime.1 ^ 2,
    pow_pos rationalComplexificationPrime.2.pos 2⟩

local instance rationalComplexificationPrimeFact :
    Fact rationalComplexificationPrime.1.Prime :=
  ⟨rationalComplexificationPrime.2⟩

local instance rationalComplexificationPrimeSquareNeZero :
    NeZero (rationalComplexificationPrime.1 ^ 2) :=
  ⟨pow_ne_zero 2 rationalComplexificationPrime.2.ne_zero⟩

/-- The actual rational cyclotomic field generated by fourth roots of
unity, inside the rational cyclotomic closure. -/
abbrev rationalComplexificationCyclotomicField :
    IntermediateField ℚ KummerTheory.rationalCyclotomicField :=
  KummerTheory.rationalCyclotomicLevel
    rationalComplexificationCyclotomicOrder

noncomputable instance
    rationalComplexificationCyclotomicField_isCyclotomicFour :
    IsCyclotomicExtension {4} ℚ
      rationalComplexificationCyclotomicField := by
  change
    IsCyclotomicExtension
      {(rationalComplexificationCyclotomicOrder : ℕ)} ℚ
      rationalComplexificationCyclotomicField
  exact
    KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
      rationalComplexificationCyclotomicOrder

noncomputable instance
    rationalComplexificationCyclotomicField_isCMField :
    NumberField.IsCMField rationalComplexificationCyclotomicField := by
  apply IsCyclotomicExtension.Rat.isCMField
    rationalComplexificationCyclotomicField
    (S := {4})
  exact
    ⟨4, Set.mem_singleton 4, by norm_num⟩

noncomputable local instance
    rationalComplexificationCyclotomicField_finiteDimensional :
    FiniteDimensional ℚ rationalComplexificationCyclotomicField :=
  rationalCyclotomicPrincipalPrimeLevelFiniteDimensional
    rationalComplexificationCyclotomicOrder

noncomputable local instance
    rationalComplexificationCyclotomicField_numberField :
    NumberField rationalComplexificationCyclotomicField :=
  KummerTheory.rationalCyclotomicLevel_numberField
    rationalComplexificationCyclotomicOrder

noncomputable local instance
    rationalComplexificationCyclotomicField_isAbelianGalois :
    IsAbelianGalois ℚ rationalComplexificationCyclotomicField :=
  rationalCyclotomicPrincipalPrimeLevelIsAbelianGalois
    rationalComplexificationCyclotomicOrder

/-- The complex number `I` is a primitive fourth root of unity. -/
theorem complexI_isPrimitiveRoot_four :
    IsPrimitiveRoot Complex.I 4 := by
  convert Complex.isPrimitiveRoot_exp 4 (by norm_num) using 1
  calc
    Complex.I =
        Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) :=
      Complex.exp_pi_div_two_mul_I.symm
    _ = Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I / (4 : ℂ)) := by
      congr 1
      ring

/-- The concrete fourth-root cyclotomic field inside `ℂ`.

It is defined by adjoining all fourth roots of unity, so it is
independent of a choice between `I` and `-I` and is visibly preserved
by complex conjugation. -/
def complexFourthRootField :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    {z : ℂ |
      ∃ n ∈ ({4} : Set ℕ), n ≠ 0 ∧ z ^ n = 1}

noncomputable instance complexFourthRootField_isCyclotomic :
    IsCyclotomicExtension {4} ℚ complexFourthRootField := by
  apply
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
      ({4} : Set ℕ) ℚ ℂ
  intro n hn _hn0
  rw [Set.mem_singleton_iff] at hn
  subst n
  exact ⟨Complex.I, complexI_isPrimitiveRoot_four⟩

noncomputable instance complexFourthRootField_finiteDimensional :
    FiniteDimensional ℚ complexFourthRootField :=
  IsCyclotomicExtension.finiteDimensional
    ({4} : Set ℕ) ℚ complexFourthRootField

noncomputable instance complexFourthRootField_numberField :
    NumberField complexFourthRootField :=
  IsCyclotomicExtension.numberField
    ({4} : Set ℕ) ℚ complexFourthRootField

/-- Identification of the abstract rational fourth-root cyclotomic
field used by the rational product formula with its concrete copy in
`ℂ`. -/
noncomputable def rationalComplexificationComplexEquiv :
    rationalComplexificationCyclotomicField ≃ₐ[ℚ]
      complexFourthRootField :=
  IsCyclotomicExtension.algEquiv
    ({4} : Set ℕ) ℚ
    rationalComplexificationCyclotomicField
    complexFourthRootField

/-- The concrete fourth-root field is stable under complex
conjugation. -/
theorem complexFourthRootField_map_complexConjugation :
    complexFourthRootField.map
        (Complex.conjAe.restrictScalars ℚ).toAlgHom =
      complexFourthRootField := by
  rw [complexFourthRootField, IntermediateField.adjoin_map]
  congr 1
  ext z
  constructor
  · rintro ⟨x, ⟨n, hn, hn0, hx⟩, rfl⟩
    refine ⟨n, hn, hn0, ?_⟩
    rw [← map_pow, hx, map_one]
  · intro hz
    refine ⟨star z, ?_, ?_⟩
    rcases hz with ⟨n, hn, hn0, hz⟩
    refine ⟨n, hn, hn0, ?_⟩
    rw [← star_pow, hz, star_one]
    change star (star z) = z
    exact star_star z

/-- The chosen infinite place of the rational complexification is
ramified over the unique real place of `ℚ`. -/
theorem rationalComplexification_chosenInfinitePlace_isRamified :
    (chosenInfinitePlaceAbove
      (L := rationalComplexificationCyclotomicField)
      Rat.infinitePlace).IsRamified ℚ := by
  rw [InfinitePlace.isRamified_iff,
    chosenInfinitePlaceAbove_comap
      (L := rationalComplexificationCyclotomicField)
      Rat.infinitePlace]
  exact
    ⟨IsTotallyComplex.isComplex _, Rat.isReal_infinitePlace⟩

/-- The rational fourth-root cyclotomic field has Galois group of order two. -/
theorem
    rationalComplexification_galoisGroup_card :
    Nat.card
        (rationalComplexificationCyclotomicField ≃ₐ[ℚ]
          rationalComplexificationCyclotomicField) =
      2 := by
  calc
    Nat.card
          (rationalComplexificationCyclotomicField ≃ₐ[ℚ]
            rationalComplexificationCyclotomicField) =
        Module.finrank ℚ rationalComplexificationCyclotomicField :=
      IsGalois.card_aut_eq_finrank
        ℚ rationalComplexificationCyclotomicField
    _ =
        (rationalComplexificationCyclotomicOrder : ℕ).totient := by
      exact
        IsCyclotomicExtension.finrank
          rationalComplexificationCyclotomicField
          (Polynomial.cyclotomic.irreducible_rat (by
            change 0 < 2 ^ 2
            norm_num))
    _ = 2 := by
      change (2 ^ 2).totient = 2
      rw [Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2)]
      norm_num

/-- The real coordinate of the infinite component of a rational principal
idele is the original rational number. -/
theorem
    rationalPrincipalInfiniteComponent_realCoordinate
    (x : ℚˣ) :
    InfinitePlace.Completion.ringEquivRealOfIsReal
        Rat.isReal_infinitePlace
        ((IdeleGroup.infiniteComponent
          Rat.infinitePlace
          (IdeleGroup.principalIdele ℚ x) :
            Rat.infinitePlace.Completionˣ) :
          Rat.infinitePlace.Completion) =
      (x : ℚ) := by
  rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply]
  rw [IdeleGroup.infiniteComponent_principalIdele]
  rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
  simp only [WithAbs.equiv_apply, eq_ratCast]

/-- A rational principal idele with positive numerator has trivial
infinite Artin factor in the rational complexification. -/
theorem
    rationalComplexificationPrincipalInfiniteArtin_eq_one_of_num_pos
    (x : ℚˣ) (hx : 0 < (x : ℚ).num) :
    chosenInfinitePlaceArtinMonoidHom
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        Rat.infinitePlace
        (IdeleGroup.infiniteComponent
          Rat.infinitePlace
          (IdeleGroup.principalIdele ℚ x)) =
      1 := by
  apply
    chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
      (K := ℚ)
      (L := rationalComplexificationCyclotomicField)
      Rat.infinitePlace Rat.isReal_infinitePlace
  rw [rationalPrincipalInfiniteComponent_realCoordinate]
  exact_mod_cast Rat.num_pos.mp hx

/-- A rational principal idele with negative numerator has nontrivial
infinite Artin factor in the rational complexification. -/
theorem
    rationalComplexificationPrincipalInfiniteArtin_ne_one_of_num_neg
    (x : ℚˣ) (hx : (x : ℚ).num < 0) :
    chosenInfinitePlaceArtinMonoidHom
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        Rat.infinitePlace
        (IdeleGroup.infiniteComponent
          Rat.infinitePlace
          (IdeleGroup.principalIdele ℚ x)) ≠
      1 := by
  let E := rationalComplexificationCyclotomicField
  let v := Rat.infinitePlace
  let w := chosenInfinitePlaceAbove (L := E) v
  have hw :
      w.comap (algebraMap ℚ E) = v :=
    chosenInfinitePlaceAbove_comap (L := E) v
  let : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace ℚ => q.1) hw⟩
  intro htrivial
  have hnorm :
      IdeleGroup.infiniteComponent v
          (IdeleGroup.principalIdele ℚ x) ∈
        infiniteTensorNormSubgroup
          (K := ℚ) (L := E) v := by
    rw [← chosenInfinitePlaceArtinMonoidHom_ker
      (K := ℚ) (L := E) v]
    exact htrivial
  rw [infiniteTensorNormSubgroup_eq_localNormSubgroup
    (K := ℚ) (L := E) v w hw] at hnorm
  obtain ⟨z, hz⟩ := hnorm
  have hpositive :=
    infinitePlace_normUnits_real_complex_pos
      (K := ℚ) v w hw
      Rat.isReal_infinitePlace
      rationalComplexification_chosenInfinitePlace_isRamified.isComplex
      z
  rw [hz] at hpositive
  rw [rationalPrincipalInfiniteComponent_realCoordinate] at hpositive
  have hxReal : (((x : ℚ) : ℝ) ≤ 0) := by
    exact_mod_cast (Rat.num_neg.mp hx).le
  exact (not_lt_of_ge hxReal) hpositive

/-- The cyclotomic character of the rational fourth-root field. -/
 noncomputable def rationalComplexificationCharacter :
    (rationalComplexificationCyclotomicField ≃ₐ[ℚ]
        rationalComplexificationCyclotomicField) ≃*
      (ZMod (rationalComplexificationPrime.1 ^ 2))ˣ :=
  IsCyclotomicExtension.Rat.galEquivZMod
    (rationalComplexificationPrime.1 ^ 2)
    rationalComplexificationCyclotomicField
    (hK :=
      KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
        rationalComplexificationCyclotomicOrder)

private theorem rationalComplexificationCharacter_apply
    (σ : rationalComplexificationCyclotomicField ≃ₐ[ℚ]
      rationalComplexificationCyclotomicField) :
    rationalComplexificationCharacter σ =
      IsCyclotomicExtension.Rat.galEquivZMod
        (rationalComplexificationPrime.1 ^ 2)
        rationalComplexificationCyclotomicField
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            rationalComplexificationCyclotomicOrder) σ :=
  rfl

/-- The finite-place Artin product of a rational principal idele in
the fourth-root character is its rational sign unit. -/
private theorem rationalComplexificationFiniteArtin_character
    (x : ℚˣ) :
    rationalComplexificationCharacter
        (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L := rationalComplexificationCyclotomicField)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x))) =
      Units.map (PadicInt.toZModPow 2).toMonoidHom
        (rationalSignPadicUnit x rationalComplexificationPrime) := by
  have hmap :=
    MonoidHom.map_finprod
      rationalComplexificationCharacter.toMonoidHom
      (finitePlaceArtinFactors_hasFiniteMulSupport
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        (IdeleGroup.principalIdele ℚ x))
  calc
    rationalComplexificationCharacter
          (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
            chosenFinitePlaceArtinMonoidHom
              (K := ℚ)
              (L := rationalComplexificationCyclotomicField)
              v
              (IdeleGroup.finiteComponent v
                (IdeleGroup.principalIdele ℚ x))) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          rationalComplexificationCharacter
            (chosenFinitePlaceArtinMonoidHom
              (K := ℚ)
              (L := rationalComplexificationCyclotomicField)
              v
              (IdeleGroup.finiteComponent v
                (IdeleGroup.principalIdele ℚ x))) :=
      hmap
    _ = _ := by
      rw [← rationalCyclotomicPrincipalFinitePlaceProduct_eq_sign
        rationalComplexificationPrime 2 x]
      apply finprod_congr
      intro v
      rw [rationalComplexificationCharacter_apply]

/-- A group of order two has a unique nonidentity automorphism. -/
private theorem rationalComplexification_existsUnique_nontrivial :
    ∃! σ :
      rationalComplexificationCyclotomicField ≃ₐ[ℚ]
        rationalComplexificationCyclotomicField,
      σ ≠ 1 := by
  rw [← Nat.card_eq_two_iff' (1 :
    rationalComplexificationCyclotomicField ≃ₐ[ℚ]
      rationalComplexificationCyclotomicField)]
  exact rationalComplexification_galoisGroup_card

private theorem rationalComplexification_signCharacter_ne_one_of_num_neg
    (x : ℚˣ) (hx : (x : ℚ).num < 0) :
    Units.map (PadicInt.toZModPow 2).toMonoidHom
        (rationalSignPadicUnit x rationalComplexificationPrime) ≠
      1 := by
  intro h
  have hval := congrArg Units.val h
  rw [rationalSignPadicUnit_toZModPow_val] at hval
  rw [Int.sign_eq_neg_one_of_neg hx] at hval
  norm_num [rationalComplexificationPrime] at hval
  exact (by decide : (-1 : ZMod (2 ^ 2)) ≠ 1) hval

private theorem rationalComplexification_signCharacter_eq_one_of_num_pos
    (x : ℚˣ) (hx : 0 < (x : ℚ).num) :
    Units.map (PadicInt.toZModPow 2).toMonoidHom
        (rationalSignPadicUnit x rationalComplexificationPrime) =
      1 := by
  apply Units.ext
  rw [rationalSignPadicUnit_toZModPow_val]
  rw [Int.sign_eq_one_of_pos hx]
  norm_num

/-- The chosen global Artin product for the actual rational
complexification is trivial on every rational principal idele. -/
@[simp]
theorem rationalComplexificationGlobalArtin_principalIdele
    (x : ℚˣ) :
    globalArtinMonoidHom
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        (IdeleGroup.principalIdele ℚ x) =
      1 := by
  rw [globalArtinMonoidHom_apply, Fintype.prod_unique]
  let u :=
    IdeleGroup.infiniteComponent
      Rat.infinitePlace
      (IdeleGroup.principalIdele ℚ x)
  let infiniteFactor :=
    chosenInfinitePlaceArtinMonoidHom
      (K := ℚ)
      (L := rationalComplexificationCyclotomicField)
      Rat.infinitePlace u
  let finiteFactor :=
    ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
      chosenFinitePlaceArtinMonoidHom
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        v
        (IdeleGroup.finiteComponent v
          (IdeleGroup.principalIdele ℚ x))
  change infiniteFactor * finiteFactor = 1
  let character :=
    rationalComplexificationCharacter
  have hfiniteCharacter :
      character finiteFactor =
        Units.map (PadicInt.toZModPow 2).toMonoidHom
          (rationalSignPadicUnit x rationalComplexificationPrime) := by
    simpa only [character, finiteFactor] using
      rationalComplexificationFiniteArtin_character x
  have hnum : (x : ℚ).num ≠ 0 :=
    Rat.num_ne_zero.mpr x.ne_zero
  have hunique :=
    rationalComplexification_existsUnique_nontrivial
  rcases lt_or_gt_of_ne hnum with hnegative | hpositive
  · have hinfinite : infiniteFactor ≠ 1 := by
      simpa only [infiniteFactor, u] using
        rationalComplexificationPrincipalInfiniteArtin_ne_one_of_num_neg
          x hnegative
    have hsign :
        Units.map (PadicInt.toZModPow 2).toMonoidHom
            (rationalSignPadicUnit x rationalComplexificationPrime) ≠
          1 :=
      rationalComplexification_signCharacter_ne_one_of_num_neg
        x hnegative
    have hfinite : finiteFactor ≠ 1 := by
      intro h
      apply hsign
      rw [← hfiniteCharacter, h, map_one]
    have heq : infiniteFactor = finiteFactor :=
      hunique.unique hinfinite hfinite
    have hinvNe : finiteFactor⁻¹ ≠ 1 :=
      inv_ne_one.mpr hfinite
    have hinvEq : finiteFactor⁻¹ = finiteFactor :=
      hunique.unique hinvNe hfinite
    calc
      infiniteFactor * finiteFactor =
          finiteFactor⁻¹ * finiteFactor := by
        rw [heq, hinvEq]
      _ = 1 := inv_mul_cancel finiteFactor
  · have hinfinite : infiniteFactor = 1 := by
      simpa only [infiniteFactor, u] using
        rationalComplexificationPrincipalInfiniteArtin_eq_one_of_num_pos
          x hpositive
    have hsign :
        Units.map (PadicInt.toZModPow 2).toMonoidHom
            (rationalSignPadicUnit x rationalComplexificationPrime) =
          1 :=
      rationalComplexification_signCharacter_eq_one_of_num_pos
        x hpositive
    have hfinite : finiteFactor = 1 := by
      apply character.injective
      rw [hfiniteCharacter, hsign, map_one]
    rw [hinfinite, hfinite, mul_one]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ComplexificationArtin.InfinitePlaceOverfield
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# The complex-conjugation overfield at an infinite place

This module realizes the embedded field `L(i)` inside `ℂ`, constructs its
complex place, and identifies ambient complex conjugation on that field.
-/

open scoped Classical IsMulCommutative
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

section ComplexConjugationOverextension

variable
    {K L : Type}
    [Field K]
    [Field L] [NumberField L] [Algebra K L]

/-- The field range of a complex embedding is preserved by complex
conjugation when a relative automorphism realizes that conjugation. -/
theorem complexEmbeddingFieldRange_map_complexConjugation
    (φ : L →+* ℂ)
    (σ : L ≃ₐ[K] L)
    (hσ : NumberField.ComplexEmbedding.IsConj φ σ) :
    φ.toRatAlgHom.fieldRange.map
        (Complex.conjAe.restrictScalars ℚ).toAlgHom =
      φ.toRatAlgHom.fieldRange := by
  rw [AlgHom.map_fieldRange]
  apply SetLike.ext
  intro z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨σ x, ?_⟩
    exact hσ.eq x
  · rintro ⟨x, rfl⟩
    refine ⟨σ.symm x, ?_⟩
    calc
      (Complex.conjAe.restrictScalars ℚ)
          (φ (σ.symm x)) =
          φ (σ (σ.symm x)) :=
        (hσ.eq (σ.symm x)).symm
      _ = φ x := by rw [σ.apply_symm_apply]

variable
    [NumberField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- The concrete field `L(i)` inside `ℂ`, formed using the complex
embedding belonging to the chosen place above `v`. -/
def infinitePlaceComplexificationOverfield
    (v : InfinitePlace K) :
    IntermediateField ℚ ℂ :=
  (InfinitePlace.embedding
      (chosenInfinitePlaceAbove (L := L) v)).toRatAlgHom.fieldRange ⊔
    complexFourthRootField

@[reducible]
noncomputable local instance
    infinitePlaceComplexificationOverfieldRationalAlgebra
    (v : InfinitePlace K) :
    Algebra ℚ
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (infinitePlaceComplexificationOverfield
    (K := K) (L := L) v).algebra'

noncomputable instance
    infinitePlaceComplexificationOverfield_finiteDimensional
    (v : InfinitePlace K) :
    FiniteDimensional ℚ
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) := by
  let φ :=
    (InfinitePlace.embedding
      (chosenInfinitePlaceAbove (L := L) v)).toRatAlgHom
  let : FiniteDimensional ℚ φ.fieldRange :=
    φ.equivFieldRange.toLinearEquiv.finiteDimensional
  exact
    IntermediateField.finiteDimensional_sup
      φ.fieldRange complexFourthRootField

noncomputable instance
    infinitePlaceComplexificationOverfield_numberField
    (v : InfinitePlace K) :
    NumberField
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  NumberField.of_module_finite ℚ
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)

/-- The chosen top-field embedding `L → L(i)`. -/
noncomputable def infinitePlaceComplexificationOverfieldEmbedding
    (v : InfinitePlace K) :
    L →ₐ[ℚ]
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v :=
  let φ :=
    (InfinitePlace.embedding
      (chosenInfinitePlaceAbove (L := L) v)).toRatAlgHom
  φ.codRestrict
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v).toSubalgebra
    (fun x =>
      (show
        φ.fieldRange ≤
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v from
        le_sup_left)
        (show φ x ∈ φ.fieldRange from
          (AlgHom.mem_fieldRange).mpr ⟨x, rfl⟩))

omit [NumberField K] [FiniteDimensional K L] in
/-- The chosen embedding into the complexification overfield agrees
with the original complex embedding after coercion to `ℂ`. -/
@[simp]
theorem infinitePlaceComplexificationOverfieldEmbedding_coe
    (v : InfinitePlace K) (x : L) :
    ((infinitePlaceComplexificationOverfieldEmbedding
        (K := K) (L := L) v x :
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) : ℂ) =
      InfinitePlace.embedding
        (chosenInfinitePlaceAbove (L := L) v) x := by
  change
    (InfinitePlace.embedding
      (chosenInfinitePlaceAbove (L := L) v)).toRatAlgHom x =
      InfinitePlace.embedding
        (chosenInfinitePlaceAbove (L := L) v) x
  rfl

noncomputable instance
    infinitePlaceComplexificationOverfield_algebra
    (v : InfinitePlace K) :
    Algebra L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (infinitePlaceComplexificationOverfieldEmbedding
    (K := K) (L := L) v).toRingHom.toAlgebra

/-- The scalar action belonging to the chosen top-field embedding. -/
noncomputable instance
    infinitePlaceComplexificationOverfield_smul
    (v : InfinitePlace K) :
    SMul L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (infinitePlaceComplexificationOverfield_algebra
    (K := K) (L := L) v).toSMul

instance
    infinitePlaceComplexificationOverfield_ratScalarTower
    (v : InfinitePlace K) :
    IsScalarTower ℚ L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  IsScalarTower.of_algebraMap_eq'
    (infinitePlaceComplexificationOverfieldEmbedding
      (K := K) (L := L) v).comp_algebraMap.symm

noncomputable instance
    infinitePlaceComplexificationOverfield_baseAlgebra
    (v : InfinitePlace K) :
    Algebra K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  ((infinitePlaceComplexificationOverfieldEmbedding
      (K := K) (L := L) v).comp
    (IsScalarTower.toAlgHom ℚ K L)).toRingHom.toAlgebra

/-- The scalar action induced from the original base-field embedding. -/
noncomputable instance
    infinitePlaceComplexificationOverfield_baseSmul
    (v : InfinitePlace K) :
    SMul K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (infinitePlaceComplexificationOverfield_baseAlgebra
    (K := K) (L := L) v).toSMul

instance
    infinitePlaceComplexificationOverfield_baseRatScalarTower
    (v : InfinitePlace K) :
    IsScalarTower ℚ K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  IsScalarTower.of_algebraMap_eq'
    (((infinitePlaceComplexificationOverfieldEmbedding
        (K := K) (L := L) v).comp
      (IsScalarTower.toAlgHom ℚ K L)).comp_algebraMap).symm

instance
    infinitePlaceComplexificationOverfield_scalarTower
    (v : InfinitePlace K) :
    IsScalarTower K L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance
    infinitePlaceComplexificationOverfield_finiteDimensional_over_extension
    (v : InfinitePlace K) :
    FiniteDimensional L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  FiniteDimensional.right ℚ L
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)

/-- The cyclotomic fourth-root field embeds into the concrete
overfield through its copy in `ℂ`. -/
noncomputable def
    rationalComplexificationEmbeddingInInfinitePlaceOverfield
    (v : InfinitePlace K) :
    rationalComplexificationCyclotomicField →ₐ[ℚ]
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v :=
  (IntermediateField.inclusion
      (show
        complexFourthRootField ≤
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v from
        le_sup_right)).comp
    (rationalComplexificationComplexEquiv.toAlgHom)

noncomputable instance
    rationalComplexification_infinitePlaceOverfield_algebra
    (v : InfinitePlace K) :
    Algebra rationalComplexificationCyclotomicField
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (rationalComplexificationEmbeddingInInfinitePlaceOverfield
    (K := K) (L := L) v).toRingHom.toAlgebra

/-- The scalar action induced by the concrete fourth-root-field
embedding.  Declaring it directly keeps instance search away from
unrelated intermediate-field algebra structures. -/
noncomputable instance
    rationalComplexification_infinitePlaceOverfield_smul
    (v : InfinitePlace K) :
    SMul rationalComplexificationCyclotomicField
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (rationalComplexification_infinitePlaceOverfield_algebra
    (K := K) (L := L) v).toSMul

instance
    rationalComplexification_infinitePlaceOverfield_scalarTower
    (v : InfinitePlace K) :
    IsScalarTower ℚ rationalComplexificationCyclotomicField
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  IsScalarTower.of_algebraMap_eq'
    (rationalComplexificationEmbeddingInInfinitePlaceOverfield
      (K := K) (L := L) v).comp_algebraMap.symm

/-- The copy of the given abelian extension inside the concrete
complexification overfield, viewed over the original base field. -/
noncomputable def infinitePlaceEmbeddedExtensionField
    (v : InfinitePlace K) :
    IntermediateField K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (IsScalarTower.toAlgHom K L
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)).fieldRange

noncomputable instance
    infinitePlaceEmbeddedExtensionField_isAbelianGalois
    (v : InfinitePlace K) :
    IsAbelianGalois K
      (infinitePlaceEmbeddedExtensionField
        (K := K) (L := L) v) :=
  IsAbelianGalois.of_algHom
    (IsScalarTower.toAlgHom K L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)).equivFieldRange.symm.toAlgHom

/-- The fourth-root cyclotomic factor over the original base field,
inside the concrete complexification overfield. -/
noncomputable def infinitePlaceBaseFourthRootField
    (v : InfinitePlace K) :
    IntermediateField K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  IntermediateField.adjoin K
    {z :
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v |
      ∃ n ∈ ({4} : Set ℕ), n ≠ 0 ∧ z ^ n = 1}

noncomputable instance
    infinitePlaceBaseFourthRootField_isCyclotomic
    (v : InfinitePlace K) :
    IsCyclotomicExtension {4} K
      (infinitePlaceBaseFourthRootField
        (K := K) (L := L) v) := by
  apply
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
      ({4} : Set ℕ) K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)
  intro n hn _hn0
  rw [Set.mem_singleton_iff] at hn
  subst n
  let C :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let ζ : C :=
    ⟨Complex.I,
      (show complexFourthRootField ≤ C from le_sup_right)
        (IntermediateField.subset_adjoin
          ℚ
          {z : ℂ |
            ∃ n ∈ ({4} : Set ℕ),
              n ≠ 0 ∧ z ^ n = 1}
          ⟨4, Set.mem_singleton 4, by norm_num,
            by norm_num [pow_succ, Complex.I_sq]⟩)⟩
  refine ⟨ζ, ?_⟩
  apply IsPrimitiveRoot.of_map_of_injective
    (f :=
      (C.val : C →ₐ[ℚ] ℂ))
    (ζ := ζ)
    (k := 4)
  · change IsPrimitiveRoot Complex.I 4
    exact complexI_isPrimitiveRoot_four
  · exact C.val.injective

noncomputable instance
    infinitePlaceBaseFourthRootField_isAbelianGalois
    (v : InfinitePlace K) :
    IsAbelianGalois K
      (infinitePlaceBaseFourthRootField
        (K := K) (L := L) v) :=
  IsCyclotomicExtension.isAbelianGalois
    ({4} : Set ℕ) K
    (infinitePlaceBaseFourthRootField
      (K := K) (L := L) v)

omit [FiniteDimensional K L] in
 noncomputable def infinitePlaceRatEmbeddedExtensionField
    (v : InfinitePlace K) :
    IntermediateField ℚ
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  let φ :=
    (InfinitePlace.embedding
      (chosenInfinitePlaceAbove (L := L) v)).toRatAlgHom
  φ.fieldRange.restrict
    (show
      φ.fieldRange ≤
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v from
      le_sup_left)

omit [FiniteDimensional K L] in
 noncomputable def infinitePlaceRatFourthRootField
    (v : InfinitePlace K) :
    IntermediateField ℚ
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  complexFourthRootField.restrict
    (show
      complexFourthRootField ≤
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v from
      le_sup_right)

omit [FiniteDimensional K L] in
 noncomputable def infinitePlaceRatComplexificationFactors
    (v : InfinitePlace K) :
    IntermediateField ℚ
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  (infinitePlaceEmbeddedExtensionField
      (K := K) (L := L) v ⊔
    infinitePlaceBaseFourthRootField
      (K := K) (L := L) v).restrictScalars ℚ

omit [FiniteDimensional K L] in
private theorem infinitePlaceRatEmbeddedExtensionField_le_factors
    (v : InfinitePlace K) :
    infinitePlaceRatEmbeddedExtensionField
          (K := K) (L := L) v ≤
      infinitePlaceRatComplexificationFactors
          (K := K) (L := L) v := by
  let C :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let φ :=
    (InfinitePlace.embedding
      (chosenInfinitePlaceAbove (L := L) v)).toRatAlgHom
  let A :=
    infinitePlaceEmbeddedExtensionField
      (K := K) (L := L) v
  let B :=
    infinitePlaceBaseFourthRootField
      (K := K) (L := L) v
  intro x hx
  have hx' :
      (x : C).1 ∈ φ.fieldRange :=
    (IntermediateField.mem_restrict
      (show φ.fieldRange ≤ C from le_sup_left) x).mp hx
  obtain ⟨y, hy⟩ := hx'
  change (x : C) ∈ A ⊔ B
  apply (show A ≤ A ⊔ B from le_sup_left)
  change
    (x : C) ∈
      (IsScalarTower.toAlgHom K L C).fieldRange
  refine ⟨y, ?_⟩
  apply Subtype.ext
  calc
    ((IsScalarTower.toAlgHom K L C y : C) : ℂ) =
        InfinitePlace.embedding
          (chosenInfinitePlaceAbove (L := L) v) y := by
      change
        ((infinitePlaceComplexificationOverfieldEmbedding
            (K := K) (L := L) v y : C) : ℂ) = _
      exact
        infinitePlaceComplexificationOverfieldEmbedding_coe
          (K := K) (L := L) v y
    _ = (x : C).1 := hy

omit [FiniteDimensional K L] in
private theorem infinitePlaceRatFourthRootField_le_factors
    (v : InfinitePlace K) :
    infinitePlaceRatFourthRootField
          (K := K) (L := L) v ≤
      infinitePlaceRatComplexificationFactors
          (K := K) (L := L) v := by
  let C :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let A :=
    infinitePlaceEmbeddedExtensionField
      (K := K) (L := L) v
  let B :=
    infinitePlaceBaseFourthRootField
      (K := K) (L := L) v
  intro x hx
  have hx' :
      (x : C).1 ∈ complexFourthRootField :=
    (IntermediateField.mem_restrict
      (show complexFourthRootField ≤ C from le_sup_right) x).mp hx
  let y : complexFourthRootField := ⟨(x : C).1, hx'⟩
  let i : complexFourthRootField →ₐ[ℚ] C :=
    IntermediateField.inclusion
      (show complexFourthRootField ≤ C from le_sup_right)
  have hy :
      y ∈
        Algebra.adjoin ℚ
          {z : complexFourthRootField |
            ∃ n ∈ ({4} : Set ℕ),
              n ≠ 0 ∧ z ^ n = 1} :=
    IsCyclotomicExtension.adjoin_roots y
  have hiy : i y ∈ B := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      change
        i z ∈
          IntermediateField.adjoin K
            {w : C |
              ∃ n ∈ ({4} : Set ℕ),
                n ≠ 0 ∧ w ^ n = 1}
      apply IntermediateField.subset_adjoin K
      rcases hz with ⟨n, hn, hn0, hz⟩
      exact
        ⟨n, hn, hn0, by
          rw [← map_pow, hz, map_one]⟩
    · intro q
      rw [i.commutes,
        IsScalarTower.algebraMap_apply ℚ K C]
      exact B.algebraMap_mem (algebraMap ℚ K q)
    · intro z w _hz _hw hiz hiw
      exact B.add_mem hiz hiw
    · intro z w _hz _hw hiz hiw
      exact B.mul_mem hiz hiw
  change (x : C) ∈ A ⊔ B
  apply (show B ≤ A ⊔ B from le_sup_right)
  have hiyx : i y = (x : C) := by
    apply Subtype.ext
    rfl
  rw [← hiyx]
  exact hiy

omit [NumberField K] [FiniteDimensional K L] in
private theorem infinitePlaceRatComplexificationFactors_sup
    (v : InfinitePlace K) :
    infinitePlaceRatEmbeddedExtensionField
          (K := K) (L := L) v ⊔
        infinitePlaceRatFourthRootField
          (K := K) (L := L) v =
      ⊤ := by
  apply IntermediateField.lift_injective
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)
  rw [infinitePlaceRatEmbeddedExtensionField,
    infinitePlaceRatFourthRootField,
    IntermediateField.lift_sup,
    IntermediateField.lift_restrict,
    IntermediateField.lift_restrict,
    IntermediateField.lift_top]
  rfl

omit [FiniteDimensional K L] in
/-- The embedded abelian extension and the base-changed fourth-root
factor generate the whole concrete complexification overfield. -/
theorem infinitePlaceComplexificationFactors_sup
    (v : InfinitePlace K) :
    infinitePlaceEmbeddedExtensionField
          (K := K) (L := L) v ⊔
        infinitePlaceBaseFourthRootField
          (K := K) (L := L) v =
      ⊤ := by
  apply
    (IntermediateField.restrictScalars_eq_top_iff
      (K := ℚ)).mp
  change
    infinitePlaceRatComplexificationFactors
        (K := K) (L := L) v =
      ⊤
  apply top_unique
  rw [← infinitePlaceRatComplexificationFactors_sup
    (K := K) (L := L) v]
  exact sup_le
    (infinitePlaceRatEmbeddedExtensionField_le_factors
      (K := K) (L := L) v)
    (infinitePlaceRatFourthRootField_le_factors
      (K := K) (L := L) v)

noncomputable instance
    infinitePlaceComplexificationOverfield_isAbelianGalois_over_base
    (v : InfinitePlace K) :
    IsAbelianGalois K
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) := by
  let C :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let A :=
    infinitePlaceEmbeddedExtensionField
      (K := K) (L := L) v
  let B :=
    infinitePlaceBaseFourthRootField
      (K := K) (L := L) v
  let : FiniteDimensional K A :=
    (IsScalarTower.toAlgHom K L C).equivFieldRange.toLinearEquiv
      |>.finiteDimensional
  let : FiniteDimensional K B :=
    IsCyclotomicExtension.finiteDimensional
      ({4} : Set ℕ) K B
  let :
      IsAbelianGalois K
        (⊤ : IntermediateField K C) := by
    rw [← infinitePlaceComplexificationFactors_sup
      (K := K) (L := L) v]
    exact
      AlgebraicNumberTheory.isAbelianGalois_sup K A B
  exact
    IsAbelianGalois.of_algHom
      (IntermediateField.topEquiv.symm.toAlgHom :
        C →ₐ[K] (⊤ : IntermediateField K C))

noncomputable instance
    infinitePlaceComplexificationOverfield_isTotallyComplex
    (v : InfinitePlace K) :
    IsTotallyComplex
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  NumberField.isTotallyComplex_of_algebra
    rationalComplexificationCyclotomicField
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)

/-- The infinite place on the concrete overfield induced by its
inclusion into `ℂ`. -/
noncomputable def infinitePlaceComplexificationOverfieldComplexPlace
    (v : InfinitePlace K) :
    InfinitePlace
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :=
  InfinitePlace.mk
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v).val.toRingHom

omit [NumberField K] [FiniteDimensional K L] in
/-- Complex conjugation preserves the concrete overfield `L(i)` at a
ramified chosen place.  Preservation of the `L`-factor is the actual
local Artin value being a conjugation; preservation of the fourth-root
factor is intrinsic. -/
theorem infinitePlaceComplexificationOverfield_map_complexConjugation
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v).map
        (Complex.conjAe.restrictScalars ℚ).toAlgHom =
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v := by
  rw [infinitePlaceComplexificationOverfield,
    IntermediateField.map_sup,
    complexEmbeddingFieldRange_map_complexConjugation
      (K := K)
      (L := L)
      (φ :=
        InfinitePlace.embedding
          (chosenInfinitePlaceAbove (L := L) v))
      (σ :=
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (-1 : v.Completionˣ))
      (hσ :=
        chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified
          (K := K) (L := L) v hRamified),
    complexFourthRootField_map_complexConjugation]

/-- Complex conjugation restricted to the actual overfield `L(i)`. -/
noncomputable def ramifiedInfinitePlaceOverfieldConjugation
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    infinitePlaceComplexificationOverfield
          (K := K) (L := L) v ≃ₐ[ℚ]
      infinitePlaceComplexificationOverfield
          (K := K) (L := L) v :=
  (IntermediateField.equivMap
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)
      (Complex.conjAe.restrictScalars ℚ).toAlgHom).trans
    (IntermediateField.equivOfEq
      (infinitePlaceComplexificationOverfield_map_complexConjugation
        (K := K) (L := L) v hRamified))

omit [NumberField K] [FiniteDimensional K L] in
/-- The restricted overfield automorphism acts by ambient complex
conjugation. -/
@[simp]
theorem ramifiedInfinitePlaceOverfieldConjugation_apply
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (z :
      infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) :
    (ramifiedInfinitePlaceOverfieldConjugation
        (K := K) (L := L) v hRamified z : ℂ) =
      star (z : ℂ) := by
  rfl

omit [NumberField K] [FiniteDimensional K L] in
/-- The restricted overfield complex conjugation is an involution. -/
@[simp]
theorem ramifiedInfinitePlaceOverfieldConjugation_sq
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceOverfieldConjugation
          (K := K) (L := L) v hRamified *
        ramifiedInfinitePlaceOverfieldConjugation
          (K := K) (L := L) v hRamified =
      1 := by
  apply AlgEquiv.ext
  intro z
  apply Subtype.ext
  change
    (ramifiedInfinitePlaceOverfieldConjugation
        (K := K) (L := L) v hRamified
        (ramifiedInfinitePlaceOverfieldConjugation
          (K := K) (L := L) v hRamified z) : ℂ) =
      (z : ℂ)
  simp only [ramifiedInfinitePlaceOverfieldConjugation_apply,
    star_star]

end ComplexConjugationOverextension

end Reciprocity
end GlobalClassFieldTheory

end

end
