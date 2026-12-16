-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0212
public import DZ436.P0205
public import DZ436.P0211
public import DZ436.P0204
public import DZ436.P0207
public import DZ436.P0181
public import DZ436.P0222
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.NarrowRayClassModulus
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassGroup
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassOfFinitePrime
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusAt
public import DZ436.P0199
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianExtension
public import DZ436.P0206
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.OrdinaryRayClassModulus
public import DZ436.P0217
public import DZ436.P0191
public import DZ436.P0215
public import Mathlib.NumberTheory.LocalField.Basic

@[expose] public section

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.ExistsRayArtinModulusProjection
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Existence of a modulus-compatible ray class field embedding

Reducing the modulus yields an embedding of ray class field realizations
that intertwines their Artin maps.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

private theorem rayArtin_prime_eq_arithmeticPrimeArtin
    {K : Type} [Field K] [NumberField K]
    {m : RayClassModulus K} (R : RayClassFieldRealization K m)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    R.rayArtin (rayClassOfFinitePrime m v hv) =
      GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := R.extension) v := by
  let w₀ := _root_.chosenFinitePlaceExtension (L := R.extension) v
  let w := _root_.finitePlaceExtensionCentre (K := K) (L := R.extension) v w₀
  have hw : w.asIdeal.LiesOver v.asIdeal :=
    _root_.finitePlaceExtensionCentre_liesOver
      (K := K) (L := R.extension) v w₀
  have hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    (R.unramifiedOutsideModulus.1 v hv) w.asIdeal inferInstance hw
  calc
    R.rayArtin (rayClassOfFinitePrime m v hv) =
        arithmeticFrobeniusAt (K := K) w := R.artin_frobenius v hv w hw
    _ = GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := R.extension) v :=
      (GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
        (K := K) (L := R.extension) v w hw hunram).symm

private theorem rayClassFieldRealization_norm_range
    {K : Type} [Field K] [NumberField K]
    {m : RayClassModulus K} (R : RayClassFieldRealization K m) :
    (_root_.ideleClassNorm K R.extension).range =
      (GlobalClassFieldComparison.rayClassModulusToOriginal K m).congruenceSubgroup := by
  let m' := GlobalClassFieldComparison.rayClassModulusToOriginal K m
  let e : RayClass.RayClassGroup m' ≃*
      (R.extension ≃ₐ[K] R.extension) :=
    (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm.trans
      R.artinEquiv
  apply GlobalClassFieldTheory.GlobalClassFields.rayModulus_normSubgroup_eq_of_arithmeticPrimeArtinEquiv
    m' e
  intro v hv
  have hvm : v ∉ m.finitePart.support := hv
  calc
    e (QuotientGroup.mk' m'.congruenceSubgroup
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
          (IdeleGroup.finitePrimeIdele v))) =
        R.rayArtin (rayClassOfFinitePrime m v hvm) := by
      change R.artinEquiv
        ((GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm
          (QuotientGroup.mk' m'.congruenceSubgroup
            (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
              (IdeleGroup.finitePrimeIdele v)))) = _
      rw [← GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele_prime K m v hvm]
      exact congrArg R.artinEquiv
        ((GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm_apply_apply _)
    _ = GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := R.extension) v :=
      rayArtin_prime_eq_arithmeticPrimeArtin R v hvm

/-- A reduction of the modulus yields an embedding of any two ray-class-field
realizations, and this embedding intertwines their Artin maps. -/
theorem exists_rayArtin_modulusProjection
    {K : Type} [Field K] [NumberField K]
    {m n : RayClassModulus K} (hmn : m ≤ n)
    (Rm : RayClassFieldRealization K m)
    (Rn : RayClassFieldRealization K n) :
    ∃ f : Rm.extension →ₐ[K] Rn.extension,
      ∀ (x : RayClassGroup n) (y : Rm.extension),
        Rn.rayArtin x (f y) =
          f (Rm.rayArtin (rayClassIdealModulusProjection K hmn x) y) := by
  have hnorm : (_root_.ideleClassNorm K Rn.extension).range ≤
      (_root_.ideleClassNorm K Rm.extension).range := by
    rw [rayClassFieldRealization_norm_range Rn,
      rayClassFieldRealization_norm_range Rm]
    exact RayClass.Modulus.congruenceSubgroup_antitone hmn
  obtain ⟨f⟩ :=
    GlobalClassFieldTheory.GlobalClassFields.finiteAbelianExtension_nonempty_algHom_of_normRange_le
      (K := K) Rm.extension Rn.extension hnorm
  exact ⟨f, rayArtin_modulusProjection hmn Rm Rn f⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassFieldModulusMonotone
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Ray class fields increase with the modulus

The modulus projection produces an embedding of realizations.  Normality
upgrades that embedding to literal inclusion in the fixed separable closure.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

/-- For `m ≤ n`, every realization of the ray class field of `m` is a
subfield of every realization of the ray class field of `n` in the fixed
separable closure. -/
theorem rayClassFieldRealization_mono_modulus
    {K : Type} [Field K] [NumberField K]
    {m n : RayClassModulus K} (hmn : m ≤ n)
    (Rm : RayClassFieldRealization K m)
    (Rn : RayClassFieldRealization K n) :
    Rm.extension.1 ≤ Rn.extension.1 := by
  obtain ⟨f, _⟩ := exists_rayArtin_modulusProjection hmn Rm Rn
  let σ : Rm.extension →ₐ[K] SeparableClosure K :=
    (IntermediateField.val Rn.extension.1).comp f
  have hσ : σ.fieldRange = Rm.extension.1 :=
    AlgHom.fieldRange_of_normal σ
  rw [← hσ]
  intro x hx
  obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
  exact (f y).property

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.EmbedsInEveryRayClassFieldRealization
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Independence of the ray class field realization

The existential definition of `EmbedsInRayClassField` is independent of
which Frobenius-normalized realization is chosen.  It does not assert
uniqueness of the embedding itself.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

/-- Embedding in some ray class field realization is equivalent to
embedding in every realization for the same modulus. -/
theorem embedsInRayClassField_iff_every_realization
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (m : RayClassModulus K) :
    EmbedsInRayClassField K L m ↔
      ∀ R : RayClassFieldRealization K m,
        Nonempty (L →ₐ[K] R.extension) := by
  constructor
  · rintro ⟨R₀, ⟨f⟩⟩ R
    have hEq : R₀.extension.1 = R.extension.1 :=
      le_antisymm
        (rayClassFieldRealization_mono_modulus le_rfl R₀ R)
        (rayClassFieldRealization_mono_modulus le_rfl R R₀)
    exact ⟨(IntermediateField.equivOfEq hEq).toAlgHom.comp f⟩
  · intro h
    obtain ⟨R⟩ := rayClassField_reciprocity K m
    exact ⟨R, h R⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.BigHilbertClassFieldArtinEquiv
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Artin isomorphism for the big Hilbert class field

The narrow ideal class group is isomorphic to the Galois group of the big
Hilbert class field.  The displayed compatibility with arithmetic Frobenius
fixes the Artin normalization of the isomorphism.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

/-- The narrow class group acts through the Frobenius-normalized Artin
isomorphism on a big Hilbert class field. -/
theorem bigHilbertClassField_artinEquiv
    (K : Type) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsBigHilbertClassField E) :
    ∃ artin : RayClassGroup (narrowRayClassModulus K) ≃*
        (E ≃ₐ[K] E),
      ∀ (v : HeightOneSpectrum (𝓞 K))
        (w : HeightOneSpectrum (𝓞 E)),
        w.asIdeal.LiesOver v.asIdeal →
          artin (narrowRayClassOfFinitePrime v) =
            arithmeticFrobeniusAt (K := K) w := by
  let g :=
    GlobalClassFieldComparison.arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroup_of_isBig E hE
  let artin : RayClassGroup (narrowRayClassModulus K) ≃* (E ≃ₐ[K] E) :=
    (GlobalClassFieldComparison.narrowRayClassGroupEquivNarrowClassGroup K).trans g.symm
  refine ⟨artin, ?_⟩
  intro v w hw
  have hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    hE.1 v w.asIdeal inferInstance hw
  apply g.injective
  calc
    g (artin (narrowRayClassOfFinitePrime v)) =
        QuotientGroup.mk' (RayClass.narrowDenominator (K := K))
          (IdeleGroup.finitePrimeIdele v) := by
      rw [show g (artin (narrowRayClassOfFinitePrime v)) =
          GlobalClassFieldComparison.narrowRayClassGroupEquivNarrowClassGroup K
            (narrowRayClassOfFinitePrime v) from by
        simp only [artin, MulEquiv.trans_apply, g.apply_symm_apply]]
      exact GlobalClassFieldComparison.narrowRayClassGroupEquivNarrowClassGroup_prime v
    _ = g (arithmeticFrobeniusAt (K := K) w) := by
      rw [← GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
        (K := K) (L := E) v w hw hunram]
      exact (GlobalClassFieldComparison.arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroup_prime
        E hE v).symm

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.BigHilbertClassFieldNarrowRayRealization
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The big Hilbert class field as a narrow ray class field

Its narrow-class Artin isomorphism and unramifiedness at finite primes give
a ray-class-field realization whose extension is the original field.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

/-- A big Hilbert class field realizes the narrow ray class group, with
the same extension and arithmetic Frobenius normalization. -/
theorem bigHilbertClassField_hasNarrowRayRealization
    (K : Type) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsBigHilbertClassField E) :
    ∃ R : RayClassFieldRealization K (narrowRayClassModulus K),
      R.extension = E := by
  classical
  obtain ⟨artin, hartin⟩ := bigHilbertClassField_artinEquiv K E hE
  let R : RayClassFieldRealization K (narrowRayClassModulus K) := {
    extension := E
    unramifiedOutsideModulus := by
      constructor
      · intro v _
        exact hE.1 v
      · intro v hv hnot
        have hmem : (⟨v, hv⟩ : RayClassRealPlace K) ∈
            (narrowRayClassModulus K).infinitePart :=
          Finset.mem_univ _
        exact (hnot hmem).elim
    artinEquiv := artin
    artin_frobenius := by
      intro v _ w hw
      change artin (narrowRayClassOfFinitePrime v) =
        arithmeticFrobeniusAt (K := K) w
      exact hartin v w hw }
  exact ⟨R, rfl⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.NarrowRayRealizationIsBigHilbertClassField
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# A narrow ray realization is a big Hilbert class field

The Frobenius-normalized realization of the narrow ray class group is
maximal among finite abelian extensions unramified at finite places.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

/-- Every realization of the narrow ray class group is a big Hilbert class
field, including its maximality property. -/
theorem narrowRayRealization_isBigHilbertClassField
    (K : Type) [Field K] [NumberField K]
    (R : RayClassFieldRealization K (narrowRayClassModulus K)) :
    IsBigHilbertClassField R.extension := by
  obtain ⟨E, hE⟩ := exists_bigHilbertClassField K
  obtain ⟨S, hS⟩ := bigHilbertClassField_hasNarrowRayRealization K E hE
  subst E
  obtain ⟨f, _⟩ :=
    exists_rayArtin_modulusProjection
      (le_refl (narrowRayClassModulus K)) S R
  constructor
  · intro v
    exact R.unramifiedOutsideModulus.1 v (by simp [narrowRayClassModulus])
  · intro F hF
    obtain ⟨g⟩ := hE.2 F hF
    exact ⟨f.comp g⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.BigHilbertClassFieldPrimeSplitting
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Prime splitting in the big Hilbert class field

A finite prime splits completely in the big Hilbert class field precisely
when its narrow ideal class is trivial.  Real-place ramification does not
affect this finite-prime criterion.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- A finite prime splits completely in the big Hilbert class field exactly
when its narrow ray class is trivial. -/
theorem finitePrime_splitsCompletelyInBigHilbertClassField_iff
    (K : Type) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsBigHilbertClassField E)
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePrimeSplitsCompletely K E v ↔
      narrowRayClassOfFinitePrime v = 1 := by
  obtain ⟨artin, hartin⟩ := bigHilbertClassField_artinEquiv K E hE
  have hunram : Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := hE.1 v
  obtain ⟨Q, hQmax, hQover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := 𝓞 E) v.asIdeal
  let : Q.LiesOver v.asIdeal := hQover
  let w : HeightOneSpectrum (𝓞 E) :=
    ⟨Q, hQmax.isPrime,
      Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have hw : w.asIdeal.LiesOver v.asIdeal := hQover
  constructor
  · intro hsplit
    apply artin.injective
    rw [map_one, hartin v w hw]
    exact (arithmeticFrobeniusAt_eq_one_iff_splitsCompletely
      v w hw hunram).2 hsplit
  · intro hclass
    apply (arithmeticFrobeniusAt_eq_one_iff_splitsCompletely
      v w hw hunram).1
    rw [← hartin v w hw, hclass, map_one]

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallHilbertClassFieldArtinEquiv
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Artin isomorphism for the small Hilbert class field

The ordinary ideal class group is isomorphic to the Galois group of the
small Hilbert class field.  The displayed compatibility with arithmetic
Frobenius fixes the Artin normalization of the isomorphism.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

/-- The ordinary class group acts through the Frobenius-normalized Artin
isomorphism on a small Hilbert class field. -/
theorem smallHilbertClassField_artinEquiv
    (K : Type) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsSmallHilbertClassField E) :
    ∃ artin : RayClassGroup (ordinaryRayClassModulus K) ≃*
        (E ≃ₐ[K] E),
      ∀ (v : HeightOneSpectrum (𝓞 K))
        (w : HeightOneSpectrum (𝓞 E)),
        w.asIdeal.LiesOver v.asIdeal →
          artin (ordinaryRayClassOfFinitePrime v) =
            arithmeticFrobeniusAt (K := K) w := by
  let g :=
    SmallHilbertClassFieldComparison.arithmeticSmallHilbertClassFieldGaloisEquivClassGroup_of_isSmall E hE
  let artin : RayClassGroup (ordinaryRayClassModulus K) ≃* (E ≃ₐ[K] E) :=
    (ordinaryRayClassGroupEquivClassGroup (K := K)).trans g.symm
  refine ⟨artin, ?_⟩
  intro v w hw
  have hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    hE.1.1 v w.asIdeal inferInstance hw
  apply g.injective
  calc
    g (artin (ordinaryRayClassOfFinitePrime v)) =
        ClassGroup.mk K (finitePrimeFractionalIdeal v) := by
      rw [show g (artin (ordinaryRayClassOfFinitePrime v)) =
          ordinaryRayClassGroupEquivClassGroup
            (ordinaryRayClassOfFinitePrime v) from by
        simp only [artin, MulEquiv.trans_apply, g.apply_symm_apply]]
      exact ordinaryRayClassGroupEquivClassGroup_prime v
    _ = g (arithmeticFrobeniusAt (K := K) w) := by
      rw [← GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
        (K := K) (L := E) v w hw hunram]
      exact (SmallHilbertClassFieldComparison.arithmeticSmallHilbertClassFieldGaloisEquivClassGroup_prime
        E hE v).symm

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallHilbertClassFieldOrdinaryRayRealization
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The small Hilbert class field as an ordinary ray class field

Its ordinary-class Artin isomorphism and everywhere-unramifiedness give a
ray-class-field realization whose extension is the original field.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

/-- A small Hilbert class field realizes the ordinary ray class group, with
the same extension and arithmetic Frobenius normalization. -/
theorem smallHilbertClassField_hasOrdinaryRayRealization
    (K : Type) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsSmallHilbertClassField E) :
    ∃ R : RayClassFieldRealization K (ordinaryRayClassModulus K),
      R.extension = E := by
  obtain ⟨artin, hartin⟩ := smallHilbertClassField_artinEquiv K E hE
  let R : RayClassFieldRealization K (ordinaryRayClassModulus K) := {
    extension := E
    unramifiedOutsideModulus := by
      constructor
      · intro v _
        exact hE.1.1 v
      · intro _ _ _ w _
        exact hE.1.2.isUnramified w
    artinEquiv := artin
    artin_frobenius := by
      intro v _ w hw
      change artin (ordinaryRayClassOfFinitePrime v) =
        arithmeticFrobeniusAt (K := K) w
      exact hartin v w hw }
  exact ⟨R, rfl⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.OrdinaryRayRealizationIsSmallHilbertClassField
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# An ordinary ray realization is a small Hilbert class field

The Frobenius-normalized realization of the ordinary ray class group is
maximal among finite abelian extensions unramified at all places.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

/-- Every realization of the ordinary ray class group is a small Hilbert
class field, including its maximality property. -/
theorem ordinaryRayRealization_isSmallHilbertClassField
    (K : Type) [Field K] [NumberField K]
    (R : RayClassFieldRealization K (ordinaryRayClassModulus K)) :
    IsSmallHilbertClassField R.extension := by
  obtain ⟨E, hE⟩ := exists_smallHilbertClassField K
  obtain ⟨S, hS⟩ := smallHilbertClassField_hasOrdinaryRayRealization K E hE
  subst E
  obtain ⟨f, _⟩ :=
    exists_rayArtin_modulusProjection
      (le_refl (ordinaryRayClassModulus K)) S R
  constructor
  · constructor
    · intro v
      exact R.unramifiedOutsideModulus.1 v (by simp [ordinaryRayClassModulus])
    · refine ⟨fun w => ?_⟩
      by_contra hw
      have hvreal : (w.comap (algebraMap K R.extension)).IsReal :=
        (InfinitePlace.not_isUnramified_iff.mp hw).2
      have hbase := R.unramifiedOutsideModulus.2
        (w.comap (algebraMap K R.extension)) hvreal
        (by simp [ordinaryRayClassModulus])
      exact hw (hbase w rfl)
  · intro F hF
    obtain ⟨g⟩ := hE.2 F hF
    exact ⟨f.comp g⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.OrdinaryNarrowModuliEqOfNoReal
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Ordinary and narrow moduli without real places
-/

namespace ClassFieldTheory

universe u

/-- If the base number field has no real places, the ordinary and narrow
class-group moduli coincide. -/
theorem ordinaryRayClassModulus_eq_narrow_of_noReal
    (K : Type u) [Field K] [NumberField K]
    [IsEmpty (RayClassRealPlace K)] :
    ordinaryRayClassModulus K = narrowRayClassModulus K := by
  classical
  have h : (Finset.univ : Finset (RayClassRealPlace K)) = ∅ := by
    ext v
    exact isEmptyElim v
  unfold ordinaryRayClassModulus narrowRayClassModulus
  rw [h]

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.HerbrandFunctionCanonical
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Strict growth of the public Herbrand function

The piecewise function defined from the public integral lower groups agrees
with the existing Herbrand function of the local lower filtration. Its strict
growth is consequently available without exposing that filtration in the
public theorem statement.
-/

noncomputable section

namespace ClassFieldTheory

open LocalFieldTheory
open RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher

/-- For a finite Abelian extension of nonarchimedean local fields, the
Herbrand function built from the canonical lower groups is strictly
increasing on the real line. -/
theorem herbrandFunction_canonical_strictMono
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    StrictMono (ClassFieldTheory.herbrandFunction K
      (ValuativeRel.valuation L).valuationSubring) := by
  intro s t hst
  rw [← HasseArf.chosenLocalExtension_valuationSubring_eq_canonical K L]
  rw [HasseArf.chosenHerbrandFunction_eq_localHerbrandFunction K L s,
    HasseArf.chosenHerbrandFunction_eq_localHerbrandFunction K L t]
  exact
    (herbrandFunctionOfUniqueExtension_strictMono
      (base := (localCompleteDVF K).toDVF)
      (target := (chosenLocalExtensionCompleteDVF K L).toDVF)
      (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension.{0} K L)) hst

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.HerbrandFunctionInverseHerbrandFunction
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-! # The Herbrand function is a right inverse -/

noncomputable section

namespace ClassFieldTheory

open LocalFieldTheory
open RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher

/-- The public Herbrand function takes its inverse value back to the given
upper index. -/
theorem herbrandFunction_inverseHerbrandFunction
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (t : ℝ) :
    ClassFieldTheory.herbrandFunction K
      (ValuativeRel.valuation L).valuationSubring
      (inverseHerbrandFunction K L t) = t := by
  have hfun :
      ClassFieldTheory.herbrandFunction K
          (ValuativeRel.valuation L).valuationSubring =
        herbrandFunctionOfUniqueExtension
          (base := (localCompleteDVF K).toDVF)
          (target := (chosenLocalExtensionCompleteDVF K L).toDVF)
          (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension.{0} K L) := by
    funext s
    exact HasseArf.canonicalHerbrandFunction_eq_localHerbrandFunction K L s
  unfold inverseHerbrandFunction
  rw [hfun]
  change herbrandFunctionOfUniqueExtension
    (base := (localCompleteDVF K).toDVF)
    (target := (chosenLocalExtensionCompleteDVF K L).toDVF)
    (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension.{0} K L)
    (inverseHerbrandFunctionOfUniqueExtension
      (base := (localCompleteDVF K).toDVF)
      (target := (chosenLocalExtensionCompleteDVF K L).toDVF)
      (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension.{0} K L) t) = t
  exact herbrandFunctionOfUniqueExtension_psi
    (base := (localCompleteDVF K).toDVF)
    (target := (chosenLocalExtensionCompleteDVF K L).toDVF)
    (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension.{0} K L) t

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.InverseHerbrandFunctionHerbrandFunction
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-! # The inverse Herbrand function is a left inverse -/

noncomputable section

namespace ClassFieldTheory

open LocalFieldTheory
open RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher

/-- The inverse public Herbrand function recovers every real lower index. -/
theorem inverseHerbrandFunction_herbrandFunction
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (s : ℝ) :
    inverseHerbrandFunction K L
      (ClassFieldTheory.herbrandFunction K
        (ValuativeRel.valuation L).valuationSubring s) = s := by
  have hfun :
      ClassFieldTheory.herbrandFunction K
          (ValuativeRel.valuation L).valuationSubring =
        herbrandFunctionOfUniqueExtension
          (base := (localCompleteDVF K).toDVF)
          (target := (chosenLocalExtensionCompleteDVF K L).toDVF)
          (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension.{0} K L) := by
    funext t
    exact HasseArf.canonicalHerbrandFunction_eq_localHerbrandFunction K L t
  unfold inverseHerbrandFunction
  rw [hfun]
  change inverseHerbrandFunctionOfUniqueExtension
    (base := (localCompleteDVF K).toDVF)
    (target := (chosenLocalExtensionCompleteDVF K L).toDVF)
    (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension.{0} K L)
    (herbrandFunctionOfUniqueExtension
      (base := (localCompleteDVF K).toDVF)
      (target := (chosenLocalExtensionCompleteDVF K L).toDVF)
      (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension.{0} K L) s) = s
  exact inverseHerbrandFunctionOfUniqueExtension_eta
    (base := (localCompleteDVF K).toDVF)
    (target := (chosenLocalExtensionCompleteDVF K L).toDVF)
    (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension.{0} K L) s

end ClassFieldTheory

end

end
