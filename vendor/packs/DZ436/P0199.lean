-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import DZ436.P0144
public import DZ436.P0186
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianExtension
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassModulus
public import DZ436.P0117
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

-- Begin source: ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.IsUnramifiedAtFinitePlaces
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Unramifiedness at all finite places
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace ClassFieldTheory

universe u v

/-- A number-field extension is unramified at every finite prime of the base. -/
def IsUnramifiedAtFinitePlaces
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K),
    Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.IsEverywhereUnramified
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Unramifiedness at every place
-/

namespace ClassFieldTheory

universe u v

/-- A number-field extension is unramified at all finite and infinite places. -/
def IsEverywhereUnramified
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] : Prop :=
  IsUnramifiedAtFinitePlaces K L ∧ IsUnramifiedAtInfinitePlaces K L

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.MathlibUnramifiedInterface
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Finite-place unramifiedness comparison

The implementation quantifies over primes of the extension, while the public
definition quantifies over primes of the base.  These are equivalent because
every prime above a nonzero base prime is itself nonzero.
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace ClassFieldTheory

/-- A number-field equivalence over `K` restricts to an equivalence of
integer rings over the integer ring of `K`. -/
noncomputable def ringOfIntegersEquivOfAlgEquiv
    (K L E : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [Field E] [NumberField E] [Algebra K E]
    (e : L ≃ₐ[K] E) : 𝓞 L ≃ₐ[𝓞 K] 𝓞 E := by
  let eℤ : L ≃ₐ[ℤ] E := e.restrictScalars ℤ
  let e𝓞 : 𝓞 L ≃ₐ[ℤ] 𝓞 E := eℤ.mapIntegralClosure
  exact AlgEquiv.ofRingEquiv (f := e𝓞.toRingEquiv) (fun x => by
    apply Subtype.ext
    change e (algebraMap (𝓞 K) L x) = algebraMap (𝓞 K) E x
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K L x,
      IsScalarTower.algebraMap_apply (𝓞 K) K E x]
    exact e.commutes (algebraMap (𝓞 K) K x))

/-- Unramifiedness at all nonzero primes is equivalent to formal
unramifiedness of the entire integer-ring extension; the zero prime is
automatically unramified in characteristic zero. -/
theorem isUnramifiedAtFinitePlaces_iff_formallyUnramified
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    _root_.IsUnramifiedAtFinitePlaces K L ↔
      Algebra.FormallyUnramified (𝓞 K) (𝓞 L) := by
  rw [Algebra.formallyUnramified_iff_forall]
  constructor
  · intro h q
    by_cases hq : q.asIdeal = ⊥
    · simpa only [hq] using
        (Algebra.isUnramifiedAt_bot (R := 𝓞 K) (S := 𝓞 L))
    · exact h ⟨q.asIdeal, q.isPrime, hq⟩
  · intro h W
    exact h ⟨W.asIdeal, W.isPrime⟩

/-- The base-prime and extension-prime formulations of finite-place
unramifiedness agree. -/
theorem isUnramifiedAtFinitePlaces_iff_original
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    ClassFieldTheory.IsUnramifiedAtFinitePlaces K L ↔
      _root_.IsUnramifiedAtFinitePlaces K L := by
  constructor
  · intro h W
    let v := finitePlaceBelow (K := K) W
    exact h v W.asIdeal W.isPrime ⟨rfl⟩
  · intro h v P hP hOver
    let W : HeightOneSpectrum (𝓞 L) :=
      ⟨P, hP,
        @Ideal.ne_bot_of_liesOver_of_ne_bot
          (𝓞 K) (𝓞 L) _ _ _ _ v.asIdeal v.ne_bot P hOver⟩
    exact h W

/-- Finite-place unramifiedness is invariant under a number-field
equivalence over the base. -/
theorem isUnramifiedAtFinitePlaces_iff_of_algEquiv
    (K L E : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [Field E] [NumberField E] [Algebra K E]
    (e : L ≃ₐ[K] E) :
    ClassFieldTheory.IsUnramifiedAtFinitePlaces K L ↔
      ClassFieldTheory.IsUnramifiedAtFinitePlaces K E := by
  rw [isUnramifiedAtFinitePlaces_iff_original,
    isUnramifiedAtFinitePlaces_iff_original,
    isUnramifiedAtFinitePlaces_iff_formallyUnramified,
    isUnramifiedAtFinitePlaces_iff_formallyUnramified]
  exact Algebra.FormallyUnramified.iff_of_equiv
    (ringOfIntegersEquivOfAlgEquiv K L E e)

/-- Unramifiedness at infinite places is also invariant under a
number-field equivalence over the base. -/
theorem isUnramifiedAtInfinitePlaces_iff_of_algEquiv
    (K L E : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [Field E] [NumberField E] [Algebra K E]
    (e : L ≃ₐ[K] E) :
    IsUnramifiedAtInfinitePlaces K L ↔
      IsUnramifiedAtInfinitePlaces K E := by
  constructor
  · intro h
    refine ⟨fun w => ?_⟩
    have hw := (h.isUnramified (w.comap (e : L →+* E))).comap_algHom
      e.symm.toAlgHom
    have hcomp :
        (e : L →+* E).comp (e.symm.toAlgHom : E →+* L) = RingHom.id E := by
      ext x
      exact e.apply_symm_apply x
    simpa only [← InfinitePlace.comap_comp, hcomp,
      InfinitePlace.comap_id] using hw
  · intro h
    refine ⟨fun w => ?_⟩
    have hw := (h.isUnramified (w.comap (e.symm : E →+* L))).comap_algHom
      e.toAlgHom
    have hcomp :
        (e.symm : E →+* L).comp (e.toAlgHom : L →+* E) = RingHom.id L := by
      ext x
      exact e.symm_apply_apply x
    simpa only [← InfinitePlace.comap_comp, hcomp,
      InfinitePlace.comap_id] using hw

/-- The public conjunction and the implementation's bundled predicate for
unramifiedness at all places agree. -/
theorem isEverywhereUnramified_iff_original
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    ClassFieldTheory.IsEverywhereUnramified K L ↔
      _root_.IsEverywhereUnramified K L := by
  constructor
  · rintro ⟨hfinite, hinfinite⟩
    exact ⟨(isUnramifiedAtFinitePlaces_iff_original K L).mp hfinite, hinfinite⟩
  · intro h
    exact ⟨(isUnramifiedAtFinitePlaces_iff_original K L).mpr h.finitePlaces,
      h.infinitePlaces⟩

/-- Everywhere-unramifiedness is invariant under a number-field
equivalence over the base. -/
theorem isEverywhereUnramified_iff_of_algEquiv
    (K L E : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [Field E] [NumberField E] [Algebra K E]
    (e : L ≃ₐ[K] E) :
    ClassFieldTheory.IsEverywhereUnramified K L ↔
      ClassFieldTheory.IsEverywhereUnramified K E := by
  exact and_congr
    (isUnramifiedAtFinitePlaces_iff_of_algEquiv K L E e)
    (isUnramifiedAtInfinitePlaces_iff_of_algEquiv K L E e)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.IsBigHilbertClassField
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Big Hilbert class fields
-/

namespace ClassFieldTheory

universe u

/-- A big Hilbert class field is a finite-prime-unramified finite abelian
extension containing every finite abelian extension unramified at the finite
places.  Ramification at real places is allowed. -/
def IsBigHilbertClassField
    {K : Type u} [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) : Prop :=
  IsUnramifiedAtFinitePlaces K E ∧
    ∀ F : FiniteAbelianExtension K,
      IsUnramifiedAtFinitePlaces K F → Nonempty (F →ₐ[K] E)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.IsSmallHilbertClassField
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Small Hilbert class fields
-/

namespace ClassFieldTheory

universe u

/-- A small Hilbert class field is an everywhere-unramified finite abelian
extension containing every other such extension. -/
def IsSmallHilbertClassField
    {K : Type u} [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) : Prop :=
  IsEverywhereUnramified K E ∧
    ∀ F : FiniteAbelianExtension K,
      IsEverywhereUnramified K F → Nonempty (F →ₐ[K] E)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallBigHilbertClassFieldIffOfNoReal
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Hilbert class fields without real places

When the base has no real places, no extension can ramify at an infinite
place. Thus the small and big Hilbert class field conditions agree.
-/

namespace ClassFieldTheory

universe u

/-- Over a number field without real places, the small and big Hilbert
class field predicates on a fixed finite abelian extension coincide. -/
theorem isSmallHilbertClassField_iff_isBig_of_noReal
    (K : Type u) [Field K] [NumberField K]
    [IsEmpty (RayClassRealPlace K)]
    (E : FiniteAbelianExtension K) :
    IsSmallHilbertClassField E ↔ IsBigHilbertClassField E := by
  classical
  have hInf (L : FiniteAbelianExtension K) :
      IsUnramifiedAtInfinitePlaces K L := by
    refine ⟨?_⟩
    intro w
    by_contra hram
    have hreal : (w.comap (algebraMap K L)).IsReal :=
      (NumberField.InfinitePlace.not_isUnramified_iff.mp hram).2
    exact isEmptyElim
      (⟨w.comap (algebraMap K L), hreal⟩ : RayClassRealPlace K)
  have hFinite (L : FiniteAbelianExtension K) :
      IsUnramifiedAtFinitePlaces K L ↔ IsEverywhereUnramified K L := by
    constructor
    · intro h
      exact ⟨h, hInf L⟩
    · intro h
      exact h.1
  constructor
  · intro hSmall
    refine ⟨hSmall.1.1, ?_⟩
    intro F hF
    exact hSmall.2 F ((hFinite F).mp hF)
  · intro hBig
    refine ⟨(hFinite E).mp hBig.1, ?_⟩
    intro F hF
    exact hBig.2 F ((hFinite F).mpr hF)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallHilbertClassFieldEmbedsInBig
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Inclusion of the small Hilbert class field in the big one

Everywhere-unramified extensions are unramified at finite places, so the
maximality property of a big Hilbert class field supplies the embedding.
-/

namespace ClassFieldTheory

universe u

/-- Every small Hilbert class field embeds over the base into every big
Hilbert class field. -/
theorem smallHilbertClassField_embedsInBig
    (K : Type u) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsSmallHilbertClassField E)
    (F : FiniteAbelianExtension K) (hF : IsBigHilbertClassField F) :
    Nonempty (E →ₐ[K] F) :=
  hF.2 E hE.1.1

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallHilbertClassFieldLeBig
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The small Hilbert class field is a subfield of the big one

The extensions are intermediate fields of one separable closure, so the
result is literal containment, not only an abstract embedding.
-/

noncomputable section

namespace ClassFieldTheory

universe u

/-- Every small Hilbert class field is contained in every big Hilbert class
field inside the fixed separable closure. -/
theorem smallHilbertClassField_le_big
    (K : Type u) [Field K] [NumberField K]
    (E F : FiniteAbelianExtension K)
    (hE : IsSmallHilbertClassField E)
    (hF : IsBigHilbertClassField F) :
    E.1 ≤ F.1 := by
  obtain ⟨f⟩ := hF.2 E hE.1.1
  let σ : E →ₐ[K] SeparableClosure K := F.1.val.comp f
  have hσ : σ.fieldRange = E.1 := AlgHom.fieldRange_of_normal σ
  rw [← hσ]
  intro x hx
  obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
  exact (f y).property

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallHilbertClassFieldUnique
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Uniqueness of the small Hilbert class field inside a separable closure

The maximality condition determines an actual intermediate field, not merely
an isomorphism class.  It does not distinguish a unique field automorphism.
-/

noncomputable section

namespace ClassFieldTheory

universe u

/-- Two small Hilbert class fields inside the same separable closure are
equal as intermediate fields. -/
theorem smallHilbertClassFields_eq
    (K : Type u) [Field K] [NumberField K]
    (E F : FiniteAbelianExtension K)
    (hE : IsSmallHilbertClassField E)
    (hF : IsSmallHilbertClassField F) :
    E.1 = F.1 := by
  have hEF : E.1 ≤ F.1 := by
    obtain ⟨f⟩ := hF.2 E hE.1
    let σ : E →ₐ[K] SeparableClosure K := F.1.val.comp f
    have hσ : σ.fieldRange = E.1 := AlgHom.fieldRange_of_normal σ
    rw [← hσ]
    intro x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    exact (f y).property
  have hFE : F.1 ≤ E.1 := by
    obtain ⟨f⟩ := hE.2 F hF.1
    let σ : F →ₐ[K] SeparableClosure K := E.1.val.comp f
    have hσ : σ.fieldRange = F.1 := AlgHom.fieldRange_of_normal σ
    rw [← hσ]
    intro x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    exact (f y).property
  exact le_antisymm hEF hFE

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallHilbertClassFieldUniqueUpToEquiv
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Small Hilbert class fields are isomorphic

The intrinsic maximality condition determines a small Hilbert class field up to
an isomorphism over the base.  This asserts existence of an isomorphism, not a
distinguished or unique choice of one.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u

/-- Any two small Hilbert class fields are isomorphic over the base field.
The isomorphism itself need not be unique. -/
theorem smallHilbertClassFields_equiv
    (K : Type u) [Field K] [NumberField K]
    (E F : FiniteAbelianExtension K)
    (hE : IsSmallHilbertClassField E)
    (hF : IsSmallHilbertClassField F) :
    Nonempty (E ≃ₐ[K] F) := by
  have hEF : E = F :=
    Subtype.ext (smallHilbertClassFields_eq K E F hE hF)
  cases hEF
  exact ⟨AlgEquiv.refl⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.BigHilbertClassFieldUnique
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Uniqueness of the big Hilbert class field inside a separable closure

Maximality among finite-prime-unramified abelian extensions determines one
intermediate field of the fixed separable closure.
-/

noncomputable section

namespace ClassFieldTheory

universe u

/-- Two big Hilbert class fields inside the same separable closure are
equal as intermediate fields. -/
theorem bigHilbertClassFields_eq
    (K : Type u) [Field K] [NumberField K]
    (E F : FiniteAbelianExtension K)
    (hE : IsBigHilbertClassField E)
    (hF : IsBigHilbertClassField F) :
    E.1 = F.1 := by
  have hEF : E.1 ≤ F.1 := by
    obtain ⟨f⟩ := hF.2 E hE.1
    let σ : E →ₐ[K] SeparableClosure K := F.1.val.comp f
    have hσ : σ.fieldRange = E.1 := AlgHom.fieldRange_of_normal σ
    rw [← hσ]
    intro x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    exact (f y).property
  have hFE : F.1 ≤ E.1 := by
    obtain ⟨f⟩ := hE.2 F hF.1
    let σ : F →ₐ[K] SeparableClosure K := E.1.val.comp f
    have hσ : σ.fieldRange = F.1 := AlgHom.fieldRange_of_normal σ
    rw [← hσ]
    intro x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    exact (f y).property
  exact le_antisymm hEF hFE

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.FinitePlaceHilbertBadSet
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Possible nontrivial finite-place Hilbert factors

This set depends on the two nonzero global arguments and the exponent.  A
finite place is excluded exactly when all three have valuation one there.
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace ClassFieldTheory

universe u

/-- The places where `a`, `b`, or the exponent is not a valuation-ring unit.
This is the precise finite-place bound for global Hilbert factors. -/
def finitePlaceHilbertBadSet
    (F : Type u) [Field F] [NumberField F]
    (n : ℕ+) (a b : Fˣ) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | v.valuation F (a : F) ≠ 1 ∨
    v.valuation F (b : F) ≠ 1 ∨
    v.valuation F ((n : ℕ) : F) ≠ 1}

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.FinitePlaceHilbertBadSetFinite
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finiteness of the possible bad finite places

The set is defined by three explicit valuation conditions, independently of
any choice of local Hilbert symbols or of a larger auxiliary support.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u

/-- Only finitely many places fail to make `a`, `b`, and `n` all units. -/
theorem finitePlaceHilbertBadSet_finite
    (F : Type u) [Field F] [NumberField F]
    (n : ℕ+) (a b : Fˣ) :
    (finitePlaceHilbertBadSet F n a b).Finite := by
  classical
  let hnF : ((n : ℕ) : F) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let nUnit : Fˣ := Units.mk0 ((n : ℕ) : F) hnF
  let T : Finset (HeightOneSpectrum (𝓞 F)) :=
    (KummerTheory.chosenUnitFiniteSupport (K := F) a ∪
      KummerTheory.chosenUnitFiniteSupport (K := F) b) ∪
      KummerTheory.chosenUnitFiniteSupport (K := F) nUnit
  apply T.finite_toSet.subset
  intro v hv
  by_contra hvT
  have hvaSupport : v ∉ KummerTheory.chosenUnitFiniteSupport (K := F) a := by
    intro h
    exact hvT (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hvbSupport : v ∉ KummerTheory.chosenUnitFiniteSupport (K := F) b := by
    intro h
    exact hvT (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hvnSupport :
      v ∉ KummerTheory.chosenUnitFiniteSupport (K := F) nUnit := by
    intro h
    exact hvT (Finset.mem_union_right _ h)
  have hva : v.valuation F (a : F) = 1 :=
    (mem_SUnitGroup_iff (K := F)
      (KummerTheory.chosenUnitFiniteSupport (K := F) a) a).mp
      (KummerTheory.mem_sUnitGroup_chosenUnitFiniteSupport (K := F) a)
        v hvaSupport
  have hvb : v.valuation F (b : F) = 1 :=
    (mem_SUnitGroup_iff (K := F)
      (KummerTheory.chosenUnitFiniteSupport (K := F) b) b).mp
      (KummerTheory.mem_sUnitGroup_chosenUnitFiniteSupport (K := F) b)
        v hvbSupport
  have hvn : v.valuation F ((n : ℕ) : F) = 1 := by
    have hnUnitVal : v.valuation F (nUnit : F) = 1 :=
      (mem_SUnitGroup_iff (K := F)
        (KummerTheory.chosenUnitFiniteSupport (K := F) nUnit) nUnit).mp
        (KummerTheory.mem_sUnitGroup_chosenUnitFiniteSupport (K := F) nUnit)
          v hvnSupport
    change v.valuation F ((n : ℕ) : F) = 1 at hnUnitVal
    exact hnUnitVal
  change v.valuation F (a : F) ≠ 1 ∨
    v.valuation F (b : F) ≠ 1 ∨
    v.valuation F ((n : ℕ) : F) ≠ 1 at hv
  rcases hv with ha | hb | hn
  · exact ha hva
  · exact hb hvb
  · exact hn hvn

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.GlobalInfinitePlaceHilbertSymbol
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Infinite-place Hilbert factors
-/

open scoped NumberField
open NumberField

noncomputable section

namespace ClassFieldTheory

universe u

/-- The Hilbert factor at an infinite place.  It is nontrivial only at a real
place for the quadratic exponent, when both arguments are negative.

In the product-formula theorem the field contains a primitive `n`-th root of
unity; under that hypothesis real places occur only in the cases covered by
this formula. -/
def globalInfinitePlaceHilbertSymbol
    (F : Type u) [Field F] [NumberField F]
    (n : ℕ+) (v : InfinitePlace F) (a b : Fˣ) :
    rootsOfUnity (n : ℕ) F := by
  by_cases hn : (n : ℕ) = 2
  · by_cases hv : v.IsReal
    · by_cases ha : InfinitePlace.embedding_of_isReal hv (a : F) < 0
      · by_cases hb : InfinitePlace.embedding_of_isReal hv (b : F) < 0
        · refine ⟨(-1 : Fˣ), ?_⟩
          change (-1 : Fˣ) ^ (n : ℕ) = 1
          rw [hn]
          simp
        · exact 1
      · exact 1
    · exact 1
  · exact 1

end ClassFieldTheory

end

end
