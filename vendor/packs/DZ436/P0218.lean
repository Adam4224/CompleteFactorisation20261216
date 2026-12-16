-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import DZ436.P0083
public import DZ436.P0134
public import DZ436.P0181
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UniformSpace.AbsoluteValue
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FinitePlaceTensorNormSubgroup
public import DZ436.P0129
public import DZ436.P0178
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.FieldTheory.KrullTopology
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianReciprocityData
public import DZ436.P0212
public import DZ436.P0207
public import DZ436.P0187
public import DZ436.P0106
public import DZ436.P0058
public import DZ436.P0047

@[expose] public section

-- Begin source: ClassFieldTheory.Definitions.NormTheorems.IsNormAtFinitePlace
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Norms at finite places
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

namespace ClassFieldTheory

universe u v

/-- A unit of `K` is a norm at a finite place `w` if its image in `K_w` is a
determinant norm from `K_w ⊗_K L`. -/
def IsNormAtFinitePlace
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    (w : HeightOneSpectrum (𝓞 K)) (x : Kˣ) : Prop :=
  ∃ y : (w.adicCompletion K ⊗[K] L)ˣ,
    Algebra.norm (w.adicCompletion K)
        (y : w.adicCompletion K ⊗[K] L) =
      algebraMap K (w.adicCompletion K) (x : K)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.NormTheorems.IsNormAtInfinitePlace
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Norms at infinite places
-/

open scoped NumberField TensorProduct
open NumberField

namespace ClassFieldTheory

universe u v

/-- A unit of `K` is a norm at an infinite place `w` if its image in the
completion `K_w` is a determinant norm from `K_w ⊗_K L`. -/
def IsNormAtInfinitePlace
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    (w : InfinitePlace K) (x : Kˣ) : Prop :=
  ∃ y : (w.Completion ⊗[K] L)ˣ,
    Algebra.norm w.Completion (y : w.Completion ⊗[K] L) =
      algebraMap K w.Completion (x : K)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.NormTheorems.IsEverywhereLocalNorm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Everywhere local norms
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace ClassFieldTheory

universe u v

/-- A unit is an everywhere local norm if it is a determinant norm after
base change to every finite and every infinite completion of `K`. -/
def IsEverywhereLocalNorm
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    (x : Kˣ) : Prop :=
  (∀ w : HeightOneSpectrum (𝓞 K), IsNormAtFinitePlace K L w x) ∧
    ∀ w : InfinitePlace K, IsNormAtInfinitePlace K L w x

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.NormTheorems.ComplexInfinitePlaceAllNorm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Norms at a complex infinite place

The positivity condition is vacuous at a complex place. Consequently every
nonzero base-field element is a determinant norm from the whole archimedean
tensor algebra.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The determinant norm from `K_v ⊗_K L` is surjective on the image of
`Kˣ` when `v` is complex. -/
theorem isNormAtInfinitePlace_of_complex
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (v : InfinitePlace K) (hv : v.IsComplex) (x : Kˣ) :
    IsNormAtInfinitePlace K L v x := by
  let xv : v.Completionˣ := Units.map (algebraMap K v.Completion) x
  have hpos : xv ∈ RayClass.infinitePositiveSubgroup v := by
    intro hr
    exact ((InfinitePlace.not_isReal_iff_isComplex).2 hv hr).elim
  have hnorm : xv ∈ infiniteTensorNormSubgroup (K := K) (L := L) v :=
    infinitePositiveSubgroup_le_infiniteTensorNormSubgroup
      (K := K) (L := L) v hpos
  obtain ⟨y, hy⟩ := hnorm
  exact ⟨y, congrArg Units.val hy⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.NormTheorems.InfiniteNormIffPositive
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The norm criterion at a real place that becomes complex

At such a place the determinant norms from the full archimedean tensor
algebra are exactly the positive real elements.  In particular this does
not incorrectly replace the tensor norm by a separate condition at every
factor of the tensor product.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

namespace ClassFieldTheory

/-- At a real place that becomes complex in a finite Galois extension,
being a norm from the archimedean tensor algebra is equivalent to positivity. -/
theorem isNormAtInfinitePlace_iff_positive_of_real_complex
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hv : v.IsReal) (hc : w.IsComplex)
    (x : Kˣ) :
    IsNormAtInfinitePlace K L v x ↔
      0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
        (algebraMap K v.Completion (x : K)) := by
  let xv : v.Completionˣ := Units.map (algebraMap K v.Completion) x
  let : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  constructor
  · rintro ⟨y, hy⟩
    have hnorm : xv ∈ infiniteTensorNormSubgroup (K := K) (L := L) v := by
      refine ⟨y, ?_⟩
      apply Units.ext
      exact hy
    rw [infiniteTensorNormSubgroup_eq_localNormSubgroup
      (K := K) (L := L) v w hw] at hnorm
    obtain ⟨z, hz⟩ := hnorm
    have hpos :=
      GlobalClassFieldTheory.Reciprocity.infinitePlace_normUnits_real_complex_pos
        (K := K) (K' := L) v w hw hv hc z
    rw [hz, InfinitePlace.Completion.ringEquivRealOfIsReal_apply] at hpos
    exact hpos
  · intro hpos
    have hxpos : xv ∈ RayClass.infinitePositiveSubgroup v := by
      intro hv'
      have heq : hv' = hv := Subsingleton.elim _ _
      subst hv'
      change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
        (algebraMap K v.Completion (x : K))
      exact hpos
    have hnorm : xv ∈ infiniteTensorNormSubgroup (K := K) (L := L) v :=
      infinitePositiveSubgroup_le_infiniteTensorNormSubgroup
        (K := K) (L := L) v hxpos
    obtain ⟨y, hy⟩ := hnorm
    refine ⟨y, ?_⟩
    exact congrArg Units.val hy

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.NormTheorems.NegativeOneNotInfiniteNorm
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The real-to-complex norm obstruction

At a real place which becomes complex, the determinant norm from the whole
archimedean tensor algebra cannot be negative.  The tensor algebra, rather
than a single chosen completion, is the object in the public statement.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

namespace ClassFieldTheory

/-- Negative one is not a norm from the complete archimedean tensor algebra
if a real place becomes complex in a finite Galois extension. -/
theorem not_isNormAtInfinitePlace_neg_one_of_real_complex
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hv : v.IsReal) (hc : w.IsComplex) :
    ¬ IsNormAtInfinitePlace K L v (-1 : Kˣ) := by
  intro h
  have hnorm : (-1 : v.Completionˣ) ∈
      infiniteTensorNormSubgroup (K := K) (L := L) v := by
    obtain ⟨y, hy⟩ := h
    refine ⟨y, ?_⟩
    apply Units.ext
    change Algebra.norm v.Completion (y : v.Completion ⊗[K] L) =
      (-1 : v.Completion)
    simpa only [Units.coe_neg_one, map_neg, map_one] using hy
  let : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  rw [infiniteTensorNormSubgroup_eq_localNormSubgroup
    (K := K) (L := L) v w hw] at hnorm
  obtain ⟨z, hz⟩ := hnorm
  have hpos := GlobalClassFieldTheory.Reciprocity.infinitePlace_normUnits_real_complex_pos
    (K := K) (K' := L) v w hw hv hc z
  have hneg : (0 : ℝ) < -1 := by
    rw [hz] at hpos
    simpa only [InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
      Units.coe_neg_one, map_neg, map_one] using hpos
  norm_num at hneg

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.NormTheorems.UnramifiedInfinitePlaceAllNorm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Norms at an unramified infinite place

For a finite abelian extension, the determinant norm from the whole
archimedean tensor algebra is surjective when the base place is
unramified in the extension.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

namespace ClassFieldTheory

/-- Every nonzero base-field element is an archimedean tensor norm at an
unramified infinite place of a finite abelian extension. -/
theorem isNormAtInfinitePlace_of_unramified
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (v : InfinitePlace K) (hv : v.IsUnramifiedIn L) (x : Kˣ) :
    IsNormAtInfinitePlace K L v x := by
  have htop : infiniteTensorNormSubgroup (K := K) (L := L) v = ⊤ :=
    (GlobalClassFieldTheory.GlobalClassFields.infiniteTensorNormSubgroup_eq_top_iff_isUnramifiedIn
      (K := K) (L := L) v).2 hv
  let xv : v.Completionˣ := Units.map (algebraMap K v.Completion) x
  have hnorm : xv ∈ infiniteTensorNormSubgroup (K := K) (L := L) v := by
    rw [htop]
    trivial
  obtain ⟨y, hy⟩ := hnorm
  exact ⟨y, congrArg Units.val hy⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.NormTheorems.ExtendingAbsoluteValue
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Absolute values above a fixed absolute value

This index type uses only Mathlib's absolute values and algebra map.  Its
elements are precisely the absolute values on `L` extending `v` on `K`.
-/

namespace ClassFieldTheory

universe u v

/-- An absolute value on `L` whose restriction along `K → L` is `v`. -/
abbrev ExtendingAbsoluteValue
    {K : Type u} [Field K] (v : AbsoluteValue K ℝ)
    (L : Type v) [Field L] [Algebra K L] :=
  { w : AbsoluteValue L ℝ // ∀ a : K, w (algebraMap K L a) = v a }

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.NormTheorems.All
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

end

-- Begin source: ClassFieldTheory.Theorems.GlobalClassFieldTheory.FinitePlaceCompletionLocalArtin
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# A local Artin map on the actual extension completion

The finite-place local Artin construction is made on an algebraic
localization inside a completion. In finite degree that localization is the
whole completion. This theorem transports the independent local Artin map
to the actual completion and records its image and kernel in public types.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- At a finite place of an abelian number-field extension, one can choose
an extension absolute value and a surjective local Artin map on its actual
completion. Its kernel is precisely the determinant-norm image of the local
tensor algebra. This map is constructed from local reciprocity, independently
of any ray-class Artin map. -/
theorem exists_finitePlaceCompletionLocalArtin
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    ∃ (w : ExtendingAbsoluteValue vK L)
      (halg : Algebra vK.Completion w.1.Completion),
      letI := halg
      ∃ localArtin : (v.adicCompletion K)ˣ →*
          (w.1.Completion ≃ₐ[vK.Completion] w.1.Completion),
        Continuous localArtin ∧ Function.Surjective localArtin ∧
          localArtin.ker = finitePlaceTensorNormSubgroup K L v := by
  classical
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial := RayClass.adicAbv_isNontrivial v
  let w : ExtendingAbsoluteValue vK L :=
    _root_.chosenFinitePlaceExtension (L := L) v
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let halg : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let : Algebra vK.Completion w.1.Completion := halg
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : Algebra vK.Completion E :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinLocalizedAlgebra v w
  let eC : E ≃ₐ[vK.Completion] w.1.Completion :=
    AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion vK hvK w
  let eAut : (E ≃ₐ[vK.Completion] E) ≃*
      (w.1.Completion ≃ₐ[vK.Completion] w.1.Completion) :=
    AlgEquiv.autCongr eC
  let localE : (v.adicCompletion K)ˣ →* (E ≃ₐ[vK.Completion] E) :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinMonoidHom v w
  let localArtin : (v.adicCompletion K)ˣ →*
      (w.1.Completion ≃ₐ[vK.Completion] w.1.Completion) :=
    eAut.toMonoidHom.comp localE
  let eD : HilbertRamification.absoluteValueDecompositionGroup K w.1 ≃*
      (E ≃ₐ[vK.Completion] E) :=
    HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  have hfactor (x : (v.adicCompletion K)ˣ) :
      GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v x =
        (HilbertRamification.absoluteValueDecompositionGroup K w.1).subtype
          (eD.symm (localE x)) := by
    change GlobalClassFieldTheory.Reciprocity.finitePlaceArtinMonoidHomOfExtension
      (K := K) (L := L) v w x = _
    rw [GlobalClassFieldTheory.Reciprocity.finitePlaceArtinMonoidHomOfExtension_factor,
      MonoidHom.comp_apply]
    rfl
  have hLocalESurj : Function.Surjective localE := by
    intro τ
    let δ := eD.symm τ
    have hδ : (δ : L ≃ₐ[K] L) ∈
        (GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v).range := by
      rw [GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom_range]
      exact δ.property
    obtain ⟨x, hx⟩ := hδ
    refine ⟨x, ?_⟩
    have hxD : eD.symm (localE x) = δ := by
      apply Subtype.coe_injective
      calc
        ((eD.symm (localE x) :
            HilbertRamification.absoluteValueDecompositionGroup K w.1) :
          L ≃ₐ[K] L) =
            GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
              (K := K) (L := L) v x := (hfactor x).symm
        _ = (δ : L ≃ₐ[K] L) := hx
    change eD.symm (localE x) = eD.symm τ at hxD
    exact eD.symm.injective hxD
  have hLocalKer : localArtin.ker = finitePlaceTensorNormSubgroup K L v := by
    apply SetLike.ext
    intro x
    change localArtin x = 1 ↔ x ∈ finitePlaceTensorNormSubgroup K L v
    have hTransport : localArtin x = 1 ↔ localE x = 1 := by
      constructor
      · intro hx
        apply eAut.injective
        change eAut (localE x) = 1 at hx
        simpa only [map_one] using hx
      · intro hx
        change eAut (localE x) = 1
        rw [hx, map_one]
    have hGlobal : localE x = 1 ↔
        GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v x = 1 := by
      constructor
      · intro hx
        rw [hfactor x, hx, map_one, map_one]
      · intro hx
        rw [hfactor x] at hx
        have hxD : eD.symm (localE x) = 1 := by
          apply Subtype.coe_injective
          exact hx
        apply eD.symm.injective
        simpa only [map_one] using hxD
    calc
      localArtin x = 1 ↔ localE x = 1 := hTransport
      _ ↔ GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
            (K := K) (L := L) v x = 1 := hGlobal
      _ ↔ x ∈ _root_.chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v :=
        GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom_eq_one_iff_chosenLocalNorm
          v x
      _ ↔ x ∈ finitePlaceTensorNormSubgroup K L v := by
        rw [← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
          (K := K) (L := L) v]
        rfl
  have hLocalKerOpen : IsOpen (localArtin.ker : Set (v.adicCompletion K)ˣ) := by
    rw [hLocalKer]
    change IsOpen ((_root_.localTensorNorm (K := K) (L := L) v).range :
      Set (v.adicCompletion K)ˣ)
    rw [finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
      (K := K) (L := L) v]
    exact _root_.chosenFinitePlaceLocalNormSubgroup_isOpen
      (K := K) (L := L) v
  have hLocalContinuous : Continuous localArtin := by
    apply continuous_of_continuousAt_one localArtin
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hLocalKerOpen.mem_nhds (by simp)] with x hx
    change localArtin x = 1 at hx
    simpa only [map_one] using hx
  exact ⟨w, halg, localArtin, hLocalContinuous,
    eAut.surjective.comp hLocalESurj, hLocalKer⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.GlobalClassFieldTheory.FinitePlaceRayArtinDecomposition
section















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/












set_option autoImplicit false

/-!
# Ray Artin values at a finite place

The canonical one-place map into an ideal-theoretic ray class group has the
actual local norm subgroup as its Artin kernel. Its Artin values preserve
the absolute-value class of one extension of that place to the top field,
including when the place divides the ray modulus.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- A Frobenius-normalized ray Artin map restricts at every finite place to
the local norm quotient and lands in a decomposition group. The extension
absolute value and the local-to-ray map are chosen independently of `D`'s
Artin values. -/
theorem exists_finitePlaceRayArtin_decomposition
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ (w : ExtendingAbsoluteValue
        (NumberField.HeightOneSpectrum.adicAbv K v) L)
      (ι : (v.adicCompletion K)ˣ →* RayClassGroup D.modulus),
      (D.artin.comp ι).ker = finitePlaceTensorNormSubgroup K L v ∧
      ∀ (x : (v.adicCompletion K)ˣ) (y : L),
        w.1 ((D.artin (ι x)) y) < 1 ↔ w.1 y < 1 := by
  classical
  let m := GlobalClassFieldComparison.rayClassModulusToOriginal K D.modulus
  let e := GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K D.modulus
  let a : RayClass.RayClassGroup m →* (L ≃ₐ[K] L) :=
    D.artin.comp e.symm.toMonoidHom
  have hprime :
      ∀ (p : HeightOneSpectrum (𝓞 K))
        (_hp : p ∉ m.finitePart.support),
        a (QuotientGroup.mk' m.congruenceSubgroup
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
            (IdeleGroup.finitePrimeIdele p))) =
          GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
            (K := K) (L := L) p := by
    intro p hp
    have hpD : p ∉ D.modulus.finitePart.support := hp
    change D.artin (e.symm (QuotientGroup.mk' m.congruenceSubgroup
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
        (IdeleGroup.finitePrimeIdele p)))) = _
    rw [← GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele_prime
      K D.modulus p hpD]
    have hFrob :
        D.artin (rayClassOfFinitePrime D.modulus p hpD) =
          GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
            (K := K) (L := L) p := by
      let w₀ := _root_.chosenFinitePlaceExtension (L := L) p
      let w := _root_.finitePlaceExtensionCentre (K := K) (L := L) p w₀
      have hw : w.asIdeal.LiesOver p.asIdeal :=
        _root_.finitePlaceExtensionCentre_liesOver
          (K := K) (L := L) p w₀
      have hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
        (D.unramifiedOutsideModulus.1 p hpD) w.asIdeal inferInstance hw
      calc
        D.artin (rayClassOfFinitePrime D.modulus p hpD) =
            arithmeticFrobeniusAt (K := K) w :=
          D.artin_frobenius p hpD w hw
        _ = GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
              (K := K) (L := L) p :=
          (GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
            (K := K) (L := L) p w hw hunram).symm
    simpa only [e, MulEquiv.symm_apply_apply] using hFrob
  let w : ExtendingAbsoluteValue
      (NumberField.HeightOneSpectrum.adicAbv K v) L :=
    _root_.chosenFinitePlaceExtension (L := L) v
  let ι : (v.adicCompletion K)ˣ →* RayClassGroup D.modulus :=
    e.symm.toMonoidHom.comp
      ((QuotientGroup.mk' m.congruenceSubgroup).comp
        (IdeleGroup.finitePlaceIdeleClass v))
  have hvalue (x : (v.adicCompletion K)ˣ) :
      D.artin (ι x) =
        GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom
          K L v x := by
    calc
      D.artin (ι x) =
          GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom
            K L (IdeleGroup.finitePlaceIdeleClass v x) :=
        GlobalClassFieldTheory.GlobalClassFields.rayArtin_comp_ideleClass_eq_arithmeticGlobalNormResidue
          m a hprime (IdeleGroup.finitePlaceIdeleClass v x)
      _ = GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom
            K L v x := by
        exact DFunLike.congr_fun
          (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom_comp_finitePlaceIdeleClass
            (K := K) (L := L) v) x
  refine ⟨w, ι, ?_, ?_⟩
  · ext x
    change D.artin (ι x) = 1 ↔
      x ∈ finitePlaceTensorNormSubgroup K L v
    rw [hvalue x,
      GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom_apply,
      inv_eq_one,
      GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom_eq_one_iff_chosenLocalNorm,
      ← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
        (K := K) (L := L) v]
    rfl
  · intro x y
    rw [hvalue x,
      GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom_apply]
    have hgeo :
        GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v x ∈
          HilbertRamification.absoluteValueDecompositionGroup K w.1 := by
      change GlobalClassFieldTheory.Reciprocity.finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w x ∈ _
      rw [GlobalClassFieldTheory.Reciprocity.finitePlaceArtinMonoidHomOfExtension_factor,
        MonoidHom.comp_apply]
      change ((HilbertRamification.absoluteValueDecompositionGroup K w.1).subtype
        _) ∈ _
      exact Subtype.property _
    have hinv :=
      (HilbertRamification.absoluteValueDecompositionGroup K w.1).inv_mem hgeo
    exact hinv y

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.GlobalClassFieldTheory.FinitePlaceRayArtinLocalValue
section

















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/














set_option autoImplicit false

/-!
# The finite-place ray Artin value diagram

The ray map comes from the one-place idèle class, while the local Artin map
comes from local reciprocity on the completed extension. The transport from
local automorphisms to the global Galois group is characterized on the dense
copy of `L`. Arithmetic ray values are inverse to the geometric local Artin
values under this transport.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- At every finite place, including those in the modulus, the
Frobenius-normalized ray Artin value equals the transported inverse of the
independently constructed local Artin value. The transport is injective and
has its standard action on the canonical copy of `L`; the local and ray
kernels are the actual local tensor-norm subgroup. -/
theorem exists_finitePlaceRayArtin_localValueDiagram
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L)
    (v : HeightOneSpectrum (𝓞 K)) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    ∃ (w : ExtendingAbsoluteValue vK L)
      (halg : Algebra vK.Completion w.1.Completion),
      letI := halg
      ∃ (ι : (v.adicCompletion K)ˣ →* RayClassGroup D.modulus)
        (localArtin : (v.adicCompletion K)ˣ →*
          (w.1.Completion ≃ₐ[vK.Completion] w.1.Completion))
        (transport : (w.1.Completion ≃ₐ[vK.Completion] w.1.Completion) →*
          (L ≃ₐ[K] L)),
        Continuous localArtin ∧
        Function.Surjective localArtin ∧
        Function.Injective transport ∧
        (∀ γ : L ≃ₐ[K] L,
          (∃ σ, transport σ = γ) ↔
            ∀ y : L, w.1 (γ y) < 1 ↔ w.1 y < 1) ∧
        localArtin.ker = finitePlaceTensorNormSubgroup K L v ∧
        (D.artin.comp ι).ker = finitePlaceTensorNormSubgroup K L v ∧
        (∀ (σ : w.1.Completion ≃ₐ[vK.Completion] w.1.Completion) (y : L),
          algebraMap L w.1.Completion ((transport σ) y) =
            σ (algebraMap L w.1.Completion y)) ∧
        ∀ x : (v.adicCompletion K)ˣ,
          D.artin (ι x) = (transport (localArtin x))⁻¹ := by
  classical
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial := RayClass.adicAbv_isNontrivial v
  let w : ExtendingAbsoluteValue vK L :=
    _root_.chosenFinitePlaceExtension (L := L) v
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let halg : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let : Algebra vK.Completion w.1.Completion := halg
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : Algebra vK.Completion E :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinLocalizedAlgebra v w
  let eC : E ≃ₐ[vK.Completion] w.1.Completion :=
    AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion vK hvK w
  let eAut : (E ≃ₐ[vK.Completion] E) ≃*
      (w.1.Completion ≃ₐ[vK.Completion] w.1.Completion) :=
    AlgEquiv.autCongr eC
  let localE : (v.adicCompletion K)ˣ →* (E ≃ₐ[vK.Completion] E) :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinMonoidHom v w
  let localArtin : (v.adicCompletion K)ˣ →*
      (w.1.Completion ≃ₐ[vK.Completion] w.1.Completion) :=
    eAut.toMonoidHom.comp localE
  let S := HilbertRamification.absoluteValueDecompositionGroup K w.1
  let eD : S ≃* (E ≃ₐ[vK.Completion] E) :=
    HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let transport : (w.1.Completion ≃ₐ[vK.Completion] w.1.Completion) →*
      (L ≃ₐ[K] L) :=
    S.subtype.comp (eD.symm.toMonoidHom.comp eAut.symm.toMonoidHom)
  let m := GlobalClassFieldComparison.rayClassModulusToOriginal K D.modulus
  let e := GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K D.modulus
  let a : RayClass.RayClassGroup m →* (L ≃ₐ[K] L) :=
    D.artin.comp e.symm.toMonoidHom
  have hprime :
      ∀ (p : HeightOneSpectrum (𝓞 K))
        (_hp : p ∉ m.finitePart.support),
        a (QuotientGroup.mk' m.congruenceSubgroup
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
            (IdeleGroup.finitePrimeIdele p))) =
          GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
            (K := K) (L := L) p := by
    intro p hp
    have hpD : p ∉ D.modulus.finitePart.support := hp
    change D.artin (e.symm (QuotientGroup.mk' m.congruenceSubgroup
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
        (IdeleGroup.finitePrimeIdele p)))) = _
    rw [← GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele_prime
      K D.modulus p hpD]
    have hFrob :
        D.artin (rayClassOfFinitePrime D.modulus p hpD) =
          GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
            (K := K) (L := L) p := by
      let w₀ := _root_.chosenFinitePlaceExtension (L := L) p
      let w' := _root_.finitePlaceExtensionCentre (K := K) (L := L) p w₀
      have hw : w'.asIdeal.LiesOver p.asIdeal :=
        _root_.finitePlaceExtensionCentre_liesOver
          (K := K) (L := L) p w₀
      have hunram : Algebra.IsUnramifiedAt (𝓞 K) w'.asIdeal :=
        (D.unramifiedOutsideModulus.1 p hpD) w'.asIdeal inferInstance hw
      calc
        D.artin (rayClassOfFinitePrime D.modulus p hpD) =
            arithmeticFrobeniusAt (K := K) w' :=
          D.artin_frobenius p hpD w' hw
        _ = GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
              (K := K) (L := L) p :=
          (GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
            (K := K) (L := L) p w' hw hunram).symm
    simpa only [e, MulEquiv.symm_apply_apply] using hFrob
  let ι : (v.adicCompletion K)ˣ →* RayClassGroup D.modulus :=
    e.symm.toMonoidHom.comp
      ((QuotientGroup.mk' m.congruenceSubgroup).comp
        (IdeleGroup.finitePlaceIdeleClass v))
  have hvalue (x : (v.adicCompletion K)ˣ) :
      D.artin (ι x) =
        GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom
          K L v x := by
    calc
      D.artin (ι x) =
          GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom
            K L (IdeleGroup.finitePlaceIdeleClass v x) :=
        GlobalClassFieldTheory.GlobalClassFields.rayArtin_comp_ideleClass_eq_arithmeticGlobalNormResidue
          m a hprime (IdeleGroup.finitePlaceIdeleClass v x)
      _ = GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom
            K L v x := by
        exact DFunLike.congr_fun
          (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom_comp_finitePlaceIdeleClass
            (K := K) (L := L) v) x
  have hfactor (x : (v.adicCompletion K)ˣ) :
      GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v x = S.subtype (eD.symm (localE x)) := by
    change GlobalClassFieldTheory.Reciprocity.finitePlaceArtinMonoidHomOfExtension
      (K := K) (L := L) v w x = _
    rw [GlobalClassFieldTheory.Reciprocity.finitePlaceArtinMonoidHomOfExtension_factor,
      MonoidHom.comp_apply]
    rfl
  have hLocalESurj : Function.Surjective localE := by
    intro τ
    let δ := eD.symm τ
    have hδ : (δ : L ≃ₐ[K] L) ∈
        (GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v).range := by
      rw [GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom_range]
      exact δ.property
    obtain ⟨x, hx⟩ := hδ
    refine ⟨x, ?_⟩
    have hxD : eD.symm (localE x) = δ := by
      apply Subtype.coe_injective
      calc
        ((eD.symm (localE x) : S) : L ≃ₐ[K] L) =
            GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
              (K := K) (L := L) v x := (hfactor x).symm
        _ = (δ : L ≃ₐ[K] L) := hx
    change eD.symm (localE x) = eD.symm τ at hxD
    exact eD.symm.injective hxD
  have hTransportInj : Function.Injective transport := by
    intro σ τ hστ
    have hD : eD.symm (eAut.symm σ) = eD.symm (eAut.symm τ) := by
      apply Subtype.coe_injective
      exact hστ
    exact eAut.symm.injective (eD.symm.injective hD)
  have hTransportRange (γ : L ≃ₐ[K] L) :
      (∃ σ, transport σ = γ) ↔
        ∀ y : L, w.1 (γ y) < 1 ↔ w.1 y < 1 := by
    constructor
    · rintro ⟨σ, rfl⟩
      exact (eD.symm (eAut.symm σ)).property
    · intro hγ
      let δ : S := ⟨γ, hγ⟩
      refine ⟨eAut (eD δ), ?_⟩
      change S.subtype (eD.symm (eAut.symm (eAut (eD δ)))) = γ
      rw [eAut.symm_apply_apply, eD.symm_apply_apply]
      change (δ : L ≃ₐ[K] L) = γ
      rfl
  let j : L →+* E := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  have hemb (y : L) : eC (j y) = algebraMap L w.1.Completion y := by
    calc
      eC (j y) = ((j y : E) : w.1.Completion) :=
        AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion_coe
          vK hvK w (j y)
      _ = AbsoluteValue.toCompletion w.1 y :=
        AbsoluteValue.toAlgebraicLocalization_apply vK w.1 w.2 y
      _ = algebraMap L w.1.Completion y :=
        AbsoluteValue.toCompletion_eq_algebraMap w.1 y
  have hTransportEval
      (σ : w.1.Completion ≃ₐ[vK.Completion] w.1.Completion) (y : L) :
      algebraMap L w.1.Completion ((transport σ) y) =
        σ (algebraMap L w.1.Completion y) := by
    let δ : S := eD.symm (eAut.symm σ)
    have hloc : eD δ (j y) = j ((δ : L ≃ₐ[K] L) y) :=
      HilbertRamification.localizationRamificationGroups_decompositionGroupEquiv_toLocalization
        vK hvK w δ y
    calc
      algebraMap L w.1.Completion ((transport σ) y) =
          eC (j ((δ : L ≃ₐ[K] L) y)) := by
        change algebraMap L w.1.Completion ((δ : L ≃ₐ[K] L) y) = _
        exact (hemb _).symm
      _ = eC (eD δ (j y)) := congrArg eC hloc.symm
      _ = σ (eC (j y)) := by
        have hδ : eD δ = eAut.symm σ :=
          eD.apply_symm_apply _
        rw [hδ]
        change eC (eC.symm (σ (eC (j y)))) = _
        exact eC.apply_symm_apply _
      _ = σ (algebraMap L w.1.Completion y) := congrArg σ (hemb y)
  have hDiagram (x : (v.adicCompletion K)ˣ) :
      D.artin (ι x) = (transport (localArtin x))⁻¹ := by
    calc
      D.artin (ι x) =
          GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom
            K L v x := hvalue x
      _ = (GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
            (K := K) (L := L) v x)⁻¹ :=
        GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom_apply
          K L v x
      _ = (transport (localArtin x))⁻¹ := by
        congr 1
  have hRayKer : (D.artin.comp ι).ker = finitePlaceTensorNormSubgroup K L v := by
    ext x
    change D.artin (ι x) = 1 ↔ x ∈ finitePlaceTensorNormSubgroup K L v
    rw [hvalue x,
      GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom_apply,
      inv_eq_one,
      GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom_eq_one_iff_chosenLocalNorm,
      ← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
        (K := K) (L := L) v]
    rfl
  have hLocalKer : localArtin.ker = finitePlaceTensorNormSubgroup K L v := by
    ext x
    change localArtin x = 1 ↔ x ∈ finitePlaceTensorNormSubgroup K L v
    calc
      localArtin x = 1 ↔ transport (localArtin x) = 1 := by
        constructor
        · intro hx
          rw [hx, map_one]
        · intro hx
          apply hTransportInj
          simpa only [map_one] using hx
      _ ↔ D.artin (ι x) = 1 := by
        rw [hDiagram x, inv_eq_one]
      _ ↔ x ∈ finitePlaceTensorNormSubgroup K L v := by
        change x ∈ (D.artin.comp ι).ker ↔
          x ∈ finitePlaceTensorNormSubgroup K L v
        rw [hRayKer]
  have hLocalKerOpen : IsOpen (localArtin.ker : Set (v.adicCompletion K)ˣ) := by
    rw [hLocalKer]
    change IsOpen ((_root_.localTensorNorm (K := K) (L := L) v).range :
      Set (v.adicCompletion K)ˣ)
    rw [finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
      (K := K) (L := L) v]
    exact _root_.chosenFinitePlaceLocalNormSubgroup_isOpen
      (K := K) (L := L) v
  have hLocalContinuous : Continuous localArtin := by
    apply continuous_of_continuousAt_one localArtin
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hLocalKerOpen.mem_nhds (by simp)] with x hx
    change localArtin x = 1 at hx
    simpa only [map_one] using hx
  exact ⟨w, halg, ι, localArtin, transport,
    hLocalContinuous, eAut.surjective.comp hLocalESurj, hTransportInj,
    hTransportRange, hLocalKer, hRayKer, hTransportEval, hDiagram⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.NormTheorems.CompletionTensorNormDecomposition
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Local norm as a product over completions

The tensor algebra `K_v ⊗[K] L` is a product of the completions of `L` at
the absolute values above `v`.  Its determinant norm is the product of the
norms of those components.  The theorem exposes the decomposition and norm
formula using only Mathlib objects and the public extension index type.
-/

open scoped BigOperators TensorProduct

noncomputable section

namespace ClassFieldTheory

universe u v

/-- A separable finite extension decomposes after completion, and its
determinant norm is the product of the norms of all completion components. -/
theorem completionTensorNormDecomposition
    {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) :
    ∃ hfin : Fintype (ExtendingAbsoluteValue vK L),
      letI := hfin
      ∃ halg : ∀ w : ExtendingAbsoluteValue vK L,
          Algebra vK.Completion w.1.Completion,
        letI := halg
        ∃ hmodule : ∀ w : ExtendingAbsoluteValue vK L,
            Module.Finite vK.Completion w.1.Completion,
          letI := hmodule
          ∃ e : vK.Completion ⊗[K] L ≃ₐ[vK.Completion]
              ∀ w : ExtendingAbsoluteValue vK L, w.1.Completion,
            ∀ z : vK.Completion ⊗[K] L,
              Algebra.norm vK.Completion z =
                ∏ w : ExtendingAbsoluteValue vK L,
                  Algebra.norm vK.Completion (e z w) := by
  classical
  refine ⟨
    AlgebraicNumberTheory.Valuations.completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK,
    (fun w => AbsoluteValue.completionAlgebra vK w.1 w.2),
    (fun w => AlgebraicNumberTheory.Valuations.completionModuleFinite vK hvK w),
    AlgebraicNumberTheory.Valuations.completionTensorDecomposition_left
      (K := K) (L := L) vK hvK,
    ?_⟩
  intro z
  exact RelativeIdeleGroup.localNorm_eq_prod vK hvK z

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.NormTheorems.CompletionTensorNormDecompositionCanonical
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Canonical evaluation in the completion tensor decomposition

The finite product decomposition sends a pure tensor to the product of its
two canonical images in each completion. This specifies the same algebra
equivalence that appears in the determinant-norm product formula.
-/

open scoped BigOperators TensorProduct

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The completion tensor algebra decomposes canonically into the completions
above `vK`: on pure tensors each coordinate is standard multiplication, and
the determinant norm is the product of the coordinate norms. -/
theorem completionTensorNormDecomposition_canonical
    {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) :
    ∃ hfin : Fintype (ExtendingAbsoluteValue vK L),
      letI := hfin
      ∃ halg : ∀ w : ExtendingAbsoluteValue vK L,
          Algebra vK.Completion w.1.Completion,
        letI := halg
        ∃ hmodule : ∀ w : ExtendingAbsoluteValue vK L,
            Module.Finite vK.Completion w.1.Completion,
          letI := hmodule
          ∃ e : vK.Completion ⊗[K] L ≃ₐ[vK.Completion]
              ∀ w : ExtendingAbsoluteValue vK L, w.1.Completion,
            (∀ (b : vK.Completion) (a : L)
                (w : ExtendingAbsoluteValue vK L),
              e (b ⊗ₜ[K] a) w =
                algebraMap vK.Completion w.1.Completion b *
                  algebraMap L w.1.Completion a) ∧
            ∀ z : vK.Completion ⊗[K] L,
              Algebra.norm vK.Completion z =
                ∏ w : ExtendingAbsoluteValue vK L,
                  Algebra.norm vK.Completion (e z w) := by
  classical
  refine ⟨
    AlgebraicNumberTheory.Valuations.completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK,
    (fun w => AbsoluteValue.completionAlgebra vK w.1 w.2),
    (fun w => AlgebraicNumberTheory.Valuations.completionModuleFinite vK hvK w),
    AlgebraicNumberTheory.Valuations.completionTensorDecomposition_left
      (K := K) (L := L) vK hvK,
    ?_, ?_⟩
  · intro b a w
    let : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    calc
      _ = algebraMap vK.Completion w.1.Completion b *
            AbsoluteValue.toCompletionAlgHom (K := K) w.1 a :=
        AlgebraicNumberTheory.Valuations.completionTensorDecomposition_left_tmul_apply
          vK hvK b a w
      _ = algebraMap vK.Completion w.1.Completion b *
            algebraMap L w.1.Completion a := by
        have hcomp : AbsoluteValue.toCompletionAlgHom (K := K) w.1 a =
            algebraMap L w.1.Completion a := by
          change AbsoluteValue.toCompletion w.1 a =
            algebraMap L w.1.Completion a
          exact AbsoluteValue.toCompletion_eq_algebraMap w.1 a
        exact congrArg (fun y : w.1.Completion =>
          algebraMap vK.Completion w.1.Completion b * y) hcomp
  · intro z
    exact RelativeIdeleGroup.localNorm_eq_prod vK hvK z

end ClassFieldTheory

end

end
