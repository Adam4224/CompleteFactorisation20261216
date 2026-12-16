-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.TensorProduct.Finite
public import DZ436.P0141
public import Mathlib.FieldTheory.SeparableDegree
public import DZ436.P0033

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.Compositum
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Field-theoretic composita for finite valued extensions

The actual common-top part of Abhyankar's lemma needs valuation data on the
compositum `L ⊔ K'` inside a common ambient field.  This file records the
purely field-theoretic source facts before any valuation extension is added:
finite-dimensionality over either branch, degree bounds and equalities, the
intersection degree square, and separability of the common top.
-/

noncomputable section

universe u v

namespace DiscreteValuationField
namespace FieldCompositum

open scoped TensorProduct

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]

/-- A finitely generated intermediate field of the ambient field `Ω` which is
contained in `L` remains finitely generated after pulling it back to the field
type `L`. -/
theorem fg_comap_val_of_fg_of_le
    (L₀ L : IntermediateField K Ω) (hL₀_le : L₀ ≤ L) (hfg : L₀.FG) :
    (L₀.comap L.val).FG := by
  classical
  obtain ⟨T, hT⟩ := hfg
  let S : Set L := L.val ⁻¹' (T : Set Ω)
  have hS_finite : S.Finite := by
    exact Set.Finite.preimage
      (f := L.val) (s := (T : Set Ω))
      (fun x _hx y _hy hxy => Subtype.ext hxy)
      T.finite_toSet
  have hImage : L.val '' S = (T : Set Ω) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hxL₀ : x ∈ L₀ := by
        rw [← hT]
        exact IntermediateField.subset_adjoin K (T : Set Ω) hx
      exact ⟨⟨x, hL₀_le hxL₀⟩, hx, rfl⟩
  have hComap :
      (L₀.comap L.val).map L.val = L₀ :=
    IntermediateField.map_comap_eq_self
      (f := L.val) (S := L₀)
      (by simpa [IntermediateField.fieldRange_val] using hL₀_le)
  refine IntermediateField.fg_def.2 ⟨S, hS_finite, ?_⟩
  apply IntermediateField.map_injective L.val
  calc
    (IntermediateField.adjoin K S).map L.val
        = IntermediateField.adjoin K (L.val '' S) := by
          rw [IntermediateField.adjoin_map]
    _ = IntermediateField.adjoin K (T : Set Ω) := by
          rw [hImage]
    _ = L₀ := hT
    _ = (L₀.comap L.val).map L.val := hComap.symm

/-- The image of an intermediate field of `L` under the ambient inclusion
`L -> Ω` is contained in the original ambient intermediate field `L`. -/
theorem map_val_le_self
    (L : IntermediateField K Ω) (U : IntermediateField K L) :
    U.map L.val ≤ L := by
  intro x hx
  rcases hx with ⟨y, _hy, rfl⟩
  exact y.2

/-- If the right finite-support field lies in `K'`, then the finite common
top built from a left subfield of `L` maps into the ambient common top
`L ⊔ K'`. -/
theorem sup_map_val_sup_le_sup_of_right_le
    (L K' : IntermediateField K Ω) (U : IntermediateField K L)
    {K₀ : IntermediateField K Ω} (hK₀ : K₀ ≤ K') :
    (U.map L.val ⊔ K₀ : IntermediateField K Ω) ≤
      (L ⊔ K' : IntermediateField K Ω) := by
  refine sup_le ?_ ?_
  · exact
      (map_val_le_self (K := K) (Ω := Ω) L U).trans
        (show L ≤ (L ⊔ K' : IntermediateField K Ω) from le_sup_left)
  · exact
      hK₀.trans
        (show K' ≤ (L ⊔ K' : IntermediateField K Ω) from le_sup_right)

/-- Finite-dimensionality transfers from a left subextension `U ≤ L` to its
image in the ambient field `Ω`. -/
theorem finiteDimensional_map_val_of_finiteDimensional
    (L : IntermediateField K Ω) (U : IntermediateField K L)
    [FiniteDimensional K U] :
    FiniteDimensional K (U.map L.val) :=
  (IntermediateField.equivMap U L.val).toLinearEquiv.finiteDimensional

instance supRightAlgebra (L K' : IntermediateField K Ω) :
    Algebra K' (L ⊔ K' : IntermediateField K Ω) :=
  (IntermediateField.inclusion (show K' ≤ L ⊔ K' from le_sup_right)).toAlgebra

instance supLeftAlgebra (L K' : IntermediateField K Ω) :
    Algebra L (L ⊔ K' : IntermediateField K Ω) :=
  (IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left)).toAlgebra

instance supRightIsScalarTower (L K' : IntermediateField K Ω) :
    IsScalarTower K K' (L ⊔ K' : IntermediateField K Ω) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  ext
  rfl

instance supLeftIsScalarTower (L K' : IntermediateField K Ω) :
    IsScalarTower K L (L ⊔ K' : IntermediateField K Ω) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  ext
  rfl

/-- Every tensor is a finite sum of pure tensors.  This local source form is
used to move from abstract field-level tensor representatives to denominator
clearing data in the compositum arguments. -/
theorem tensorProduct_exists_list_sum_tmul
    {R : Type u} {A B : Type v} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    (z : A ⊗[R] B) :
    ∃ l : List (A × B), z = (l.map (fun p => p.1 ⊗ₜ[R] p.2)).sum := by
  refine TensorProduct.inductionOn z ?tmul ?add
  · intro a b
    exact ⟨[(a, b)], by simp⟩
  · intro x y hx hy
    rcases hx with ⟨lx, hx⟩
    rcases hy with ⟨ly, hy⟩
    refine ⟨lx ++ ly, ?_⟩
    rw [List.map_append, List.sum_append, ← hx, ← hy]

/-- The field-level product map `L ⊗_K K' -> Ω` has image exactly the
compositum subalgebra `L ⊔ K'`.  This is the pure algebraic generation source
behind the later valuation-ring common-top comparison. -/
theorem sup_productMap_range
    (L K' : IntermediateField K Ω) [FiniteDimensional K L] :
    (Algebra.TensorProduct.productMap L.val K'.val).range =
      (L ⊔ K').toSubalgebra := by
  rw [Algebra.TensorProduct.productMap_range, L.range_val, K'.range_val,
    IntermediateField.sup_toSubalgebra_of_left]

/-- Every element of the compositum is represented by a tensor under the
field-level product map `L ⊗_K K' -> Ω`. -/
theorem exists_tensor_productMap_eq_of_mem_sup
    (L K' : IntermediateField K Ω) [FiniteDimensional K L]
    {x : Ω} (hx : x ∈ (L ⊔ K' : IntermediateField K Ω)) :
    ∃ z : L ⊗[K] K', Algebra.TensorProduct.productMap L.val K'.val z = x := by
  have hmem :
      x ∈ (Algebra.TensorProduct.productMap L.val K'.val).range := by
    rw [sup_productMap_range (K := K) (Ω := Ω) L K']
    exact hx
  rcases hmem with ⟨z, hz⟩
  exact ⟨z, hz⟩

/-- The product map into the actual compositum subtype agrees with the
ambient product map after coercing the target back to `Ω`. -/
theorem sup_productMap_val_comp
    (L K' : IntermediateField K Ω) :
    (L ⊔ K').val.comp
        (Algebra.TensorProduct.productMap
          (IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left))
          (IntermediateField.inclusion (show K' ≤ L ⊔ K' from le_sup_right))) =
        Algebra.TensorProduct.productMap L.val K'.val := by
    apply Algebra.TensorProduct.ext
    · ext a
      rfl
    · ext b
      rfl

/-- Every element of the compositum subtype is represented by a tensor under
the intrinsic product map `L ⊗_K K' -> L ⊔ K'`. -/
theorem exists_sup_tensor_productMap_eq
    (L K' : IntermediateField K Ω) [FiniteDimensional K L]
    (x : (L ⊔ K' : IntermediateField K Ω)) :
    ∃ z : L ⊗[K] K',
      Algebra.TensorProduct.productMap
          (IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left))
          (IntermediateField.inclusion (show K' ≤ L ⊔ K' from le_sup_right)) z =
        x := by
  rcases exists_tensor_productMap_eq_of_mem_sup
      (K := K) (Ω := Ω) L K' x.2 with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  rw [← hz]
  exact congrArg (fun f => f z)
    (sup_productMap_val_comp (K := K) (Ω := Ω) L K')

/-- The intrinsic field-level product map `L ⊗_K K' -> L ⊔ K'` is
surjective.  This is the exact field-generation source used before any
valuation-ring generation statement is attempted. -/
theorem sup_productMap_surjective
    (L K' : IntermediateField K Ω) [FiniteDimensional K L] :
    Function.Surjective
      (Algebra.TensorProduct.productMap
        (IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left))
        (IntermediateField.inclusion (show K' ≤ L ⊔ K' from le_sup_right))) := by
  intro x
  exact exists_sup_tensor_productMap_eq (K := K) (Ω := Ω) L K' x

/-- Finite-sum form of the intrinsic field-level product-map generation
`L ⊗_K K' -> L ⊔ K'`. -/
theorem exists_list_sum_sup_tensor_productMap_eq
    (L K' : IntermediateField K Ω) [FiniteDimensional K L]
    (x : (L ⊔ K' : IntermediateField K Ω)) :
    ∃ l : List (L × K'),
      Algebra.TensorProduct.productMap
          (IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left))
          (IntermediateField.inclusion (show K' ≤ L ⊔ K' from le_sup_right))
          ((l.map (fun p => p.1 ⊗ₜ[K] p.2)).sum) =
        x := by
  rcases exists_sup_tensor_productMap_eq (K := K) (Ω := Ω) L K' x with
    ⟨z, hz⟩
  rcases tensorProduct_exists_list_sum_tmul
      (R := K) (A := L) (B := K') z with ⟨l, hl⟩
  refine ⟨l, ?_⟩
  rw [← hl]
  exact hz

/-- The compositum is generated over the left factor by the right factor. -/
theorem sup_left_adjoin_right_range_eq_top
    (L K' : IntermediateField K Ω) [FiniteDimensional K L] :
    Algebra.adjoin L
        (Set.range
          (IntermediateField.inclusion
            (show K' ≤ L ⊔ K' from le_sup_right))) =
      (⊤ : Subalgebra L (L ⊔ K' : IntermediateField K Ω)) := by
  let iL :
      L →ₐ[K] (L ⊔ K' : IntermediateField K Ω) :=
    IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left)
  let iK' :
      K' →ₐ[K] (L ⊔ K' : IntermediateField K Ω) :=
    IntermediateField.inclusion (show K' ≤ L ⊔ K' from le_sup_right)
  let S : Subalgebra L (L ⊔ K' : IntermediateField K Ω) :=
    Algebra.adjoin L (Set.range iK')
  change S = ⊤
  apply Algebra.eq_top_iff.2
  intro x
  rcases exists_sup_tensor_productMap_eq (K := K) (Ω := Ω) L K' x with
    ⟨z, hz⟩
  rw [← hz]
  refine TensorProduct.inductionOn z ?tmul ?add
  · intro a b
    have ha : iL a ∈ S := by
      change algebraMap L (L ⊔ K' : IntermediateField K Ω) a ∈ S
      exact S.algebraMap_mem a
    have hb : iK' b ∈ S :=
      Algebra.subset_adjoin (R := L) (s := Set.range iK') ⟨b, rfl⟩
    simpa [S, iL, iK', Algebra.TensorProduct.productMap_apply_tmul] using
      S.mul_mem ha hb
  · intro x y hx hy
    simpa [map_add] using S.add_mem hx hy

/-- The field-level product map `K' ⊗_K L -> Ω` has image exactly the
compositum subalgebra `L ⊔ K'`.  This is the order matching the later
valuation-ring tensor product `O_K' ⊗_{O_K} O_L`. -/
theorem sup_flip_productMap_range
    (L K' : IntermediateField K Ω) [FiniteDimensional K L] :
    (Algebra.TensorProduct.productMap K'.val L.val).range =
      (L ⊔ K').toSubalgebra := by
  rw [Algebra.TensorProduct.productMap_range, K'.range_val, L.range_val,
    ← IntermediateField.sup_toSubalgebra_of_right (E1 := K') (E2 := L),
    sup_comm]

/-- Every element of the compositum is represented by a tensor under the
field-level product map `K' ⊗_K L -> Ω`, in the order matching the valuation
ring tensor product. -/
theorem exists_flip_tensor_productMap_eq_of_mem_sup
    (L K' : IntermediateField K Ω) [FiniteDimensional K L]
    {x : Ω} (hx : x ∈ (L ⊔ K' : IntermediateField K Ω)) :
    ∃ z : K' ⊗[K] L, Algebra.TensorProduct.productMap K'.val L.val z = x := by
  have hmem :
      x ∈ (Algebra.TensorProduct.productMap K'.val L.val).range := by
    rw [sup_flip_productMap_range (K := K) (Ω := Ω) L K']
    exact hx
  rcases hmem with ⟨z, hz⟩
  exact ⟨z, hz⟩

/-- The product map `K' ⊗_K L -> L ⊔ K'` agrees with the ambient product map
after coercing the target back to `Ω`. -/
theorem sup_flip_productMap_val_comp
    (L K' : IntermediateField K Ω) :
    (L ⊔ K').val.comp
        (Algebra.TensorProduct.productMap
          (IntermediateField.inclusion (show K' ≤ L ⊔ K' from le_sup_right))
          (IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left))) =
        Algebra.TensorProduct.productMap K'.val L.val := by
    apply Algebra.TensorProduct.ext
    · ext a
      rfl
    · ext b
      rfl

/-- Every element of the compositum subtype is represented by a tensor under
the intrinsic product map `K' ⊗_K L -> L ⊔ K'`. -/
theorem exists_sup_flip_tensor_productMap_eq
    (L K' : IntermediateField K Ω) [FiniteDimensional K L]
    (x : (L ⊔ K' : IntermediateField K Ω)) :
    ∃ z : K' ⊗[K] L,
      Algebra.TensorProduct.productMap
          (IntermediateField.inclusion (show K' ≤ L ⊔ K' from le_sup_right))
          (IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left)) z =
        x := by
  rcases exists_flip_tensor_productMap_eq_of_mem_sup
      (K := K) (Ω := Ω) L K' x.2 with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  rw [← hz]
  exact congrArg (fun f => f z)
    (sup_flip_productMap_val_comp (K := K) (Ω := Ω) L K')

/-- The intrinsic field-level product map `K' ⊗_K L -> L ⊔ K'` is
surjective.  This is the source form aligned with the valuation-ring tensor
map used in the unramified base-change construction. -/
theorem sup_flip_productMap_surjective
    (L K' : IntermediateField K Ω) [FiniteDimensional K L] :
    Function.Surjective
      (Algebra.TensorProduct.productMap
        (IntermediateField.inclusion (show K' ≤ L ⊔ K' from le_sup_right))
        (IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left))) := by
  intro x
  exact exists_sup_flip_tensor_productMap_eq (K := K) (Ω := Ω) L K' x

/-- The intrinsic product map `K' ⊗_K L -> L ⊔ K'`, regarded as a
`K'`-algebra hom.  This is the field-level base-change map used in the
the unramified base-change theorem; no separability of `K'/K` is involved. -/
noncomputable def supFlipProductMapRightAlgHom
    (L K' : IntermediateField K Ω) :
    K' ⊗[K] L →ₐ[K'] (L ⊔ K' : IntermediateField K Ω) :=
  AlgHom.mk'
    (Algebra.TensorProduct.productMap
      (IntermediateField.inclusion (show K' ≤ L ⊔ K' from le_sup_right))
      (IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left))).toRingHom
    (by
      intro c x
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra])

/-- The `K'`-algebra product map `K' ⊗_K L -> L ⊔ K'` is surjective. -/
theorem supFlipProductMapRightAlgHom_surjective
    (L K' : IntermediateField K Ω) [FiniteDimensional K L] :
    Function.Surjective
      (supFlipProductMapRightAlgHom (K := K) (Ω := Ω) L K') := by
  simpa [supFlipProductMapRightAlgHom] using
    sup_flip_productMap_surjective (K := K) (Ω := Ω) L K'

/-- The actual compositum `L ⊔ K'` is finite over the right factor whenever
the left factor is finite over the base.

This is the finite-dimensional source needed for unramified base change:
base change by an arbitrary algebraic extension is reduced elementwise to a
finite right subextension, but the finiteness of the right branch itself comes
from the finite left factor. -/
theorem finiteDimensional_sup_over_right_of_left
    (L K' : IntermediateField K Ω) [FiniteDimensional K L] :
    FiniteDimensional K' (L ⊔ K' : IntermediateField K Ω) := by
  exact
    FiniteDimensional.of_surjective
      (supFlipProductMapRightAlgHom (K := K) (Ω := Ω) L K').toLinearMap
      (supFlipProductMapRightAlgHom_surjective (K := K) (Ω := Ω) L K')

/-- The algebraic first-isomorphism theorem with the source ring structure
fixed by its commutative-ring parent. -/
local instance tensorProductIdealHasQuotient
    (L K' : IntermediateField K Ω) :
    HasQuotient (K' ⊗[K] L) (Ideal (K' ⊗[K] L)) :=
  @Ideal.instHasQuotient (K' ⊗[K] L)
    (inferInstance : CommRing (K' ⊗[K] L)).toRing

 noncomputable def quotientKerAlgEquivOfSurjectiveCommRing
    {R A B : Type*}
    [ringR : CommSemiring R] [ringA : CommRing A]
    [algebraRA : Algebra R A]
    [ringB : Semiring B] [algebraRB : Algebra R B]
    {f : A →ₐ[R] B} (hf : Function.Surjective f) :
    (@HasQuotient.Quotient A (Ideal A)
      (@Ideal.instHasQuotient A ringA.toRing)
      (RingHom.ker f.toRingHom)) ≃ₐ[R] B :=
  Ideal.quotientKerAlgEquivOfSurjective hf

/-- The field factor selected by the product map `K' ⊗_K L -> L ⊔ K'` is
the actual compositum field: quotienting by the kernel of the surjective
`K'`-algebra map gives `L ⊔ K'`. -/
noncomputable def supFlipProductMapRightAlgHomQuotientKerAlgEquiv
    (L K' : IntermediateField K Ω) [FiniteDimensional K L] :
    ((K' ⊗[K] L) ⧸
        (RingHom.ker
          (supFlipProductMapRightAlgHom (K := K) (Ω := Ω) L K').toRingHom))
      ≃ₐ[K'] (L ⊔ K' : IntermediateField K Ω) :=
  let f : K' ⊗[K] L →ₐ[K'] (L ⊔ K' : IntermediateField K Ω) :=
    supFlipProductMapRightAlgHom (K := K) (Ω := Ω) L K'
  have hf : Function.Surjective f :=
    supFlipProductMapRightAlgHom_surjective (K := K) (Ω := Ω) L K'
  quotientKerAlgEquivOfSurjectiveCommRing
    (R := K') (A := K' ⊗[K] L)
    (B := (L ⊔ K' : IntermediateField K Ω))
    (ringR := (inferInstance : CommSemiring K'))
    (ringA := (inferInstance : CommRing (K' ⊗[K] L)))
    (algebraRA := (inferInstance : Algebra K' (K' ⊗[K] L)))
    (ringB := (inferInstance : Semiring (L ⊔ K' : IntermediateField K Ω)))
    (algebraRB := (inferInstance : Algebra K' (L ⊔ K' : IntermediateField K Ω)))
    (f := f) hf

/-- Finite-sum form of the intrinsic field-level product-map generation
`K' ⊗_K L -> L ⊔ K'`, in the order matching the valuation-ring tensor
product. -/
theorem exists_list_sum_sup_flip_tensor_productMap_eq
    (L K' : IntermediateField K Ω) [FiniteDimensional K L]
    (x : (L ⊔ K' : IntermediateField K Ω)) :
    ∃ l : List (K' × L),
      Algebra.TensorProduct.productMap
          (IntermediateField.inclusion (show K' ≤ L ⊔ K' from le_sup_right))
          (IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left))
          ((l.map (fun p => p.1 ⊗ₜ[K] p.2)).sum) =
        x := by
  rcases exists_sup_flip_tensor_productMap_eq (K := K) (Ω := Ω) L K' x with
    ⟨z, hz⟩
  rcases tensorProduct_exists_list_sum_tmul
      (R := K) (A := K') (B := L) z with ⟨l, hl⟩
  refine ⟨l, ?_⟩
  rw [← hl]
  exact hz

/-- The compositum is generated over the right factor by the left factor. -/
theorem sup_right_adjoin_left_range_eq_top
    (L K' : IntermediateField K Ω) [FiniteDimensional K L] :
    Algebra.adjoin K'
        (Set.range
          (IntermediateField.inclusion
            (show L ≤ L ⊔ K' from le_sup_left))) =
      (⊤ : Subalgebra K' (L ⊔ K' : IntermediateField K Ω)) := by
  let iK' :
      K' →ₐ[K] (L ⊔ K' : IntermediateField K Ω) :=
    IntermediateField.inclusion (show K' ≤ L ⊔ K' from le_sup_right)
  let iL :
      L →ₐ[K] (L ⊔ K' : IntermediateField K Ω) :=
    IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left)
  let S : Subalgebra K' (L ⊔ K' : IntermediateField K Ω) :=
    Algebra.adjoin K' (Set.range iL)
  change S = ⊤
  apply Algebra.eq_top_iff.2
  intro x
  rcases exists_sup_flip_tensor_productMap_eq (K := K) (Ω := Ω) L K' x with
    ⟨z, hz⟩
  rw [← hz]
  refine TensorProduct.inductionOn z ?tmul ?add
  · intro a b
    have ha : iK' a ∈ S := by
      change algebraMap K' (L ⊔ K' : IntermediateField K Ω) a ∈ S
      exact S.algebraMap_mem a
    have hb : iL b ∈ S :=
      Algebra.subset_adjoin (R := K') (s := Set.range iL) ⟨b, rfl⟩
    simpa [S, iK', iL, Algebra.TensorProduct.productMap_apply_tmul] using
      S.mul_mem ha hb
  · intro x y hx hy
    simpa [map_add] using S.add_mem hx hy

/-- If the left factor is generated over `K` by one element, then the
compositum is generated over the right factor by the image of that same
element.  This is the field-level primitive-generator source behind the
residue-generation step in unramified base change. -/
theorem sup_right_adjoin_left_singleton_eq_top_of_adjoin_eq_top
    (L K' : IntermediateField K Ω) [FiniteDimensional K L]
    (x : L)
    (hx : Algebra.adjoin K ({x} : Set L) =
      (⊤ : Subalgebra K L)) :
    Algebra.adjoin K'
        ({(IntermediateField.inclusion
            (show L ≤ L ⊔ K' from le_sup_left)) x} :
          Set (L ⊔ K' : IntermediateField K Ω)) =
      (⊤ : Subalgebra K' (L ⊔ K' : IntermediateField K Ω)) := by
  let iL :
      L →ₐ[K] (L ⊔ K' : IntermediateField K Ω) :=
    IntermediateField.inclusion (show L ≤ L ⊔ K' from le_sup_left)
  let S : Subalgebra K' (L ⊔ K' : IntermediateField K Ω) :=
    Algebra.adjoin K' ({iL x} : Set (L ⊔ K' : IntermediateField K Ω))
  have hrange_le :
      Algebra.adjoin K' (Set.range iL) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rcases hy with ⟨z, rfl⟩
    have hz : z ∈ Algebra.adjoin K ({x} : Set L) := by
      simp [hx]
    change iL z ∈ S
    refine
      Algebra.adjoin_induction
        (p := fun z _ => iL z ∈ S)
        ?mem ?algebraMap ?add ?mul hz
    · intro z hz
      have hz_eq : z = x := by
        simpa using hz
      rw [hz_eq]
      exact Algebra.self_mem_adjoin_singleton K' (iL x)
    · intro a
      have hscalar :
          iL (algebraMap K L a) =
            algebraMap K' (L ⊔ K' : IntermediateField K Ω)
              (algebraMap K K' a) := by
        ext
        rfl
      rw [hscalar]
      exact S.algebraMap_mem (algebraMap K K' a)
    · intro z₁ z₂ _hz₁ _hz₂ hz₁_mem hz₂_mem
      simpa [map_add] using S.add_mem hz₁_mem hz₂_mem
    · intro z₁ z₂ _hz₁ _hz₂ hz₁_mem hz₂_mem
      simpa [map_mul] using S.mul_mem hz₁_mem hz₂_mem
  have htop_le : (⊤ : Subalgebra K' (L ⊔ K' : IntermediateField K Ω)) ≤ S := by
    rw [← sup_right_adjoin_left_range_eq_top (K := K) (Ω := Ω) L K']
    exact hrange_le
  exact le_antisymm le_top htop_le

/-- Tower formula for the degree of the compositum over the right factor. -/
theorem right_finrank_mul_compositum_finrank
    (L K' : IntermediateField K Ω) :
    Module.finrank K K' *
        Module.finrank K'
          (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) =
      Module.finrank K (L ⊔ K' : IntermediateField K Ω) := by
  have h := IntermediateField.finrank_bot_mul_relfinrank
    (show K' ≤ L ⊔ K' from le_sup_right)
  simpa [IntermediateField.relfinrank_eq_finrank_of_le
    (show K' ≤ L ⊔ K' from le_sup_right)] using h

/-- Tower formula for the degree of the compositum over the left factor. -/
theorem left_finrank_mul_compositum_finrank
    (L K' : IntermediateField K Ω) :
    Module.finrank K L *
        Module.finrank L
          (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) =
      Module.finrank K (L ⊔ K' : IntermediateField K Ω) := by
  have h := IntermediateField.finrank_bot_mul_relfinrank
    (show L ≤ L ⊔ K' from le_sup_left)
  simpa [IntermediateField.relfinrank_eq_finrank_of_le
    (show L ≤ L ⊔ K' from le_sup_left)] using h

/-- The compositum is finite over the right factor when the left factor is
finite over the base. -/
theorem finiteDimensional_compositum_over_right_of_left
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] :
    FiniteDimensional K'
      (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) := by
  change FiniteDimensional K' (L ⊔ K' : IntermediateField K Ω)
  exact finiteDimensional_sup_over_right_of_left L K'

/-- The compositum is finite over the right factor when both factors are
finite over the base. -/
theorem finiteDimensional_compositum_over_right
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K'] :
    FiniteDimensional K'
      (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) := by
  exact finiteDimensional_compositum_over_right_of_left L K'

/-- The compositum is finite over the left factor when both factors are finite
over the base. -/
theorem finiteDimensional_compositum_over_left
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K'] :
    FiniteDimensional L
      (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) := by
  apply FiniteDimensional.of_finrank_pos
  have hformula := left_finrank_mul_compositum_finrank (K := K) (Ω := Ω) L K'
  have hsup_pos : 0 < Module.finrank K (L ⊔ K' : IntermediateField K Ω) := by
    exact Module.finrank_pos
  rw [← hformula] at hsup_pos
  exact Nat.pos_of_mul_pos_left hsup_pos

/-- The common top field `L ⊔ K'` is finite over the right factor. -/
theorem finiteDimensional_sup_over_right
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K'] :
    FiniteDimensional K' (L ⊔ K' : IntermediateField K Ω) := by
  exact finiteDimensional_sup_over_right_of_left L K'

/-- The common top field `L ⊔ K'` is finite over the left factor. -/
theorem finiteDimensional_sup_over_left
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K'] :
    FiniteDimensional L (L ⊔ K' : IntermediateField K Ω) := by
  exact FiniteDimensional.right K L (L ⊔ K' : IntermediateField K Ω)

/-- The degree of the base-changed field extension `L K' / K'` is bounded by
the degree of `L / K`. -/
theorem compositum_finrank_over_right_le_left
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K'] :
    Module.finrank K'
        (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) ≤
      Module.finrank K L := by
  have hformula := right_finrank_mul_compositum_finrank (K := K) (Ω := Ω) L K'
  have hsup_le := IntermediateField.finrank_sup_le L K'
  have hmul :
      Module.finrank K K' *
          Module.finrank K'
            (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) ≤
        Module.finrank K K' * Module.finrank K L := by
    calc
      Module.finrank K K' *
          Module.finrank K'
            (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) =
          Module.finrank K (L ⊔ K' : IntermediateField K Ω) := hformula
      _ ≤ Module.finrank K L * Module.finrank K K' := hsup_le
      _ = Module.finrank K K' * Module.finrank K L := by rw [mul_comm]
  exact Nat.le_of_mul_le_mul_left hmul
    (Module.finrank_pos (R := K) (M := K'))

/-- Symmetric bound for the degree of the compositum over the left factor. -/
theorem compositum_finrank_over_left_le_right
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K'] :
    Module.finrank L
        (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) ≤
      Module.finrank K K' := by
  have hformula := left_finrank_mul_compositum_finrank (K := K) (Ω := Ω) L K'
  have hsup_le := IntermediateField.finrank_sup_le L K'
  have hmul :
      Module.finrank K L *
          Module.finrank L
            (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) ≤
        Module.finrank K L * Module.finrank K K' := by
    calc
      Module.finrank K L *
          Module.finrank L
            (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) =
          Module.finrank K (L ⊔ K' : IntermediateField K Ω) := hformula
      _ ≤ Module.finrank K L * Module.finrank K K' := hsup_le
  exact Nat.le_of_mul_le_mul_left hmul
    (Module.finrank_pos (R := K) (M := L))

/-- Common-top form of the degree bound for `L ⊔ K' / K'`. -/
theorem sup_finrank_over_right_le_left
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K'] :
    Module.finrank K' (L ⊔ K' : IntermediateField K Ω) ≤
      Module.finrank K L := by
  have hformula :
      Module.finrank K K' *
          Module.finrank K' (L ⊔ K' : IntermediateField K Ω) =
        Module.finrank K (L ⊔ K' : IntermediateField K Ω) :=
    Module.finrank_mul_finrank K K' (L ⊔ K' : IntermediateField K Ω)
  have hsup_le := IntermediateField.finrank_sup_le L K'
  have hmul :
      Module.finrank K K' *
          Module.finrank K' (L ⊔ K' : IntermediateField K Ω) ≤
        Module.finrank K K' * Module.finrank K L := by
    calc
      Module.finrank K K' *
          Module.finrank K' (L ⊔ K' : IntermediateField K Ω) =
          Module.finrank K (L ⊔ K' : IntermediateField K Ω) := hformula
      _ ≤ Module.finrank K L * Module.finrank K K' := hsup_le
      _ = Module.finrank K K' * Module.finrank K L := by rw [mul_comm]
  exact Nat.le_of_mul_le_mul_left hmul
    (Module.finrank_pos (R := K) (M := K'))

/-- Common-top form of the degree bound for `L ⊔ K' / L`. -/
theorem sup_finrank_over_left_le_right
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K'] :
    Module.finrank L (L ⊔ K' : IntermediateField K Ω) ≤
      Module.finrank K K' := by
  have hformula :
      Module.finrank K L *
          Module.finrank L (L ⊔ K' : IntermediateField K Ω) =
        Module.finrank K (L ⊔ K' : IntermediateField K Ω) :=
    Module.finrank_mul_finrank K L (L ⊔ K' : IntermediateField K Ω)
  have hsup_le := IntermediateField.finrank_sup_le L K'
  have hmul :
      Module.finrank K L *
          Module.finrank L (L ⊔ K' : IntermediateField K Ω) ≤
        Module.finrank K L * Module.finrank K K' := by
    calc
      Module.finrank K L *
          Module.finrank L (L ⊔ K' : IntermediateField K Ω) =
          Module.finrank K (L ⊔ K' : IntermediateField K Ω) := hformula
      _ ≤ Module.finrank K L * Module.finrank K K' := hsup_le
  exact Nat.le_of_mul_le_mul_left hmul
    (Module.finrank_pos (R := K) (M := L))

/-- Relative-degree square for a compositum, measured from the intersection
`L ⊓ K'`. -/
theorem relfinrank_intersection_square
    (L K' : IntermediateField K Ω) :
    (L ⊓ K').relfinrank K' * K'.relfinrank (L ⊔ K') =
      (L ⊓ K').relfinrank L * L.relfinrank (L ⊔ K') := by
  have hright :
      (L ⊓ K').relfinrank K' * K'.relfinrank (L ⊔ K') =
        (L ⊓ K').relfinrank (L ⊔ K') :=
    IntermediateField.relfinrank_mul_relfinrank
      (show L ⊓ K' ≤ K' from inf_le_right)
      (show K' ≤ L ⊔ K' from le_sup_right)
  have hleft :
      (L ⊓ K').relfinrank L * L.relfinrank (L ⊔ K') =
        (L ⊓ K').relfinrank (L ⊔ K') :=
    IntermediateField.relfinrank_mul_relfinrank
      (show L ⊓ K' ≤ L from inf_le_left)
      (show L ≤ L ⊔ K' from le_sup_left)
  rw [hright, hleft]

/-- The same relative-degree square written with base-changed intermediate
fields over the right and left compositum branches. -/
theorem relfinrank_intersection_extendScalars_square
    (L K' : IntermediateField K Ω) :
    (L ⊓ K').relfinrank K' *
        Module.finrank K'
          (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) =
      (L ⊓ K').relfinrank L *
        Module.finrank L
          (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) := by
  rw [← IntermediateField.relfinrank_eq_finrank_of_le
      (show K' ≤ L ⊔ K' from le_sup_right),
    ← IntermediateField.relfinrank_eq_finrank_of_le
      (show L ≤ L ⊔ K' from le_sup_left)]
  exact relfinrank_intersection_square L K'

/-- The right compositum degree divides the left intersection-product. -/
theorem compositum_finrank_over_right_dvd_intersection_product
    (L K' : IntermediateField K Ω) :
    Module.finrank K'
        (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) ∣
      (L ⊓ K').relfinrank L *
        Module.finrank L
          (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) := by
  exact dvd_of_mul_left_eq _
    (relfinrank_intersection_extendScalars_square L K')

/-- The left compositum degree divides the symmetric intersection-product. -/
theorem compositum_finrank_over_left_dvd_intersection_product
    (L K' : IntermediateField K Ω) :
    Module.finrank L
        (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) ∣
      (L ⊓ K').relfinrank K' *
        Module.finrank K'
          (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) := by
  exact dvd_of_mul_left_eq _
    (relfinrank_intersection_extendScalars_square L K').symm

/-- Common-top form of the right branch degree divisibility. -/
theorem sup_finrank_over_right_dvd_intersection_product
    (L K' : IntermediateField K Ω) :
    Module.finrank K' (L ⊔ K' : IntermediateField K Ω) ∣
      (L ⊓ K').relfinrank L *
        Module.finrank L (L ⊔ K' : IntermediateField K Ω) := by
  change Module.finrank K'
      (IntermediateField.extendScalars
        (show K' ≤ L ⊔ K' from le_sup_right)) ∣
    (L ⊓ K').relfinrank L *
      Module.finrank L
        (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left))
  exact compositum_finrank_over_right_dvd_intersection_product L K'

/-- Common-top form of the left branch degree divisibility. -/
theorem sup_finrank_over_left_dvd_intersection_product
    (L K' : IntermediateField K Ω) :
    Module.finrank L (L ⊔ K' : IntermediateField K Ω) ∣
      (L ⊓ K').relfinrank K' *
        Module.finrank K' (L ⊔ K' : IntermediateField K Ω) := by
  change Module.finrank L
      (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) ∣
    (L ⊓ K').relfinrank K' *
      Module.finrank K'
        (IntermediateField.extendScalars
          (show K' ≤ L ⊔ K' from le_sup_right))
  exact compositum_finrank_over_left_dvd_intersection_product L K'

/-- If two finite-degree intermediate fields have coprime degrees over the
base, then they are linearly disjoint over the base. -/
theorem linearDisjoint_of_finrank_coprime
    (L K' : IntermediateField K Ω)
    (hcop : Nat.Coprime (Module.finrank K L) (Module.finrank K K')) :
    L.LinearDisjoint K' :=
  IntermediateField.LinearDisjoint.of_finrank_coprime hcop

/-- Under linear disjointness, the degree of `L K' / K'` equals the degree of
`L / K`. -/
theorem compositum_finrank_over_right_eq_left_of_linearDisjoint
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K K']
    (hlin : L.LinearDisjoint K') :
    Module.finrank K'
        (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) =
      Module.finrank K L := by
  have hformula := right_finrank_mul_compositum_finrank (K := K) (Ω := Ω) L K'
  have hsup := hlin.finrank_sup
  have hmul :
      Module.finrank K K' *
          Module.finrank K'
            (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) =
        Module.finrank K K' * Module.finrank K L := by
    calc
      Module.finrank K K' *
          Module.finrank K'
            (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) =
          Module.finrank K (L ⊔ K' : IntermediateField K Ω) := hformula
      _ = Module.finrank K L * Module.finrank K K' := hsup
      _ = Module.finrank K K' * Module.finrank K L := by rw [mul_comm]
  exact Nat.mul_left_cancel (Module.finrank_pos (R := K) (M := K')) hmul

/-- Under linear disjointness, the degree of `L K' / L` equals the degree of
`K' / K`. -/
theorem compositum_finrank_over_left_eq_right_of_linearDisjoint
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L]
    (hlin : L.LinearDisjoint K') :
    Module.finrank L
        (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) =
      Module.finrank K K' := by
  have hformula := left_finrank_mul_compositum_finrank (K := K) (Ω := Ω) L K'
  have hsup := hlin.finrank_sup
  have hmul :
      Module.finrank K L *
          Module.finrank L
            (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) =
        Module.finrank K L * Module.finrank K K' := by
    calc
      Module.finrank K L *
          Module.finrank L
            (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) =
          Module.finrank K (L ⊔ K' : IntermediateField K Ω) := hformula
      _ = Module.finrank K L * Module.finrank K K' := hsup
  exact Nat.mul_left_cancel (Module.finrank_pos (R := K) (M := L)) hmul

/-- Common-top form of the degree equality for `L ⊔ K' / K'` under linear
disjointness. -/
theorem sup_finrank_over_right_eq_left_of_linearDisjoint
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K']
    (hlin : L.LinearDisjoint K') :
    Module.finrank K' (L ⊔ K' : IntermediateField K Ω) =
      Module.finrank K L := by
  have hformula :
      Module.finrank K K' *
          Module.finrank K' (L ⊔ K' : IntermediateField K Ω) =
        Module.finrank K (L ⊔ K' : IntermediateField K Ω) :=
    Module.finrank_mul_finrank K K' (L ⊔ K' : IntermediateField K Ω)
  have hsup := hlin.finrank_sup
  have hmul :
      Module.finrank K K' *
          Module.finrank K' (L ⊔ K' : IntermediateField K Ω) =
        Module.finrank K K' * Module.finrank K L := by
    calc
      Module.finrank K K' *
          Module.finrank K' (L ⊔ K' : IntermediateField K Ω) =
          Module.finrank K (L ⊔ K' : IntermediateField K Ω) := hformula
      _ = Module.finrank K L * Module.finrank K K' := hsup
      _ = Module.finrank K K' * Module.finrank K L := by rw [mul_comm]
  exact Nat.mul_left_cancel (Module.finrank_pos (R := K) (M := K')) hmul

/-- Common-top form of the degree equality for `L ⊔ K' / L` under linear
disjointness. -/
theorem sup_finrank_over_left_eq_right_of_linearDisjoint
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K']
    (hlin : L.LinearDisjoint K') :
    Module.finrank L (L ⊔ K' : IntermediateField K Ω) =
      Module.finrank K K' := by
  have hformula :
      Module.finrank K L *
          Module.finrank L (L ⊔ K' : IntermediateField K Ω) =
        Module.finrank K (L ⊔ K' : IntermediateField K Ω) :=
    Module.finrank_mul_finrank K L (L ⊔ K' : IntermediateField K Ω)
  have hsup := hlin.finrank_sup
  have hmul :
      Module.finrank K L *
          Module.finrank L (L ⊔ K' : IntermediateField K Ω) =
        Module.finrank K L * Module.finrank K K' := by
    calc
      Module.finrank K L *
          Module.finrank L (L ⊔ K' : IntermediateField K Ω) =
          Module.finrank K (L ⊔ K' : IntermediateField K Ω) := hformula
      _ = Module.finrank K L * Module.finrank K K' := hsup
  exact Nat.mul_left_cancel (Module.finrank_pos (R := K) (M := L)) hmul

/-- Coprime-degree form of the degree equality for `L K' / K'`. -/
theorem compositum_finrank_over_right_eq_left_of_finrank_coprime
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K K']
    (hcop : Nat.Coprime (Module.finrank K L) (Module.finrank K K')) :
    Module.finrank K'
        (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) =
      Module.finrank K L :=
  compositum_finrank_over_right_eq_left_of_linearDisjoint L K'
    (linearDisjoint_of_finrank_coprime L K' hcop)

/-- Coprime-degree form of the degree equality for `L K' / L`. -/
theorem compositum_finrank_over_left_eq_right_of_finrank_coprime
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L]
    (hcop : Nat.Coprime (Module.finrank K L) (Module.finrank K K')) :
    Module.finrank L
        (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) =
      Module.finrank K K' :=
  compositum_finrank_over_left_eq_right_of_linearDisjoint L K'
    (linearDisjoint_of_finrank_coprime L K' hcop)

/-- Common-top coprime-degree form of the degree equality for `L ⊔ K' / K'`. -/
theorem sup_finrank_over_right_eq_left_of_finrank_coprime
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K']
    (hcop : Nat.Coprime (Module.finrank K L) (Module.finrank K K')) :
    Module.finrank K' (L ⊔ K' : IntermediateField K Ω) =
      Module.finrank K L :=
  sup_finrank_over_right_eq_left_of_linearDisjoint L K'
    (linearDisjoint_of_finrank_coprime L K' hcop)

/-- Common-top coprime-degree form of the degree equality for `L ⊔ K' / L`. -/
theorem sup_finrank_over_left_eq_right_of_finrank_coprime
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K']
    (hcop : Nat.Coprime (Module.finrank K L) (Module.finrank K K')) :
    Module.finrank L (L ⊔ K' : IntermediateField K Ω) =
      Module.finrank K K' :=
  sup_finrank_over_left_eq_right_of_linearDisjoint L K'
    (linearDisjoint_of_finrank_coprime L K' hcop)

/-- Field-level source for unramified base change: after arbitrary finite
base change `K'/K`, the common top `L ⊔ K'` is separable over `K'` as soon as
`L/K` is separable.

This uses formal unramifiedness of separable field extensions, stability under
base change, and the surjective product map `K' ⊗_K L -> L ⊔ K'`. -/
theorem isSeparable_sup_over_right_of_left
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K']
    [Algebra.IsSeparable K L] :
    Algebra.IsSeparable K' (L ⊔ K' : IntermediateField K Ω) := by
  have : Algebra.FormallyUnramified K L :=
    Algebra.FormallyUnramified.of_isSeparable K L
  have hsurj : Function.Surjective
      (supFlipProductMapRightAlgHom (K := K) (Ω := Ω) L K') :=
    supFlipProductMapRightAlgHom_surjective (K := K) (Ω := Ω) L K'
  have : Algebra.FormallyUnramified K'
      (L ⊔ K' : IntermediateField K Ω) :=
    Algebra.FormallyUnramified.of_surjective
      (R := K') (A := K' ⊗[K] L)
      (B := (L ⊔ K' : IntermediateField K Ω))
      (supFlipProductMapRightAlgHom (K := K) (Ω := Ω) L K')
      hsurj
  have : Algebra.EssFiniteType K'
      (L ⊔ K' : IntermediateField K Ω) := by
    have : FiniteDimensional K' (L ⊔ K' : IntermediateField K Ω) :=
      finiteDimensional_sup_over_right_of_left (K := K) (Ω := Ω) L K'
    infer_instance
  exact Algebra.FormallyUnramified.isSeparable K'
    (L ⊔ K' : IntermediateField K Ω)

/-- The compositum is separable over the right factor after arbitrary finite
base change, provided the left factor is separable over the base. -/
theorem isSeparable_compositum_over_right
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K']
    [Algebra.IsSeparable K L] :
    Algebra.IsSeparable K'
      (IntermediateField.extendScalars (show K' ≤ L ⊔ K' from le_sup_right)) := by
  change Algebra.IsSeparable K' (L ⊔ K' : IntermediateField K Ω)
  exact isSeparable_sup_over_right_of_left L K'

/-- Symmetric separability statement for the compositum over the left factor. -/
theorem isSeparable_compositum_over_left
    (L K' : IntermediateField K Ω)
    [Algebra.IsSeparable K L] [Algebra.IsSeparable K K'] :
    Algebra.IsSeparable L
      (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) := by
  have : Algebra.IsSeparable K
      (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left)) := by
    change Algebra.IsSeparable K
      ((IntermediateField.extendScalars
        (show L ≤ L ⊔ K' from le_sup_left)).restrictScalars K)
    rw [IntermediateField.extendScalars_restrictScalars]
    infer_instance
  exact Algebra.isSeparable_tower_top_of_isSeparable K L
    (IntermediateField.extendScalars (show L ≤ L ⊔ K' from le_sup_left))

/-- The common top field is separable over the right factor after arbitrary
finite base change, provided the left factor is separable over the base. -/
theorem isSeparable_sup_over_right
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K K']
    [Algebra.IsSeparable K L] :
    Algebra.IsSeparable K' (L ⊔ K' : IntermediateField K Ω) := by
  exact isSeparable_sup_over_right_of_left L K'

/-- The common top field is separable over the left factor when both factors
are separable over the base. -/
theorem isSeparable_sup_over_left
    (L K' : IntermediateField K Ω)
    [Algebra.IsSeparable K L] [Algebra.IsSeparable K K'] :
    Algebra.IsSeparable L (L ⊔ K' : IntermediateField K Ω) := by
  exact Algebra.isSeparable_tower_top_of_isSeparable K L
    (L ⊔ K' : IntermediateField K Ω)

end FieldCompositum
end DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.BaseChange
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# A base-change polynomial model for unramified extensions

Let `L` and `K'` be intermediate fields of a common algebraic ambient field
`Ω`.  Starting from the primitive integral model of a finite unramified
extension `L/K`, this file maps its generator and polynomial to the actual
compositum `L ⊔ K'`.  The resulting data are exactly the inputs of the
primitive-separable integral-model criterion: generation over `K'`, a monic
polynomial vanishing at the mapped generator, and separable reduction.

No finite-dimensionality of `K'/K` is used.
-/

noncomputable section

universe u

namespace AlgebraicNumberTheory
namespace Valuations

open DiscreteValuationField.FieldCompositum

section RestrictedValuationMaps

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

/-- Inclusion of restricted valuation rings along an inclusion of ambient
intermediate fields. -/
def restrictedValuationRingMapOfLE
    (w : LubinTate.Valuations.ExponentialValuation Ω)
    {E F : IntermediateField K Ω} (hEF : E ≤ F) :
    LubinTate.Valuations.exponentialValuationSubring
        (exponentialValuationRestrict w E) →+*
      LubinTate.Valuations.exponentialValuationSubring
        (exponentialValuationRestrict w F) :=
  (IntermediateField.inclusion hEF).toRingHom.restrict _ _ fun x hx ↦ by
    change (0 : WithTop ℝ) ≤ w (x : Ω)
    exact hx

@[simp]
theorem restrictedValuationRingMapOfLE_apply
    (w : LubinTate.Valuations.ExponentialValuation Ω)
    {E F : IntermediateField K Ω} (hEF : E ≤ F)
    (x : LubinTate.Valuations.exponentialValuationSubring
      (exponentialValuationRestrict w E)) :
    ((restrictedValuationRingMapOfLE w hEF x :
      LubinTate.Valuations.exponentialValuationSubring
        (exponentialValuationRestrict w F)) : F) =
      IntermediateField.inclusion hEF (x : E) :=
  rfl

end RestrictedValuationMaps

section BaseChangeModel

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

/-! The private common-top core retains the source generator together with
its canonical image.  Public projections below expose both the original
primitive integral model and the residue-generator endpoint without
duplicating the base-change proof. -/
private theorem primitive_separable_integral_model_on_commonTop_core
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L]
    [Algebra.IsAlgebraic K K']
    (v : LubinTate.Valuations.ExponentialValuation K)
    (w : LubinTate.Valuations.ExponentialValuation Ω)
    (hExt : ∀ a : K, w (algebraMap K Ω a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation)
    (hUnramified : FiniteUnramifiedExtension v
      (exponentialValuationRestrict w L)
      (exponentialValuationRestrict_extends v w hExt L)) :
    let wLeft := exponentialValuationRestrict w L
    let wRight := exponentialValuationRestrict w K'
    let wTop := exponentialValuationRestrict w (L ⊔ K')
    ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
        (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring wRight).valuation ∧
      (∀ a : K',
        wTop (algebraMap K' (L ⊔ K' : IntermediateField K Ω) a) =
          wRight a) ∧
        ∃ aLeft : LubinTate.Valuations.exponentialValuationSubring wLeft,
          ∃ aTop : LubinTate.Valuations.exponentialValuationSubring wTop,
            ∃ FRight : Polynomial (LubinTate.Valuations.exponentialValuationSubring wRight),
              aTop = restrictedValuationRingMapOfLE w
                  (show L ≤ (L ⊔ K' : IntermediateField K Ω) from le_sup_left)
                  aLeft ∧
                Algebra.adjoin K'
                ({(aTop : (L ⊔ K' : IntermediateField K Ω))} :
                  Set (L ⊔ K' : IntermediateField K Ω)) = ⊤ ∧
              FRight.Monic ∧
                (FRight.map
                  ((algebraMap K'
                    (L ⊔ K' : IntermediateField K Ω)).comp
                    (LubinTate.Valuations.exponentialValuationSubring wRight).subtype)).eval
                    (aTop : (L ⊔ K' : IntermediateField K Ω)) = 0 ∧
                  (FRight.map (IsLocalRing.residue
                    (LubinTate.Valuations.exponentialValuationSubring wRight))).Separable := by
  classical
  let wLeft := exponentialValuationRestrict w L
  let wRight := exponentialValuationRestrict w K'
  let wTop := exponentialValuationRestrict w (L ⊔ K')
  let hLeft : ∀ a : K, wLeft (algebraMap K L a) = v a :=
    exponentialValuationRestrict_extends v w hExt L
  let hRight : ∀ a : K, wRight (algebraMap K K' a) = v a :=
    exponentialValuationRestrict_extends v w hExt K'
  let hRightTop : ∀ a : K',
      wTop (algebraMap K' (L ⊔ K' : IntermediateField K Ω) a) =
        wRight a := by
    intro a
    rfl
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let WRight := LubinTate.Valuations.exponentialValuationSubring wRight
  let WTop := LubinTate.Valuations.exponentialValuationSubring wTop
  let iRight := unramifiedValuationRingValuationRingMap v wRight hRight
  let : IsLocalHom iRight :=
    unramifiedValuationRingValuationRingMap_isLocalHom v wRight hRight
  let k := IsLocalRing.ResidueField V
  let kRight := IsLocalRing.ResidueField WRight
  let : Algebra k kRight :=
    (IsLocalRing.ResidueField.map iRight).toAlgebra
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have hhensRight :
      ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
        (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring wRight).valuation :=
    henselianValuation_of_algebraic_extension
      v wRight hRight hhens

  obtain ⟨a, F, haGen, hFfield, _hFresidueMinpoly,
      hFreduction, _haSeparable⟩ :=
    exists_primitive_lift_minpoly_of_finiteUnramifiedExtension
      v wLeft hLeft hhens hUnramified

  let aTop : WTop :=
    restrictedValuationRingMapOfLE w
      (show L ≤ (L ⊔ K' : IntermediateField K Ω) from le_sup_left) a
  let FRight : Polynomial WRight := F.map iRight

  have haGenAlg :
      Algebra.adjoin K ({(a : L)} : Set L) =
        (⊤ : Subalgebra K L) := by
    exact Algebra.adjoin_eq_top_of_intermediateField
      (by intro x hx; exact Algebra.IsAlgebraic.isAlgebraic x) haGen
  have haTopGen :
      Algebra.adjoin K'
          ({(aTop : (L ⊔ K' : IntermediateField K Ω))} :
            Set (L ⊔ K' : IntermediateField K Ω)) = ⊤ := by
    simpa [aTop] using
      (sup_right_adjoin_left_singleton_eq_top_of_adjoin_eq_top
        (K := K) (Ω := Ω) L K' (a : L) haGenAlg)

  have hFRightMonic : FRight.Monic := by
    have hFmapMonic : (F.map V.subtype).Monic := by
      rw [hFfield]
      exact minpoly.monic (Algebra.IsIntegral.isIntegral (a : L))
    have hFMonic : F.Monic :=
      (V.subtype_injective.monic_map_iff (p := F)).2 hFmapMonic
    exact hFMonic.map iRight

  have hFrootLeft :
      (F.map ((algebraMap K L).comp V.subtype)).eval (a : L) = 0 := by
    have hmin : Polynomial.aeval (a : L) (minpoly K (a : L)) = 0 :=
      minpoly.aeval K (a : L)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hmin
    have hpoly :
        F.map ((algebraMap K L).comp V.subtype) =
          (F.map V.subtype).map (algebraMap K L) := by
      rw [Polynomial.map_map]
    rw [hpoly, hFfield]
    exact hmin

  let iLeftTop : L →+* (L ⊔ K' : IntermediateField K Ω) :=
    (IntermediateField.inclusion
      (show L ≤ (L ⊔ K' : IntermediateField K Ω) from le_sup_left)).toRingHom
  have hFrootTopFromLeft :
      ((F.map ((algebraMap K L).comp V.subtype)).map iLeftTop).eval
          (aTop : (L ⊔ K' : IntermediateField K Ω)) = 0 := by
    change ((F.map ((algebraMap K L).comp V.subtype)).map iLeftTop).eval
      (iLeftTop (a : L)) = 0
    rw [Polynomial.eval_map_apply, hFrootLeft, map_zero]
  have hFmapTop :
      FRight.map
          ((algebraMap K' (L ⊔ K' : IntermediateField K Ω)).comp
            WRight.subtype) =
        (F.map ((algebraMap K L).comp V.subtype)).map iLeftTop := by
    apply Polynomial.ext
    intro n
    apply Subtype.ext
    simp [FRight, iRight, iLeftTop]
    rw [unramifiedValuationRingValuationRingMap_apply]
    change (((algebraMap K' (L ⊔ K' : IntermediateField K Ω))
        (algebraMap K K' (F.coeff n : K)) :
          (L ⊔ K' : IntermediateField K Ω)) : Ω) =
      algebraMap K Ω (F.coeff n : K)
    rw [← IsScalarTower.algebraMap_apply K K'
      (L ⊔ K' : IntermediateField K Ω)]
    rfl
  have hFRightRoot :
      (FRight.map
        ((algebraMap K' (L ⊔ K' : IntermediateField K Ω)).comp
          WRight.subtype)).eval
          (aTop : (L ⊔ K' : IntermediateField K Ω)) = 0 := by
    rw [hFmapTop]
    exact hFrootTopFromLeft

  have hFRightReduction :
      (FRight.map (IsLocalRing.residue WRight)).Separable := by
    have hReductionMap :=
      unramifiedValuationRing_polynomial_target_reduction_eq
        v wRight hRight F
    change (F.map iRight).map (IsLocalRing.residue WRight) =
        (F.map (IsLocalRing.residue V)).map (algebraMap k kRight)
      at hReductionMap
    rw [hReductionMap]
    exact hFreduction.map

  exact ⟨hhensRight, hRightTop, a, aTop, FRight, rfl, haTopGen,
    hFRightMonic, hFRightRoot, hFRightReduction⟩

/-- the unramified base-change theorem, concrete base-change model.

The original extension `L/K` is finite, but `K'/K` is only algebraic.  The
ambient valuation is restricted to `L`, `K'`, and `L ⊔ K'`.  The returned
generator and polynomial have the exact four properties required by the
primitive-separable integral-model criterion on the upper branch. -/
theorem exists_primitive_separable_integral_model_on_commonTop
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L]
    [Algebra.IsAlgebraic K K']
    (v : LubinTate.Valuations.ExponentialValuation K)
    (w : LubinTate.Valuations.ExponentialValuation Ω)
    (hExt : ∀ a : K, w (algebraMap K Ω a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation)
    (hUnramified : FiniteUnramifiedExtension v
      (exponentialValuationRestrict w L)
      (exponentialValuationRestrict_extends v w hExt L)) :
    let wRight := exponentialValuationRestrict w K'
    let wTop := exponentialValuationRestrict w (L ⊔ K')
    ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
        (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring wRight).valuation ∧
      (∀ a : K',
        wTop (algebraMap K' (L ⊔ K' : IntermediateField K Ω) a) =
          wRight a) ∧
        ∃ aTop : LubinTate.Valuations.exponentialValuationSubring wTop,
          ∃ FRight : Polynomial (LubinTate.Valuations.exponentialValuationSubring wRight),
            Algebra.adjoin K'
                ({(aTop : (L ⊔ K' : IntermediateField K Ω))} :
                  Set (L ⊔ K' : IntermediateField K Ω)) = ⊤ ∧
              FRight.Monic ∧
                (FRight.map
                  ((algebraMap K'
                    (L ⊔ K' : IntermediateField K Ω)).comp
                    (LubinTate.Valuations.exponentialValuationSubring wRight).subtype)).eval
                    (aTop : (L ⊔ K' : IntermediateField K Ω)) = 0 ∧
                  (FRight.map (IsLocalRing.residue
                    (LubinTate.Valuations.exponentialValuationSubring wRight))).Separable := by
  rcases primitive_separable_integral_model_on_commonTop_core
      L K' v w hExt hhens hUnramified with
    ⟨hhensRight, hRightTop, _aLeft, aTop, FRight, _haTop,
      haGen, hFmonic, hFroot, hFreduction⟩
  exact ⟨hhensRight, hRightTop, aTop, FRight, haGen,
    hFmonic, hFroot, hFreduction⟩

/-- the unramified base-change theorem, residue generator on the actual common top.

The primitive generator may be kept on the original unramified factor: its
canonical image in `L ⊔ K'` has residue generating the whole common-top
residue field over the residue field of `K'`. -/
theorem unramifiedBaseChange_exists_commonTop_residue_generator_from_left
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L]
    [Algebra.IsAlgebraic K K']
    (v : LubinTate.Valuations.ExponentialValuation K)
    (w : LubinTate.Valuations.ExponentialValuation Ω)
    (hExt : ∀ a : K, w (algebraMap K Ω a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation)
    (hUnramified : FiniteUnramifiedExtension v
      (exponentialValuationRestrict w L)
      (exponentialValuationRestrict_extends v w hExt L)) :
    let wLeft := exponentialValuationRestrict w L
    let wRight := exponentialValuationRestrict w K'
    let wTop := exponentialValuationRestrict w (L ⊔ K')
    let hRightTop : ∀ a : K',
        wTop (algebraMap K' (L ⊔ K' : IntermediateField K Ω) a) =
          wRight a := by intro a; rfl
    ∃ aLeft : LubinTate.Valuations.exponentialValuationSubring wLeft,
      ∃ aTop : LubinTate.Valuations.exponentialValuationSubring wTop,
        aTop = restrictedValuationRingMapOfLE w
            (show L ≤ (L ⊔ K' : IntermediateField K Ω) from le_sup_left)
            aLeft ∧
          (let i := unramifiedValuationRingValuationRingMap wRight wTop hRightTop
           letI : IsLocalHom i :=
             unramifiedValuationRingValuationRingMap_isLocalHom
               wRight wTop hRightTop
           letI : Algebra (LubinTate.Valuations.exponentialValuationSubring wRight)
               (LubinTate.Valuations.exponentialValuationSubring wTop) := i.toAlgebra
           letI : Algebra
               (IsLocalRing.ResidueField
                 (LubinTate.Valuations.exponentialValuationSubring wRight))
               (IsLocalRing.ResidueField
                 (LubinTate.Valuations.exponentialValuationSubring wTop)) :=
             (IsLocalRing.ResidueField.map i).toAlgebra
           IntermediateField.adjoin
               (IsLocalRing.ResidueField
                 (LubinTate.Valuations.exponentialValuationSubring wRight))
               ({IsLocalRing.residue
                   (LubinTate.Valuations.exponentialValuationSubring wTop) aTop} :
                 Set (IsLocalRing.ResidueField
                   (LubinTate.Valuations.exponentialValuationSubring wTop))) = ⊤) := by
  let wLeft := exponentialValuationRestrict w L
  let wRight := exponentialValuationRestrict w K'
  let wTop := exponentialValuationRestrict w (L ⊔ K')
  let hRightTop : ∀ a : K',
      wTop (algebraMap K' (L ⊔ K' : IntermediateField K Ω) a) =
        wRight a := by
    intro a
    rfl
  rcases primitive_separable_integral_model_on_commonTop_core
      L K' v w hExt hhens hUnramified with
    ⟨hhensRight, hRightTop', aLeft, aTop, FRight, haTop,
      haGen, hFmonic, hFroot, hFreduction⟩
  have hRightTopEq : hRightTop' = hRightTop := by
    funext a
    rfl
  subst hRightTop'
  refine ⟨aLeft, aTop, haTop, ?_⟩
  let : FiniteDimensional K' (L ⊔ K' : IntermediateField K Ω) :=
    finiteDimensional_sup_over_right_of_left L K'
  exact
    unramifiedBaseChange_residue_adjoin_eq_top_of_primitive_separable_integral_model
      wRight wTop hRightTop hhensRight aTop FRight hFmonic hFroot
        hFreduction haGen

/-- Finite base-change endpoint for unramified extensions.

If `L/K` is finite unramified and `K'/K` is an arbitrary algebraic
intermediate extension in the common ambient field, then the actual
compositum `L ⊔ K'` is finite unramified over `K'` for the restricted ambient
valuation.  In particular, no finite-dimensionality hypothesis on `K'/K`
appears at the theorem boundary. -/
theorem finiteUnramifiedExtension_commonTop_of_baseChange
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L]
    [Algebra.IsAlgebraic K K']
    (v : LubinTate.Valuations.ExponentialValuation K)
    (w : LubinTate.Valuations.ExponentialValuation Ω)
    (hExt : ∀ a : K, w (algebraMap K Ω a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation)
    (hUnramified : FiniteUnramifiedExtension v
      (exponentialValuationRestrict w L)
      (exponentialValuationRestrict_extends v w hExt L)) :
    let wRight := exponentialValuationRestrict w K'
    let wTop := exponentialValuationRestrict w (L ⊔ K')
    let hRightTop : ∀ a : K',
        wTop (algebraMap K' (L ⊔ K' : IntermediateField K Ω) a) =
          wRight a := by intro a; rfl
    letI : FiniteDimensional K' (L ⊔ K' : IntermediateField K Ω) :=
      finiteDimensional_sup_over_right_of_left L K'
    FiniteUnramifiedExtension wRight wTop hRightTop := by
  let wRight := exponentialValuationRestrict w K'
  let wTop := exponentialValuationRestrict w (L ⊔ K')
  let hRightTop : ∀ a : K',
      wTop (algebraMap K' (L ⊔ K' : IntermediateField K Ω) a) =
        wRight a := by
    intro a
    rfl
  let : FiniteDimensional K' (L ⊔ K' : IntermediateField K Ω) :=
    finiteDimensional_sup_over_right_of_left L K'
  rcases exists_primitive_separable_integral_model_on_commonTop
      L K' v w hExt hhens hUnramified with
    ⟨hhensRight, hRightTop', aTop, FRight, haGen,
      hFmonic, hFroot, hFreduction⟩
  have hRightTopEq : hRightTop' = hRightTop := by
    funext a
    rfl
  subst hRightTop'
  exact finiteUnramifiedExtension_of_primitive_separable_integral_model
    wRight wTop hRightTop hhensRight aTop FRight hFmonic hFroot
      hFreduction haGen

end BaseChangeModel

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.Composition
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite composita of unramified extensions

The finite case of stability under finite composita says that the composite of two finite
unramified extensions is again unramified.  The proof first applies
the unramified base-change theorem to one extension along the other and then uses transitivity
of residue separability and multiplicativity of the field and residue
degrees.
-/

noncomputable section

universe u

namespace AlgebraicNumberTheory
namespace Valuations

open DiscreteValuationField.FieldCompositum

section Tower

variable {K M L : Type u}
variable [Field K] [Field M] [Field L]
variable [Algebra K M] [Algebra M L] [Algebra K L]
variable [IsScalarTower K M L]

/-- The finite tower step used in the proof of stability under finite composita.

This is the literal the finite unramified-extension definition argument: separability of the residue
extensions is transitive, while both field degrees and residue degrees are
multiplicative in a tower. -/
theorem finiteUnramifiedExtension_trans
    [FiniteDimensional K M]
    [FiniteDimensional M L]
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K)
    (w : LubinTate.Valuations.ExponentialValuation M)
    (u : LubinTate.Valuations.ExponentialValuation L)
    (hKM : ∀ a : K, w (algebraMap K M a) = v a)
    (hML : ∀ a : M, u (algebraMap M L a) = w a)
    (hKL : ∀ a : K, u (algebraMap K L a) = v a)
    (hM : FiniteUnramifiedExtension v w hKM)
    (hL : FiniteUnramifiedExtension w u hML) :
    FiniteUnramifiedExtension v u hKL := by
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let U := LubinTate.Valuations.exponentialValuationSubring u
  let iVM := unramifiedValuationRingValuationRingMap v w hKM
  let iWU := unramifiedValuationRingValuationRingMap w u hML
  let iVU := unramifiedValuationRingValuationRingMap v u hKL
  let : IsLocalHom iVM :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hKM
  let : IsLocalHom iWU :=
    unramifiedValuationRingValuationRingMap_isLocalHom w u hML
  let : IsLocalHom iVU :=
    unramifiedValuationRingValuationRingMap_isLocalHom v u hKL
  let : Algebra V W := iVM.toAlgebra
  let : Algebra W U := iWU.toAlgebra
  let : Algebra V U := iVU.toAlgebra
  let k := IsLocalRing.ResidueField V
  let m := IsLocalRing.ResidueField W
  let ell := IsLocalRing.ResidueField U
  let f := IsLocalRing.ResidueField.map iVM
  let g := IsLocalRing.ResidueField.map iWU
  let d := IsLocalRing.ResidueField.map iVU
  let : Algebra k m := f.toAlgebra
  let : Algebra m ell := g.toAlgebra
  let : Algebra k ell := d.toAlgebra
  have hi : iVU = iWU.comp iVM := by
    ext x
    change algebraMap K L (x : K) =
      algebraMap M L (algebraMap K M (x : K))
    exact IsScalarTower.algebraMap_apply K M L (x : K)
  have hd : d = g.comp f := by
    dsimp only [d, g, f]
    simpa only [hi] using
      (IsLocalRing.ResidueField.map_comp iVM iWU)
  let residueTower : IsScalarTower k m ell :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change d x = g (f x)
      rw [hd]
      rfl
  let : IsScalarTower k m ell := residueTower
  let kmResidueModule : Module k m := inferInstance
  let mellResidueModule : Module m ell := inferInstance
  let kellResidueModule : Module k ell := inferInstance
  let kmAlgebraModule : Module k m :=
    (inferInstance : Algebra k m).toModule
  let mellAlgebraModule : Module m ell :=
    (inferInstance : Algebra m ell).toModule
  let kellAlgebraModule : Module k ell :=
    (inferInstance : Algebra k ell).toModule
  have hkmModule : kmResidueModule = kmAlgebraModule := by
    apply Module.ext
    funext r x
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    rfl
  have hmellModule : mellResidueModule = mellAlgebraModule := by
    apply Module.ext
    funext r x
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    rfl
  have hkellModule : kellResidueModule = kellAlgebraModule := by
    apply Module.ext
    funext r x
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    rfl
  have hMsep : Algebra.IsSeparable k m := by
    exact hM.1
  have hLsep : Algebra.IsSeparable m ell := by
    exact hL.1
  have hsep : Algebra.IsSeparable k ell :=
    Algebra.IsSeparable.trans k m ell
  have hMdegreeResidue :
      Module.finrank K M =
        @Module.finrank k m _ _ kmResidueModule := by
    exact hM.2
  have hLdegreeResidue :
      Module.finrank M L =
        @Module.finrank m ell _ _ mellResidueModule := by
    exact hL.2
  have hMdegreeAlgebra :
      Module.finrank K M =
        @Module.finrank k m _ _ kmAlgebraModule := by
    calc
      Module.finrank K M =
          @Module.finrank k m _ _ kmResidueModule :=
        hMdegreeResidue
      _ = @Module.finrank k m _ _ kmAlgebraModule := by
        rw [hkmModule]
  have hLdegreeAlgebra :
      Module.finrank M L =
        @Module.finrank m ell _ _ mellAlgebraModule := by
    calc
      Module.finrank M L =
          @Module.finrank m ell _ _ mellResidueModule :=
        hLdegreeResidue
      _ = @Module.finrank m ell _ _ mellAlgebraModule := by
        rw [hmellModule]
  have hdegreeResidue :
      Module.finrank K L =
        @Module.finrank k ell _ _ kellResidueModule := by
    calc
      Module.finrank K L =
          Module.finrank K M * Module.finrank M L :=
        (Module.finrank_mul_finrank K M L).symm
      _ = @Module.finrank k m _ _ kmAlgebraModule *
          @Module.finrank m ell _ _ mellAlgebraModule := by
        rw [hMdegreeAlgebra, hLdegreeAlgebra]
      _ = @Module.finrank k ell _ _ kellAlgebraModule :=
        @Module.finrank_mul_finrank k m ell _ _ _
          kmAlgebraModule mellAlgebraModule kellAlgebraModule
          residueTower _ _ _ _
      _ = @Module.finrank k ell _ _ kellResidueModule := by
        rw [hkellModule]
  refine ⟨hsep, ?_⟩
  change Module.finrank K L =
    @Module.finrank k ell _ _ kellResidueModule
  exact hdegreeResidue

end Tower

section FiniteCompositum

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

/-- Finite common-ambient form of stability under composita.

If `L/K` and `K'/K` are finite unramified extensions inside the same
algebraic ambient field, then their actual compositum `L ⊔ K'` is finite
unramified over `K`.  No separate degree or separability hypothesis is used.
-/
theorem finiteUnramifiedExtension_sup
    (L K' : IntermediateField K Ω)
    [FiniteDimensional K L]
    [FiniteDimensional K K']
    (v : LubinTate.Valuations.ExponentialValuation K)
    (w : LubinTate.Valuations.ExponentialValuation Ω)
    (hExt : ∀ a : K, w (algebraMap K Ω a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation)
    (hL : FiniteUnramifiedExtension v
      (exponentialValuationRestrict w L)
      (exponentialValuationRestrict_extends v w hExt L))
    (hK' : FiniteUnramifiedExtension v
      (exponentialValuationRestrict w K')
      (exponentialValuationRestrict_extends v w hExt K')) :
    let wTop := exponentialValuationRestrict w (L ⊔ K')
    let hBaseTop : ∀ a : K,
        wTop (algebraMap K (L ⊔ K' : IntermediateField K Ω) a) =
          v a := exponentialValuationRestrict_extends v w hExt (L ⊔ K')
    letI : FiniteDimensional K (L ⊔ K' : IntermediateField K Ω) :=
      IntermediateField.finiteDimensional_sup L K'
    FiniteUnramifiedExtension v wTop hBaseTop := by
  let wRight := exponentialValuationRestrict w K'
  let wTop := exponentialValuationRestrict w (L ⊔ K')
  let hBaseRight : ∀ a : K,
      wRight (algebraMap K K' a) = v a :=
    exponentialValuationRestrict_extends v w hExt K'
  let hRightTop : ∀ a : K',
      wTop (algebraMap K' (L ⊔ K' : IntermediateField K Ω) a) =
        wRight a := by
    intro a
    rfl
  let hBaseTop : ∀ a : K,
      wTop (algebraMap K (L ⊔ K' : IntermediateField K Ω) a) =
        v a := exponentialValuationRestrict_extends v w hExt (L ⊔ K')
  let : Algebra.IsAlgebraic K K' := Algebra.IsAlgebraic.of_finite K K'
  let : FiniteDimensional K' (L ⊔ K' : IntermediateField K Ω) :=
    finiteDimensional_sup_over_right_of_left L K'
  let : FiniteDimensional K (L ⊔ K' : IntermediateField K Ω) :=
    IntermediateField.finiteDimensional_sup L K'
  have hTopRight : FiniteUnramifiedExtension wRight wTop hRightTop := by
    exact finiteUnramifiedExtension_commonTop_of_baseChange
      L K' v w hExt hhens hL
  exact finiteUnramifiedExtension_trans
    v wRight wTop hBaseRight hRightTop hBaseTop hK' hTopRight

end FiniteCompositum

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.FiniteSupport
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite support in the maximal unramified field

The maximal unramified subextension is defined as a compositum.  Compactness
of a simple intermediate field and stability under finite composita imply that every one of its
elements already belongs to a single finite unramified subextension.  This is
the finite-support fact used in the maximal-residue theorem.
-/

noncomputable section

universe u

namespace AlgebraicNumberTheory
namespace Valuations

section FiniteSupport

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- The base field, viewed as the bottom intermediate field, is finite
unramified.  This supplies the empty finite-compositum case. -/
theorem finiteUnramifiedSubextension_bot
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    FiniteUnramifiedSubextension v w hExt ⊥ := by
  let w0 := exponentialValuationRestrict w (⊥ : IntermediateField K L)
  let h0 := exponentialValuationRestrict_extends v w hExt
    (⊥ : IntermediateField K L)
  let a : LubinTate.Valuations.exponentialValuationSubring w0 := 0
  let F : Polynomial (LubinTate.Valuations.exponentialValuationSubring v) := Polynomial.X
  have hFmonic : F.Monic := Polynomial.monic_X
  have hFroot :
      (F.map ((algebraMap K (⊥ : IntermediateField K L)).comp
        (LubinTate.Valuations.exponentialValuationSubring v).subtype)).eval
          (a : (⊥ : IntermediateField K L)) = 0 := by
    simp [F, a]
  have hFreduction :
      (F.map (IsLocalRing.residue
        (LubinTate.Valuations.exponentialValuationSubring v))).Separable := by
    simpa [F] using
      (Polynomial.separable_X : (Polynomial.X : Polynomial
        (IsLocalRing.ResidueField
          (LubinTate.Valuations.exponentialValuationSubring v))).Separable)
  have haGen :
      Algebra.adjoin K ({(a : (⊥ : IntermediateField K L))} :
        Set (⊥ : IntermediateField K L)) = ⊤ := by
    apply top_unique
    intro x _hx
    obtain ⟨b, rfl⟩ := (IntermediateField.botEquiv K L).symm.surjective x
    exact algebraMap_mem _ b
  refine ⟨inferInstance, ?_⟩
  exact finiteUnramifiedExtension_of_primitive_separable_integral_model
    v w0 h0 hhens a F hFmonic hFroot hFreduction haGen

/-- A finite supremum of finite unramified intermediate fields is finite
unramified. -/
theorem finiteUnramifiedSubextension_finset_iSup
    {ι : Type*}
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation)
    (s : Finset ι) (F : ι → IntermediateField K L)
    (hs : ∀ i ∈ s, FiniteUnramifiedSubextension v w hExt (F i)) :
    FiniteUnramifiedSubextension v w hExt
      (⨆ i : ι, ⨆ (_h : i ∈ s), F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using finiteUnramifiedSubextension_bot v w hExt hhens
  | @insert i s his ih =>
      let E := F i
      have hE := hs i (by simp)
      have hs' : ∀ j ∈ s,
          FiniteUnramifiedSubextension v w hExt (F j) := by
        intro j hjs
        exact hs j (by simp [hjs])
      have hS := ih hs'
      rcases hE with ⟨hfinE, hEunramified⟩
      rcases hS with ⟨hfinS, hSunramified⟩
      let : FiniteDimensional K E := hfinE
      let Ssup : IntermediateField K L :=
        ⨆ j : ι, ⨆ (_h : j ∈ s), F j
      let : FiniteDimensional K Ssup := hfinS
      let hfinTop : FiniteDimensional K
          (E ⊔ Ssup : IntermediateField K L) :=
        IntermediateField.finiteDimensional_sup E Ssup
      have hTop : FiniteUnramifiedSubextension v w hExt
          (E ⊔ Ssup : IntermediateField K L) := by
        refine ⟨hfinTop, ?_⟩
        exact finiteUnramifiedExtension_sup E Ssup
          v w hExt hhens hEunramified hSunramified
      have hsup :
          (⨆ j : ι, ⨆ (_h : j ∈ insert i s), F j) =
            E ⊔ Ssup := by
        apply le_antisymm
        · apply iSup_le
          intro j
          apply iSup_le
          intro hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact le_sup_left
          · exact le_sup_of_le_right
              (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
        · apply sup_le
          · exact le_iSup_of_le i
              (le_iSup_of_le (Finset.mem_insert_self i s) le_rfl)
          · dsimp [Ssup]
            apply iSup_le
            intro j
            apply iSup_le
            intro hj
            exact le_iSup_of_le j
              (le_iSup_of_le (Finset.mem_insert_of_mem hj) le_rfl)
      rw [hsup]
      exact hTop

/-- Every element of the maximal unramified subextension belongs to one
finite unramified intermediate field. -/
theorem exists_finiteUnramifiedSubextension_of_mem_maximal
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation)
    {x : L}
    (hx : x ∈ maximalUnramifiedSubextension v w hExt) :
    ∃ E : IntermediateField K L,
      x ∈ E ∧ FiniteUnramifiedSubextension v w hExt E := by
  classical
  let S := finiteUnramifiedSubextensions v w hExt
  have hxSup : x ∈ ⨆ E : S, (E : IntermediateField K L) := by
    simpa [maximalUnramifiedSubextension, S, sSup_eq_iSup'] using hx
  obtain ⟨s, hxs⟩ := IntermediateField.exists_finset_of_mem_iSup hxSup
  let E : IntermediateField K L :=
    ⨆ U : S, ⨆ (_h : U ∈ s), (U : IntermediateField K L)
  have hEunramified : FiniteUnramifiedSubextension v w hExt E := by
    apply finiteUnramifiedSubextension_finset_iSup
      v w hExt hhens s (fun U : S ↦ (U : IntermediateField K L))
    intro U hUs
    exact U.property
  exact ⟨E, hxs, hEunramified⟩

end FiniteSupport

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.MaximalResidue
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The maximal unramified subextension from residue-field data

Finite support in the compositum reduces the value-group equality and the
forward residue-field inclusion to the corresponding finite statements.
-/

noncomputable section

universe u

namespace AlgebraicNumberTheory
namespace Valuations

section MaximalUnramifiedSubextensionInvariants

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- the maximal-residue theorem, exact value-group equality for the maximal unramified
subextension. -/
theorem maximalUnramifiedSubextension_valueSubgroup_eq
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    exponentialValueSubgroup
        (exponentialValuationRestrict w
          (maximalUnramifiedSubextension v w hExt)) =
      exponentialValueSubgroup v := by
  classical
  let T := maximalUnramifiedSubextension v w hExt
  let wT := exponentialValuationRestrict w T
  ext r
  constructor
  · rintro ⟨x, hx0, hxval⟩
    obtain ⟨E, hxE, hEunramified⟩ :=
      exists_finiteUnramifiedSubextension_of_mem_maximal
        v w hExt hhens x.property
    let y : E := ⟨((x : T) : L), hxE⟩
    have hy0 : y ≠ 0 := by
      intro hy
      apply hx0
      apply Subtype.ext
      have hyL := congrArg (fun z : E ↦ (z : L)) hy
      simpa [y] using hyL
    have hyr : r ∈ exponentialValueSubgroup
        (exponentialValuationRestrict w E) := by
      refine ⟨y, hy0, ?_⟩
      exact hxval
    rw [finiteUnramifiedSubextension_valueSubgroup_eq
      v w hExt hEunramified] at hyr
    exact hyr
  · rintro ⟨a, ha0, haval⟩
    let x : T := algebraMap K T a
    have hx0 : x ≠ 0 := (map_ne_zero (algebraMap K T)).2 ha0
    refine ⟨x, hx0, ?_⟩
    change w (algebraMap K L a) = (r : WithTop ℝ)
    rw [hExt]
    exact haval

/-- the maximal-residue theorem, the residue field of `T` embeds into the separable
closure of the base residue field in the ambient residue field. -/
theorem maximalUnramifiedSubextension_residue_fieldRange_le_separableClosure
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    let T := maximalUnramifiedSubextension v w hExt
    let wT := exponentialValuationRestrict w T
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let VT := LubinTate.Valuations.exponentialValuationSubring wT
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v wT
      (exponentialValuationRestrict_extends v w hExt T)
    let b := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v wT
        (exponentialValuationRestrict_extends v w hExt T)
    letI : IsLocalHom b :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    let k := IsLocalRing.ResidueField V
    let kT := IsLocalRing.ResidueField VT
    let ell := IsLocalRing.ResidueField W
    letI : Algebra k kT := (IsLocalRing.ResidueField.map i).toAlgebra
    letI : Algebra k ell := (IsLocalRing.ResidueField.map b).toAlgebra
    (restrictedResidueAlgHomToAmbient v w hExt T).fieldRange ≤
      separableClosure k ell := by
  classical
  simp only
  intro y hy
  rcases hy with ⟨yT, rfl⟩
  let T := maximalUnramifiedSubextension v w hExt
  let wT := exponentialValuationRestrict w T
  let VT := LubinTate.Valuations.exponentialValuationSubring wT
  obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective yT
  obtain ⟨E, htE, hEunramified⟩ :=
    exists_finiteUnramifiedSubextension_of_mem_maximal
      v w hExt hhens (show ((t : T) : L) ∈ T from (t : T).property)
  let wE := exponentialValuationRestrict w E
  let VE := LubinTate.Valuations.exponentialValuationSubring wE
  let z : VE :=
    ⟨⟨((t : T) : L), htE⟩, by
      change (0 : WithTop ℝ) ≤ w ((t : T) : L)
      exact t.property⟩
  have hz :=
    finiteUnramifiedSubextension_residue_image_mem_separableClosure
      v w hExt hEunramified (IsLocalRing.residue VE z)
  exact hz

end MaximalUnramifiedSubextensionInvariants

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.ResidueLifting
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Lifting separable residue elements to unramified extensions

The reverse residue-field inclusion in the maximal-residue theorem is the Hensel step
from the residue-lifting argument: lift the minimal polynomial of a separable ambient residue
element, then lift its simple linear factor over the ambient valuation ring.
-/

noncomputable section

universe u

namespace AlgebraicNumberTheory
namespace Valuations

section SeparableResidueLift

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable [Algebra.IsAlgebraic K L]

/-- A separable ambient residue element is the residue of an actual root of
a monic lift of its base minimal polynomial. -/
theorem exists_integral_root_lifting_separable_residue_element
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    let k := IsLocalRing.ResidueField V
    let ell := IsLocalRing.ResidueField W
    letI : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
    ∀ alpha : ell, IsSeparable k alpha →
    ∃ F : Polynomial V,
      ∃ beta : W,
        F.Monic ∧
          F.map (IsLocalRing.residue V) = minpoly k alpha ∧
          (F.map ((algebraMap K L).comp
            V.subtype)).eval (beta : L) = 0 ∧
          IsLocalRing.residue W beta = alpha := by
  classical
  simp only
  intro alpha halpha
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let k := IsLocalRing.ResidueField V
  let ell := IsLocalRing.ResidueField W
  let : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
  let fbar : Polynomial k := minpoly k alpha
  have hfbarMonic : fbar.Monic := minpoly.monic halpha.isIntegral
  have hfbarSep : fbar.Separable := halpha
  have hlifts : fbar ∈ Polynomial.lifts (IsLocalRing.residue V) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact IsLocalRing.residue_surjective (fbar.coeff n)
  obtain ⟨F, hFmap, _hFdegree, hFmonic⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlifts hfbarMonic
  let FW : Polynomial W := F.map i
  let pbar : Polynomial ell := fbar.map (algebraMap k ell)
  have hFWmonic : FW.Monic := hFmonic.map i
  have hFWmap : FW.map (IsLocalRing.residue W) = pbar := by
    have hred := unramifiedValuationRing_polynomial_target_reduction_eq
      v w hExt F
    change (F.map i).map (IsLocalRing.residue W) =
      (F.map (IsLocalRing.residue V)).map (algebraMap k ell) at hred
    rw [hred, hFmap]
  have hpbarMonic : pbar.Monic := hfbarMonic.map (algebraMap k ell)
  have hpbarSep : pbar.Separable := hfbarSep.map
  have hpbarRoot : pbar.eval alpha = 0 := by
    have hroot := minpoly.aeval k alpha
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hroot
    exact hroot
  have hpbarDerivative : pbar.derivative.eval alpha ≠ 0 := by
    exact hpbarSep.eval₂_derivative_ne_zero (RingHom.id ell) (by
      simpa using hpbarRoot)
  let gbar : Polynomial ell := Polynomial.X - Polynomial.C alpha
  let hbar : Polynomial ell := pbar /ₘ gbar
  have hgbarMonic : gbar.Monic := Polynomial.monic_X_sub_C alpha
  have hfactor : pbar = gbar * hbar := by
    have hdivision :=
      Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic pbar alpha
    have hmod : pbar %ₘ (Polynomial.X - Polynomial.C alpha) = 0 := by
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hpbarRoot,
        Polynomial.C_0]
    rw [hmod, sub_zero] at hdivision
    simpa [gbar, hbar] using hdivision.symm
  have hhbarMonic : hbar.Monic := by
    exact hgbarMonic.of_mul_monic_left (hfactor ▸ hpbarMonic)
  have hcoprime : IsCoprime gbar hbar := by
    exact Polynomial.isCoprime_of_is_root_of_eval_derivative_ne_zero
      pbar alpha hpbarDerivative

  have hHenselianW : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring w).valuation :=
    henselianValuation_of_algebraic_extension v w hExt hhens
  let Wv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring w
  have hfactorization : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty Wv := by
    change ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      Wv.valuation.valuationSubring at hHenselianW
    rw [ValuationSubring.valuationSubring_valuation] at hHenselianW
    exact hHenselianW
  have hlift : DiscreteValuationField.MonicResidualCoprimeFactorLifting Wv :=
    DiscreteValuationField.monicResidualCoprimeFactorLifting_of_henselFactorization
      hfactorization
  have hFWfactor : FW.map (IsLocalRing.residue W) = gbar * hbar :=
    hFWmap.trans hfactor
  rcases hlift hFWmonic hgbarMonic hhbarMonic hFWfactor hcoprime with
    ⟨G, H, hGmonic, _hHmonic, hGH, hGmap, _hHmap⟩
  have hGdegree : G.natDegree = 1 := by
    calc
      G.natDegree = (G.map (IsLocalRing.residue W)).natDegree :=
        (hGmonic.natDegree_map (IsLocalRing.residue W)).symm
      _ = gbar.natDegree := congrArg Polynomial.natDegree hGmap
      _ = 1 := Polynomial.natDegree_X_sub_C alpha
  let betaV : Wv := -G.coeff 0
  let beta : W := ⟨betaV.1, betaV.2⟩
  have hGform : G = Polynomial.X - Polynomial.C betaV := by
    simpa [betaV, sub_eq_add_neg] using hGmonic.eq_X_add_C hGdegree
  have hbetaResidue : IsLocalRing.residue W beta = alpha := by
    have hcoeff := congrArg (fun P ↦ P.coeff 0) hGmap
    rw [Polynomial.coeff_map] at hcoeff
    have hC : (Polynomial.C alpha : Polynomial ell).coeff 0 = alpha :=
      Polynomial.coeff_C_zero
    have hg0 : gbar.coeff 0 = -alpha := by
      rw [show gbar = Polynomial.X - Polynomial.C alpha from rfl,
        Polynomial.coeff_sub, Polynomial.coeff_X_zero, hC, zero_sub]
    have hcoeffNeg := hcoeff.trans hg0
    let coeffW : W := ⟨G.coeff 0, (G.coeff 0).property⟩
    have hresCoeff :
        IsLocalRing.residue W coeffW =
          IsLocalRing.residue Wv (G.coeff 0) := by
      rfl
    have hcoeffWNeg :
        IsLocalRing.residue W coeffW = -alpha :=
      hresCoeff.trans hcoeffNeg
    calc
      IsLocalRing.residue W beta =
          -(IsLocalRing.residue W coeffW) := by rfl
      _ = -(-alpha) := congrArg Neg.neg hcoeffWNeg
      _ = alpha := neg_neg alpha
  have hbetaRootV : (G * H).IsRoot betaV := by
    apply Polynomial.dvd_iff_isRoot.mp
    refine ⟨H, ?_⟩
    rw [hGform]
  have hbetaRootL :
      (F.map ((algebraMap K L).comp V.subtype)).eval (beta : L) = 0 := by
    change (F.map ((algebraMap K L).comp V.subtype)).eval (betaV : L) = 0
    have hpoly :
        F.map ((algebraMap K L).comp V.subtype) =
          (G * H).map Wv.subtype := by
      apply Polynomial.ext
      intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      calc
        (algebraMap K L) ↑(F.coeff n) =
            Wv.subtype (show Wv from FW.coeff n) := by
          rw [show FW.coeff n = i (F.coeff n) by
            simp [FW]]
          exact (unramifiedValuationRingValuationRingMap_apply
            v w hExt (F.coeff n)).symm
        _ = Wv.subtype ((G * H).coeff n) := by
          exact congrArg Wv.subtype
            (congrArg (fun P : Polynomial Wv => P.coeff n) hGH)
    rw [hpoly]
    calc
      _ = Wv.subtype ((G * H).eval betaV) :=
        Polynomial.eval_map_apply Wv.subtype betaV
      _ = Wv.subtype 0 := congrArg Wv.subtype hbetaRootV
      _ = 0 := map_zero Wv.subtype
  exact ⟨F, beta, hFmonic, hFmap, hbetaRootL, hbetaResidue⟩

/-- The lifted root generates a concrete finite unramified subextension whose
residue image is the prescribed separable ambient residue element. -/
theorem exists_finiteUnramifiedSubextension_residue_image_eq
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    let k := IsLocalRing.ResidueField V
    let ell := IsLocalRing.ResidueField W
    letI : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
    ∀ alpha : ell, IsSeparable k alpha →
      ∃ E : IntermediateField K L,
        ∃ z : IsLocalRing.ResidueField
          (LubinTate.Valuations.exponentialValuationSubring
            (exponentialValuationRestrict w E)),
          FiniteUnramifiedSubextension v w hExt E ∧
            restrictedResidueAlgHomToAmbient v w hExt E z = alpha := by
  classical
  simp only
  intro alpha halpha
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let k := IsLocalRing.ResidueField V
  let ell := IsLocalRing.ResidueField W
  let : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
  obtain ⟨F, beta, hFmonic, hFmap, hFroot, hbetaResidue⟩ :=
    exists_integral_root_lifting_separable_residue_element
      v w hExt hhens alpha halpha

  let pK : Polynomial K := F.map V.subtype
  have hpKmonic : pK.Monic := hFmonic.map V.subtype
  have hpKroot : Polynomial.aeval (beta : L) pK = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hpoly : pK.map (algebraMap K L) =
        F.map ((algebraMap K L).comp V.subtype) := by
      rw [Polynomial.map_map]
    rw [hpoly]
    exact hFroot
  have hbetaIntegral : IsIntegral K (beta : L) :=
    ⟨pK, hpKmonic, hpKroot⟩
  let E : IntermediateField K L :=
    IntermediateField.adjoin K ({(beta : L)} : Set L)
  let hfinE : FiniteDimensional K E := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    have hx' : x = (beta : L) := by simpa using hx
    subst x
    exact hbetaIntegral
  let : FiniteDimensional K E := hfinE
  let wE := exponentialValuationRestrict w E
  let hKE := exponentialValuationRestrict_extends v w hExt E
  let betaE : LubinTate.Valuations.exponentialValuationSubring wE :=
    ⟨⟨(beta : L), IntermediateField.subset_adjoin K
      ({(beta : L)} : Set L) (Set.mem_singleton (beta : L))⟩,
      beta.property⟩
  have hFrootE :
      (F.map ((algebraMap K E).comp V.subtype)).eval (betaE : E) = 0 := by
    apply E.val.injective
    rw [← Polynomial.eval_map_apply]
    have hpoly :
        (F.map ((algebraMap K E).comp V.subtype)).map E.val.toRingHom =
          F.map ((algebraMap K L).comp V.subtype) := by
      rw [Polynomial.map_map]
      apply Polynomial.ext
      intro n
      rfl
    rw [hpoly]
    simp only [map_zero]
    exact hFroot
  have hFreduction :
      (F.map (IsLocalRing.residue V)).Separable := by
    rw [hFmap]
    exact halpha
  have hGenIF :
      IntermediateField.adjoin K ({(betaE : E)} : Set E) = ⊤ := by
    have hmapTop : IntermediateField.map E.val ⊤ = E := by
      ext x
      constructor
      · rintro ⟨y, _hy, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x, hx⟩, by trivial, rfl⟩
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    change IntermediateField.adjoin K ({(beta : L)} : Set L) =
      IntermediateField.map E.val ⊤
    change E = IntermediateField.map E.val ⊤
    exact hmapTop.symm
  have hGen : Algebra.adjoin K ({(betaE : E)} : Set E) = ⊤ := by
    apply Algebra.adjoin_eq_top_of_intermediateField
      (fun x _hx ↦ Algebra.IsAlgebraic.isAlgebraic x)
    exact hGenIF
  have hEfinite : FiniteUnramifiedExtension v wE hKE :=
    finiteUnramifiedExtension_of_primitive_separable_integral_model
      v wE hKE hhens betaE F hFmonic hFrootE hFreduction hGen
  let VE := LubinTate.Valuations.exponentialValuationSubring wE
  let z := IsLocalRing.residue VE betaE
  refine ⟨E, z, ⟨hfinE, hEfinite⟩, ?_⟩
  change IsLocalRing.residue W beta = alpha
  exact hbetaResidue

/-- the maximal-residue theorem, reverse residue-field inclusion: every ambient residue
element separable over the base occurs already in the residue field of the
maximal unramified subextension. -/
theorem separableClosure_le_maximalUnramifiedSubextension_residue_fieldRange
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    let T := maximalUnramifiedSubextension v w hExt
    let wT := exponentialValuationRestrict w T
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let VT := LubinTate.Valuations.exponentialValuationSubring wT
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v wT
      (exponentialValuationRestrict_extends v w hExt T)
    let b := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v wT
        (exponentialValuationRestrict_extends v w hExt T)
    letI : IsLocalHom b :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    let k := IsLocalRing.ResidueField V
    let kT := IsLocalRing.ResidueField VT
    let ell := IsLocalRing.ResidueField W
    letI : Algebra k kT := (IsLocalRing.ResidueField.map i).toAlgebra
    letI : Algebra k ell := (IsLocalRing.ResidueField.map b).toAlgebra
    separableClosure k ell ≤
      (restrictedResidueAlgHomToAmbient v w hExt T).fieldRange := by
  classical
  simp only
  intro alpha halpha
  let T := maximalUnramifiedSubextension v w hExt
  let wT := exponentialValuationRestrict w T
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let VT := LubinTate.Valuations.exponentialValuationSubring wT
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let b := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom b :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let k := IsLocalRing.ResidueField V
  let ell := IsLocalRing.ResidueField W
  let : Algebra k ell := (IsLocalRing.ResidueField.map b).toAlgebra
  have hsep : IsSeparable k alpha :=
    mem_separableClosure_iff.mp halpha
  obtain ⟨E, z, hEunramified, hz⟩ :=
    exists_finiteUnramifiedSubextension_residue_image_eq
      v w hExt hhens alpha hsep
  have hET : E ≤ T :=
    finiteUnramifiedSubextension_le_maximal v w hExt hEunramified
  let wE := exponentialValuationRestrict w E
  let VE := LubinTate.Valuations.exponentialValuationSubring wE
  obtain ⟨e, rfl⟩ := IsLocalRing.residue_surjective z
  let eT : VT := restrictedValuationRingMapOfLE w hET e
  let zT := IsLocalRing.residue VT eT
  refine ⟨zT, ?_⟩
  calc
    restrictedResidueAlgHomToAmbient v w hExt T zT =
        restrictedResidueAlgHomToAmbient v w hExt E
          (IsLocalRing.residue VE e) := by rfl
    _ = alpha := hz

/-- Exact residue-field identity for the lifted unramified extension. -/
theorem maximalUnramifiedSubextension_residue_fieldRange_eq_separableClosure
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    let T := maximalUnramifiedSubextension v w hExt
    let wT := exponentialValuationRestrict w T
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let VT := LubinTate.Valuations.exponentialValuationSubring wT
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v wT
      (exponentialValuationRestrict_extends v w hExt T)
    let b := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v wT
        (exponentialValuationRestrict_extends v w hExt T)
    letI : IsLocalHom b :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    let k := IsLocalRing.ResidueField V
    let kT := IsLocalRing.ResidueField VT
    let ell := IsLocalRing.ResidueField W
    letI : Algebra k kT := (IsLocalRing.ResidueField.map i).toAlgebra
    letI : Algebra k ell := (IsLocalRing.ResidueField.map b).toAlgebra
    (restrictedResidueAlgHomToAmbient v w hExt T).fieldRange =
      separableClosure k ell := by
  apply le_antisymm
  · exact
      maximalUnramifiedSubextension_residue_fieldRange_le_separableClosure
        v w hExt hhens
  · exact
      separableClosure_le_maximalUnramifiedSubextension_residue_fieldRange
        v w hExt hhens

end SeparableResidueLift

end Valuations
end AlgebraicNumberTheory

end

end
