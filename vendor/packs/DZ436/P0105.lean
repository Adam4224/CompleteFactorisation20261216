-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0096
public import DZ436.P0058
public import DZ436.P0059
public import DZ436.P0101
public import DZ436.P0062
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import DZ436.P0053

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.BaseChange
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Scalar extension from relative to ordinary ideles

The finite restricted-product comparison is combined here with the
archimedean form of the canonical local tensor decomposition. Infinite places above a fixed
infinite place of the base field are identified with exact extensions of
its absolute value.  Surjectivity is reduced through the finite normal
closure to the Galois valuation-extension comparison.
-/

open scoped NumberField TensorProduct RestrictedProduct
open NumberField IsDedekindDomain

noncomputable section


open AlgebraicNumberTheory.Valuations

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- Restriction of an infinite place of `L` to the base field. -/
def infinitePlaceBelow
    (W : InfinitePlace L) : InfinitePlace K :=
  W.comap (algebraMap K L)

omit [NumberField K] in
/-- Restricting an infinite place along the identity extension fixes it. -/
@[simp]
theorem infinitePlaceBelow_self
    (W : InfinitePlace K) :
    infinitePlaceBelow (K := K) W = W := by
  rw [infinitePlaceBelow,
    Algebra.algebraMap_self, InfinitePlace.comap_id]

section InfinitePlaceTower

variable {M : Type*}
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]

omit [NumberField K] [NumberField L] [NumberField M]
    [FiniteDimensional K L] in
/-- Restriction of infinite places is transitive in a tower of number
fields. -/
@[simp]
theorem infinitePlaceBelow_infinitePlaceBelow
    (W : InfinitePlace L) :
    infinitePlaceBelow (K := K)
        (infinitePlaceBelow (K := M) W) =
      infinitePlaceBelow (K := K) W := by
  rw [infinitePlaceBelow, infinitePlaceBelow, infinitePlaceBelow,
    ← InfinitePlace.comap_comp,
    IsScalarTower.algebraMap_eq K M L]

end InfinitePlaceTower

omit [NumberField K] in
/-- The map on infinite-place completions induced by the identity field
extension is the identity map. -/
@[simp]
theorem infinitePlaceCompletionMap_self_apply
    (W : InfinitePlace K)
    (x : W.Completion) :
    letI : W.1.LiesOver W.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1)
        (infinitePlaceBelow_self (K := K) W)⟩
    AbsoluteValue.Completion.map W.1 W.1 x = x := by
  let : W.1.LiesOver W.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1)
      (infinitePlaceBelow_self (K := K) W)⟩
  refine InfinitePlace.Completion.induction_on W x ?_ ?_
  · exact isClosed_eq
      (AbsoluteValue.Completion.continuous_map W.1 W.1)
      continuous_id
  · intro y
    change
      AbsoluteValue.Completion.map W.1 W.1
          (y : W.Completion) =
        (y : W.Completion)
    rw [NumberField.LiesOver.completionMap_coe
      (v := W) (w := W) y]
    have hy :
        algebraMap (WithAbs W.1) (WithAbs W.1) y = y := by
      apply (WithAbs.equiv W.1).injective
      change
        algebraMap K K (WithAbs.equiv W.1 y) =
          WithAbs.equiv W.1 y
      rw [Algebra.algebraMap_self]
      rfl
    exact
      congrArg
        (fun z : WithAbs W.1 => (z : W.Completion)) hy

/-- Completion maps at infinite places compose in a tower of number
fields. -/
theorem infinitePlaceCompletionMap_comp_apply
    {M : Type*}
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]
    (W : InfinitePlace L)
    (x :
      (infinitePlaceBelow
        (K := K) W).Completion) :
    let V :=
      infinitePlaceBelow (K := M) W
    let v :=
      infinitePlaceBelow (K := K) W
    letI : V.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1)
        (infinitePlaceBelow_infinitePlaceBelow
          (K := K) (M := M) (L := L) W)⟩
    letI : W.1.LiesOver V.1 := ⟨rfl⟩
    letI : W.1.LiesOver v.1 := ⟨rfl⟩
    AbsoluteValue.Completion.map V.1 W.1
        (AbsoluteValue.Completion.map v.1 V.1 x) =
      AbsoluteValue.Completion.map v.1 W.1 x := by
  dsimp only
  let V :=
    infinitePlaceBelow (K := M) W
  let v :=
    infinitePlaceBelow (K := K) W
  let : V.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1)
      (infinitePlaceBelow_infinitePlaceBelow
        (K := K) (M := M) (L := L) W)⟩
  let : W.1.LiesOver V.1 := ⟨rfl⟩
  let : W.1.LiesOver v.1 := ⟨rfl⟩
  refine InfinitePlace.Completion.induction_on v x ?_ ?_
  · exact isClosed_eq
      ((AbsoluteValue.Completion.continuous_map V.1 W.1).comp
        (AbsoluteValue.Completion.continuous_map v.1 V.1))
      (AbsoluteValue.Completion.continuous_map v.1 W.1)
  · intro y
    rw [NumberField.LiesOver.completionMap_coe
        (v := v) (w := V) y,
      NumberField.LiesOver.completionMap_coe
        (v := V) (w := W)
        (algebraMap (WithAbs v.1) (WithAbs V.1) y),
      NumberField.LiesOver.completionMap_coe
        (v := v) (w := W) y]
    apply congrArg
      (fun z : WithAbs W.1 => (z : W.Completion))
    apply (WithAbs.equiv W.1).injective
    change
      algebraMap M L
          (algebraMap K M (WithAbs.equiv v.1 y)) =
        algebraMap K L (WithAbs.equiv v.1 y)
    rw [IsScalarTower.algebraMap_apply K M L]

/-- An infinite place above `w`, regarded as an exact extension of the
underlying absolute value. -/
def infinitePlaceAboveToExtension
    (w : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w}) :
    AbsoluteValueExtension w.1 L := by
  refine ⟨W.1.1, ?_⟩
  intro x
  have h :=
    congrArg (fun v : InfinitePlace K => v x) W.2
  exact h

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
/-- For a finite Galois extension, every extension of an infinite-place
absolute value is represented by an infinite place above the base
place. -/
theorem
    infinitePlaceAboveToExtension_surjective_of_isGalois
    [IsGalois K L]
    (w : InfinitePlace K) :
    Function.Surjective
      (infinitePlaceAboveToExtension
        (K := K) (L := L) w) := by
  intro u
  obtain ⟨W₀, hW₀⟩ :=
    InfinitePlace.comap_surjective
      (k := K) (K := L) w
  let W₀' :
      {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = w} :=
    ⟨W₀, hW₀⟩
  let u₀ : AbsoluteValueExtension w.1 L :=
    infinitePlaceAboveToExtension
      (K := K) (L := L) w W₀'
  obtain ⟨σ, hσ⟩ :=
    absoluteValueConjugacy w.1 w.isNontrivial u₀ u
  let Wσ : InfinitePlace L :=
    W₀.comap σ.toRingEquiv.toRingHom
  have hWσ :
      infinitePlaceBelow (K := K) Wσ = w := by
    apply InfinitePlace.ext
    intro x
    change W₀ (σ (algebraMap K L x)) = w x
    rw [σ.commutes]
    exact congrArg (fun v : InfinitePlace K => v x) hW₀
  refine ⟨⟨Wσ, hWσ⟩, ?_⟩
  rw [hσ]
  apply Subtype.ext
  rfl

/-- Infinite places of `L` above `w` are exactly the exact extensions of
the absolute value represented by `w`. -/
noncomputable def infinitePlaceAboveEquivExtension
    (w : InfinitePlace K) :
    {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w} ≃
      AbsoluteValueExtension w.1 L := by
  apply Equiv.ofBijective
    (infinitePlaceAboveToExtension
      (K := K) (L := L) w)
  constructor
  · intro W W' h
    have habs : W.1.1 = W'.1.1 :=
      congrArg
        (fun u : AbsoluteValueExtension w.1 L => u.1) h
    apply Subtype.ext
    apply Subtype.ext
    exact habs
  · intro u
    let M := finiteNormalClosure K L
    let e : L →ₐ[K] M :=
      finiteNormalClosureEmbedding K L
    let : Algebra L M :=
      e.toRingHom.toAlgebra
    let : IsScalarTower K L M :=
      IsScalarTower.of_algebraMap_eq'
        e.comp_algebraMap.symm
    let : FiniteDimensional L M :=
      FiniteDimensional.right K L M
    let hu : u.1.IsNontrivial :=
      u.isNontrivial w.isNontrivial
    let uOverL : AbsoluteValueExtension u.1 M :=
      pullbackAbsoluteValueExtension
        u.1 hu IsAlgClosed.lift
    let uM : AbsoluteValueExtension w.1 M :=
      { val := uOverL.1
        property := by
          intro x
          rw [IsScalarTower.algebraMap_apply K L M,
            uOverL.2, u.2] }
    obtain ⟨WM, hWM⟩ :=
      infinitePlaceAboveToExtension_surjective_of_isGalois
        (K := K) (L := M) w uM
    let WL : InfinitePlace L :=
      WM.1.comap (algebraMap L M)
    have hWL :
        infinitePlaceBelow (K := K) WL = w := by
      apply InfinitePlace.ext
      intro x
      change
        WM.1
            (algebraMap L M
              (algebraMap K L x)) =
          w x
      rw [← IsScalarTower.algebraMap_apply K L M]
      exact congrArg (fun v : InfinitePlace K => v x) WM.2
    refine ⟨⟨WL, hWL⟩, ?_⟩
    apply Subtype.ext
    ext x
    have hWMval :
        WM.1.1 = uM.1 :=
      congrArg Subtype.val hWM
    change
      WM.1.1 (algebraMap L M x) = u.1 x
    rw [hWMval]
    exact uOverL.2 x

/-- The absolute value underlying the extension corresponding to an
infinite place above `w`. -/
@[simp]
theorem infinitePlaceAboveEquivExtension_apply_val
    (w : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w}) :
    (infinitePlaceAboveEquivExtension
      (K := K) (L := L) w W).1 = W.1.1 :=
  rfl

/-- Reindex the relative completion product by actual infinite
places above `w`. -/
noncomputable def infiniteCompletionProductReindexAbove
    (w : InfinitePlace K) :
    (∀ u : AbsoluteValueExtension w.1 L,
      u.1.Completionˣ) ≃*
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.1.Completionˣ := by
  let e :=
    Equiv.piCongrLeft'
      (fun u : AbsoluteValueExtension w.1 L =>
        u.1.Completionˣ)
      (infinitePlaceAboveEquivExtension
        (K := K) (L := L) w).symm
  exact
    { e with
      map_mul' := by
        intro x y
        funext W
        rfl }

/-- Replace the absolute-value completion in every factor by mathlib's
concrete infinite-place completion. -/
noncomputable def infiniteCompletionProductEquivAbove
    (w : InfinitePlace K) :
    (∀ u : AbsoluteValueExtension w.1 L,
      u.1.Completionˣ) ≃*
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.Completionˣ :=
  (infiniteCompletionProductReindexAbove
    (K := K) (L := L) w).trans
    (MulEquiv.piCongrRight fun W =>
      Units.mapEquiv
        (InfinitePlace.Completion.equiv W.1).symm.toMulEquiv)

/-- The canonical local tensor decomposition for the actual archimedean tensor component, with
codomain indexed by concrete infinite places above the base place. -/
noncomputable def infinitePlaceTensorUnitsEquivAbove
    (w : InfinitePlace K) :
    (w.Completion ⊗[K] L)ˣ ≃*
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.Completionˣ := by
  letI : ∀ u : AbsoluteValueExtension w.1 L,
      Algebra w.1.Completion u.1.Completion :=
    fun u =>
      AbsoluteValue.completionAlgebra w.1 u.1 u.2
  exact
    (infinitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) w).trans
      ((localTensorUnitsEquivCompletionProduct
        (K := K) (L := L) w.1 w.isNontrivial).trans
        (infiniteCompletionProductEquivAbove
          (K := K) (L := L) w))

/-- Evaluation formula for the archimedean relative-to-ordinary
comparison at a concrete infinite place above the base place. -/
@[simp]
theorem infinitePlaceTensorUnitsEquivAbove_apply
    (w : InfinitePlace K)
    (z : (w.Completion ⊗[K] L)ˣ)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w}) :
    infinitePlaceTensorUnitsEquivAbove
        (K := K) (L := L) w z W =
      Units.mapEquiv
          (InfinitePlace.Completion.equiv W.1).symm.toMulEquiv
        (localTensorUnitsEquivCompletionProduct
          w.1 w.isNontrivial
          (infinitePlaceLocalTensorUnitsEquiv
            (K := K) (L := L) w z)
        (infinitePlaceAboveEquivExtension
          (K := K) (L := L) w W)) :=
  rfl

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
/-- After replacing the concrete completion by the underlying
absolute-value completion, scalar extension of a local unit is the pure
tensor with right factor one. -/
@[simp]
theorem infinitePlaceLocalTensorUnitsEquiv_infiniteLocalIdeleInclusion_coe
    (w : InfinitePlace K) (x : w.Completionˣ) :
    (infinitePlaceLocalTensorUnitsEquiv
        (K := K) (L := L) w
        (infiniteLocalIdeleInclusion
          (K := K) (L := L) w x) :
      LocalClassFieldTheory.LocalTensorAlgebra (L := L) w.1) =
      infinitePlaceCompletionAlgEquiv w
          (x : w.Completion) ⊗ₜ[K] (1 : L) := by
  rfl

/-- On a diagonal extension-field unit, the infinite local
relative-to-ordinary comparison is the ordinary diagonal embedding. -/
theorem infinitePlaceTensorUnitsEquivAbove_localFieldIdeleInclusion
    (w : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w})
    (x : Lˣ) :
    infinitePlaceTensorUnitsEquivAbove
        (K := K) (L := L) w
        (infiniteLocalFieldIdeleInclusion
          (K := K) (L := L) w x) W =
      Units.map
        (algebraMap L W.1.Completion)
        x := by
  rw [infinitePlaceTensorUnitsEquivAbove_apply]
  apply Units.ext
  simp only [Units.coe_map]
  change
    (InfinitePlace.Completion.equiv W.1).symm
        (completionTensorDecomposition_left
          w.1 w.isNontrivial
          (1 ⊗ₜ[K] (x : L))
          (infinitePlaceAboveEquivExtension
            (K := K) (L := L) w W)) =
      algebraMap L W.1.Completion (x : L)
  rw [completionTensorDecomposition_left_tmul_apply]
  simp only [map_one, one_mul]
  apply InfinitePlace.Completion.ext
  rfl

/-- Flatten the products over base infinite places and places above them
to the product over all infinite places of `L`. -/
noncomputable def infinitePlaceAbovePiMulEquiv :
    (∀ w : InfinitePlace K,
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.Completionˣ) ≃*
      ∀ W : InfinitePlace L, W.Completionˣ where
  toFun f W :=
    f (infinitePlaceBelow (K := K) W) ⟨W, rfl⟩
  invFun f w W := f W.1
  left_inv f := by
    funext w W
    rcases W with ⟨W, hW⟩
    subst w
    rfl
  right_inv f := by
    funext W
    rfl
  map_mul' f g := by
    funext W
    rfl

/-- The unrestricted product of all archimedean tensor-unit factors is
the product of the concrete archimedean local unit groups of `L`. -/
noncomputable def relativeInfiniteTensorPiMulEquiv :
    (∀ w : InfinitePlace K,
      (w.Completion ⊗[K] L)ˣ) ≃*
      ∀ W : InfinitePlace L, W.Completionˣ :=
  (MulEquiv.piCongrRight fun w =>
    infinitePlaceTensorUnitsEquivAbove
      (K := K) (L := L) w).trans
    (infinitePlaceAbovePiMulEquiv
      (K := K) (L := L))

/-- Evaluation of the archimedean tensor-product comparison at an
infinite place of the extension field. -/
@[simp]
theorem relativeInfiniteTensorPiMulEquiv_apply
    (f : ∀ w : InfinitePlace K, (w.Completion ⊗[K] L)ˣ)
    (W : InfinitePlace L) :
    relativeInfiniteTensorPiMulEquiv (K := K) (L := L) f W =
      infinitePlaceTensorUnitsEquivAbove
        (K := K) (L := L)
        (infinitePlaceBelow (K := K) W)
        (f (infinitePlaceBelow (K := K) W))
        ⟨W, rfl⟩ := rfl

/-- The archimedean relative tensor factors form the ordinary infinite
idele group of `L`. -/
noncomputable def relativeInfiniteIdeleMulEquiv :
    (∀ w : InfinitePlace K,
      (w.Completion ⊗[K] L)ˣ) ≃*
      InfiniteIdeleGroup L :=
  (relativeInfiniteTensorPiMulEquiv
    (K := K) (L := L)).trans
    ContinuousMulEquiv.piUnits.symm.toMulEquiv

/-- Multiplication in the transported finite relative restricted product
is pointwise on its local tensor factors. -/
@[simp]
theorem RelativeFiniteIdeleData.finite_mul
    (a b : RelativeFiniteIdeleData (K := K) (L := L))
    (w : HeightOneSpectrum (𝓞 K)) :
    (a * b).finite w = a.finite w * b.finite w := by
  change
    (relativeFiniteTensorPiMulEquiv
      (K := K) (L := L)).symm
        (relativeFiniteTensorPiMulEquiv
            (K := K) (L := L) a.finite *
          relativeFiniteTensorPiMulEquiv
            (K := K) (L := L) b.finite) w =
      a.finite w * b.finite w
  rw [← map_mul,
    (relativeFiniteTensorPiMulEquiv
      (K := K) (L := L)).symm_apply_apply]
  rfl

/-- Forget the infinite component of restricted local idele data. -/
noncomputable def RelativeLocalIdeleData.toFiniteData
    (a : RelativeLocalIdeleData (K := K) (L := L)) :
    RelativeFiniteIdeleData (K := K) (L := L) where
  finite := a.finite
  eventually_integral := a.eventually_integral
  eventually_inverse_integral :=
    a.eventually_inverse_integral

/-- Passing relative local idele data to finite data preserves
multiplication. -/
@[simp]
theorem RelativeLocalIdeleData.toFiniteData_mul
    (a b : RelativeLocalIdeleData (K := K) (L := L)) :
    (a * b).toFiniteData =
      a.toFiniteData * b.toFiniteData := by
  apply RelativeFiniteIdeleData.ext
  funext w
  rw [RelativeFiniteIdeleData.finite_mul]
  change (a * b).finite w = a.finite w * b.finite w
  exact RelativeLocalIdeleData.finite_mul
    (K := K) (L := L) a b w

/-- Split restricted local idele data into its unrestricted infinite part
and finite restricted part. -/
noncomputable def relativeLocalIdeleDataSplitMulEquiv :
    RelativeLocalIdeleData (K := K) (L := L) ≃*
      ((∀ w : InfinitePlace K,
          (w.Completion ⊗[K] L)ˣ) ×
        RelativeFiniteIdeleData (K := K) (L := L)) where
  toFun a :=
    ⟨a.infinite, a.toFiniteData⟩
  invFun a :=
    { infinite := a.1
      finite := a.2.finite
      eventually_integral := a.2.eventually_integral
      eventually_inverse_integral :=
        a.2.eventually_inverse_integral }
  left_inv a := by
    apply RelativeLocalIdeleData.ext <;> rfl
  right_inv a := by
    rcases a with ⟨a, b⟩
    rfl
  map_mul' a b := by
    apply Prod.ext
    · funext w
      exact RelativeLocalIdeleData.infinite_mul
        (K := K) (L := L) a b w
    · exact RelativeLocalIdeleData.toFiniteData_mul
        (K := K) (L := L) a b

/-- Scalar extension identifies the actual relative
idele group `I_K ⊗_K L` with the ordinary idele group `I_L`. -/
noncomputable def relativeIdeleBaseChangeMulEquiv :
    RelativeIdeleGroup K L ≃* IdeleGroup L :=
  (relativeIdeleMulEquivLocalData
    (K := K) (L := L)).trans
    ((relativeLocalIdeleDataSplitMulEquiv
      (K := K) (L := L)).trans
      ((relativeInfiniteIdeleMulEquiv
        (K := K) (L := L)).prodCongr
        (relativeFiniteIdeleMulEquiv
          (K := K) (L := L))))

/-- The infinite component of the relative idele base-change
equivalence. -/
@[simp]
theorem relativeIdeleBaseChangeMulEquiv_infinite
    (z : RelativeIdeleGroup K L) :
    (relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L) z).1 =
      relativeInfiniteIdeleMulEquiv
        (K := K) (L := L)
        (relativeIdeleToLocalData
          (K := K) (L := L) z).infinite :=
  rfl

/-- The finite component of the relative idele base-change
equivalence. -/
@[simp]
theorem relativeIdeleBaseChangeMulEquiv_finite
    (z : RelativeIdeleGroup K L) :
    (relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L) z).2 =
      relativeFiniteIdeleToFiniteIdele
        (K := K) (L := L)
        (relativeIdeleToLocalData
          (K := K) (L := L) z).toFiniteData :=
  rfl

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.AdeleBaseChange
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Scalar extension from relative to ordinary adeles

This file upgrades the relative-to-ordinary idele comparison to the
underlying adele rings.  The additive structure is needed to transport
determinant norms in a field tower.
-/

open scoped NumberField TensorProduct RestrictedProduct
open NumberField IsDedekindDomain

noncomputable section


open AlgebraicNumberTheory.Valuations

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- The finite local tensor algebra, decomposed into the concrete adic
completions above the chosen base place. -/
noncomputable def finitePlaceTensorRingEquivAboveAdic
    (w : HeightOneSpectrum (𝓞 K)) :
    (w.adicCompletion K ⊗[K] L) ≃+*
      ∀ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = w},
        W.1.adicCompletion L := by
  let vK := HeightOneSpectrum.adicAbv K w
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial w
  letI : ∀ u : AbsoluteValueExtension vK L,
      Algebra vK.Completion u.1.Completion :=
    fun u =>
      AbsoluteValue.completionAlgebra vK u.1 u.2
  let e₁ :
      (w.adicCompletion K ⊗[K] L) ≃+*
        (∀ u : AbsoluteValueExtension vK L,
          u.1.Completion) :=
    (relativeFinitePlaceLocalTensorAlgEquiv
      (K := K) (L := L) w).symm.toRingEquiv.trans
      (completionTensorDecomposition_left
        (K := K) (L := L) vK hvK).toRingEquiv
  let e₂ :
      (∀ u : AbsoluteValueExtension vK L,
          u.1.Completion) ≃+*
        (∀ u : AbsoluteValueExtension vK L,
          (finitePlaceExtensionCentre
            (K := K) (L := L) w u).adicCompletion L) :=
    RingEquiv.piCongrRight fun u =>
      finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) w u
  let e₃ :
      (∀ u : AbsoluteValueExtension vK L,
          (finitePlaceExtensionCentre
            (K := K) (L := L) w u).adicCompletion L) ≃+*
        (∀ W : {W : HeightOneSpectrum (𝓞 L) //
            finitePlaceBelow (K := K) W = w},
          W.1.adicCompletion L) :=
    RingEquiv.piCongrLeft
      (fun W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = w} =>
        W.1.adicCompletion L)
      (finitePlaceExtensionEquivAbove
        (K := K) (L := L) w)
  exact e₁.trans (e₂.trans e₃)

/-- Evaluation of the finite-place tensor equivalence at an extension of
the given adic absolute value. -/
@[simp]
theorem finitePlaceTensorRingEquivAboveAdic_apply_extension
    (w : HeightOneSpectrum (𝓞 K))
    (x : w.adicCompletion K ⊗[K] L)
    (u : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L) :
    finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w x
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) w u) =
      finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) w u
        (finitePlaceLocalTensorDecompositionComponent
          (K := K) (L := L) w u x) := by
  let P :=
    fun W : {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = w} =>
      W.1.adicCompletion L
  let e := finitePlaceExtensionEquivAbove (K := K) (L := L) w
  let f : ∀ a, P (e a) := fun a =>
    finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) w a
      (finitePlaceLocalTensorDecompositionComponent
        (K := K) (L := L) w a x)
  exact Equiv.piCongrLeft_apply_apply P e f u

/-- On a pure tensor, the finite-place relative-to-ordinary comparison
is the canonical completion map on the local coefficient multiplied by
the diagonal image of the extension-field factor. -/
theorem finitePlaceTensorRingEquivAboveAdic_tmul
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (a : w.adicCompletion K)
    (x : L) :
    finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w
        (a ⊗ₜ[K] x) W =
      finitePlaceAdicCompletionMap K L w W a *
        algebraMap L (W.1.adicCompletion L) x := by
  obtain ⟨u, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  rw [finitePlaceTensorRingEquivAboveAdic_apply_extension,
    finitePlaceLocalTensorDecompositionComponent_tmul, map_mul]
  change
    finitePlaceExtensionAdicCompletionMap K L w u a *
        finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) w u
          (AbsoluteValue.toCompletion u.1 x) =
      _
  rw [
    finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap,
    finitePlaceExtensionAdicCompletionRingEquiv_toCompletion]
  rfl

/-- Reindex the archimedean relative-tensor product by concrete places
above `w`, before replacing the completion wrappers. -/
noncomputable def infiniteCompletionRingProductReindexAbove
    (w : InfinitePlace K) :
    (∀ u : AbsoluteValueExtension w.1 L,
      u.1.Completion) ≃+*
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.1.Completion := by
  let e :=
    Equiv.piCongrLeft'
      (fun u : AbsoluteValueExtension w.1 L =>
        u.1.Completion)
      (infinitePlaceAboveEquivExtension
        (K := K) (L := L) w).symm
  exact
    { e with
      map_add' := by
        intro x y
        funext W
        rfl
      map_mul' := by
        intro x y
        funext W
        rfl }

/-- The archimedean local tensor algebra, decomposed into the concrete
infinite completions above the chosen base place. -/
noncomputable def infinitePlaceTensorRingEquivAbove
    (w : InfinitePlace K) :
    (w.Completion ⊗[K] L) ≃+*
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.Completion := by
  letI : ∀ u : AbsoluteValueExtension w.1 L,
      Algebra w.1.Completion u.1.Completion :=
    fun u =>
      AbsoluteValue.completionAlgebra w.1 u.1 u.2
  exact
    (infinitePlaceLocalTensorAlgEquiv
      (K := K) (L := L) w).toRingEquiv.trans
    ((completionTensorDecomposition_left
        (K := K) (L := L) w.1
        w.isNontrivial).toRingEquiv.trans
      ((infiniteCompletionRingProductReindexAbove
          (K := K) (L := L) w).trans
        (RingEquiv.piCongrRight fun W =>
          (InfinitePlace.Completion.equiv W.1).symm)))

/-- Evaluation of the infinite-place tensor equivalence at a place above
the chosen base place. -/
@[simp]
theorem infinitePlaceTensorRingEquivAbove_apply
    (w : InfinitePlace K)
    (z : w.Completion ⊗[K] L)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w}) :
    infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) w z W =
      (InfinitePlace.Completion.equiv W.1).symm
        (completionTensorDecomposition_left
          w.1 w.isNontrivial
          (infinitePlaceLocalTensorAlgEquiv
            (K := K) (L := L) w z)
          (infinitePlaceAboveEquivExtension
            (K := K) (L := L) w W)) :=
  rfl

/-- On a pure tensor, the infinite-place relative-to-ordinary comparison
is the canonical completion map on the local coefficient multiplied by
the diagonal image of the extension-field factor. -/
theorem infinitePlaceTensorRingEquivAbove_tmul
    (w : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w})
    (a : w.Completion)
    (x : L) :
    letI : W.1.1.LiesOver w.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
    infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) w
        (a ⊗ₜ[K] x) W =
      AbsoluteValue.Completion.map w.1 W.1.1 a *
        algebraMap L W.1.Completion x := by
  let : W.1.1.LiesOver w.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
  rw [infinitePlaceTensorRingEquivAbove_apply]
  change
    (InfinitePlace.Completion.equiv W.1).symm
        (completionTensorDecomposition_left
          w.1 w.isNontrivial
          ((infinitePlaceCompletionAlgEquiv w a) ⊗ₜ[K] x)
          (infinitePlaceAboveToExtension
            (K := K) (L := L) w W)) =
      AbsoluteValue.Completion.map w.1 W.1.1 a *
        algebraMap L W.1.Completion x
  dsimp only [infinitePlaceAboveToExtension]
  rw [completionTensorDecomposition_left_tmul_apply, map_mul]
  congr 1
  have h := DFunLike.congr_fun
    (infinitePlaceCompletionAlgEquiv_algebraMap
      (K := K) (L := L) w W.1 W.property) a
  apply (InfinitePlace.Completion.equiv W.1).injective
  rw [(InfinitePlace.Completion.equiv W.1).apply_symm_apply]
  exact h

/-- Flatten the products over finite base places and places above them
to the product over all finite places of the extension field. -/
noncomputable def finitePlaceAbovePiRingEquiv :
    (∀ w : HeightOneSpectrum (𝓞 K),
      ∀ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = w},
        W.1.adicCompletion L) ≃+*
      ∀ W : HeightOneSpectrum (𝓞 L),
        W.adicCompletion L where
  toFun f W :=
    f (finitePlaceBelow (K := K) W) ⟨W, rfl⟩
  invFun f w W := f W.1
  left_inv f := by
    funext w W
    rcases W with ⟨W, hW⟩
    subst w
    rfl
  right_inv f := by
    funext W
    rfl
  map_add' f g := by
    funext W
    rfl
  map_mul' f g := by
    funext W
    rfl

/-- All finite local tensor rings, flattened to the concrete finite
completion family of the extension field. -/
noncomputable def relativeFiniteTensorPiRingEquiv :
    (∀ w : HeightOneSpectrum (𝓞 K),
      w.adicCompletion K ⊗[K] L) ≃+*
      ∀ W : HeightOneSpectrum (𝓞 L),
        W.adicCompletion L :=
  (RingEquiv.piCongrRight fun w =>
      finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w).trans
    (finitePlaceAbovePiRingEquiv (K := K) (L := L))

/-- Coordinate formula for the relative finite tensor product
equivalence. -/
@[simp]
theorem relativeFiniteTensorPiRingEquiv_apply
    (x : ∀ w : HeightOneSpectrum (𝓞 K),
      w.adicCompletion K ⊗[K] L)
    (W : HeightOneSpectrum (𝓞 L)) :
    relativeFiniteTensorPiRingEquiv
        (K := K) (L := L) x W =
      finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L)
        (finitePlaceBelow (K := K) W)
        (x (finitePlaceBelow (K := K) W)) ⟨W, rfl⟩ :=
  rfl

/-- Coordinate formula for the inverse relative finite tensor product
equivalence. -/
@[simp]
theorem relativeFiniteTensorPiRingEquiv_symm_apply
    (y : ∀ W : HeightOneSpectrum (𝓞 L),
      W.adicCompletion L)
    (w : HeightOneSpectrum (𝓞 K)) :
    (relativeFiniteTensorPiRingEquiv
        (K := K) (L := L)).symm y w =
      (finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w).symm
        (fun W => y W.1) :=
  rfl

/-- Flatten the products over infinite base places and places above
them to the product over all infinite places of the extension field. -/
noncomputable def infinitePlaceAbovePiRingEquiv :
    (∀ w : InfinitePlace K,
      ∀ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = w},
        W.1.Completion) ≃+*
      ∀ W : InfinitePlace L, W.Completion where
  toFun f W :=
    f (infinitePlaceBelow (K := K) W) ⟨W, rfl⟩
  invFun f w W := f W.1
  left_inv f := by
    funext w W
    rcases W with ⟨W, hW⟩
    subst w
    rfl
  right_inv f := by
    funext W
    rfl
  map_add' f g := by
    funext W
    rfl
  map_mul' f g := by
    funext W
    rfl

/-- All infinite local tensor rings, flattened to the concrete infinite
completion family of the extension field. -/
noncomputable def relativeInfiniteTensorPiRingEquiv :
    (∀ w : InfinitePlace K,
      w.Completion ⊗[K] L) ≃+*
      ∀ W : InfinitePlace L, W.Completion :=
  (RingEquiv.piCongrRight fun w =>
      infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) w).trans
    (infinitePlaceAbovePiRingEquiv (K := K) (L := L))

/-- Coordinate formula for the relative infinite tensor product
equivalence. -/
@[simp]
theorem relativeInfiniteTensorPiRingEquiv_apply
    (x : ∀ w : InfinitePlace K,
      w.Completion ⊗[K] L)
    (W : InfinitePlace L) :
    relativeInfiniteTensorPiRingEquiv
        (K := K) (L := L) x W =
      infinitePlaceTensorRingEquivAbove
        (K := K) (L := L)
        (infinitePlaceBelow (K := K) W)
        (x (infinitePlaceBelow (K := K) W)) ⟨W, rfl⟩ :=
  rfl

/-- Coordinate formula for the inverse relative infinite tensor product
equivalence. -/
@[simp]
theorem relativeInfiniteTensorPiRingEquiv_symm_apply
    (y : ∀ W : InfinitePlace L, W.Completion)
    (w : InfinitePlace K) :
    (relativeInfiniteTensorPiRingEquiv
        (K := K) (L := L)).symm y w =
      (infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) w).symm
        (fun W => y W.1) :=
  rfl

/-- Integrality in the relative-tensor factors is exactly integrality
of every concrete finite completion coordinate. -/
theorem relativeLocalTensorDecompositionIntegralAt_iff_aboveAdicRing
    (w : HeightOneSpectrum (𝓞 K))
    (x : w.adicCompletion K ⊗[K] L) :
    RelativeLocalTensorDecompositionIntegralAt
        (K := K) (L := L) w x ↔
      ∀ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = w},
        finitePlaceTensorRingEquivAboveAdic
            (K := K) (L := L) w x W ∈
          W.1.adicCompletionIntegers L := by
  constructor
  · intro hx W
    let u :=
      (finitePlaceExtensionEquivAbove
        (K := K) (L := L) w).symm W
    have hW :
        finitePlaceExtensionEquivAbove
            (K := K) (L := L) w u = W :=
      (finitePlaceExtensionEquivAbove
        (K := K) (L := L) w).apply_symm_apply W
    rw [← hW,
      finitePlaceTensorRingEquivAboveAdic_apply_extension]
    exact
      (finitePlaceExtensionAdicCompletionRingEquiv_mem_integers_iff
        (K := K) (L := L) w u _).2 (hx u)
  · intro hx u
    have h :=
      hx (finitePlaceExtensionEquivAbove
        (K := K) (L := L) w u)
    rw [finitePlaceTensorRingEquivAboveAdic_apply_extension] at h
    exact
      (finitePlaceExtensionAdicCompletionRingEquiv_mem_integers_iff
        (K := K) (L := L) w u _).1 h

omit [NumberField L] in
/-- Outside its coefficient support, a relative adele finite component
belongs to the fixed local basis lattice. -/
theorem relativeAdele_finiteComponent_basisIntegral_of_notMem
    (z : RelativeAdeleRing K L)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ relativeAdeleCoefficientSupport
      (K := K) (L := L) z) :
    RelativeBasisIntegralAt
      (K := K) (L := L) w
      (relativeAdeleFiniteComponent
        (K := K) (L := L) w z) := by
  let c :
      ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
        w.adicCompletionIntegers K :=
    fun i =>
      ⟨(relativeAdeleCoefficient
          (K := K) (L := L) z i).2 w, by
        by_contra hi
        apply hw
        exact
          (mem_relativeAdeleCoefficientSupport_iff
            (K := K) (L := L) z w).2 ⟨i, hi⟩⟩
  refine ⟨c, ?_⟩
  simpa only [c, Subtype.coe_mk] using
    relativeAdeleFiniteComponent_eq_sum_tmul_coefficients
      (K := K) (L := L) z w

/-- A relative adele becomes integral in every concrete completion
above almost every finite base place. -/
theorem relativeAdele_eventually_aboveAdicIntegral
    (z : RelativeAdeleRing K L) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ∀ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = w},
        finitePlaceTensorRingEquivAboveAdic
            (K := K) (L := L) w
            (relativeAdeleFiniteComponent
              (K := K) (L := L) w z) W ∈
          W.1.adicCompletionIntegers L := by
  classical
  filter_upwards [
    (relativeAdeleCoefficientSupport
      (K := K) (L := L) z).eventually_cofinite_notMem,
    (integralTensorComparisonBadPlaces
      (K := K) (L := L)).eventually_cofinite_notMem] with w hs hbad
  apply
    (relativeLocalTensorDecompositionIntegralAt_iff_aboveAdicRing
      (K := K) (L := L) w _).1
  apply
    (relativeBasisIntegralAt_iff_localTensorDecompositionIntegral_of_notMem
      (K := K) (L := L) w hbad).1
  exact relativeAdele_finiteComponent_basisIntegral_of_notMem
    (K := K) (L := L) z w hs

/-- The forward ring-level scalar-extension map on adeles. -/
noncomputable def relativeAdeleToAdele
    (z : RelativeAdeleRing K L) :
    NumberField.AdeleRing (𝓞 L) L :=
  ⟨relativeInfiniteTensorPiRingEquiv
      (K := K) (L := L)
      (fun w =>
        relativeAdeleInfiniteComponent
          (K := K) (L := L) w z),
    ⟨relativeFiniteTensorPiRingEquiv
        (K := K) (L := L)
        (fun w =>
          relativeAdeleFiniteComponent
            (K := K) (L := L) w z),
      (eventually_finitePlace_iff_eventually_all_above
        (K := K) (L := L)
        (fun W =>
          relativeFiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleFiniteComponent
                  (K := K) (L := L) w z) W ∈
            W.adicCompletionIntegers L)).2 <| by
        filter_upwards [
          relativeAdele_eventually_aboveAdicIntegral
            (K := K) (L := L) z] with w hw
        intro W
        rcases W with ⟨W, hW⟩
        subst w
        exact hw ⟨W, rfl⟩⟩⟩

/-- The infinite component of the underlying adele of a relative adele. -/
@[simp]
theorem relativeAdeleToAdele_infinite
    (z : RelativeAdeleRing K L)
    (W : InfinitePlace L) :
    (relativeAdeleToAdele
      (K := K) (L := L) z).1 W =
      infinitePlaceTensorRingEquivAbove
        (K := K) (L := L)
        (infinitePlaceBelow (K := K) W)
        (relativeAdeleInfiniteComponent
          (K := K) (L := L)
          (infinitePlaceBelow (K := K) W) z) ⟨W, rfl⟩ :=
  rfl

/-- The finite component of the underlying adele of a relative adele. -/
@[simp]
theorem relativeAdeleToAdele_finite
    (z : RelativeAdeleRing K L)
    (W : HeightOneSpectrum (𝓞 L)) :
    (relativeAdeleToAdele
      (K := K) (L := L) z).2 W =
      finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L)
        (finitePlaceBelow (K := K) W)
        (relativeAdeleFiniteComponent
          (K := K) (L := L)
          (finitePlaceBelow (K := K) W) z) ⟨W, rfl⟩ :=
  rfl

/-- Pull the finite coordinates of an ordinary adele back to the
relative local tensor family. -/
noncomputable def finiteAdeleRelativeTensorFamily
    (y : IsDedekindDomain.FiniteAdeleRing (𝓞 L) L) :
    ∀ w : HeightOneSpectrum (𝓞 K),
      w.adicCompletion K ⊗[K] L :=
  (relativeFiniteTensorPiRingEquiv
    (K := K) (L := L)).symm (fun W => y W)

/-- The pulled-back finite tensor family is basis-integral at almost
every finite place. -/
theorem finiteAdeleRelativeTensorFamily_eventually_basisIntegral
    (y : IsDedekindDomain.FiniteAdeleRing (𝓞 L) L) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      RelativeBasisIntegralAt
        (K := K) (L := L) w
        (finiteAdeleRelativeTensorFamily
          (K := K) (L := L) y w) := by
  have habove :
      ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        ∀ W : {W : HeightOneSpectrum (𝓞 L) //
            finitePlaceBelow (K := K) W = w},
          y W.1 ∈ W.1.adicCompletionIntegers L :=
    (eventually_finitePlace_iff_eventually_all_above
      (K := K) (L := L)
      (fun W => y W ∈ W.adicCompletionIntegers L)).1 y.2
  filter_upwards [
    habove,
    (integralTensorComparisonBadPlaces
      (K := K) (L := L)).eventually_cofinite_notMem] with w hw hbad
  apply
    (relativeBasisIntegralAt_iff_localTensorDecompositionIntegral_of_notMem
      (K := K) (L := L) w hbad).2
  apply
    (relativeLocalTensorDecompositionIntegralAt_iff_aboveAdicRing
      (K := K) (L := L) w _).2
  intro W
  have hcomponent :=
    congrFun
      ((finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w).apply_symm_apply
          (fun W => y W.1)) W
  rw [finiteAdeleRelativeTensorFamily,
    relativeFiniteTensorPiRingEquiv_symm_apply,
    hcomponent]
  exact hw W

/-- Pull an ordinary adele back to restricted relative local data. -/
noncomputable def adeleToRelativeLocalAdeleData
    (y : NumberField.AdeleRing (𝓞 L) L) :
    RelativeLocalAdeleData (K := K) (L := L) where
  infinite :=
    (relativeInfiniteTensorPiRingEquiv
      (K := K) (L := L)).symm (fun W => y.1 W)
  finite :=
    finiteAdeleRelativeTensorFamily
      (K := K) (L := L) y.2
  eventually_integral i :=
    (finiteAdeleRelativeTensorFamily_eventually_basisIntegral
      (K := K) (L := L) y.2).mono fun w hw =>
        relativeBasisIntegralAt_repr_mem
          (K := K) (L := L) w _ hw i

/-- The inverse ring-level scalar-extension map on adeles. -/
noncomputable def adeleToRelativeAdele
    (y : NumberField.AdeleRing (𝓞 L) L) :
    RelativeAdeleRing K L :=
  relativeAdeleOfLocalData
    (K := K) (L := L)
    (adeleToRelativeLocalAdeleData
      (K := K) (L := L) y)

/-- The infinite component of the relative adele reconstructed from an
ordinary adele. -/
@[simp]
theorem adeleToRelativeAdele_infiniteComponent
    (y : NumberField.AdeleRing (𝓞 L) L)
    (w : InfinitePlace K) :
    relativeAdeleInfiniteComponent
        (K := K) (L := L) w
        (adeleToRelativeAdele
          (K := K) (L := L) y) =
      (relativeInfiniteTensorPiRingEquiv
        (K := K) (L := L)).symm
        (fun W => y.1 W) w := by
  rw [adeleToRelativeAdele,
    relativeAdeleOfLocalData_infiniteComponent]
  rfl

/-- The finite component of the relative adele reconstructed from an
ordinary adele. -/
@[simp]
theorem adeleToRelativeAdele_finiteComponent
    (y : NumberField.AdeleRing (𝓞 L) L)
    (w : HeightOneSpectrum (𝓞 K)) :
    relativeAdeleFiniteComponent
        (K := K) (L := L) w
        (adeleToRelativeAdele
          (K := K) (L := L) y) =
      (relativeFiniteTensorPiRingEquiv
        (K := K) (L := L)).symm
        (fun W => y.2 W) w := by
  rw [adeleToRelativeAdele,
    relativeAdeleOfLocalData_finiteComponent]
  rfl

/-- Scalar extension identifies the relative adele ring over `K` with
the ordinary adele ring of `L`. -/
noncomputable def relativeAdeleBaseChangeRingEquiv :
    RelativeAdeleRing K L ≃+*
      NumberField.AdeleRing (𝓞 L) L where
  toFun :=
    relativeAdeleToAdele (K := K) (L := L)
  invFun :=
    adeleToRelativeAdele (K := K) (L := L)
  left_inv z := by
    apply relativeAdele_ext_of_components
    · intro w
      rw [adeleToRelativeAdele_infiniteComponent]
      change
        (relativeInfiniteTensorPiRingEquiv
          (K := K) (L := L)).symm
            (relativeInfiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleInfiniteComponent
                  (K := K) (L := L) w z)) w =
          relativeAdeleInfiniteComponent
            (K := K) (L := L) w z
      rw [(relativeInfiniteTensorPiRingEquiv
        (K := K) (L := L)).symm_apply_apply]
    · intro w
      rw [adeleToRelativeAdele_finiteComponent]
      change
        (relativeFiniteTensorPiRingEquiv
          (K := K) (L := L)).symm
            (relativeFiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleFiniteComponent
                  (K := K) (L := L) w z)) w =
          relativeAdeleFiniteComponent
            (K := K) (L := L) w z
      rw [(relativeFiniteTensorPiRingEquiv
        (K := K) (L := L)).symm_apply_apply]
  right_inv y := by
    apply Prod.ext
    · funext W
      rw [relativeAdeleToAdele_infinite,
        adeleToRelativeAdele_infiniteComponent]
      change
        relativeInfiniteTensorPiRingEquiv
            (K := K) (L := L)
            ((relativeInfiniteTensorPiRingEquiv
              (K := K) (L := L)).symm
              (fun W => y.1 W)) W =
          y.1 W
      rw [(relativeInfiniteTensorPiRingEquiv
        (K := K) (L := L)).apply_symm_apply]
    · apply DFunLike.coe_injective
      funext W
      change
        relativeFiniteTensorPiRingEquiv
            (K := K) (L := L)
            (fun w =>
              relativeAdeleFiniteComponent
                (K := K) (L := L) w
                (adeleToRelativeAdele
                  (K := K) (L := L) y)) W =
          y.2 W
      rw [show
        (fun w =>
          relativeAdeleFiniteComponent
            (K := K) (L := L) w
            (adeleToRelativeAdele
              (K := K) (L := L) y)) =
          (relativeFiniteTensorPiRingEquiv
            (K := K) (L := L)).symm
            (fun W => y.2 W) by
          funext w
          exact adeleToRelativeAdele_finiteComponent
            (K := K) (L := L) y w]
      rw [(relativeFiniteTensorPiRingEquiv
        (K := K) (L := L)).apply_symm_apply]
  map_add' x y := by
    apply Prod.ext
    · funext W
      change
        relativeInfiniteTensorPiRingEquiv
            (K := K) (L := L)
            (fun w =>
              relativeAdeleInfiniteComponent
                (K := K) (L := L) w (x + y)) W =
          relativeInfiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleInfiniteComponent
                  (K := K) (L := L) w x) W +
            relativeInfiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleInfiniteComponent
                  (K := K) (L := L) w y) W
      rw [show
        (fun w =>
          relativeAdeleInfiniteComponent
            (K := K) (L := L) w (x + y)) =
          (fun w =>
            relativeAdeleInfiniteComponent
              (K := K) (L := L) w x) +
          (fun w =>
            relativeAdeleInfiniteComponent
              (K := K) (L := L) w y) by
          funext w
          exact map_add _ _ _,
        map_add]
      rfl
    · apply Subtype.ext
      funext W
      change
        relativeFiniteTensorPiRingEquiv
            (K := K) (L := L)
            (fun w =>
              relativeAdeleFiniteComponent
                (K := K) (L := L) w (x + y)) W =
          relativeFiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleFiniteComponent
                  (K := K) (L := L) w x) W +
            relativeFiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleFiniteComponent
                  (K := K) (L := L) w y) W
      rw [show
        (fun w =>
          relativeAdeleFiniteComponent
            (K := K) (L := L) w (x + y)) =
          (fun w =>
            relativeAdeleFiniteComponent
              (K := K) (L := L) w x) +
          (fun w =>
            relativeAdeleFiniteComponent
              (K := K) (L := L) w y) by
          funext w
          exact map_add _ _ _,
        map_add]
      rfl
  map_mul' x y := by
    apply Prod.ext
    · funext W
      change
        relativeInfiniteTensorPiRingEquiv
            (K := K) (L := L)
            (fun w =>
              relativeAdeleInfiniteComponent
                (K := K) (L := L) w (x * y)) W =
          relativeInfiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleInfiniteComponent
                  (K := K) (L := L) w x) W *
            relativeInfiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleInfiniteComponent
                  (K := K) (L := L) w y) W
      rw [show
        (fun w =>
          relativeAdeleInfiniteComponent
            (K := K) (L := L) w (x * y)) =
          (fun w =>
            relativeAdeleInfiniteComponent
              (K := K) (L := L) w x) *
          (fun w =>
            relativeAdeleInfiniteComponent
              (K := K) (L := L) w y) by
          funext w
          exact map_mul _ _ _,
        map_mul]
      rfl
    · apply Subtype.ext
      funext W
      change
        relativeFiniteTensorPiRingEquiv
            (K := K) (L := L)
            (fun w =>
              relativeAdeleFiniteComponent
                (K := K) (L := L) w (x * y)) W =
          relativeFiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleFiniteComponent
                  (K := K) (L := L) w x) W *
            relativeFiniteTensorPiRingEquiv
              (K := K) (L := L)
              (fun w =>
                relativeAdeleFiniteComponent
                  (K := K) (L := L) w y) W
      rw [show
        (fun w =>
          relativeAdeleFiniteComponent
            (K := K) (L := L) w (x * y)) =
          (fun w =>
            relativeAdeleFiniteComponent
              (K := K) (L := L) w x) *
          (fun w =>
            relativeAdeleFiniteComponent
              (K := K) (L := L) w y) by
          funext w
          exact map_mul _ _ _,
        map_mul]
      rfl

/-- Finite-coordinate formula for scalar extension of a pure relative
adele tensor. -/
@[simp]
theorem relativeAdeleBaseChangeRingEquiv_finiteComponent_tmul
    (a : NumberField.AdeleRing (𝓞 K) K)
    (x : L)
    (W : HeightOneSpectrum (𝓞 L)) :
    (relativeAdeleBaseChangeRingEquiv
        (K := K) (L := L) (a ⊗ₜ[K] x)).2 W =
      finitePlaceAdicCompletionMap K L
          (finitePlaceBelow (K := K) W) ⟨W, rfl⟩
          (a.2 (finitePlaceBelow (K := K) W)) *
        algebraMap L (W.adicCompletion L) x := by
  change
    finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L)
        (finitePlaceBelow (K := K) W)
        (a.2 (finitePlaceBelow (K := K) W) ⊗ₜ[K] x)
        ⟨W, rfl⟩ =
      _
  exact
    finitePlaceTensorRingEquivAboveAdic_tmul
      (K := K) (L := L)
      (finitePlaceBelow (K := K) W) ⟨W, rfl⟩
      (a.2 (finitePlaceBelow (K := K) W)) x

/-- Infinite-coordinate formula for scalar extension of a pure relative
adele tensor. -/
@[simp]
theorem relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul
    (a : NumberField.AdeleRing (𝓞 K) K)
    (x : L)
    (W : InfinitePlace L) :
    let v := infinitePlaceBelow (K := K) W
    letI : W.1.LiesOver v.1 := ⟨rfl⟩
    (relativeAdeleBaseChangeRingEquiv
        (K := K) (L := L) (a ⊗ₜ[K] x)).1 W =
      AbsoluteValue.Completion.map v.1 W.1 (a.1 v) *
        algebraMap L W.Completion x := by
  let v := infinitePlaceBelow (K := K) W
  let : W.1.LiesOver v.1 := ⟨rfl⟩
  change
    infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) v
        (a.1 v ⊗ₜ[K] x) ⟨W, rfl⟩ =
      AbsoluteValue.Completion.map v.1 W.1 (a.1 v) *
        algebraMap L W.Completion x
  exact
    infinitePlaceTensorRingEquivAbove_tmul
      (K := K) (L := L) v ⟨W, rfl⟩ (a.1 v) x

/-- A diagonal extension-field element has its expected concrete
finite component under the ring comparison. -/
theorem finitePlaceTensorRingEquivAboveAdic_tmul_one
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : L) :
    finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w
        ((1 : w.adicCompletion K) ⊗ₜ[K] x) W =
      algebraMap L (W.1.adicCompletion L) x := by
  obtain ⟨u, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  rw [finitePlaceTensorRingEquivAboveAdic_apply_extension,
    finitePlaceLocalTensorDecompositionComponent_tmul]
  simp only [map_one, one_mul,
    finitePlaceExtensionAdicCompletionRingEquiv_toCompletion]
  rfl

/-- A diagonal extension-field element has its expected concrete
archimedean component under the ring comparison. -/
theorem infinitePlaceTensorRingEquivAbove_tmul_one
    (w : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = w})
    (x : L) :
    infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) w
        ((1 : w.Completion) ⊗ₜ[K] x) W =
      algebraMap L W.1.Completion x := by
  rw [infinitePlaceTensorRingEquivAbove_apply]
  change
    (InfinitePlace.Completion.equiv W.1).symm
        (completionTensorDecomposition_left
          w.1 w.isNontrivial
          ((1 : w.1.Completion) ⊗ₜ[K] x)
          (infinitePlaceAboveEquivExtension
            (K := K) (L := L) w W)) =
      algebraMap L W.1.Completion x
  rw [completionTensorDecomposition_left_tmul_apply]
  simp only [map_one, one_mul]
  apply InfinitePlace.Completion.ext
  rfl

/-- The ring comparison carries the diagonal copy of `L` to the
ordinary diagonal adele. -/
theorem relativeAdeleBaseChangeRingEquiv_fieldInclusion
    (x : L) :
    relativeAdeleBaseChangeRingEquiv
        (K := K) (L := L)
        ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] x) =
      algebraMap L (NumberField.AdeleRing (𝓞 L) L) x := by
  change
    relativeAdeleToAdele
        (K := K) (L := L)
        ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] x) =
      algebraMap L (NumberField.AdeleRing (𝓞 L) L) x
  apply Prod.ext
  · funext W
    rw [relativeAdeleToAdele_infinite]
    change
      infinitePlaceTensorRingEquivAbove
          (K := K) (L := L)
          (infinitePlaceBelow (K := K) W)
          ((1 :
            (infinitePlaceBelow
              (K := K) W).Completion) ⊗ₜ[K] x)
          ⟨W, rfl⟩ =
        algebraMap L W.Completion x
    exact infinitePlaceTensorRingEquivAbove_tmul_one
      (K := K) (L := L)
      (infinitePlaceBelow (K := K) W) ⟨W, rfl⟩ x
  · apply DFunLike.coe_injective
    funext W
    rw [relativeAdeleToAdele_finite]
    change
      finitePlaceTensorRingEquivAboveAdic
          (K := K) (L := L)
          (finitePlaceBelow (K := K) W)
          ((1 :
            (finitePlaceBelow
              (K := K) W).adicCompletion K) ⊗ₜ[K] x)
          ⟨W, rfl⟩ =
        algebraMap L (W.adicCompletion L) x
    exact finitePlaceTensorRingEquivAboveAdic_tmul_one
      (K := K) (L := L)
      (finitePlaceBelow (K := K) W) ⟨W, rfl⟩ x

/-- The finite local unit comparison is induced by the corresponding
ring equivalence. -/
theorem finitePlaceTensorUnitsEquivAboveAdic_coe
    (w : HeightOneSpectrum (𝓞 K))
    (x : (w.adicCompletion K ⊗[K] L)ˣ)
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    ((finitePlaceTensorUnitsEquivAboveAdic
        (K := K) (L := L) w x W :
        (W.1.adicCompletion L)ˣ) :
        W.1.adicCompletion L) =
      finitePlaceTensorRingEquivAboveAdic
        (K := K) (L := L) w
        (x : w.adicCompletion K ⊗[K] L) W := by
  obtain ⟨u, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  rw [finitePlaceTensorUnitsEquivAboveAdic_apply_extension,
    finitePlaceTensorRingEquivAboveAdic_apply_extension]
  rfl

/-- The flattened finite unit comparison is induced by the flattened
finite ring comparison. -/
theorem relativeFiniteTensorPiMulEquiv_coe
    (x : ∀ w : HeightOneSpectrum (𝓞 K),
      (w.adicCompletion K ⊗[K] L)ˣ)
    (W : HeightOneSpectrum (𝓞 L)) :
    ((relativeFiniteTensorPiMulEquiv
        (K := K) (L := L) x W :
        (W.adicCompletion L)ˣ) :
        W.adicCompletion L) =
      relativeFiniteTensorPiRingEquiv
        (K := K) (L := L)
        (fun w =>
          (x w : w.adicCompletion K ⊗[K] L)) W := by
  rw [relativeFiniteTensorPiMulEquiv_apply,
    relativeFiniteTensorPiRingEquiv_apply]
  exact finitePlaceTensorUnitsEquivAboveAdic_coe
    (K := K) (L := L)
    (finitePlaceBelow (K := K) W)
    (x (finitePlaceBelow (K := K) W)) ⟨W, rfl⟩

/-- The previously constructed idele comparison is the unit-group map
induced by the ring comparison. -/
theorem relativeIdeleBaseChangeMulEquiv_eq_ringUnits
    (z : RelativeIdeleGroup K L) :
    IdeleGroup.equivAdeleRingUnits
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z) =
      Units.mapEquiv
        (relativeAdeleBaseChangeRingEquiv
          (K := K) (L := L)).toMulEquiv z := by
  apply Units.ext
  apply Prod.ext
  · funext W
    change
      ((IdeleGroup.infiniteComponent W
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L) z) :
          W.Completionˣ) : W.Completion) =
        (relativeAdeleToAdele
          (K := K) (L := L)
          (z : RelativeAdeleRing K L)).1 W
    rfl
  · apply DFunLike.coe_injective
    funext W
    change
      ((((relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z).2 W :
          (W.adicCompletion L)ˣ)) :
          W.adicCompletion L) =
        relativeFiniteTensorPiRingEquiv
          (K := K) (L := L)
          (fun w =>
            relativeAdeleFiniteComponent
              (K := K) (L := L) w
              (z : RelativeAdeleRing K L)) W
    rw [relativeIdeleBaseChangeMulEquiv_finite,
      relativeFiniteIdeleToFiniteIdele_apply]
    exact relativeFiniteTensorPiMulEquiv_coe
      (K := K) (L := L)
      (fun w =>
        RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w z) W

/-- The relative-to-ordinary comparison sends the extension-field
diagonal to the ordinary diagonal idele. -/
@[simp]
theorem relativeIdeleBaseChangeMulEquiv_principalIdele
    (x : Lˣ) :
    relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)
        (RelativeIdeleGroup.principalIdele K L x) =
      IdeleGroup.principalIdele L x := by
  apply Prod.ext
  · apply Units.ext
    funext W
    change
      infinitePlaceTensorUnitsEquivAbove
          (K := K) (L := L)
          (infinitePlaceBelow (K := K) W)
          ((relativeIdeleToLocalData
            (K := K) (L := L)
            (RelativeIdeleGroup.principalIdele K L x)).infinite
              (infinitePlaceBelow (K := K) W))
          ⟨W, rfl⟩ =
        algebraMap L W.Completion (x : L)
    simp only [relativeIdeleToLocalData]
    rw [RelativeIdeleGroup.infiniteComponent_principalIdele,
      infinitePlaceTensorUnitsEquivAbove_localFieldIdeleInclusion]
    simp
  · rw [relativeIdeleBaseChangeMulEquiv_finite]
    apply RestrictedProduct.ext
    intro W
    rw [relativeFiniteIdeleToFiniteIdele_apply,
      relativeFiniteTensorPiMulEquiv_apply]
    change
      finitePlaceTensorUnitsEquivAboveAdic
          (K := K) (L := L)
          (finitePlaceBelow (K := K) W)
          ((relativeIdeleToLocalData
            (K := K) (L := L)
            (RelativeIdeleGroup.principalIdele K L x)).finite
              (finitePlaceBelow (K := K) W))
          ⟨W, rfl⟩ =
        Units.map (FinitePlace.embedding (K := L) W) x
    simp only [relativeIdeleToLocalData]
    rw [RelativeIdeleGroup.finiteComponent_principalIdele,
      finitePlaceTensorUnitsEquivAboveAdic_localFieldIdeleInclusion]

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdealClass
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Extension of ideles and ideal classes

For a finite Galois extension of number fields, scalar extension of the
relative adele algebra followed by the relative-to-ordinary comparison
gives the usual extension map on ideles.  This file descends that map to
idele classes and compares it with extension of fractional ideals and
ideal classes.
-/

open scoped NumberField TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u v w

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [IsGalois K L] in
/-- On a base-field local unit, the finite relative-to-ordinary
comparison is the canonical map to the chosen place above it. -/
theorem finitePlaceTensorUnitsEquivAboveAdic_localIdeleInclusion
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : (w.adicCompletion K)ˣ) :
    finitePlaceTensorUnitsEquivAboveAdic
        (K := K) (L := L) w
        (localIdeleInclusion
          (K := K) (L := L) w x) W =
      Units.map
        (finitePlaceAdicCompletionMap K L w W).toMonoidHom
        x := by
  obtain ⟨a, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  rw [finitePlaceTensorUnitsEquivAboveAdic_apply_extension]
  apply Units.ext
  simp only [Units.coe_map, Units.coe_mapEquiv,
    finitePlaceLocalTensorDecompositionUnitsComponent_coe,
    localIdeleInclusion]
  change
    finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) w a
        (finitePlaceLocalTensorDecompositionComponent
          (K := K) (L := L) w a
          ((x : w.adicCompletion K) ⊗ₜ[K] 1)) =
      finitePlaceAdicCompletionMap K L w
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) w a)
        (x : w.adicCompletion K)
  rw [finitePlaceLocalTensorDecompositionComponent_tmul]
  simp only [map_one, mul_one]
  exact
    finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap
      K L w a (x : w.adicCompletion K)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Local orders under the canonical completion map are multiplied by
the ramification index. -/
theorem localOrder_finitePlaceAdicCompletionMap
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : (w.adicCompletion K)ˣ) :
    (FiniteIdeleGroup.localOrder W.1
      (Units.map
        (finitePlaceAdicCompletionMap K L w W).toMonoidHom
        x)).toAdd =
      (w.asIdeal.ramificationIdx' W.1.asIdeal : ℤ) *
        (FiniteIdeleGroup.localOrder w x).toAdd := by
  rw [FiniteIdeleGroup.localOrder_apply,
    FiniteIdeleGroup.localOrder_apply]
  simp only [Units.coe_map]
  change
    -WithZero.log
        (Valued.v
          (finitePlaceAdicCompletionMap K L w W
            (x : w.adicCompletion K))) =
      (w.asIdeal.ramificationIdx' W.1.asIdeal : ℤ) *
        -WithZero.log (Valued.v (x : w.adicCompletion K))
  rw [finitePlaceAdicCompletionMap_valued, WithZero.log_pow]
  simp

namespace FractionalIdealGroup

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Extension of nonzero fractional ideals along the inclusion of number
fields. -/
noncomputable def extension :
    FractionalIdealGroup K →* FractionalIdealGroup L :=
  Units.map
    (FractionalIdeal.extendedHom L (𝓞 L)).toMonoidHom

omit [FiniteDimensional K L] [IsGalois K L] in
/-- On a prime fractional ideal, extension is the fractional ideal
associated with the mapped integral ideal. -/
theorem extension_prime_val
    (w : HeightOneSpectrum (𝓞 K)) :
    ((extension K L (prime w) : FractionalIdealGroup L) :
      FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
      (w.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) := by
  change FractionalIdeal.extendedHom L (𝓞 L)
      (w.asIdeal :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = _
  exact
    FractionalIdeal.extendedHom_coeIdeal_eq_map
      L (𝓞 L) w.asIdeal

omit [FiniteDimensional K L] [IsGalois K L] in
/-- At a place above `w`, the exponent of the extended prime is the
ramification index. -/
theorem count_extension_prime
    (w : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 L))
    (hW : _root_.finitePlaceBelow (K := K) W = w) :
    FractionalIdeal.count L W
      ((extension K L (prime w) : FractionalIdealGroup L) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
      (w.asIdeal.ramificationIdx' W.asIdeal : ℤ) := by
  let : W.asIdeal.LiesOver w.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal hW.symm
  have hmap :
      w.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot w.ne_bot
  rw [extension_prime_val,
    FractionalIdeal.count_coe L W hmap,
    Ideal.count_associates_factors_eq
      hmap W.isPrime W.ne_bot]
  norm_cast
  rw [←
    Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      w.asIdeal W.asIdeal hmap]
  exact
    (Ideal.ramificationIdx'_eq_ramificationIdx
      w.asIdeal W.asIdeal w.ne_bot).symm

omit [FiniteDimensional K L] [IsGalois K L] in
/-- A prime below a different place has zero exponent after extension. -/
theorem count_extension_prime_ne
    (w : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 L))
    (hW : _root_.finitePlaceBelow (K := K) W ≠ w) :
    FractionalIdeal.count L W
      ((extension K L (prime w) : FractionalIdealGroup L) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) = 0 := by
  have hmap :
      w.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot w.ne_bot
  rw [extension_prime_val,
    FractionalIdeal.count_coe L W hmap,
    Ideal.count_associates_factors_eq
      hmap W.isPrime W.ne_bot]
  norm_cast
  rw [Multiset.count_eq_zero]
  intro hmem
  have hprimes :
      W.asIdeal ∈ w.asIdeal.primesOver (𝓞 L) :=
    (Ideal.mem_primesOver_iff_mem_normalizedFactors
      (𝓞 L) w.ne_bot).2 hmem
  apply hW
  apply HeightOneSpectrum.ext
  rw [_root_.finitePlaceBelow_asIdeal]
  exact hprimes.2.over.symm

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The exponent formula for extension of a fractional ideal presented
by its prime factorization. -/
theorem count_extension_factorization
    (exps : Multiplicative
      (HeightOneSpectrum (𝓞 K) →₀ ℤ))
    (W : HeightOneSpectrum (𝓞 L)) :
    FractionalIdeal.count L W
      ((extension K L
          (factorization exps) : FractionalIdealGroup L) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
      ((_root_.finitePlaceBelow
          (K := K) W).asIdeal.ramificationIdx' W.asIdeal : ℤ) *
        exps.toAdd
          (_root_.finitePlaceBelow (K := K) W) := by
  classical
  change FractionalIdeal.count L W
      (((extension K L)
        (exps.toAdd.prod fun v n =>
          primePowerHom v (Multiplicative.ofAdd n)) :
          FractionalIdealGroup L) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) = _
  rw [Finsupp.prod, map_prod]
  simp only [primePowerHom, MonoidHom.mk'_apply,
    toAdd_ofAdd, map_zpow]
  have hcoe :
      (((∏ v ∈ exps.toAdd.support,
          extension K L (prime v) ^ exps.toAdd v) :
            FractionalIdealGroup L) :
          FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
        ∏ v ∈ exps.toAdd.support,
          (((extension K L (prime v) :
            FractionalIdealGroup L) :
              FractionalIdeal (nonZeroDivisors (𝓞 L)) L) ^
            exps.toAdd v) := by
    simp
  rw [hcoe, FractionalIdeal.count_prod]
  · simp only [FractionalIdeal.count_zpow]
    by_cases hbelow :
        _root_.finitePlaceBelow
          (K := K) W ∈ exps.toAdd.support
    · rw [Finset.sum_eq_single
          (_root_.finitePlaceBelow (K := K) W)]
      · rw [count_extension_prime K L
          (_root_.finitePlaceBelow (K := K) W) W rfl]
        ring
      · intro v hv hne
        rw [count_extension_prime_ne K L v W]
        · simp
        · exact Ne.symm hne
      · exact fun h => (h hbelow).elim
    · have hzero :
          exps.toAdd
            (_root_.finitePlaceBelow (K := K) W) = 0 :=
        Finsupp.notMem_support_iff.mp hbelow
      rw [hzero, mul_zero]
      apply Finset.sum_eq_zero
      intro v hv
      rw [count_extension_prime_ne K L v W]
      · simp
      · intro h
        apply hbelow
        simpa [h] using hv
  · intro v hv
    exact zpow_ne_zero _ (Units.ne_zero
      (extension K L (prime v)))

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Extension multiplies the exponent at `W` by the ramification index
over the place below `W`. -/
theorem count_extension
    (I : FractionalIdealGroup K)
    (W : HeightOneSpectrum (𝓞 L)) :
    FractionalIdeal.count L W
      ((extension K L I : FractionalIdealGroup L) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
      ((_root_.finitePlaceBelow
          (K := K) W).asIdeal.ramificationIdx' W.asIdeal : ℤ) *
        FractionalIdeal.count K
          (_root_.finitePlaceBelow (K := K) W)
          (I : FractionalIdeal
            (nonZeroDivisors (𝓞 K)) K) := by
  obtain ⟨exps, rfl⟩ :=
    factorization_surjective (K := K) I
  rw [count_extension_factorization,
    count_factorization]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Extension of a prime fractional ideal commutes with passage to the
ideal class group. -/
@[simp]
theorem classGroup_mk_extension_prime
    (w : HeightOneSpectrum (𝓞 K)) :
    ClassGroup.mk L (extension K L (prime w)) =
      ClassGroup.extendedHom (𝓞 K) (𝓞 L)
        (ClassGroup.mk K (prime w)) := by
  let w₀ : (Ideal (𝓞 K))⁰ :=
    ⟨w.asIdeal,
      mem_nonZeroDivisors_iff_ne_zero.mpr w.ne_bot⟩
  have hw :
      prime w = FractionalIdeal.mk0 K w₀ := by
    apply Units.ext
    rfl
  rw [hw, ClassGroup.mk_mk0,
    ClassGroup.extendedHom_mk0]
  rw [← ClassGroup.mk_mk0 L
    (ClassGroup.extendedIdeal (𝓞 K) (𝓞 L) w₀)]
  apply congrArg (ClassGroup.mk L)
  apply Units.ext
  exact extension_prime_val K L w

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Extension of arbitrary fractional ideals commutes with passage to
the ideal class group. -/
@[simp]
theorem classGroup_mk_extension
    (I : FractionalIdealGroup K) :
    ClassGroup.mk L (extension K L I) =
      ClassGroup.extendedHom (𝓞 K) (𝓞 L)
        (ClassGroup.mk K I) := by
  obtain ⟨exps, rfl⟩ :=
    factorization_surjective (K := K) I
  change
    ((ClassGroup.mk L).comp (extension K L))
        (factorization exps) =
      ((ClassGroup.extendedHom (𝓞 K) (𝓞 L)).comp
        (ClassGroup.mk K)) (factorization exps)
  rw [factorization, MonoidHom.mk'_apply, Finsupp.prod]
  simp only [map_prod, primePowerHom, MonoidHom.mk'_apply,
    toAdd_ofAdd, MonoidHom.comp_apply, map_zpow,
    classGroup_mk_extension_prime]

end FractionalIdealGroup

namespace ClassGroup

section ExtensionPrincipality

variable
    (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Module.IsTorsionFree A B]
    [IsDedekindDomain A] [IsDedekindDomain B]

/-- If extension of ideal classes is trivial, then the extension of
each integral ideal is principal. -/
theorem ideal_map_isPrincipal_of_extendedHom_eq_one
    (h : extendedHom A B = 1)
    (I : Ideal A) :
    (I.map (algebraMap A B)).IsPrincipal := by
  by_cases hI : I = ⊥
  · subst I
    refine ⟨0, ?_⟩
    simp
  · let I₀ : (Ideal A)⁰ :=
      ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
    have hclass :=
      DFunLike.congr_fun h (mk0 I₀)
    rw [extendedHom_mk0] at hclass
    simp only [MonoidHom.one_apply] at hclass
    have hprincipal :=
      (mk0_eq_one_iff
        (extendedIdeal A B I₀).2).mp hclass
    simpa [extendedIdeal, I₀] using hprincipal

/-- Triviality of the class-group extension map is exactly the
principalization of every integral ideal. -/
theorem extendedHom_eq_one_iff_forall_ideal_map_isPrincipal :
    extendedHom A B = 1 ↔
      ∀ I : Ideal A,
        (I.map (algebraMap A B)).IsPrincipal := by
  constructor
  · intro h I
    exact ideal_map_isPrincipal_of_extendedHom_eq_one A B h I
  · exact extendedHom_eq_one_of_forall_isPrincipal A B

end ExtensionPrincipality

end ClassGroup

namespace IdeleGroup

/-- The usual extension map on ideles, constructed through the relative
tensor-product presentation. -/
noncomputable def extension :
    IdeleGroup K →* IdeleGroup L :=
  relativeIdeleBaseChangeMulEquiv.toMonoidHom.comp
    (RelativeIdeleGroup.inclusion K L)

omit [IsGalois K L] in
theorem extension_infiniteComponent
    (a : IdeleGroup K)
    (W : InfinitePlace L) :
    infiniteComponent W (extension K L a) =
      letI : Algebra.IsIntegral K L :=
        Algebra.IsIntegral.of_finite K L
      let v :=
        _root_.infinitePlaceBelow (K := K) W
      letI : W.1.LiesOver v.1 := ⟨rfl⟩
      Units.map
        (AbsoluteValue.Completion.map v.1 W.1)
        (infiniteComponent v a) := by
  let : Algebra.IsIntegral K L :=
    Algebra.IsIntegral.of_finite K L
  let : Algebra.IsSeparable K L :=
    Algebra.IsSeparable.of_integral K L
  let v :=
    _root_.infinitePlaceBelow (K := K) W
  let : W.1.LiesOver v.1 := ⟨rfl⟩
  apply Units.ext
  change
    (ContinuousMulEquiv.piUnits (extension K L a).1 W :
      W.Completion) = _
  change
    (ContinuousMulEquiv.piUnits
      (_root_.relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)
        (RelativeIdeleGroup.inclusion K L a)).1 W :
      W.Completion) = _
  rw [_root_.relativeIdeleBaseChangeMulEquiv_infinite]
  let f :=
    _root_.relativeInfiniteTensorPiMulEquiv
      (K := K) (L := L)
      ((_root_.relativeIdeleToLocalData
        (K := K) (L := L)
        (RelativeIdeleGroup.inclusion K L a)).infinite)
  change
    (ContinuousMulEquiv.piUnits
      (ContinuousMulEquiv.piUnits.symm f) W :
      W.Completion) = _
  rw [ContinuousMulEquiv.piUnits.apply_symm_apply]
  dsimp only [f]
  rw [_root_.relativeInfiniteTensorPiMulEquiv_apply]
  simp only [_root_.relativeIdeleToLocalData]
  rw [RelativeIdeleGroup.infiniteComponent_inclusion]
  rw [_root_.infinitePlaceTensorUnitsEquivAbove_apply]
  simp only [Units.coe_map]
  change
    _root_.infinitePlaceTensorRingEquivAbove
        (K := K) (L := L) v
        ((infiniteComponent v a : v.Completion) ⊗ₜ[K] (1 : L))
        ⟨W, rfl⟩ =
      AbsoluteValue.Completion.map v.1 W.1
        (infiniteComponent v a : v.Completion)
  simpa only [map_one, mul_one] using
    (_root_.infinitePlaceTensorRingEquivAbove_tmul
      (K := K) (L := L) v ⟨W, rfl⟩
      (infiniteComponent v a : v.Completion) (1 : L))

omit [IsGalois K L] in
/-- The finite component of an extended idele is the canonical local
completion map applied to the component below it. -/
@[simp]
theorem extension_finiteComponent
    (a : IdeleGroup K)
    (W : HeightOneSpectrum (𝓞 L)) :
    finiteComponent W (extension K L a) =
      Units.map
        (finitePlaceAdicCompletionMap K L
          (_root_.finitePlaceBelow (K := K) W)
          ⟨W, rfl⟩).toMonoidHom
        (finiteComponent
          (_root_.finitePlaceBelow (K := K) W) a) := by
  change (extension K L a).2 W = _
  rw [extension, MonoidHom.comp_apply]
  change
    (relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)
      (RelativeIdeleGroup.inclusion K L a)).2 W = _
  rw [
    relativeIdeleBaseChangeMulEquiv_finite,
    _root_.relativeFiniteIdeleToFiniteIdele_apply,
    _root_.relativeFiniteTensorPiMulEquiv_apply]
  change
    _root_.finitePlaceTensorUnitsEquivAboveAdic
        (K := K) (L := L)
        (_root_.finitePlaceBelow (K := K) W)
        ((_root_.relativeIdeleToLocalData
          (K := K) (L := L)
          (RelativeIdeleGroup.inclusion K L a)).finite
            (_root_.finitePlaceBelow (K := K) W))
        ⟨W, rfl⟩ =
      _
  simp only [_root_.relativeIdeleToLocalData]
  rw [RelativeIdeleGroup.finiteComponent_inclusion,
    _root_.finitePlaceTensorUnitsEquivAboveAdic_localIdeleInclusion]

omit [IsGalois K L] in
/-- The local order of an extended idele is multiplied by the
ramification index at the chosen place above. -/
theorem extension_localOrder
    (a : IdeleGroup K)
    (W : HeightOneSpectrum (𝓞 L)) :
    (FiniteIdeleGroup.localOrder W
      (finiteComponent W (extension K L a))).toAdd =
      ((_root_.finitePlaceBelow
          (K := K) W).asIdeal.ramificationIdx' W.asIdeal : ℤ) *
        (FiniteIdeleGroup.localOrder
          (_root_.finitePlaceBelow (K := K) W)
          (finiteComponent
            (_root_.finitePlaceBelow (K := K) W) a)).toAdd := by
  rw [extension_finiteComponent]
  exact
    _root_.localOrder_finitePlaceAdicCompletionMap K L
      (_root_.finitePlaceBelow (K := K) W) ⟨W, rfl⟩
      (finiteComponent
        (_root_.finitePlaceBelow (K := K) W) a)

omit [IsGalois K L] in
/-- The fractional ideal attached to an extended idele is the extension
of the fractional ideal attached to the original idele. -/
theorem fractionalIdeal_extension
    (a : IdeleGroup K) :
    fractionalIdeal (extension K L a) =
      FractionalIdealGroup.extension K L
        (fractionalIdeal a) := by
  apply FractionalIdealGroup.ext_count
  intro W
  rw [FractionalIdealGroup.count_extension]
  change
    FractionalIdeal.count L W
        (((FractionalIdealGroup.factorization (K := L))
          (FiniteIdeleGroup.valuationVector
            (extension K L a).2) : FractionalIdealGroup L) :
          FractionalIdeal
            (nonZeroDivisors (𝓞 L)) L) =
      ((_root_.finitePlaceBelow
          (K := K) W).asIdeal.ramificationIdx' W.asIdeal : ℤ) *
        FractionalIdeal.count K
          (_root_.finitePlaceBelow (K := K) W)
          (((FractionalIdealGroup.factorization (K := K))
            (FiniteIdeleGroup.valuationVector a.2) :
              FractionalIdealGroup K) :
            FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K)
  rw [FractionalIdealGroup.count_factorization,
    FractionalIdealGroup.count_factorization]
  exact extension_localOrder K L a W

omit [IsGalois K L] in
/-- The ideal class attached to an extended idele is the extension of
the ideal class attached to the original idele. -/
theorem idealClass_extension
    (a : IdeleGroup K) :
    idealClass (extension K L a) =
      ClassGroup.extendedHom (𝓞 K) (𝓞 L)
        (idealClass a) := by
  change
    ClassGroup.mk L
        (fractionalIdeal (extension K L a)) =
      ClassGroup.extendedHom (𝓞 K) (𝓞 L)
        (ClassGroup.mk K (fractionalIdeal a))
  rw [fractionalIdeal_extension,
    FractionalIdealGroup.classGroup_mk_extension]

omit [IsGalois K L] in
/-- Extension sends the subgroup defining the ordinary ideal class
quotient into the corresponding subgroup over the extension field. -/
theorem extension_mem_ordinaryIdealClassSubgroup
    {a : IdeleGroup K}
    (ha : a ∈
      integralAtFinitePlaces (K := K) ⊔
        principalSubgroup K) :
    extension K L a ∈
      integralAtFinitePlaces (K := L) ⊔
        principalSubgroup L := by
  change a ∈ ordinaryIdealClassSubgroup at ha
  change extension K L a ∈ ordinaryIdealClassSubgroup
  rw [ordinaryIdealClassSubgroup_eq_ker,
    MonoidHom.mem_ker] at ha ⊢
  rw [idealClass_extension, ha, map_one]

omit [IsGalois K L] in
/-- Extension of a principal idele is the corresponding principal idele
of the extension field. -/
@[simp]
theorem extension_principalIdele (x : Kˣ) :
    extension K L (principalIdele K x) =
      principalIdele L
        (Units.map (algebraMap K L).toMonoidHom x) := by
  rw [extension, MonoidHom.comp_apply,
    RelativeIdeleGroup.inclusion_principalIdele]
  apply Prod.ext
  · apply Units.ext
    funext W
    change
      _root_.infinitePlaceTensorUnitsEquivAbove
          (K := K) (L := L)
          (_root_.infinitePlaceBelow (K := K) W)
          ((_root_.relativeIdeleToLocalData
            (K := K) (L := L)
            (RelativeIdeleGroup.principalIdele K L
              (Units.map (algebraMap K L).toMonoidHom x))).infinite
              (_root_.infinitePlaceBelow (K := K) W))
          ⟨W, rfl⟩ =
        algebraMap L W.Completion
          (algebraMap K L (x : K))
    simp only [_root_.relativeIdeleToLocalData]
    rw [RelativeIdeleGroup.infiniteComponent_principalIdele]
    rw [
      _root_.infinitePlaceTensorUnitsEquivAbove_localFieldIdeleInclusion]
    simp
  · change
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)
        (RelativeIdeleGroup.principalIdele K L
          (Units.map (algebraMap K L).toMonoidHom x))).2 =
        (principalIdele L
          (Units.map (algebraMap K L).toMonoidHom x)).2
    rw [relativeIdeleBaseChangeMulEquiv_finite]
    apply RestrictedProduct.ext
    intro W
    rw [_root_.relativeFiniteIdeleToFiniteIdele_apply,
      _root_.relativeFiniteTensorPiMulEquiv_apply]
    change
      _root_.finitePlaceTensorUnitsEquivAboveAdic
          (K := K) (L := L)
          (_root_.finitePlaceBelow (K := K) W)
          ((_root_.relativeIdeleToLocalData
            (K := K) (L := L)
            (RelativeIdeleGroup.principalIdele K L
              (Units.map (algebraMap K L).toMonoidHom x))).finite
              (_root_.finitePlaceBelow (K := K) W))
          ⟨W, rfl⟩ =
        Units.map (FinitePlace.embedding (K := L) W)
          (Units.map (algebraMap K L).toMonoidHom x)
    simp only [_root_.relativeIdeleToLocalData]
    rw [RelativeIdeleGroup.finiteComponent_principalIdele]
    rw [
      _root_.finitePlaceTensorUnitsEquivAboveAdic_localFieldIdeleInclusion]

/-- Extension of ideles along the identity field extension is the
identity homomorphism. -/
@[simp]
theorem extension_self :
    extension K K = MonoidHom.id (IdeleGroup K) := by
  apply MonoidHom.ext
  intro a
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext W
    change
      infiniteComponent W (extension K K a) =
        infiniteComponent W a
    rw [extension_infiniteComponent]
    dsimp only
    have hmap
        (v : InfinitePlace K)
        (hv : v = W)
        [hov : W.1.LiesOver v.1] :
        Units.map
            (AbsoluteValue.Completion.map v.1 W.1).toMonoidHom
            (infiniteComponent v a) =
          infiniteComponent W a := by
      subst v
      apply Units.ext
      change
        AbsoluteValue.Completion.map W.1 W.1
            (infiniteComponent W a : W.Completion) =
          (infiniteComponent W a : W.Completion)
      exact
        _root_.infinitePlaceCompletionMap_self_apply
          (K := K) W
          (infiniteComponent W a : W.Completion)
    exact
      hmap
        (_root_.infinitePlaceBelow (K := K) W)
        (_root_.infinitePlaceBelow_self (K := K) W)
        (hov := ⟨rfl⟩)
  · apply RestrictedProduct.ext
    intro W
    change
      finiteComponent W (extension K K a) =
        finiteComponent W a
    rw [extension_finiteComponent]
    dsimp only
    have hmap
        (v : HeightOneSpectrum (𝓞 K))
        (hbelow :
          _root_.finitePlaceBelow (K := K) W = v)
        (hv : v = W) :
        Units.map
            (finitePlaceAdicCompletionMap K K v
              ⟨W, hbelow⟩).toMonoidHom
            (finiteComponent v a) =
          finiteComponent W a := by
      subst v
      apply Units.ext
      change
        finitePlaceAdicCompletionMap K K W
            ⟨W,
              _root_.finitePlaceBelow_self
                (K := K) W⟩
            (finiteComponent W a : W.adicCompletion K) =
          (finiteComponent W a : W.adicCompletion K)
      exact
        _root_.finitePlaceAdicCompletionMap_self_apply K W
          (finiteComponent W a : W.adicCompletion K)
    exact
      hmap
        (_root_.finitePlaceBelow (K := K) W)
        rfl
        (_root_.finitePlaceBelow_self (K := K) W)

/-- Extension of ideles is functorial in a tower of finite Galois
extensions. -/
theorem extension_comp
    (M : Type w)
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    [IsGalois K M] [IsGalois M L] :
    (extension M L).comp (extension K M) =
      extension K L := by
  apply MonoidHom.ext
  intro a
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext W
    change
      infiniteComponent W
          (extension M L (extension K M a)) =
        infiniteComponent W (extension K L a)
    rw [extension_infiniteComponent,
      extension_infiniteComponent]
    dsimp only
    rw [extension_infiniteComponent]
    dsimp only
    let V := _root_.infinitePlaceBelow (K := M) W
    let v := _root_.infinitePlaceBelow (K := K) W
    have hmap
        (v' : InfinitePlace K)
        (hv' : v' = v)
        [hVv : V.1.LiesOver v'.1]
        [hWV : W.1.LiesOver V.1]
        [hWv : W.1.LiesOver v.1] :
        Units.map
            (AbsoluteValue.Completion.map V.1 W.1).toMonoidHom
            (Units.map
              (AbsoluteValue.Completion.map v'.1 V.1).toMonoidHom
              (infiniteComponent v' a)) =
          Units.map
            (AbsoluteValue.Completion.map v.1 W.1).toMonoidHom
            (infiniteComponent v a) := by
      subst v'
      apply Units.ext
      change
        AbsoluteValue.Completion.map V.1 W.1
            (AbsoluteValue.Completion.map v.1 V.1
              (infiniteComponent v a : v.Completion)) =
          AbsoluteValue.Completion.map v.1 W.1
            (infiniteComponent v a : v.Completion)
      exact
        _root_.infinitePlaceCompletionMap_comp_apply
          (K := K) (L := L) (M := M) W
          (infiniteComponent v a : v.Completion)
    exact
      hmap
        (_root_.infinitePlaceBelow (K := K) V)
        (_root_.infinitePlaceBelow_infinitePlaceBelow
          (K := K) (M := M) (L := L) W)
        (hVv := ⟨rfl⟩)
        (hWV := ⟨rfl⟩)
        (hWv := ⟨rfl⟩)
  · apply RestrictedProduct.ext
    intro W
    change
      finiteComponent W
          (extension M L (extension K M a)) =
        finiteComponent W (extension K L a)
    rw [extension_finiteComponent,
      extension_finiteComponent]
    dsimp only
    rw [extension_finiteComponent]
    dsimp only
    let V := _root_.finitePlaceBelow (K := M) W
    let v := _root_.finitePlaceBelow (K := K) W
    have hmap
        (v' : HeightOneSpectrum (𝓞 K))
        (hv' : v' = v)
        (hV : _root_.finitePlaceBelow (K := K) V = v')
        (hWV : _root_.finitePlaceBelow (K := M) W = V)
        (hWv : _root_.finitePlaceBelow (K := K) W = v) :
        Units.map
            (finitePlaceAdicCompletionMap M L V
              ⟨W, hWV⟩).toMonoidHom
            (Units.map
              (finitePlaceAdicCompletionMap K M v'
                ⟨V, hV⟩).toMonoidHom
              (finiteComponent v' a)) =
          Units.map
            (finitePlaceAdicCompletionMap K L v
              ⟨W, hWv⟩).toMonoidHom
            (finiteComponent v a) := by
      subst v'
      apply Units.ext
      change
        finitePlaceAdicCompletionMap M L V ⟨W, hWV⟩
            (finitePlaceAdicCompletionMap K M v ⟨V, hV⟩
              (finiteComponent v a : v.adicCompletion K)) =
          finitePlaceAdicCompletionMap K L v ⟨W, hWv⟩
            (finiteComponent v a : v.adicCompletion K)
      exact
        finitePlaceAdicCompletionMap_comp
          K L (M := M) v V W
          hV hWV hWv
          (finiteComponent v a : v.adicCompletion K)
    exact
      hmap
        (_root_.finitePlaceBelow (K := K) V)
        (_root_.finitePlaceBelow_finitePlaceBelow
          (K := K) (M := M) (L := L) W)
        rfl rfl rfl

end IdeleGroup

/-- The usual extension map on idele classes. -/
noncomputable def ideleClassExtension :
    IdeleClassGroup K →* IdeleClassGroup L :=
  QuotientGroup.map
    (IdeleGroup.principalSubgroup K)
    (IdeleGroup.principalSubgroup L)
    (IdeleGroup.extension K L)
    (by
      rintro _ ⟨x, rfl⟩
      exact
        ⟨Units.map (algebraMap K L).toMonoidHom x,
          (IdeleGroup.extension_principalIdele K L x).symm⟩)

omit [IsGalois K L] in
@[simp]
theorem ideleClassExtension_mk (a : IdeleGroup K) :
    ideleClassExtension K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (IdeleGroup.extension K L a) :=
  rfl

/-- Extension of idele classes along the identity field extension is
the identity homomorphism. -/
@[simp]
theorem ideleClassExtension_self :
    ideleClassExtension K K =
      MonoidHom.id (IdeleClassGroup K) := by
  apply MonoidHom.ext
  intro c
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    ideleClassExtension K K
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a
  rw [ideleClassExtension_mk,
    IdeleGroup.extension_self]
  rfl

/-- Extension of idele classes is functorial in a tower of finite
Galois extensions. -/
theorem ideleClassExtension_comp
    (M : Type w)
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    [IsGalois K M] [IsGalois M L] :
    (ideleClassExtension M L).comp
        (ideleClassExtension K M) =
      ideleClassExtension K L := by
  apply MonoidHom.ext
  intro c
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    ideleClassExtension M L
        (ideleClassExtension K M
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      ideleClassExtension K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a)
  rw [ideleClassExtension_mk,
    ideleClassExtension_mk,
    ideleClassExtension_mk]
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (((IdeleGroup.extension M L).comp
          (IdeleGroup.extension K M)) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (IdeleGroup.extension K L a)
  rw [IdeleGroup.extension_comp]

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleClassBaseChange
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Relative and ordinary idele classes

The tensor-product presentation of the ideles of a finite Galois
extension is canonically equivalent to the ordinary restricted-product
presentation.  This file descends that equivalence through principal
ideles and identifies relative class inclusion with the concrete
extension map on ordinary idele classes.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

/-- Scalar extension identifies the relative and ordinary principal
idele subgroups. -/
theorem relativeIdelePrincipalSubgroup_map_baseChange :
    (RelativeIdeleGroup.principalSubgroup K L).map
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L)).toMonoidHom =
      IdeleGroup.principalSubgroup L := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx⟩, rfl⟩
    rw [← hx]
    exact
      ⟨x,
        (relativeIdeleBaseChangeMulEquiv_principalIdele
          (K := K) (L := L) x).symm⟩
  · rintro ⟨x, rfl⟩
    refine
      ⟨RelativeIdeleGroup.principalIdele K L x,
        ⟨x, rfl⟩, ?_⟩
    exact
      relativeIdeleBaseChangeMulEquiv_principalIdele
        (K := K) (L := L) x

/-- Scalar extension identifies the relative presentation of the idele
class group with the ordinary idele class group of the extension field. -/
noncomputable def relativeIdeleClassBaseChangeMulEquiv :
    RelativeIdeleGroup.ClassGroup K L ≃*
      IdeleClassGroup L :=
  QuotientGroup.congr
    (RelativeIdeleGroup.principalSubgroup K L)
    (IdeleGroup.principalSubgroup L)
    (relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L))
    (relativeIdelePrincipalSubgroup_map_baseChange
      (K := K) (L := L))

@[simp]
theorem relativeIdeleClassBaseChangeMulEquiv_mk
    (z : RelativeIdeleGroup K L) :
    relativeIdeleClassBaseChangeMulEquiv
        (K := K) (L := L)
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) z) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z) :=
  rfl

/-- Under the relative-to-ordinary comparison, relative class inclusion
is the concrete extension map on ordinary idele classes. -/
@[simp]
theorem relativeIdeleClassBaseChangeMulEquiv_classInclusion
    (c : IdeleClassGroup K) :
    relativeIdeleClassBaseChangeMulEquiv
        (K := K) (L := L)
        (RelativeIdeleGroup.classInclusion K L c) =
      ideleClassExtension K L c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  rfl

/-- Homomorphism form of the compatibility between relative class
inclusion and ordinary idele-class extension. -/
theorem relativeIdeleClassBaseChange_comp_classInclusion :
    (relativeIdeleClassBaseChangeMulEquiv
        (K := K) (L := L)).toMonoidHom.comp
      (RelativeIdeleGroup.classInclusion K L) =
        ideleClassExtension K L := by
  ext c
  exact
    relativeIdeleClassBaseChangeMulEquiv_classInclusion
      (K := K) (L := L) c

end

end
