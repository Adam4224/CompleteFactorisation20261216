-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0053
public import DZ436.P0111
public import DZ436.P0058
public import DZ436.P0112
public import DZ436.P0062
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import DZ436.P0101
public import DZ436.P0065

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.TowerBaseChange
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
# The fixed-bottom tower model and the actual intermediate-field model

For a tower `K ⊂ M ⊂ L`, `IdeleClassTower` presents the ideles of `L`
as units of `(𝔸_K ⊗[K] M) ⊗[M] L`.  Here we compare that presentation
with the actual relative idele group `𝔸_M ⊗[M] L`, by passing through
the ordinary ideles of `L`.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u

variable
    (K M L : Type u)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]

-- These canonical commutativity proofs are local to the imported tower
-- module; retain them here for the quotient-group instances.
local instance
    towerBaseChange_towerRelativeIdeleGroupIsMulCommutative
    (A B C : Type u) [Field A] [NumberField A]
    [Field B] [Field C] [Algebra A B] [Algebra B C] :
    IsMulCommutative (TowerRelativeIdeleGroup A B C) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance
    towerBaseChange_relativeIdeleClassGroupIsMulCommutative
    (A B : Type u) [Field A] [NumberField A]
    [Field B] [Algebra A B] :
    IsMulCommutative (RelativeIdeleGroup.ClassGroup A B) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance towerBaseChange_ideleClassGroupIsMulCommutative
    (A : Type u) [Field A] [NumberField A] :
    IsMulCommutative (IdeleClassGroup A) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

section RingComparison

/-- The ring-level relative-to-ordinary comparison, regarded as an
equivalence of `M`-algebras. -/
noncomputable def intermediateRelativeAdeleBaseChangeAlgEquiv :
    RelativeAdeleRing K M ≃ₐ[M]
      NumberField.AdeleRing (𝓞 M) M :=
  AlgEquiv.ofRingEquiv
    (f := relativeAdeleBaseChangeRingEquiv
      (K := K) (L := M))
    (by
      intro m
      change
        relativeAdeleBaseChangeRingEquiv
            (K := K) (L := M)
            ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] m) =
          algebraMap M
            (NumberField.AdeleRing (𝓞 M) M) m
      exact relativeAdeleBaseChangeRingEquiv_fieldInclusion
        (K := K) (L := M) m)

/-- Extend the intermediate adele-ring comparison along `M → L`. -/
noncomputable def towerActualRelativeAdeleRingEquiv :
    TowerRelativeAdeleRing K M L ≃+*
      RelativeAdeleRing M L :=
  (Algebra.TensorProduct.congr
    (intermediateRelativeAdeleBaseChangeAlgEquiv K M)
    (AlgEquiv.refl : L ≃ₐ[M] L)).toRingEquiv

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in
@[simp]
theorem towerActualRelativeAdeleRingEquiv_tmul
    (b : RelativeAdeleRing K M)
    (x : L) :
    towerActualRelativeAdeleRingEquiv K M L (b ⊗ₜ[M] x) =
      intermediateRelativeAdeleBaseChangeAlgEquiv K M b ⊗ₜ[M] x :=
  rfl

omit [NumberField L] [FiniteDimensional M L] in
/-- Passing from the fixed-bottom tower presentation to the actual
relative adele ring over the intermediate field intertwines
conjugation by an automorphism of the top field. -/
theorem towerActualRelativeAdeleRingEquiv_unflatten_conjugation
    (σ : L ≃ₐ[M] L)
    (z : RelativeAdeleRing K L) :
    towerActualRelativeAdeleRingEquiv K M L
        (towerRelativeAdeleUnflatten K M L
          (RelativeIdeleGroup.conjugation K L
            (σ.restrictScalars K) z)) =
      RelativeIdeleGroup.conjugation M L σ
        (towerActualRelativeAdeleRingEquiv K M L
          (towerRelativeAdeleUnflatten K M L z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
      simp [RelativeIdeleGroup.conjugation_tmul,
        towerRelativeAdeleUnflatten_tmul,
        bottomAdeleToTower_apply, topFieldToTower_apply,
        towerActualRelativeAdeleRingEquiv_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy =>
      simp only [map_add, hx, hy]

private theorem relativeAdeleBaseChangeRingEquiv_tower_finiteComponent
    (z : TowerRelativeAdeleRing K M L)
    (W : HeightOneSpectrum (𝓞 L)) :
    (relativeAdeleBaseChangeRingEquiv
        (K := M) (L := L)
        (towerActualRelativeAdeleRingEquiv K M L z)).2 W =
      (relativeAdeleBaseChangeRingEquiv
        (K := K) (L := L)
        (towerRelativeAdeleRingEquiv K M L z)).2 W := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add]
      change
        (relativeAdeleBaseChangeRingEquiv
            (towerActualRelativeAdeleRingEquiv K M L z₁)).2 W +
          (relativeAdeleBaseChangeRingEquiv
            (towerActualRelativeAdeleRingEquiv K M L z₂)).2 W =
        (relativeAdeleBaseChangeRingEquiv
            (towerRelativeAdeleRingEquiv K M L z₁)).2 W +
          (relativeAdeleBaseChangeRingEquiv
            (towerRelativeAdeleRingEquiv K M L z₂)).2 W
      exact congrArg₂ (· + ·) hz₁ hz₂
  | tmul b x =>
      induction b using TensorProduct.inductionOn with
      | add b₁ b₂ hb₁ hb₂ =>
          simp only [TensorProduct.add_tmul, map_add]
          change
            (relativeAdeleBaseChangeRingEquiv
                (towerActualRelativeAdeleRingEquiv K M L
                  (b₁ ⊗ₜ[M] x))).2 W +
              (relativeAdeleBaseChangeRingEquiv
                (towerActualRelativeAdeleRingEquiv K M L
                  (b₂ ⊗ₜ[M] x))).2 W =
            (relativeAdeleBaseChangeRingEquiv
                (towerRelativeAdeleRingEquiv K M L
                  (b₁ ⊗ₜ[M] x))).2 W +
              (relativeAdeleBaseChangeRingEquiv
                (towerRelativeAdeleRingEquiv K M L
                  (b₂ ⊗ₜ[M] x))).2 W
          exact congrArg₂ (· + ·) hb₁ hb₂
      | tmul a m =>
          have hflatten :
              towerRelativeAdeleRingEquiv K M L
                  ((a ⊗ₜ[K] m) ⊗ₜ[M] x) =
                a ⊗ₜ[K] (algebraMap M L m * x) := by
            change
              towerRelativeAdeleFlatten K M L
                  ((a ⊗ₜ[K] m) ⊗ₜ[M] x) =
                a ⊗ₜ[K] (algebraMap M L m * x)
            rw [
              towerRelativeAdeleFlatten_tmul,
              intermediateAdeleInclusion_tmul,
              topFieldToOneStep_apply,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          let V := finitePlaceBelow (K := M) W
          let v := finitePlaceBelow (K := K) W
          have hv :
              finitePlaceBelow (K := K) V = v :=
            finitePlaceBelow_finitePlaceBelow
              (K := K) (M := M) (L := L) W
          have hcomponent
              (v' : HeightOneSpectrum (𝓞 K))
              (hv' : v' = v)
              (hV : finitePlaceBelow (K := K) V = v')
              (hWV : finitePlaceBelow (K := M) W = V)
              (hWv : finitePlaceBelow (K := K) W = v) :
              finitePlaceAdicCompletionMap M L V ⟨W, hWV⟩
                    (finitePlaceAdicCompletionMap K M v' ⟨V, hV⟩
                        (a.2 v') *
                      algebraMap M (V.adicCompletion M) m) *
                  algebraMap L (W.adicCompletion L) x =
                finitePlaceAdicCompletionMap K L v ⟨W, hWv⟩
                    (a.2 v) *
                  algebraMap L (W.adicCompletion L)
                    (algebraMap M L m * x) := by
            subst v'
            have hm :
                finitePlaceAdicCompletionMap M L V ⟨W, hWV⟩
                    (algebraMap M (V.adicCompletion M) m) =
                  algebraMap L (W.adicCompletion L)
                    (algebraMap M L m) := by
              change
                finitePlaceAdicCompletionMap M L V ⟨W, hWV⟩
                    (m : V.adicCompletion M) =
                  (algebraMap M L m : W.adicCompletion L)
              exact
                finitePlaceAdicCompletionMap_coe M L
                  V ⟨W, hWV⟩ m
            rw [map_mul,
              finitePlaceAdicCompletionMap_comp K L (M := M) v V W
                hV hWV hWv,
              hm,
              map_mul, mul_assoc]
          rw [towerActualRelativeAdeleRingEquiv_tmul, hflatten]
          rw [
            relativeAdeleBaseChangeRingEquiv_finiteComponent_tmul
              (K := M) (L := L)]
          change
            finitePlaceAdicCompletionMap M L V ⟨W, rfl⟩
                ((relativeAdeleBaseChangeRingEquiv
                  (K := K) (L := M) (a ⊗ₜ[K] m)).2 V) *
              algebraMap L (W.adicCompletion L) x =
            (relativeAdeleBaseChangeRingEquiv
              (K := K) (L := L)
              (a ⊗ₜ[K] (algebraMap M L m * x))).2 W
          rw [
            relativeAdeleBaseChangeRingEquiv_finiteComponent_tmul
              (K := K) (L := M),
            relativeAdeleBaseChangeRingEquiv_finiteComponent_tmul
              (K := K) (L := L)]
          exact hcomponent
            (finitePlaceBelow (K := K) V) hv rfl rfl rfl

private theorem relativeAdeleBaseChangeRingEquiv_tower_infiniteComponent
    (z : TowerRelativeAdeleRing K M L)
    (W : InfinitePlace L) :
    (relativeAdeleBaseChangeRingEquiv
        (K := M) (L := L)
        (towerActualRelativeAdeleRingEquiv K M L z)).1 W =
      (relativeAdeleBaseChangeRingEquiv
        (K := K) (L := L)
        (towerRelativeAdeleRingEquiv K M L z)).1 W := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add]
      change
        (relativeAdeleBaseChangeRingEquiv
            (towerActualRelativeAdeleRingEquiv K M L z₁)).1 W +
          (relativeAdeleBaseChangeRingEquiv
            (towerActualRelativeAdeleRingEquiv K M L z₂)).1 W =
        (relativeAdeleBaseChangeRingEquiv
            (towerRelativeAdeleRingEquiv K M L z₁)).1 W +
          (relativeAdeleBaseChangeRingEquiv
            (towerRelativeAdeleRingEquiv K M L z₂)).1 W
      exact congrArg₂ (· + ·) hz₁ hz₂
  | tmul b x =>
      induction b using TensorProduct.inductionOn with
      | add b₁ b₂ hb₁ hb₂ =>
          simp only [TensorProduct.add_tmul, map_add]
          change
            (relativeAdeleBaseChangeRingEquiv
                (towerActualRelativeAdeleRingEquiv K M L
                  (b₁ ⊗ₜ[M] x))).1 W +
              (relativeAdeleBaseChangeRingEquiv
                (towerActualRelativeAdeleRingEquiv K M L
                  (b₂ ⊗ₜ[M] x))).1 W =
            (relativeAdeleBaseChangeRingEquiv
                (towerRelativeAdeleRingEquiv K M L
                  (b₁ ⊗ₜ[M] x))).1 W +
              (relativeAdeleBaseChangeRingEquiv
                (towerRelativeAdeleRingEquiv K M L
                  (b₂ ⊗ₜ[M] x))).1 W
          exact congrArg₂ (· + ·) hb₁ hb₂
      | tmul a m =>
          have hflatten :
              towerRelativeAdeleRingEquiv K M L
                  ((a ⊗ₜ[K] m) ⊗ₜ[M] x) =
                a ⊗ₜ[K] (algebraMap M L m * x) := by
            change
              towerRelativeAdeleFlatten K M L
                  ((a ⊗ₜ[K] m) ⊗ₜ[M] x) =
                a ⊗ₜ[K] (algebraMap M L m * x)
            rw [
              towerRelativeAdeleFlatten_tmul,
              intermediateAdeleInclusion_tmul,
              topFieldToOneStep_apply,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          let V := infinitePlaceBelow (K := M) W
          let v := infinitePlaceBelow (K := K) W
          have hv :
              infinitePlaceBelow (K := K) V = v :=
            infinitePlaceBelow_infinitePlaceBelow
              (K := K) (M := M) (L := L) W
          have hcomponent
              (v' : InfinitePlace K)
              (hv' : v' = v)
              [hVv : V.1.LiesOver v'.1]
              [hWV : W.1.LiesOver V.1]
              [hWv : W.1.LiesOver v.1] :
              AbsoluteValue.Completion.map V.1 W.1
                    (AbsoluteValue.Completion.map v'.1 V.1 (a.1 v') *
                      algebraMap M V.Completion m) *
                  algebraMap L W.Completion x =
                AbsoluteValue.Completion.map v.1 W.1 (a.1 v) *
                  algebraMap L W.Completion
                    (algebraMap M L m * x) := by
            subst v'
            have hm :
                AbsoluteValue.Completion.map V.1 W.1
                    (algebraMap M V.Completion m) =
                  algebraMap L W.Completion
                    (algebraMap M L m) := by
              rw [InfinitePlace.Completion.algebraMap_apply V,
                AbsoluteValue.Completion.map_coe, InfinitePlace.Completion.algebraMap_apply W]
              simp [WithAbs.algebraMap_left_apply, WithAbs.algebraMap_right_apply]
            rw [map_mul,
              infinitePlaceCompletionMap_comp_apply
                (K := K) (M := M) (L := L) W,
              hm,
              map_mul, mul_assoc]
          let : V.1.LiesOver v.1 :=
            ⟨congrArg (fun q : InfinitePlace K => q.1)
              hv⟩
          let : W.1.LiesOver V.1 := ⟨rfl⟩
          let : W.1.LiesOver v.1 := ⟨rfl⟩
          rw [towerActualRelativeAdeleRingEquiv_tmul, hflatten]
          rw [
            relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul
              (K := M) (L := L)]
          change
            AbsoluteValue.Completion.map V.1 W.1
                ((relativeAdeleBaseChangeRingEquiv
                  (K := K) (L := M) (a ⊗ₜ[K] m)).1 V) *
              algebraMap L W.Completion x =
            _
          rw [
            relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul
              (K := K) (L := M),
            relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul
              (K := K) (L := L)]
          exact hcomponent
            (infinitePlaceBelow (K := K) V) hv
            (hVv := ⟨rfl⟩)
            (hWV := ⟨rfl⟩)
            (hWv := ⟨rfl⟩)

/-- Passing from the fixed-bottom tower presentation to ordinary adeles
is independent of whether one first changes to the actual relative
presentation over the intermediate field. -/
theorem relativeAdeleBaseChangeRingEquiv_tower
    (z : TowerRelativeAdeleRing K M L) :
    relativeAdeleBaseChangeRingEquiv
        (K := M) (L := L)
        (towerActualRelativeAdeleRingEquiv K M L z) =
      relativeAdeleBaseChangeRingEquiv
        (K := K) (L := L)
        (towerRelativeAdeleRingEquiv K M L z) := by
  apply Prod.ext
  · funext W
    exact
      relativeAdeleBaseChangeRingEquiv_tower_infiniteComponent
        K M L z W
  · apply DFunLike.coe_injective
    funext W
    exact
      relativeAdeleBaseChangeRingEquiv_tower_finiteComponent
        K M L z W

end RingComparison

section IdeleComparison

section ViaOrdinary

/-- The comparison through ordinary ideles, recording the compatibility
with the original fixed-bottom flattening construction. -/
noncomputable def towerRelativeIdeleViaOrdinaryMulEquiv :
    TowerRelativeIdeleGroup K M L ≃*
      RelativeIdeleGroup M L :=
  (towerRelativeIdeleEquiv K M L).trans
    ((relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)).trans
      (relativeIdeleBaseChangeMulEquiv
        (K := M) (L := L)).symm)

omit [FiniteDimensional K M] in
@[simp]
theorem towerRelativeIdeleViaOrdinaryMulEquiv_apply
    (a : TowerRelativeIdeleGroup K M L) :
    towerRelativeIdeleViaOrdinaryMulEquiv K M L a =
      (relativeIdeleBaseChangeMulEquiv
        (K := M) (L := L)).symm
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L)
          (towerRelativeIdeleEquiv K M L a)) :=
  rfl

end ViaOrdinary

/-- The fixed-bottom tower presentation of the ideles of `L` is
canonically equivalent to the actual relative idele group over `M`,
using the underlying adele-ring scalar-extension equivalence. -/
noncomputable def towerRelativeIdeleBaseChangeMulEquiv :
    TowerRelativeIdeleGroup K M L ≃*
      RelativeIdeleGroup M L :=
  Units.mapEquiv
    (towerActualRelativeAdeleRingEquiv K M L).toMulEquiv

/-- The ring-level tower coherence identifies the direct
tower-to-actual comparison with the comparison through ordinary ideles. -/
theorem towerRelativeIdeleBaseChangeMulEquiv_eq_viaOrdinary
    (a : TowerRelativeIdeleGroup K M L) :
    towerRelativeIdeleBaseChangeMulEquiv K M L a =
      towerRelativeIdeleViaOrdinaryMulEquiv K M L a := by
  apply
    (relativeIdeleBaseChangeMulEquiv
      (K := M) (L := L)).injective
  rw [towerRelativeIdeleViaOrdinaryMulEquiv_apply,
    (relativeIdeleBaseChangeMulEquiv
      (K := M) (L := L)).apply_symm_apply]
  apply (IdeleGroup.equivAdeleRingUnits (K := L)).injective
  rw [relativeIdeleBaseChangeMulEquiv_eq_ringUnits
      (K := M) (L := L),
    relativeIdeleBaseChangeMulEquiv_eq_ringUnits
      (K := K) (L := L)]
  apply Units.ext
  exact
    relativeAdeleBaseChangeRingEquiv_tower
      K M L (a : TowerRelativeAdeleRing K M L)

/-- Scalar extension from the tower presentation to ordinary ideles is
the same along the direct and intermediate-field routes. -/
theorem relativeIdeleBaseChangeMulEquiv_tower
    (a : TowerRelativeIdeleGroup K M L) :
    relativeIdeleBaseChangeMulEquiv
        (K := M) (L := L)
        (towerRelativeIdeleBaseChangeMulEquiv K M L a) =
      relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)
        (towerRelativeIdeleEquiv K M L a) := by
  rw [towerRelativeIdeleBaseChangeMulEquiv_eq_viaOrdinary,
    towerRelativeIdeleViaOrdinaryMulEquiv_apply,
    (relativeIdeleBaseChangeMulEquiv
      (K := M) (L := L)).apply_symm_apply]

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in
/-- The comparison preserves the diagonal copy of `Lˣ`. -/
@[simp]
theorem towerRelativeIdeleBaseChangeMulEquiv_principalIdele
    (x : Lˣ) :
    towerRelativeIdeleBaseChangeMulEquiv K M L
        (TowerRelativeIdeleGroup.principalIdele K M L x) =
      RelativeIdeleGroup.principalIdele M L x := by
  apply Units.ext
  change
    towerActualRelativeAdeleRingEquiv K M L
        ((1 : RelativeAdeleRing K M) ⊗ₜ[M] (x : L)) =
      (1 : NumberField.AdeleRing (𝓞 M) M) ⊗ₜ[M] (x : L)
  rw [towerActualRelativeAdeleRingEquiv_tmul]
  simp

omit [NumberField L] [FiniteDimensional M L] in
/-- The tower-to-actual comparison transports the restricted
bottom-field conjugation to conjugation over the intermediate field. -/
theorem towerRelativeIdeleBaseChangeMulEquiv_unflatten_conjugation
    (σ : L ≃ₐ[M] L)
    (a : RelativeIdeleGroup K L) :
    towerRelativeIdeleBaseChangeMulEquiv K M L
        ((towerRelativeIdeleEquiv K M L).symm
          (RelativeIdeleGroup.conjugationIdele K L
            (σ.restrictScalars K) a)) =
      RelativeIdeleGroup.conjugationIdele M L σ
        (towerRelativeIdeleBaseChangeMulEquiv K M L
          ((towerRelativeIdeleEquiv K M L).symm a)) := by
  apply Units.ext
  exact
    towerActualRelativeAdeleRingEquiv_unflatten_conjugation
      K M L σ (a : RelativeAdeleRing K L)

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in
/-- Extending an idele from the intermediate relative adele ring into
the tower and then passing to the actual `M`-relative presentation is
the ordinary relative class-field-theoretic inclusion. -/
theorem towerRelativeIdeleBaseChangeMulEquiv_includeLeft
    (a : RelativeIdeleGroup K M) :
    towerRelativeIdeleBaseChangeMulEquiv K M L
        (Units.map
          (Algebra.TensorProduct.includeLeft
            (R := M) (S := M)
            (A := RelativeAdeleRing K M) (B := L)).toRingHom a) =
      RelativeIdeleGroup.inclusion M L
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := M) a) := by
  apply Units.ext
  change
    towerActualRelativeAdeleRingEquiv K M L
        ((a : RelativeAdeleRing K M) ⊗ₜ[M] (1 : L)) =
      ((IdeleGroup.equivAdeleRingUnits (K := M)
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := M) a) :
        (NumberField.AdeleRing (𝓞 M) M)ˣ) :
          NumberField.AdeleRing (𝓞 M) M) ⊗ₜ[M] (1 : L)
  rw [towerActualRelativeAdeleRingEquiv_tmul]
  congr 1
  simpa [intermediateRelativeAdeleBaseChangeAlgEquiv] using
    congrArg Units.val
      (relativeIdeleBaseChangeMulEquiv_eq_ringUnits
        (K := K) (L := M) a).symm

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in
/-- The comparison maps tower principal ideles exactly onto the actual
relative principal-ideles subgroup over `M`. -/
theorem towerPrincipalSubgroup_map_baseChange :
    (TowerRelativeIdeleGroup.principalSubgroup K M L).map
        (towerRelativeIdeleBaseChangeMulEquiv K M L) =
      RelativeIdeleGroup.principalSubgroup M L := by
  rw [TowerRelativeIdeleGroup.principalSubgroup,
    RelativeIdeleGroup.principalSubgroup,
    MonoidHom.map_range]
  congr 1
  ext x
  exact congrArg Units.val
    (towerRelativeIdeleBaseChangeMulEquiv_principalIdele
      K M L x)

/-- The fixed-bottom tower class group is canonically the actual
relative idele class group of `L/M`. -/
noncomputable def towerRelativeIdeleClassBaseChangeMulEquiv :
    TowerRelativeIdeleGroup.ClassGroup K M L ≃*
      RelativeIdeleGroup.ClassGroup M L :=
  QuotientGroup.congr
    (TowerRelativeIdeleGroup.principalSubgroup K M L)
    (RelativeIdeleGroup.principalSubgroup M L)
    (towerRelativeIdeleBaseChangeMulEquiv K M L)
    (towerPrincipalSubgroup_map_baseChange K M L)

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in
@[simp]
theorem towerRelativeIdeleClassBaseChangeMulEquiv_mk
    (a : TowerRelativeIdeleGroup K M L) :
    towerRelativeIdeleClassBaseChangeMulEquiv K M L
        (QuotientGroup.mk'
          (TowerRelativeIdeleGroup.principalSubgroup K M L) a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup M L)
        (towerRelativeIdeleBaseChangeMulEquiv K M L a) :=
  rfl

/-- Scalar extension from a fixed-bottom tower class group to the
ordinary top-field idele class group is independent of the intermediate
presentation. -/
theorem relativeIdeleClassBaseChangeMulEquiv_tower
    (c : RelativeIdeleGroup.ClassGroup K L) :
    relativeIdeleClassBaseChangeMulEquiv
        (K := M) (L := L)
        (towerRelativeIdeleClassBaseChangeMulEquiv K M L
          ((TowerRelativeIdeleGroup.classGroupEquiv
            K M L).symm c)) =
      relativeIdeleClassBaseChangeMulEquiv
        (K := K) (L := L) c := by
  obtain ⟨d, hd⟩ :=
    (TowerRelativeIdeleGroup.classGroupEquiv
      K M L).surjective c
  rw [← hd]
  rw [(TowerRelativeIdeleGroup.classGroupEquiv
    K M L).symm_apply_apply]
  refine QuotientGroup.induction_on d ?_
  intro a
  change
    QuotientGroup.mk' (IdeleGroup.principalSubgroup L)
        (relativeIdeleBaseChangeMulEquiv
          (K := M) (L := L)
          (towerRelativeIdeleBaseChangeMulEquiv K M L a)) =
      QuotientGroup.mk' (IdeleGroup.principalSubgroup L)
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L)
          (towerRelativeIdeleEquiv K M L a))
  exact
    congrArg
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L))
      (relativeIdeleBaseChangeMulEquiv_tower K M L a)

omit [NumberField L] [FiniteDimensional M L] in
/-- The class-group comparison transports the Galois action obtained
by restricting scalars from the bottom field to the natural action
over the intermediate field. -/
theorem towerRelativeIdeleClassBaseChangeMulEquiv_smul
    (σ : L ≃ₐ[M] L)
    (c : RelativeIdeleGroup.ClassGroup K L) :
    towerRelativeIdeleClassBaseChangeMulEquiv K M L
        ((TowerRelativeIdeleGroup.classGroupEquiv K M L).symm
          ((σ.restrictScalars K) • c)) =
      σ •
        towerRelativeIdeleClassBaseChangeMulEquiv K M L
          ((TowerRelativeIdeleGroup.classGroupEquiv K M L).symm c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup M L)
        (towerRelativeIdeleBaseChangeMulEquiv K M L
          ((towerRelativeIdeleEquiv K M L).symm
            (RelativeIdeleGroup.conjugationIdele K L
              (σ.restrictScalars K) a))) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup M L)
        (RelativeIdeleGroup.conjugationIdele M L σ
          (towerRelativeIdeleBaseChangeMulEquiv K M L
            ((towerRelativeIdeleEquiv K M L).symm a)))
  exact congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup M L))
    (towerRelativeIdeleBaseChangeMulEquiv_unflatten_conjugation
      K M L σ a)

end IdeleComparison

section NormComparison

/-- The actual finite component of the tower model after the
intermediate adele-ring comparison. -/
noncomputable def towerActualFiniteComponent
    (W : HeightOneSpectrum (𝓞 M)) :
    TowerRelativeIdeleGroup K M L →*
      (W.adicCompletion M ⊗[M] L)ˣ :=
  Units.map
    (Algebra.TensorProduct.map
      ((finiteAdeleComponentAlgHom W).comp
        (intermediateRelativeAdeleBaseChangeAlgEquiv
          K M).toAlgHom)
      (AlgHom.id M L)).toRingHom

/-- The actual archimedean component of the tower model after the
intermediate adele-ring comparison. -/
noncomputable def towerActualInfiniteComponent
    (W : InfinitePlace M) :
    TowerRelativeIdeleGroup K M L →*
      (W.Completion ⊗[M] L)ˣ :=
  Units.map
    (Algebra.TensorProduct.map
      ((infiniteAdeleComponentAlgHom W).comp
        (intermediateRelativeAdeleBaseChangeAlgEquiv
          K M).toAlgHom)
      (AlgHom.id M L)).toRingHom

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in
/-- Finite-component identification for the norm-compatible tower
comparison. -/
@[simp]
theorem towerRelativeIdeleBaseChangeMulEquiv_finiteComponent
    (W : HeightOneSpectrum (𝓞 M))
    (a : TowerRelativeIdeleGroup K M L) :
    RelativeIdeleGroup.finiteComponent
        (K := M) (L := L) W
        (towerRelativeIdeleBaseChangeMulEquiv K M L a) =
      towerActualFiniteComponent K M L W a := by
  apply Units.ext
  change
    relativeAdeleFiniteComponent
        (K := M) (L := L) W
        (towerActualRelativeAdeleRingEquiv K M L
          (a : TowerRelativeAdeleRing K M L)) =
      Algebra.TensorProduct.map
        ((finiteAdeleComponentAlgHom W).comp
          (intermediateRelativeAdeleBaseChangeAlgEquiv
            K M).toAlgHom)
        (AlgHom.id M L)
        (a : TowerRelativeAdeleRing K M L)
  induction (a : TowerRelativeAdeleRing K M L) using
      TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul b x =>
      simp [towerActualRelativeAdeleRingEquiv_tmul,
        relativeAdeleFiniteComponent_tmul]

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in
/-- Archimedean-component identification for the norm-compatible tower
comparison. -/
@[simp]
theorem towerRelativeIdeleBaseChangeMulEquiv_infiniteComponent
    (W : InfinitePlace M)
    (a : TowerRelativeIdeleGroup K M L) :
    RelativeIdeleGroup.infiniteComponent
        (K := M) (L := L) W
        (towerRelativeIdeleBaseChangeMulEquiv K M L a) =
      towerActualInfiniteComponent K M L W a := by
  apply Units.ext
  change
    relativeAdeleInfiniteComponent
        (K := M) (L := L) W
        (towerActualRelativeAdeleRingEquiv K M L
          (a : TowerRelativeAdeleRing K M L)) =
      Algebra.TensorProduct.map
        ((infiniteAdeleComponentAlgHom W).comp
          (intermediateRelativeAdeleBaseChangeAlgEquiv
            K M).toAlgHom)
        (AlgHom.id M L)
        (a : TowerRelativeAdeleRing K M L)
  induction (a : TowerRelativeAdeleRing K M L) using
      TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul b x =>
      simp [towerActualRelativeAdeleRingEquiv_tmul,
        relativeAdeleInfiniteComponent_tmul]

/-- Evaluation of the fixed-bottom relative adele ring at one exact
finite extension of a place of `K`, as an `M`-algebra map. -/
noncomputable def towerIntermediateFiniteComponentAlgHom
    (w : HeightOneSpectrum (𝓞 K))
    (uM : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) M) :
    RelativeAdeleRing K M →ₐ[M] uM.1.Completion := by
  let f : RelativeAdeleRing K M →+* uM.1.Completion :=
    (finitePlaceLocalTensorDecompositionComponentRingHom
      (K := K) (L := M) w uM).comp
        (relativeAdeleFiniteComponent
          (K := K) (L := M) w).toRingHom
  exact
    { f with
      commutes' := by
        intro m
        change
          finitePlaceLocalTensorDecompositionComponent
              (K := K) (L := M) w uM
              (relativeAdeleFiniteComponent
                (K := K) (L := M) w
                ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] m)) =
            algebraMap M uM.1.Completion m
        rw [relativeAdeleFiniteComponent_tmul,
          finitePlaceLocalTensorDecompositionComponent_tmul]
        have hOne :
            ((1 : NumberField.AdeleRing (𝓞 K) K).2 w) = 1 :=
          rfl
        rw [hOne, map_one, map_one, one_mul]
        rfl }

/-- The local tensor component of a tower idele at an exact finite
extension place of `M`. -/
noncomputable def towerIntermediateFiniteComponent
    (w : HeightOneSpectrum (𝓞 K))
    (uM : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) M) :
    TowerRelativeIdeleGroup K M L →*
      (uM.1.Completion ⊗[M] L)ˣ :=
  Units.map
    (Algebra.TensorProduct.map
      (towerIntermediateFiniteComponentAlgHom K M w uM)
      (AlgHom.id M L)).toRingHom

/-- Evaluation of a relative idele over `K` at the same exact finite
extension place of `M`. -/
noncomputable def intermediateFiniteComponent
    (w : HeightOneSpectrum (𝓞 K))
    (uM : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) M) :
    RelativeIdeleGroup K M →* uM.1.Completionˣ :=
  Units.map
    (towerIntermediateFiniteComponentAlgHom K M w uM).toRingHom

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L] in
/-- Determinant norm commutes with the exact finite-place component of
the fixed-bottom tower model. -/
theorem towerIntermediateFiniteComponent_norm
    (w : HeightOneSpectrum (𝓞 K))
    (uM : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) M)
    (a : TowerRelativeIdeleGroup K M L) :
    intermediateFiniteComponent K M w uM
        (TowerRelativeIdeleGroup.norm K M L a) =
      Units.map (Algebra.norm uM.1.Completion)
        (towerIntermediateFiniteComponent K M L w uM a) := by
  apply Units.ext
  exact
    map_norm_tensorProduct_baseChange
      (K := M) (L := L)
      (towerIntermediateFiniteComponentAlgHom K M w uM)
      (a : TowerRelativeAdeleRing K M L)

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in
/-- The actual relative-idele norm is the tower determinant norm after
the intermediate relative-to-ordinary adele comparison. -/
theorem towerRelativeIdeleBaseChangeMulEquiv_norm
    (a : TowerRelativeIdeleGroup K M L) :
    relativeIdeleBaseChangeMulEquiv
        (K := K) (L := M)
        (TowerRelativeIdeleGroup.norm K M L a) =
      RelativeIdeleGroup.norm M L
        (towerRelativeIdeleBaseChangeMulEquiv K M L a) := by
  let e₁ :=
    relativeAdeleBaseChangeRingEquiv
      (K := K) (L := M)
  let e₂ :=
    towerActualRelativeAdeleRingEquiv K M L
  have he :
      (algebraMap
          (NumberField.AdeleRing (𝓞 M) M)
          (RelativeAdeleRing M L)).comp e₁.toRingHom =
        e₂.toRingHom.comp
          (algebraMap
            (RelativeAdeleRing K M)
            (TowerRelativeAdeleRing K M L)) := by
    apply DFunLike.ext _ _
    intro b
    change
      (e₁ b) ⊗ₜ[M] (1 : L) =
        e₂ (b ⊗ₜ[M] (1 : L))
    rw [towerActualRelativeAdeleRingEquiv_tmul]
    rfl
  have hnorm :=
    Algebra.norm_eq_of_equiv_equiv
      e₁ e₂ he (a : TowerRelativeAdeleRing K M L)
  have hnorm' :
      e₁
          (Algebra.norm
            (RelativeAdeleRing K M)
            (a : TowerRelativeAdeleRing K M L)) =
        Algebra.norm
          (NumberField.AdeleRing (𝓞 M) M)
          (e₂ (a : TowerRelativeAdeleRing K M L)) := by
    simpa using congrArg e₁ hnorm
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := M)).injective
  rw [relativeIdeleBaseChangeMulEquiv_eq_ringUnits
    (K := K) (L := M)]
  simp only [RelativeIdeleGroup.norm,
    MonoidHom.comp_apply]
  simp only [MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  apply Units.ext
  change
    e₁
        (Algebra.norm
          (RelativeAdeleRing K M)
          (a : TowerRelativeAdeleRing K M L)) =
      Algebra.norm
        (NumberField.AdeleRing (𝓞 M) M)
        (e₂ (a : TowerRelativeAdeleRing K M L))
  exact hnorm'

end NormComparison

section ClassNormComparison

omit [NumberField L] [Algebra K L] [IsScalarTower K M L] in
/-- After both relative presentations are replaced by the ordinary
idele class groups, the fixed-bottom tower class norm is the actual
class norm for `L/M`. -/
theorem towerRelativeIdeleClassBaseChangeMulEquiv_classNorm
    (c : TowerRelativeIdeleGroup.ClassGroup K M L) :
    relativeIdeleClassBaseChangeMulEquiv
        (K := K) (L := M)
        (TowerRelativeIdeleGroup.classNorm K M L c) =
      RelativeIdeleGroup.classNorm M L
        (towerRelativeIdeleClassBaseChangeMulEquiv K M L c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup M))
    (towerRelativeIdeleBaseChangeMulEquiv_norm K M L a)

omit [NumberField L] [Algebra K L] [IsScalarTower K M L] in
/-- The fixed-bottom tower norm subgroup becomes exactly the actual
`L/M` class-norm subgroup after base change to the ordinary class group
of `M`. -/
theorem towerClassNorm_range_map_baseChange :
    (TowerRelativeIdeleGroup.classNorm K M L).range.map
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M)).toMonoidHom =
      (RelativeIdeleGroup.classNorm M L).range := by
  ext c
  constructor
  · rintro ⟨d, ⟨a, rfl⟩, rfl⟩
    exact
      ⟨towerRelativeIdeleClassBaseChangeMulEquiv K M L a,
        (towerRelativeIdeleClassBaseChangeMulEquiv_classNorm
          K M L a).symm⟩
  · rintro ⟨d, rfl⟩
    have h :
        relativeIdeleClassBaseChangeMulEquiv
            (K := K) (L := M)
            (TowerRelativeIdeleGroup.classNorm K M L
              ((towerRelativeIdeleClassBaseChangeMulEquiv
                K M L).symm d)) =
          RelativeIdeleGroup.classNorm M L d := by
      simpa using
        (towerRelativeIdeleClassBaseChangeMulEquiv_classNorm
          K M L
          ((towerRelativeIdeleClassBaseChangeMulEquiv
            K M L).symm d))
    exact
      ⟨TowerRelativeIdeleGroup.classNorm K M L
          ((towerRelativeIdeleClassBaseChangeMulEquiv
            K M L).symm d),
        ⟨(towerRelativeIdeleClassBaseChangeMulEquiv
            K M L).symm d, rfl⟩, h⟩

/-- The fixed-bottom quotient `C_M / N_{L/M} C_L` is canonically the
ordinary idele-class norm quotient for the actual extension `L/M`. -/
noncomputable def intermediateClassNormQuotientBaseChangeMulEquiv :
    IntermediateClassNormQuotient K M L ≃*
      RelativeIdeleGroup.ClassNormQuotient M L :=
  QuotientGroup.congr
    (TowerRelativeIdeleGroup.classNorm K M L).range
    (RelativeIdeleGroup.classNorm M L).range
    (relativeIdeleClassBaseChangeMulEquiv
      (K := K) (L := M))
    (towerClassNorm_range_map_baseChange K M L)

omit [NumberField L] [Algebra K L] [IsScalarTower K M L] in
@[simp]
theorem intermediateClassNormQuotientBaseChangeMulEquiv_mk
    (c : RelativeIdeleGroup.ClassGroup K M) :
    intermediateClassNormQuotientBaseChangeMulEquiv K M L
        (QuotientGroup.mk'
          (TowerRelativeIdeleGroup.classNorm K M L).range c) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.classNorm M L).range
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M) c) :=
  rfl

end ClassNormComparison

section OrdinaryNormTower

/-- Ordinary idele-class norms are pointwise transitive in an arbitrary
finite tower of number fields.  This is determinant-norm transitivity,
transported through the actual relative-idele presentations over the
bottom and intermediate fields. -/
theorem ordinaryIdeleClassNorm_tower
    (c : IdeleClassGroup L) :
    _root_.ideleClassNorm K M
        (_root_.ideleClassNorm M L c) =
      _root_.ideleClassNorm K L c := by
  let d : RelativeIdeleGroup.ClassGroup K L :=
    (relativeIdeleClassBaseChangeMulEquiv
      (K := K) (L := L)).symm c
  let t : TowerRelativeIdeleGroup.ClassGroup K M L :=
    (TowerRelativeIdeleGroup.classGroupEquiv
      K M L).symm d
  have htop :
      relativeIdeleClassBaseChangeMulEquiv
          (K := M) (L := L)
          (towerRelativeIdeleClassBaseChangeMulEquiv
            K M L t) =
        c := by
    calc
      relativeIdeleClassBaseChangeMulEquiv
          (K := M) (L := L)
          (towerRelativeIdeleClassBaseChangeMulEquiv
            K M L t) =
          relativeIdeleClassBaseChangeMulEquiv
            (K := K) (L := L) d := by
        change
          relativeIdeleClassBaseChangeMulEquiv
              (K := M) (L := L)
              (towerRelativeIdeleClassBaseChangeMulEquiv K M L
                ((TowerRelativeIdeleGroup.classGroupEquiv
                  K M L).symm d)) =
            relativeIdeleClassBaseChangeMulEquiv
              (K := K) (L := L) d
        exact relativeIdeleClassBaseChangeMulEquiv_tower K M L d
      _ = c := by
        exact
          (relativeIdeleClassBaseChangeMulEquiv
            (K := K) (L := L)).apply_symm_apply c
  calc
    _root_.ideleClassNorm K M
        (_root_.ideleClassNorm M L c) =
      _root_.ideleClassNorm K M
        (_root_.ideleClassNorm M L
          (relativeIdeleClassBaseChangeMulEquiv
            (K := M) (L := L)
            (towerRelativeIdeleClassBaseChangeMulEquiv
              K M L t))) := by
                rw [htop]
    _ = _root_.ideleClassNorm K M
        (RelativeIdeleGroup.classNorm M L
          (towerRelativeIdeleClassBaseChangeMulEquiv
            K M L t)) := by
      exact congrArg
        (_root_.ideleClassNorm K M)
        (ordinaryIdeleClassNorm_relativeIdeleClassBaseChange
          (K := M) (L := L)
          (towerRelativeIdeleClassBaseChangeMulEquiv
            K M L t))
    _ = _root_.ideleClassNorm K M
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M)
          (TowerRelativeIdeleGroup.classNorm K M L t)) := by
              rw [
                towerRelativeIdeleClassBaseChangeMulEquiv_classNorm]
    _ = RelativeIdeleGroup.classNorm K M
        (TowerRelativeIdeleGroup.classNorm K M L t) := by
      exact
        ordinaryIdeleClassNorm_relativeIdeleClassBaseChange
          (K := K) (L := M)
          (TowerRelativeIdeleGroup.classNorm K M L t)
    _ = towerCompositeClassNorm K M L t := rfl
    _ = RelativeIdeleGroup.classNorm K L
        (TowerRelativeIdeleGroup.classGroupEquiv K M L t) :=
      towerCompositeClassNorm_eq_ideleClassNorm K M L t
    _ = RelativeIdeleGroup.classNorm K L d := by
      exact congrArg
        (RelativeIdeleGroup.classNorm K L)
        ((TowerRelativeIdeleGroup.classGroupEquiv
          K M L).apply_symm_apply d)
    _ = _root_.ideleClassNorm K L
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L) d) := by
      exact
        (ordinaryIdeleClassNorm_relativeIdeleClassBaseChange
          (K := K) (L := L) d).symm
    _ = _root_.ideleClassNorm K L c := by
      exact congrArg
        (_root_.ideleClassNorm K L)
        ((relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L)).apply_symm_apply c)

/-- In an arbitrary finite tower of number fields, every ordinary
idele-class norm from the top field is already a norm from the
intermediate field.  No normality hypothesis is needed: this is
determinant-norm transitivity transported from the fixed-bottom tower
presentation to the ordinary idele class groups. -/
theorem ordinaryIdeleClassNorm_range_le_of_tower :
    (_root_.ideleClassNorm K L).range ≤
      (_root_.ideleClassNorm K M).range := by
  rw [
    ordinaryIdeleClassNorm_range_eq_relative
      (K := K) (L := L),
    ordinaryIdeleClassNorm_range_eq_relative
      (K := K) (L := M),
    ← towerCompositeClassNorm_range_eq K M L]
  rintro _ ⟨c, rfl⟩
  exact
    ⟨TowerRelativeIdeleGroup.classNorm K M L c, rfl⟩

end OrdinaryNormTower

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.NormalClosureNorm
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
# Idèle-class norms from a finite normal closure

The distinguished copy of a finite extension inside its normal closure
is an intermediate field.  Norm transitivity therefore puts every norm
from the normal closure inside the norm subgroup of that copy.  Transport
across the canonical algebra equivalence identifies the latter subgroup
with the norm subgroup of the original extension.
-/

open scoped NumberField
open NumberField

noncomputable section

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- Every idèle-class norm from the finite normal closure of `L / K` is
already an idèle-class norm from `L / K`.  This supplies a genuine
finite Galois norm neighbourhood inside the norm subgroup of an
arbitrary finite extension. -/
theorem finiteNormalClosure_ideleClassNorm_range_le_source :
    (_root_.ideleClassNorm K (finiteNormalClosure K L)).range ≤
      (_root_.ideleClassNorm K L).range := by
  let N := finiteNormalClosure K L
  let : Algebra (finiteNormalClosureOriginalField K L) N :=
    (finiteNormalClosureOriginalField K L).val.toRingHom.toAlgebra
  let : IsScalarTower K (finiteNormalClosureOriginalField K L) N :=
    by infer_instance
  let : FiniteDimensional (finiteNormalClosureOriginalField K L) N :=
    FiniteDimensional.right K (finiteNormalClosureOriginalField K L) N
  let : IsMulCommutative
      (RelativeIdeleGroup K
        (finiteNormalClosureOriginalField K L)) :=
    ⟨⟨fun a b => mul_comm a b⟩⟩
  let : Group
      (RelativeIdeleGroup.ClassGroup K
        (finiteNormalClosureOriginalField K L)) :=
    QuotientGroup.Quotient.group
      (RelativeIdeleGroup.principalSubgroup K
        (finiteNormalClosureOriginalField K L))
  calc
    (_root_.ideleClassNorm K N).range ≤
        (_root_.ideleClassNorm K (finiteNormalClosureOriginalField K L)).range :=
      ordinaryIdeleClassNorm_range_le_of_tower
        (K := K) (M := finiteNormalClosureOriginalField K L) (L := N)
    _ = (RelativeIdeleGroup.classNorm K (finiteNormalClosureOriginalField K L)).range :=
      ordinaryIdeleClassNorm_range_eq_relative
        (K := K) (L := finiteNormalClosureOriginalField K L)
    _ = (RelativeIdeleGroup.classNorm K L).range :=
      (ideleClassNorm_range_algEquiv
        (K := K) (L := L)
        (M := finiteNormalClosureOriginalField K L)
        (finiteNormalClosureOriginalFieldEquiv K L) :
          (RelativeIdeleGroup.classNorm K
            (finiteNormalClosureOriginalField K L)).range =
            (RelativeIdeleGroup.classNorm K L).range)
    _ = (_root_.ideleClassNorm K L).range :=
      (ordinaryIdeleClassNorm_range_eq_relative
        (K := K) (L := L)).symm

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.TowerAlgEquivNaturality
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
# Naturality of tower base change under number-field equivalences

The ordinary idele group of a finite extension is obtained from the
relative tensor presentation by scalar extension.  This file proves that
this comparison is natural when both fields in the extension are replaced
by compatible equivalent number fields.  The proof passes through the
fixed-bottom tower

`(𝔸_ℚ ⊗[ℚ] K) ⊗[K] L`

and therefore uses only tensor-product coherence; no new description of
local components is introduced.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

variable
    {K K' L L' : Type}
    [Field K] [NumberField K]
    [Field K'] [NumberField K']
    [Field L] [NumberField L] [Algebra K L]
    [Field L'] [NumberField L'] [Algebra K' L']
    [FiniteDimensional K L]
    [FiniteDimensional K' L']

section CongrComposition

variable
    {M N : Type}
    [Field M] [NumberField M]
    [Field N] [NumberField N]

/-- Relative adelic transport over `ℚ` is functorial in the transported
top field. -/
theorem relativeAdeleCongr_trans
    (e : K ≃ₐ[ℚ] M)
    (f : M ≃ₐ[ℚ] N)
    (z : RelativeAdeleRing ℚ K) :
    relativeAdeleCongr (K := ℚ) f
        (relativeAdeleCongr (K := ℚ) e z) =
      relativeAdeleCongr (K := ℚ) (e.trans f) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul a x =>
      rw [relativeAdeleCongr_tmul,
        relativeAdeleCongr_tmul,
        relativeAdeleCongr_tmul]
      rfl

/-- Canonical transport of ordinary adele rings is functorial. -/
theorem adeleCongr_trans
    (e : K ≃ₐ[ℚ] M)
    (f : M ≃ₐ[ℚ] N)
    (a : NumberField.AdeleRing (𝓞 K) K) :
    adeleCongr f (adeleCongr e a) =
      adeleCongr (e.trans f) a := by
  change
    relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := N)
        (relativeAdeleCongr (K := ℚ) f
          ((relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := M)).symm
            (relativeAdeleBaseChangeRingEquiv
              (K := ℚ) (L := M)
              (relativeAdeleCongr (K := ℚ) e
                ((relativeAdeleBaseChangeRingEquiv
                  (K := ℚ) (L := K)).symm a))))) =
      relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := N)
        (relativeAdeleCongr (K := ℚ) (e.trans f)
          ((relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := K)).symm a))
  rw [RingEquiv.symm_apply_apply,
    relativeAdeleCongr_trans]

/-- Canonical transport of ordinary ideles is functorial. -/
theorem ideleCongr_trans
    (e : K ≃ₐ[ℚ] M)
    (f : M ≃ₐ[ℚ] N)
    (a : IdeleGroup K) :
    ideleCongr f (ideleCongr e a) =
      ideleCongr (e.trans f) a := by
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := N)).injective
  simp only [ideleCongr, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]
  apply Units.ext
  exact adeleCongr_trans e f
    (((IdeleGroup.equivAdeleRingUnits
      (K := K) a :
        (NumberField.AdeleRing (𝓞 K) K)ˣ) :
      NumberField.AdeleRing (𝓞 K) K))

/-- Canonical transport of ordinary idele classes is functorial. -/
theorem ideleClassCongr_trans
    (e : K ≃ₐ[ℚ] M)
    (f : M ≃ₐ[ℚ] N)
    (c : IdeleClassGroup K) :
    ideleClassCongr f (ideleClassCongr e c) =
      ideleClassCongr (e.trans f) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup N))
    (ideleCongr_trans e f a)

/-- Transport of ordinary idele classes along the identity
number-field equivalence is the identity. -/
@[simp]
theorem ideleClassCongr_refl
    (c : IdeleClassGroup K) :
    ideleClassCongr
        (AlgEquiv.refl : K ≃ₐ[ℚ] K) c =
      c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    ideleClassCongr
        (AlgEquiv.refl : K ≃ₐ[ℚ] K)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a
  rw [ideleClassCongr_mk]
  congr 1
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := K)).injective
  simp only [ideleCongr, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]
  apply Units.ext
  let u : NumberField.AdeleRing (𝓞 K) K :=
    ((IdeleGroup.equivAdeleRingUnits (K := K) a :
      (NumberField.AdeleRing (𝓞 K) K)ˣ) :
      NumberField.AdeleRing (𝓞 K) K)
  change
    adeleCongr
        (AlgEquiv.refl : K ≃ₐ[ℚ] K) u =
      u
  let z : RelativeAdeleRing ℚ K :=
    (relativeAdeleBaseChangeRingEquiv
      (K := ℚ) (L := K)).symm u
  have hz :
      relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K) z = u :=
    (relativeAdeleBaseChangeRingEquiv
      (K := ℚ) (L := K)).apply_symm_apply u
  have hcongr :
      relativeAdeleCongr (K := ℚ)
          (AlgEquiv.refl : K ≃ₐ[ℚ] K) z = z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
        simpa only [map_add] using congrArg₂ (· + ·) hx hy
    | tmul b x =>
        rw [relativeAdeleCongr_tmul]
        rfl
  calc
    adeleCongr
          (AlgEquiv.refl : K ≃ₐ[ℚ] K) u =
        adeleCongr
          (AlgEquiv.refl : K ≃ₐ[ℚ] K)
          (relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := K) z) :=
      congrArg _ hz.symm
    _ =
        relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K)
          (relativeAdeleCongr (K := ℚ)
            (AlgEquiv.refl : K ≃ₐ[ℚ] K) z) :=
      (relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr
        (AlgEquiv.refl : K ≃ₐ[ℚ] K) z).symm
    _ =
        relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K) z := by
      rw [hcongr]
    _ = u := hz

end CongrComposition

omit [FiniteDimensional K L] [FiniteDimensional K' L'] in
/-- Before passing to ordinary adeles, compatible transport of a tower
agrees with transporting its flattened rational tensor presentation. -/
theorem relativeAdeleCongrOfAlgEquiv_towerActual
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (z : TowerRelativeAdeleRing ℚ K L) :
    relativeAdeleCongrOfAlgEquiv eK eL h
        (towerActualRelativeAdeleRingEquiv ℚ K L z) =
      towerActualRelativeAdeleRingEquiv ℚ K' L'
        (towerRelativeAdeleUnflatten ℚ K' L'
          (relativeAdeleCongr (K := ℚ) eL
            (towerRelativeAdeleFlatten ℚ K L z))) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
      simpa only [map_add] using congrArg₂ (· + ·) hz₁ hz₂
  | tmul b x =>
      induction b using TensorProduct.inductionOn with
      | add b₁ b₂ hb₁ hb₂ =>
          simpa only [TensorProduct.add_tmul, map_add] using
            congrArg₂ (· + ·) hb₁ hb₂
      | tmul a y =>
          have hK :
              adeleCongr eK
                  (relativeAdeleBaseChangeRingEquiv
                    (K := ℚ) (L := K) (a ⊗ₜ[ℚ] y)) =
                relativeAdeleBaseChangeRingEquiv
                  (K := ℚ) (L := K')
                  (a ⊗ₜ[ℚ] eK y) := by
            rw [←
              relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr
                eK (a ⊗ₜ[ℚ] y),
              relativeAdeleCongr_tmul]
          change
            relativeAdeleCongrOfAlgEquiv eK eL h
                (relativeAdeleBaseChangeRingEquiv
                    (K := ℚ) (L := K) (a ⊗ₜ[ℚ] y) ⊗ₜ[K] x) =
              towerActualRelativeAdeleRingEquiv ℚ K' L'
                (towerRelativeAdeleUnflatten ℚ K' L'
                  (relativeAdeleCongr (K := ℚ) eL
                    (towerRelativeAdeleFlatten ℚ K L
                      ((a ⊗ₜ[ℚ] y) ⊗ₜ[K] x))))
          rw [relativeAdeleCongrOfAlgEquiv_tmul,
            towerRelativeAdeleFlatten_tmul,
            intermediateAdeleInclusion_tmul,
            topFieldToOneStep_apply,
            Algebra.TensorProduct.tmul_mul_tmul,
            mul_one,
            relativeAdeleCongr_tmul,
            map_mul, h,
            towerRelativeAdeleUnflatten_tmul,
            bottomAdeleToTower_apply,
            topFieldToTower_apply,
            Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul,
            towerActualRelativeAdeleRingEquiv_tmul]
          rw [hK]
          change
            relativeAdeleBaseChangeRingEquiv
                  (K := ℚ) (L := K') (a ⊗ₜ[ℚ] eK y) ⊗ₜ[K'] eL x =
              relativeAdeleBaseChangeRingEquiv
                  (K := ℚ) (L := K') (a ⊗ₜ[ℚ] (1 : K')) ⊗ₜ[K']
                ((algebraMap K' L') (eK y) * eL x)
          have htmul :
              (a ⊗ₜ[ℚ] eK y : RelativeAdeleRing ℚ K') =
                (a ⊗ₜ[ℚ] (1 : K')) *
                  ((1 : NumberField.AdeleRing (𝓞 ℚ) ℚ) ⊗ₜ[ℚ] eK y) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, one_mul]
          rw [htmul, map_mul,
            relativeAdeleBaseChangeRingEquiv_fieldInclusion]
          rw [mul_comm
            (relativeAdeleBaseChangeRingEquiv
              (K := ℚ) (L := K') (a ⊗ₜ[ℚ] (1 : K')))
            (algebraMap K'
              (NumberField.AdeleRing (𝓞 K') K') (eK y)),
            ← Algebra.smul_def, TensorProduct.smul_tmul,
            Algebra.smul_def]

/-- The relative-to-ordinary adele comparison commutes with compatible
equivalences of both fields in a finite extension. -/
theorem relativeAdeleBaseChangeRingEquiv_congrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (z : RelativeAdeleRing K L) :
    relativeAdeleBaseChangeRingEquiv
        (K := K') (L := L')
        (relativeAdeleCongrOfAlgEquiv eK eL h z) =
      adeleCongr eL
        (relativeAdeleBaseChangeRingEquiv
          (K := K) (L := L) z) := by
  let t : TowerRelativeAdeleRing ℚ K L :=
    (towerActualRelativeAdeleRingEquiv ℚ K L).symm z
  let q : RelativeAdeleRing ℚ L' :=
    relativeAdeleCongr (K := ℚ) eL
      (towerRelativeAdeleFlatten ℚ K L t)
  calc
    relativeAdeleBaseChangeRingEquiv
          (K := K') (L := L')
          (relativeAdeleCongrOfAlgEquiv eK eL h z) =
        relativeAdeleBaseChangeRingEquiv
          (K := K') (L := L')
          (relativeAdeleCongrOfAlgEquiv eK eL h
            (towerActualRelativeAdeleRingEquiv ℚ K L t)) := by
      rw [(towerActualRelativeAdeleRingEquiv ℚ K L).apply_symm_apply]
    _ =
        relativeAdeleBaseChangeRingEquiv
          (K := K') (L := L')
          (towerActualRelativeAdeleRingEquiv ℚ K' L'
            (towerRelativeAdeleUnflatten ℚ K' L' q)) := by
      rw [relativeAdeleCongrOfAlgEquiv_towerActual]
    _ =
        relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := L')
          (towerRelativeAdeleRingEquiv ℚ K' L'
            (towerRelativeAdeleUnflatten ℚ K' L' q)) :=
      relativeAdeleBaseChangeRingEquiv_tower
        ℚ K' L' (towerRelativeAdeleUnflatten ℚ K' L' q)
    _ =
        relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := L') q := by
      change
        relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := L')
            ((towerRelativeAdeleRingEquiv ℚ K' L')
              ((towerRelativeAdeleRingEquiv ℚ K' L').symm q)) =
          relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := L') q
      rw [RingEquiv.apply_symm_apply]
    _ =
        adeleCongr eL
          (relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := L)
            (towerRelativeAdeleFlatten ℚ K L t)) :=
      relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr
        eL (towerRelativeAdeleFlatten ℚ K L t)
    _ =
        adeleCongr eL
          (relativeAdeleBaseChangeRingEquiv
            (K := K) (L := L)
            (towerActualRelativeAdeleRingEquiv ℚ K L t)) := by
      change
        adeleCongr eL
          (relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := L)
            ((towerRelativeAdeleRingEquiv ℚ K L) t)) =
          adeleCongr eL
            (relativeAdeleBaseChangeRingEquiv
              (K := K) (L := L)
              (towerActualRelativeAdeleRingEquiv ℚ K L t))
      rw [← relativeAdeleBaseChangeRingEquiv_tower]
    _ =
        adeleCongr eL
          (relativeAdeleBaseChangeRingEquiv
            (K := K) (L := L) z) := by
      rw [(towerActualRelativeAdeleRingEquiv ℚ K L).apply_symm_apply]

/-- The relative-to-ordinary idele comparison commutes with compatible
equivalences of both fields in a finite extension. -/
theorem relativeIdeleBaseChangeMulEquiv_congrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (a : RelativeIdeleGroup K L) :
    relativeIdeleBaseChangeMulEquiv
        (K := K') (L := L')
        (relativeIdeleCongrOfAlgEquiv eK eL h a) =
      ideleCongr eL
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) a) := by
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := L')).injective
  rw [relativeIdeleBaseChangeMulEquiv_eq_ringUnits]
  simp only [ideleCongr, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply,
    relativeIdeleBaseChangeMulEquiv_eq_ringUnits]
  apply Units.ext
  exact
    relativeAdeleBaseChangeRingEquiv_congrOfAlgEquiv
      eK eL h (a : RelativeAdeleRing K L)

/-- The relative-to-ordinary idele-class comparison commutes with
compatible equivalences of both fields in a finite extension. -/
@[simp]
theorem relativeIdeleClassBaseChangeMulEquiv_congrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (c : RelativeIdeleGroup.ClassGroup K L) :
    relativeIdeleClassBaseChangeMulEquiv
        (K := K') (L := L')
        (relativeIdeleClassCongrOfAlgEquiv eK eL h c) =
      ideleClassCongr eL
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L) c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup L'))
    (relativeIdeleBaseChangeMulEquiv_congrOfAlgEquiv
      eK eL h a)

/-- Ordinary idele-class norms are natural under compatible
equivalences of finite number-field extensions. -/
@[simp]
theorem ideleClassCongr_ideleClassNorm
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (c : IdeleClassGroup L) :
    ideleClassCongr eK (_root_.ideleClassNorm K L c) =
      _root_.ideleClassNorm K' L' (ideleClassCongr eL c) := by
  let d : RelativeIdeleGroup.ClassGroup K L :=
    (relativeIdeleClassBaseChangeMulEquiv
      (K := K) (L := L)).symm c
  have hd :
      relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L) d = c :=
    (relativeIdeleClassBaseChangeMulEquiv
      (K := K) (L := L)).apply_symm_apply c
  calc
    ideleClassCongr eK (_root_.ideleClassNorm K L c) =
        ideleClassCongr eK
          (_root_.ideleClassNorm K L
            (relativeIdeleClassBaseChangeMulEquiv
              (K := K) (L := L) d)) := by rw [hd]
    _ =
        ideleClassCongr eK
          (RelativeIdeleGroup.classNorm K L d) := by
      rw [ordinaryIdeleClassNorm_relativeIdeleClassBaseChange]
    _ =
        RelativeIdeleGroup.classNorm K' L'
          (relativeIdeleClassCongrOfAlgEquiv eK eL h d) :=
      relativeIdeleClassCongrOfAlgEquiv_ideleClassNorm
        eK eL h d
    _ =
        _root_.ideleClassNorm K' L'
          (relativeIdeleClassBaseChangeMulEquiv
            (K := K') (L := L')
            (relativeIdeleClassCongrOfAlgEquiv eK eL h d)) := by
      rw [ordinaryIdeleClassNorm_relativeIdeleClassBaseChange]
    _ =
        _root_.ideleClassNorm K' L'
          (ideleClassCongr eL
            (relativeIdeleClassBaseChangeMulEquiv
              (K := K) (L := L) d)) := by
      rw [relativeIdeleClassBaseChangeMulEquiv_congrOfAlgEquiv]
    _ =
        _root_.ideleClassNorm K' L'
          (ideleClassCongr eL c) := by
      rw [hd]

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.SufficientlyLarge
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
# A sufficiently large finite set of places

Finiteness of the ordinary ideal
class group lets us choose one idele representing each ideal class.  The
union of the (finite) supports of those representatives is a finite set
`S` for which

`I_K = I_K^S Kˣ`.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section


variable {K : Type*} [Field K] [NumberField K]

namespace IdeleGroup

/-- A chosen idele representing an ordinary ideal class. -/
 def classRepresentative (c : ClassGroup (𝓞 K)) :
    IdeleGroup K :=
  Classical.choose (idealClass_surjective (K := K) c)

@[simp]
private theorem idealClass_classRepresentative
    (c : ClassGroup (𝓞 K)) :
    idealClass (classRepresentative (K := K) c) = c :=
  Classical.choose_spec (idealClass_surjective (K := K) c)

/-- A finite set outside which the chosen representative of `c` is
integral. -/
 def classRepresentativeSupport (c : ClassGroup (𝓞 K)) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  Classical.choose
    (exists_finset_supportedAt
      (classRepresentative (K := K) c))

private theorem classRepresentative_mem_support
    (c : ClassGroup (𝓞 K)) :
    classRepresentative (K := K) c ∈
      supportedAt (K := K)
        (classRepresentativeSupport (K := K) c : Set _) :=
  Classical.choose_spec
    (exists_finset_supportedAt
      (classRepresentative (K := K) c))

/-- The union of the supports of one representative of every ordinary
ideal class.  It is finite because the ideal class group is finite. -/
def sufficientlyLargeFiniteSet :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact Finset.univ.biUnion (classRepresentativeSupport (K := K))

private theorem classRepresentative_mem_sufficientlyLarge
    (c : ClassGroup (𝓞 K)) :
    classRepresentative (K := K) c ∈
      supportedAt (K := K)
        (sufficientlyLargeFiniteSet (K := K) : Set _) := by
  classical
  apply supportedAt_mono
    (S := (classRepresentativeSupport (K := K) c : Set _))
  · intro v hv
    exact Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_univ c, hv⟩
  · exact classRepresentative_mem_support (K := K) c

/-- The ideles supported at `sufficientlyLargeFiniteSet` already map
surjectively to the ordinary ideal class group. -/
theorem idealClass_surjective_on_sufficientlyLarge :
    ∀ c : ClassGroup (𝓞 K),
      ∃ a ∈ supportedAt (K := K)
          (sufficientlyLargeFiniteSet (K := K) : Set _),
        idealClass a = c := by
  intro c
  exact ⟨classRepresentative (K := K) c,
    classRepresentative_mem_sufficientlyLarge (K := K) c,
    idealClass_classRepresentative (K := K) c⟩

/-- For a sufficiently large finite set `S` of
finite places, every idele is the product of an idele integral away from
`S` and a principal idele. -/
theorem supportedAt_sup_principalSubgroup_eq_top :
    supportedAt (K := K)
        (sufficientlyLargeFiniteSet (K := K) : Set _) ⊔
      principalSubgroup K = ⊤ := by
  let S : Set (HeightOneSpectrum (𝓞 K)) :=
    (sufficientlyLargeFiniteSet (K := K) : Set _)
  have hintegral :
      integralAtFinitePlaces (K := K) ≤ supportedAt (K := K) S := by
    rw [← supportedAt_empty (K := K)]
    exact supportedAt_mono (K := K) (Set.empty_subset S)
  have hkernel :
      (idealClass (K := K)).ker ≤
        supportedAt (K := K) S ⊔ principalSubgroup K := by
    rw [← ordinaryIdealClassSubgroup_eq_ker (K := K)]
    exact sup_le
      (hintegral.trans le_sup_left)
      le_sup_right
  apply top_unique
  intro a _
  obtain ⟨r, hrS, hr⟩ :=
    idealClass_surjective_on_sufficientlyLarge
      (K := K) (idealClass a)
  have hquot : a * r⁻¹ ∈ (idealClass (K := K)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hr]
    simp
  have hquot' :
      a * r⁻¹ ∈ supportedAt (K := K) S ⊔ principalSubgroup K :=
    hkernel hquot
  have hr' :
      r ∈ supportedAt (K := K) S ⊔ principalSubgroup K :=
    Subgroup.mem_sup_left hrS
  convert Subgroup.mul_mem _ hquot' hr' using 1
  group

/-- Existential form of the sufficiently-large support theorem. -/
theorem exists_finset_supportedAt_sup_principalSubgroup_eq_top :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      supportedAt (K := K) (S : Set _) ⊔ principalSubgroup K = ⊤ :=
  ⟨sufficientlyLargeFiniteSet (K := K),
    supportedAt_sup_principalSubgroup_eq_top (K := K)⟩

end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.AlgEquivTopology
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
# Local continuity for transport under a number-field equivalence

The finite-completion map used by `adeleCongr` is continuous. This is the
local continuity input for transporting the restricted-product topology.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

universe u v

variable {K : Type u} {M : Type v}
  [Field K] [NumberField K] [Algebra ℚ K]
  [Field M] [NumberField M] [Algebra ℚ M]

/-- Field-isomorphism transport is continuous on each finite completion. -/
theorem finitePlaceAdicCompletionCongrHom_continuous
    (e : K ≃ₐ[ℚ] M) (W : HeightOneSpectrum (𝓞 M)) :
    Continuous (finitePlaceAdicCompletionCongrHom e W) := by
  let : Algebra K M := e.toRingHom.toAlgebra
  unfold finitePlaceAdicCompletionCongrHom
  exact finitePlaceAdicCompletionMap_continuous K M _ _

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.AlgEquivFiniteIntegral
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
# Integral finite completions under a number-field equivalence

The finite-completion map associated with a field equivalence preserves
the local valuation subring. This is the restricted-product compatibility
needed for continuity of adelic transport.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

universe u v

variable {K : Type u} {M : Type v}
  [Field K] [NumberField K] [Algebra ℚ K]
  [Field M] [NumberField M] [Algebra ℚ M]

/-- Corresponding finite-completion maps carry local integers to local
integers. -/
theorem finitePlaceAdicCompletionCongrHom_mapsToIntegers
    (e : K ≃ₐ[ℚ] M) (W : HeightOneSpectrum (𝓞 M)) :
    Set.MapsTo (finitePlaceAdicCompletionCongrHom e W)
      (((finitePlaceCongr e).symm W).adicCompletionIntegers K :
        Set (((finitePlaceCongr e).symm W).adicCompletion K))
      (W.adicCompletionIntegers M : Set (W.adicCompletion M)) := by
  intro x hx
  let : Algebra K M := e.toRingHom.toAlgebra
  let w := (finitePlaceCongr e).symm W
  have hKM : finitePlaceBelow (K := K) W = w := by
    apply HeightOneSpectrum.ext
    rfl
  let W' : {W : HeightOneSpectrum (𝓞 M) //
      finitePlaceBelow (K := K) W = w} := ⟨W, hKM⟩
  let : W.asIdeal.LiesOver w.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal hKM.symm
  have he : w.asIdeal.ramificationIdx' W.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
      W.asIdeal w.ne_bot
  change finitePlaceAdicCompletionMap K M w W' x ∈
    W.adicCompletionIntegers M
  change Valued.v x ≤ 1 at hx
  change Valued.v (finitePlaceAdicCompletionMap K M w W' x) ≤ 1
  rw [finitePlaceAdicCompletionMap_valued K M w W' x]
  exact (pow_le_one_iff he).mpr hx

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleNormComponents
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
# Local components of the ordinary idele norm

The ordinary idele norm is transported from the determinant norm on the
relative idele group. At each place, the canonical local tensor decomposition identifies that
determinant with the product of the ordinary field norms on the completion
factors above the place.  These are the concrete finite- and infinite-place
forms of the local idele norm formula.
-/

open scoped BigOperators NumberField TensorProduct NumberField.LiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

open AlgebraicNumberTheory.Valuations

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

/-- The relative-tensor coordinate form underlying the public finite-place
formula below. -/
private theorem finiteComponent_norm_eq_prod_extensions
    (v : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let z :=
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)).symm a
    let x :=
      RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) v z
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w =>
        AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w =>
        completionModuleFinite vK hvK w
    Units.mapEquiv
        (_root_.relativeFinitePlaceCompletionAlgEquiv
          (K := K) v).symm.toMulEquiv
        (finiteComponent v (norm K L a)) =
      ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (_root_.finitePlaceLocalTensorDecompositionUnitsComponent
            (K := K) (L := L) v w x) := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let e :=
    relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)
  let z := e.symm a
  let x :=
    RelativeIdeleGroup.finiteComponent
      (K := K) (L := L) v z
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w =>
      AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w =>
      completionModuleFinite vK hvK w
  have hz : e z = a :=
    e.apply_symm_apply a
  change
    Units.mapEquiv
        (_root_.relativeFinitePlaceCompletionAlgEquiv
          (K := K) v).symm.toMulEquiv
        (finiteComponent v (norm K L a)) =
      ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (_root_.finitePlaceLocalTensorDecompositionUnitsComponent
            (K := K) (L := L) v w x)
  rw [← hz, norm_relativeIdeleBaseChangeMulEquiv,
    RelativeIdeleGroup.finiteComponent_norm]
  apply Units.ext
  change
    (_root_.relativeFinitePlaceCompletionAlgEquiv
        (K := K) v).symm
        (Algebra.norm (v.adicCompletion K)
          (x : v.adicCompletion K ⊗[K] L)) =
      (((∏ w : AbsoluteValueExtension vK L,
          Units.map (Algebra.norm vK.Completion)
            (_root_.finitePlaceLocalTensorDecompositionUnitsComponent
              (K := K) (L := L) v w x)) :
          vK.Completionˣ) : vK.Completion)
  let x' : (vK.Completion ⊗[K] L)ˣ :=
    Units.mapEquiv
      (_root_.relativeFinitePlaceLocalTensorAlgEquiv
        (K := K) (L := L) v).symm.toMulEquiv x
  calc
    (_root_.relativeFinitePlaceCompletionAlgEquiv
        (K := K) v).symm
        (Algebra.norm (v.adicCompletion K)
          (x : v.adicCompletion K ⊗[K] L)) =
        Algebra.norm vK.Completion
          (x' : vK.Completion ⊗[K] L) := by
      exact
        map_norm_tensorProduct_baseChange
          (K := K) (L := L)
          (_root_.relativeFinitePlaceCompletionAlgEquiv
            (K := K) v).symm.toAlgHom
          (x : v.adicCompletion K ⊗[K] L)
    _ = ∏ w : AbsoluteValueExtension vK L,
        Algebra.norm vK.Completion
          (completionTensorDecomposition_left
            (K := K) (L := L) vK hvK
            (x' : vK.Completion ⊗[K] L) w) := by
      exact
        RelativeIdeleGroup.localNorm_units_eq_prod
          vK hvK x'
    _ =
        (((∏ w : AbsoluteValueExtension vK L,
            Units.map (Algebra.norm vK.Completion)
              (_root_.finitePlaceLocalTensorDecompositionUnitsComponent
                (K := K) (L := L) v w x)) :
            vK.Completionˣ) : vK.Completion) := by
      change _ = Units.coeHom vK.Completion _
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro w _
      rfl

/-- The finite-place form of the ordinary idele norm. Each factor
is the mathlib field norm of the actual idele component at the concrete
finite place corresponding to an exact extension of `v`; the existing
completion equivalence is used only to put that component in the canonical
absolute-value completion. -/
private theorem finiteComponent_norm_eq_prod_completion
    (v : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w =>
        AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w =>
        completionModuleFinite vK hvK w
    Units.mapEquiv
        (_root_.relativeFinitePlaceCompletionAlgEquiv
          (K := K) v).symm.toMulEquiv
        (finiteComponent v (norm K L a)) =
      ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (Units.mapEquiv
            (finitePlaceExtensionAdicCompletionRingEquiv
              (K := K) (L := L) v w).symm.toMulEquiv
            (finiteComponent
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) v w).1 a)) := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let e :=
    relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)
  let z := e.symm a
  let x :=
    RelativeIdeleGroup.finiteComponent
      (K := K) (L := L) v z
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w =>
      AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w =>
      completionModuleFinite vK hvK w
  have hz : e z = a :=
    e.apply_symm_apply a
  change
    Units.mapEquiv
        (_root_.relativeFinitePlaceCompletionAlgEquiv
          (K := K) v).symm.toMulEquiv
        (finiteComponent v (norm K L a)) =
      ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (Units.mapEquiv
            (finitePlaceExtensionAdicCompletionRingEquiv
              (K := K) (L := L) v w).symm.toMulEquiv
            (finiteComponent
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) v w).1 a))
  calc
    Units.mapEquiv
        (_root_.relativeFinitePlaceCompletionAlgEquiv
          (K := K) v).symm.toMulEquiv
        (finiteComponent v (norm K L a)) =
        ∏ w : AbsoluteValueExtension vK L,
          Units.map (Algebra.norm vK.Completion)
            (_root_.finitePlaceLocalTensorDecompositionUnitsComponent
              (K := K) (L := L) v w x) :=
      finiteComponent_norm_eq_prod_extensions
        (K := K) (L := L) v a
    _ = ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (Units.mapEquiv
            (finitePlaceExtensionAdicCompletionRingEquiv
              (K := K) (L := L) v w).symm.toMulEquiv
            (finiteComponent
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) v w).1 a)) := by
      apply Finset.prod_congr rfl
      intro w _
      apply congrArg (Units.map (Algebra.norm vK.Completion))
      let W :=
        finitePlaceExtensionEquivAbove
          (K := K) (L := L) v w
      have hcomponent :=
        congrArg (fun b : IdeleGroup L => finiteComponent W.1 b) hz
      change
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z).2 W.1 =
          finiteComponent W.1 a at hcomponent
      rw [relativeIdeleBaseChangeMulEquiv_finite,
        _root_.relativeFiniteIdeleToFiniteIdele_apply,
        _root_.relativeFiniteTensorPiMulEquiv_apply] at hcomponent
      change
        _root_.finitePlaceTensorUnitsEquivAboveAdic
            (K := K) (L := L)
            (_root_.finitePlaceBelow (K := K) W.1)
            (RelativeIdeleGroup.finiteComponent
              (K := K) (L := L)
              (_root_.finitePlaceBelow (K := K) W.1) z)
            ⟨W.1, rfl⟩ =
          finiteComponent W.1 a at hcomponent
      have hcomponent' :
          _root_.finitePlaceTensorUnitsEquivAboveAdic
              (K := K) (L := L) v x W =
            finiteComponent W.1 a := by
        let W₀ : HeightOneSpectrum (𝓞 L) := W.1
        let P : HeightOneSpectrum (𝓞 K) → Prop := fun q =>
          ∀ hq : _root_.finitePlaceBelow (K := K) W₀ = q,
            _root_.finitePlaceTensorUnitsEquivAboveAdic
                (K := K) (L := L) q
                (RelativeIdeleGroup.finiteComponent
                  (K := K) (L := L) q z)
                ⟨W₀, hq⟩ =
              finiteComponent W₀ a
        have hP :
            P (_root_.finitePlaceBelow (K := K) W₀) := by
          intro hq
          simpa only [P, W₀] using hcomponent
        have hW :
            _root_.finitePlaceBelow (K := K) W₀ = v :=
          W.2
        have hPv : P v :=
          hW ▸ hP
        simpa only [P, W₀, x] using hPv W.2
      dsimp only [W] at hcomponent'
      rw [
        _root_.finitePlaceTensorUnitsEquivAboveAdic_apply_extension
      ] at hcomponent'
      apply
        (Units.mapEquiv
          (finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w).toMulEquiv).injective
      rw [hcomponent']
      exact
        ((Units.mapEquiv
          (finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w).toMulEquiv).apply_symm_apply
          (finiteComponent
            (finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1 a)).symm

/-- The finite-place form of the ordinary idele norm, entirely in
the concrete adic completions.  Thus the component at `v` is the product
of the ordinary field norms of the components at all finite places above
`v`. -/
private theorem finiteComponent_norm_eq_prod_exact_index
    (v : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra (v.adicCompletion K)
          ((finitePlaceExtensionEquivAbove
            (K := K) (L := L) v w).1.adicCompletion L) :=
      fun w =>
        (finitePlaceAdicCompletionMap K L v
          (finitePlaceExtensionEquivAbove
            (K := K) (L := L) v w)).toAlgebra
    finiteComponent v (norm K L a) =
      ∏ w : AbsoluteValueExtension vK L,
        LocalFieldTheory.normUnits
          (v.adicCompletion K)
          ((finitePlaceExtensionEquivAbove
            (K := K) (L := L) v w).1.adicCompletion L)
          (finiteComponent
            (finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1 a) := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let eBase :=
    _root_.relativeFinitePlaceCompletionAlgEquiv
      (K := K) v
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w =>
      AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w =>
      completionModuleFinite vK hvK w
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra (v.adicCompletion K)
        ((finitePlaceExtensionEquivAbove
          (K := K) (L := L) v w).1.adicCompletion L) :=
    fun w =>
      (finitePlaceAdicCompletionMap K L v
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) v w)).toAlgebra
  have hCompatible
      (w : AbsoluteValueExtension vK L) :
      RingHom.comp
          (algebraMap
            (v.adicCompletion K)
            ((finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1.adicCompletion L))
          eBase.toRingEquiv =
        RingHom.comp
          (finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w).toRingHom
          (algebraMap vK.Completion w.1.Completion) := by
    apply RingHom.ext
    intro x
    change
      finitePlaceAdicCompletionMap K L v
          (finitePlaceExtensionEquivAbove
            (K := K) (L := L) v w)
          (eBase x) =
        finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) v w
          (algebraMap vK.Completion w.1.Completion x)
    rw [←
      finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap
        K L v w]
    simp [finitePlaceExtensionAdicCompletionMap, eBase, vK]
  have hcompletion :=
    finiteComponent_norm_eq_prod_completion
      (K := K) (L := L) v a
  change
    finiteComponent v (norm K L a) =
      ∏ w : AbsoluteValueExtension vK L,
        LocalFieldTheory.normUnits
          (v.adicCompletion K)
          ((finitePlaceExtensionEquivAbove
            (K := K) (L := L) v w).1.adicCompletion L)
          (finiteComponent
            (finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1 a)
  calc
    finiteComponent v (norm K L a) =
        Units.mapEquiv eBase.toMulEquiv
          (Units.mapEquiv eBase.symm.toMulEquiv
            (finiteComponent v (norm K L a))) := by
      apply Units.ext
      simp
    _ = Units.mapEquiv eBase.toMulEquiv
        (∏ w : AbsoluteValueExtension vK L,
          Units.map (Algebra.norm vK.Completion)
            (Units.mapEquiv
              (finitePlaceExtensionAdicCompletionRingEquiv
                (K := K) (L := L) v w).symm.toMulEquiv
              (finiteComponent
                (finitePlaceExtensionEquivAbove
                  (K := K) (L := L) v w).1 a))) := by
      exact congrArg (Units.mapEquiv eBase.toMulEquiv) hcompletion
    _ = ∏ w : AbsoluteValueExtension vK L,
        Units.mapEquiv eBase.toMulEquiv
          (Units.map (Algebra.norm vK.Completion)
            (Units.mapEquiv
              (finitePlaceExtensionAdicCompletionRingEquiv
                (K := K) (L := L) v w).symm.toMulEquiv
              (finiteComponent
                (finitePlaceExtensionEquivAbove
                  (K := K) (L := L) v w).1 a))) := by
      rw [map_prod]
    _ = ∏ w : AbsoluteValueExtension vK L,
        LocalFieldTheory.normUnits
          (v.adicCompletion K)
          ((finitePlaceExtensionEquivAbove
            (K := K) (L := L) v w).1.adicCompletion L)
          (finiteComponent
            (finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1 a) := by
      apply Finset.prod_congr rfl
      intro w _
      let W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v} :=
        ⟨finitePlaceExtensionCentre (K := K) (L := L) v w,
          finitePlaceBelow_finitePlaceExtensionCentre
            (K := K) (L := L) v w⟩
      let : Algebra (v.adicCompletion K)
          ((finitePlaceExtensionCentre
            (K := K) (L := L) v w).adicCompletion L) :=
        (finitePlaceAdicCompletionMap K L v W).toAlgebra
      let eExtension :=
        finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) v w
      let x : w.1.Completionˣ :=
        Units.mapEquiv eExtension.symm.toMulEquiv
          (finiteComponent
            (finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1 a)
      have hNorm :=
        LocalClassFieldTheory.normUnits_map_ringEquiv
          eBase.toRingEquiv eExtension (hCompatible w) x
      have hx :
          Units.mapEquiv eExtension.toMulEquiv x =
            finiteComponent
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) v w).1 a := by
        exact
          (Units.mapEquiv eExtension.toMulEquiv).apply_symm_apply
            (finiteComponent
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) v w).1 a)
      rw [hx] at hNorm
      change
        Units.mapEquiv eBase.toMulEquiv
            (LocalFieldTheory.normUnits
              vK.Completion w.1.Completion x) =
          LocalFieldTheory.normUnits
            (v.adicCompletion K)
            ((finitePlaceExtensionEquivAbove
              (K := K) (L := L) v w).1.adicCompletion L)
            (finiteComponent
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) v w).1 a)
      exact hNorm

/-- The finite-place form of the ordinary idele norm. The
component at `v` is the product of the ordinary field norms of the actual
idele components at the finite places above `v`. -/
theorem finiteComponent_norm_eq_prod
    (v : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    let eAbove :=
      finitePlaceExtensionEquivAbove
        (K := K) (L := L) v
    letI : Fintype {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
    letI : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v},
        Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
      fun W =>
        (finitePlaceAdicCompletionMap
          K L v W).toAlgebra
    finiteComponent v (norm K L a) =
      ∏ W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v},
        LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.1.adicCompletion L)
          (finiteComponent W.1 a) := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let eAbove :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : Fintype {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v} :=
    Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
  let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v},
      Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
    fun W =>
      (finitePlaceAdicCompletionMap
        K L v W).toAlgebra
  have hexact :=
    finiteComponent_norm_eq_prod_exact_index
      (K := K) (L := L) v a
  change
    finiteComponent v (norm K L a) =
      ∏ W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v},
        LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.1.adicCompletion L)
          (finiteComponent W.1 a)
  calc
    finiteComponent v (norm K L a) =
        ∏ w : AbsoluteValueExtension vK L,
          LocalFieldTheory.normUnits
            (v.adicCompletion K)
            ((eAbove w).1.adicCompletion L)
            (finiteComponent (eAbove w).1 a) :=
      by
        simpa only [eAbove, finitePlaceExtensionEquivAbove_coe] using
          hexact
    _ = ∏ W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v},
        LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.1.adicCompletion L)
          (finiteComponent W.1 a) := by
      exact
        Fintype.prod_equiv eAbove
          (fun w : AbsoluteValueExtension vK L =>
            LocalFieldTheory.normUnits
              (v.adicCompletion K)
              ((eAbove w).1.adicCompletion L)
              (finiteComponent (eAbove w).1 a))
          (fun W : {W : HeightOneSpectrum (𝓞 L) //
              _root_.finitePlaceBelow (K := K) W = v} =>
            LocalFieldTheory.normUnits
              (v.adicCompletion K) (W.1.adicCompletion L)
              (finiteComponent W.1 a))
          (fun _ => rfl)

/-- The absolute-value-extension-coordinate form underlying the public
archimedean formula below. -/
private theorem infiniteComponent_norm_eq_prod_extensions
    (v : InfinitePlace K)
    (a : IdeleGroup L) :
    let vK := v.1
    let hvK : vK.IsNontrivial := v.isNontrivial
    let z :=
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)).symm a
    let x :=
      RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) v z
    let x' :=
      _root_.infinitePlaceLocalTensorUnitsEquiv
        (K := K) (L := L) v x
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w =>
        AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w =>
        completionModuleFinite vK hvK w
    Units.mapEquiv
        (_root_.infinitePlaceCompletionAlgEquiv
          (K := K) v).toMulEquiv
        (infiniteComponent v (norm K L a)) =
      ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
            vK hvK x' w) := by
  classical
  let vK := v.1
  let hvK : vK.IsNontrivial := v.isNontrivial
  let e :=
    relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)
  let z := e.symm a
  let x :=
    RelativeIdeleGroup.infiniteComponent
      (K := K) (L := L) v z
  let x' :=
    _root_.infinitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v x
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w =>
      AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w =>
      completionModuleFinite vK hvK w
  have hz : e z = a :=
    e.apply_symm_apply a
  change
    Units.mapEquiv
        (_root_.infinitePlaceCompletionAlgEquiv
          (K := K) v).toMulEquiv
        (infiniteComponent v (norm K L a)) =
      ∏ w : AbsoluteValueExtension vK L,
        Units.map (Algebra.norm vK.Completion)
          (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
            vK hvK x' w)
  rw [← hz, norm_relativeIdeleBaseChangeMulEquiv,
    RelativeIdeleGroup.infiniteComponent_norm]
  apply Units.ext
  change
    _root_.infinitePlaceCompletionAlgEquiv
        (K := K) v
        (Algebra.norm v.Completion
          (x : v.Completion ⊗[K] L)) =
      (((∏ w : AbsoluteValueExtension vK L,
          Units.map (Algebra.norm vK.Completion)
            (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
              vK hvK x' w)) :
          vK.Completionˣ) : vK.Completion)
  calc
    _root_.infinitePlaceCompletionAlgEquiv
        (K := K) v
        (Algebra.norm v.Completion
          (x : v.Completion ⊗[K] L)) =
        Algebra.norm vK.Completion
          (x' : vK.Completion ⊗[K] L) := by
      exact
        map_norm_tensorProduct_baseChange
          (K := K) (L := L)
          (_root_.infinitePlaceCompletionAlgEquiv
            (K := K) v).toAlgHom
          (x : v.Completion ⊗[K] L)
    _ = ∏ w : AbsoluteValueExtension vK L,
        Algebra.norm vK.Completion
          (completionTensorDecomposition_left
            (K := K) (L := L) vK hvK
            (x' : vK.Completion ⊗[K] L) w) := by
      exact
        RelativeIdeleGroup.localNorm_units_eq_prod
          vK hvK x'
    _ =
        (((∏ w : AbsoluteValueExtension vK L,
            Units.map (Algebra.norm vK.Completion)
              (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
                vK hvK x' w)) :
            vK.Completionˣ) : vK.Completion) := by
      change _ = Units.coeHom vK.Completion _
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro w _
      rfl

/-- The completion-coordinate form underlying the public archimedean
formula below, already reindexed by concrete infinite places. -/
private theorem infiniteComponent_norm_eq_prod_completion
    (v : InfinitePlace K)
    (a : IdeleGroup L) :
    let vK := v.1
    let hvK : vK.IsNontrivial := v.isNontrivial
    let eAbove :=
      _root_.infinitePlaceAboveEquivExtension
        (K := K) (L := L) v
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w =>
        AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w =>
        completionModuleFinite vK hvK w
    letI : Fintype {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove.symm
    letI : ∀ W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v},
        W.1.1.LiesOver vK :=
      fun W =>
        ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
    letI : ∀ W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v},
        Algebra vK.Completion W.1.1.Completion :=
      fun W =>
        AbsoluteValue.completionAlgebra vK W.1.1
          (eAbove W).2
    letI : ∀ W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v},
        Module.Finite vK.Completion W.1.1.Completion :=
      fun W =>
        completionModuleFinite vK hvK (eAbove W)
    Units.mapEquiv
        (_root_.infinitePlaceCompletionAlgEquiv
          (K := K) v).toMulEquiv
        (infiniteComponent v (norm K L a)) =
      ∏ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v},
        Units.map (Algebra.norm vK.Completion)
          (Units.mapEquiv
            (InfinitePlace.Completion.equiv W.1).toMulEquiv
            (infiniteComponent W.1 a)) := by
  classical
  let vK := v.1
  let hvK : vK.IsNontrivial := v.isNontrivial
  let e :=
    relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)
  let z := e.symm a
  let x :=
    RelativeIdeleGroup.infiniteComponent
      (K := K) (L := L) v z
  let x' :=
    _root_.infinitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v x
  let eAbove :=
    _root_.infinitePlaceAboveEquivExtension
      (K := K) (L := L) v
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w =>
      AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w =>
      completionModuleFinite vK hvK w
  let : Fintype {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v} :=
    Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove.symm
  let : ∀ W : {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v},
      W.1.1.LiesOver vK :=
    fun W =>
      ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
  let : ∀ W : {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v},
      Algebra vK.Completion W.1.1.Completion :=
    fun W =>
      AbsoluteValue.completionAlgebra vK W.1.1
        (eAbove W).2
  let : ∀ W : {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v},
      Module.Finite vK.Completion W.1.1.Completion :=
    fun W =>
      completionModuleFinite vK hvK (eAbove W)
  have hz : e z = a :=
    e.apply_symm_apply a
  change
    Units.mapEquiv
        (_root_.infinitePlaceCompletionAlgEquiv
          (K := K) v).toMulEquiv
        (infiniteComponent v (norm K L a)) =
      ∏ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v},
        Units.map (Algebra.norm vK.Completion)
          (Units.mapEquiv
            (InfinitePlace.Completion.equiv W.1).toMulEquiv
            (infiniteComponent W.1 a))
  calc
    Units.mapEquiv
        (_root_.infinitePlaceCompletionAlgEquiv
          (K := K) v).toMulEquiv
        (infiniteComponent v (norm K L a)) =
        ∏ w : AbsoluteValueExtension vK L,
          Units.map (Algebra.norm vK.Completion)
            (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
              vK hvK x' w) :=
      infiniteComponent_norm_eq_prod_extensions
        (K := K) (L := L) v a
    _ = ∏ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v},
        Units.map (Algebra.norm vK.Completion)
          (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
            vK hvK x' (eAbove W)) := by
      exact
        (eAbove.prod_comp
          (fun w : AbsoluteValueExtension vK L =>
            Units.map (Algebra.norm vK.Completion)
              (AlgebraicNumberTheory.Valuations.localTensorUnitsEquivCompletionProduct
                vK hvK x' w))).symm
    _ = ∏ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v},
        Units.map (Algebra.norm vK.Completion)
          (Units.mapEquiv
            (InfinitePlace.Completion.equiv W.1).toMulEquiv
            (infiniteComponent W.1 a)) := by
      apply Finset.prod_congr rfl
      intro W _
      apply congrArg (Units.map (Algebra.norm vK.Completion))
      have hcomponent :=
        congrArg (fun b : IdeleGroup L => infiniteComponent W.1 b) hz
      change
        _root_.infinitePlaceTensorUnitsEquivAbove
            (K := K) (L := L)
            (_root_.infinitePlaceBelow (K := K) W.1)
            ((_root_.relativeIdeleToLocalData
              (K := K) (L := L) z).infinite
              (_root_.infinitePlaceBelow (K := K) W.1))
            ⟨W.1, rfl⟩ =
          infiniteComponent W.1 a at hcomponent
      simp only [_root_.relativeIdeleToLocalData] at hcomponent
      have hcomponentFixed :
          _root_.infinitePlaceTensorUnitsEquivAbove
              (K := K) (L := L) v x W =
            infiniteComponent W.1 a := by
        let W₀ : InfinitePlace L := W.1
        let P : InfinitePlace K → Prop := fun q =>
          ∀ hq : _root_.infinitePlaceBelow (K := K) W₀ = q,
            _root_.infinitePlaceTensorUnitsEquivAbove
                (K := K) (L := L) q
                (RelativeIdeleGroup.infiniteComponent
                  (K := K) (L := L) q z)
                ⟨W₀, hq⟩ =
              infiniteComponent W₀ a
        have hP :
            P (_root_.infinitePlaceBelow (K := K) W₀) := by
          intro hq
          simpa only [P, W₀] using hcomponent
        have hW :
            _root_.infinitePlaceBelow (K := K) W₀ = v :=
          W.2
        have hPv : P v :=
          hW ▸ hP
        simpa only [P, W₀, x] using hPv W.2
      rw [_root_.infinitePlaceTensorUnitsEquivAbove_apply]
        at hcomponentFixed
      apply
        (Units.mapEquiv
          (InfinitePlace.Completion.equiv W.1).symm.toMulEquiv).injective
      rw [hcomponentFixed]
      apply Units.ext
      exact
        ((InfinitePlace.Completion.equiv W.1).symm_apply_apply _).symm

/-- The archimedean form of the ordinary idele norm. The component
at `v` is the product of the ordinary field norms of the actual idele
components at the infinite places above `v`. -/
theorem infiniteComponent_norm_eq_prod
    (v : InfinitePlace K)
    (a : IdeleGroup L) :
    let vK := v.1
    let hvK : vK.IsNontrivial := v.isNontrivial
    let eAbove :=
      _root_.infinitePlaceAboveEquivExtension
        (K := K) (L := L) v
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : Fintype {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v} :=
      Fintype.ofEquiv
        (AbsoluteValueExtension vK L) eAbove.symm
    letI : ∀ W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v},
        W.1.1.LiesOver v.1 :=
      fun W =>
        ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
    infiniteComponent v (norm K L a) =
      ∏ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v},
        LocalFieldTheory.normUnits
          v.Completion W.1.Completion
          (infiniteComponent W.1 a) := by
  classical
  let vK := v.1
  let hvK : vK.IsNontrivial := v.isNontrivial
  let eBase :=
    _root_.infinitePlaceCompletionAlgEquiv
      (K := K) v
  let eAbove :=
    _root_.infinitePlaceAboveEquivExtension
      (K := K) (L := L) v
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : Fintype {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v} :=
    Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove.symm
  let : ∀ W : {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v},
      W.1.1.LiesOver v.1 :=
    fun W =>
      ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
  let nativeAlgebra : ∀ W : {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v}, Algebra v.Completion W.1.Completion :=
    fun W => inferInstance
  have nativeMap (W : {W : InfinitePlace L // _root_.infinitePlaceBelow (K := K) W = v}) :
      @algebraMap v.Completion W.1.Completion _ _ (nativeAlgebra W) =
        AbsoluteValue.Completion.map v.1 W.1.1 := by
    ext y
    exact AbsoluteValue.Completion.algebraMap_apply_of_liesOver v.1 W.1.1 y
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w =>
      AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w =>
      completionModuleFinite vK hvK w
  let extensionAlgebra : ∀ W : {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v}, Algebra vK.Completion W.1.1.Completion :=
    fun W => AbsoluteValue.completionAlgebra vK W.1.1 (eAbove W).2
  letI := extensionAlgebra
  let : ∀ W : {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v},
      Module.Finite vK.Completion W.1.1.Completion :=
    fun W =>
      completionModuleFinite vK hvK (eAbove W)
  have hcompletion :=
    infiniteComponent_norm_eq_prod_completion
      (K := K) (L := L) v a
  change
    infiniteComponent v (norm K L a) =
      ∏ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v},
        @LocalFieldTheory.normUnits v.Completion W.1.Completion _ _ (nativeAlgebra W)
          (infiniteComponent W.1 a)
  calc
    infiniteComponent v (norm K L a) =
        Units.mapEquiv eBase.symm.toMulEquiv
          (Units.mapEquiv eBase.toMulEquiv
            (infiniteComponent v (norm K L a))) := by
      apply Units.ext
      simp
    _ = Units.mapEquiv eBase.symm.toMulEquiv
        (∏ W : {W : InfinitePlace L //
            _root_.infinitePlaceBelow (K := K) W = v},
          Units.map (Algebra.norm vK.Completion)
            (Units.mapEquiv
              (InfinitePlace.Completion.equiv W.1).toMulEquiv
              (infiniteComponent W.1 a))) := by
      exact
        congrArg (Units.mapEquiv eBase.symm.toMulEquiv) hcompletion
    _ = ∏ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v},
        Units.mapEquiv eBase.symm.toMulEquiv
          (Units.map (Algebra.norm vK.Completion)
            (Units.mapEquiv
              (InfinitePlace.Completion.equiv W.1).toMulEquiv
              (infiniteComponent W.1 a))) := by
      rw [map_prod]
    _ = ∏ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v},
        @LocalFieldTheory.normUnits v.Completion W.1.Completion _ _ (nativeAlgebra W)
          (infiniteComponent W.1 a) := by
      apply Finset.prod_congr rfl
      intro W _
      have hComparison := DFunLike.congr_fun
        (_root_.infinitePlaceCompletionAlgEquiv_algebraMap (K := K) (L := L) v W.1 W.2)
      have hAlgebra : extensionAlgebra W = nativeAlgebra W := by
        refine Algebra.algebra_ext _ _ fun x => ?_
        have hx := hComparison x
        change @algebraMap vK.Completion W.1.1.Completion _ _ (extensionAlgebra W) x =
          AbsoluteValue.Completion.map v.1 W.1.1 x at hx
        rw [nativeMap W]
        exact hx
      change @LocalFieldTheory.normUnits vK.Completion W.1.1.Completion _ _ (extensionAlgebra W)
          (infiniteComponent W.1 a) =
        @LocalFieldTheory.normUnits v.Completion W.1.Completion _ _ (nativeAlgebra W)
          (infiniteComponent W.1 a)
      rw [hAlgebra]

end IdeleGroup

end

end
