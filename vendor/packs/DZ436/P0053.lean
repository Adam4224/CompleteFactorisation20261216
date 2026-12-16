-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.NormProperties
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.LocalComponent
public import Mathlib.RingTheory.IsTensorProduct
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Basic
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.IdealMap
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.ClassGroup
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Idele classes in finite extensions

The tensor-product model makes the key intersection calculation

`I_K ∩ Lˣ = Kˣ`

an elementary linear-algebra statement.  A linear retraction of
`K → 𝔸_K` shows that an equality `a ⊗ 1 = 1 ⊗ x` forces both factors to
come from the same scalar in `K`.  We then descend the idele inclusion to
quotients and prove it injective.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section


variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

namespace RelativeIdeleGroup

omit [NumberField L] [FiniteDimensional K L] in
/-- If a base adele and an extension-field element define the same
element of `𝔸_K ⊗_K L`, then they arise from one scalar of `K`. -/
theorem exists_scalar_of_adeleInclusion_eq_fieldInclusion
    (a : NumberField.AdeleRing (𝓞 K) K) (x : L)
    (h : adeleInclusion K L a = fieldInclusion K L x) :
    ∃ k : K,
      a = algebraMap K (NumberField.AdeleRing (𝓞 K) K) k ∧
      x = algebraMap K L k := by
  let η :=
    Algebra.linearMap K
      (NumberField.AdeleRing (𝓞 K) K)
  have hη : LinearMap.ker η = ⊥ :=
    LinearMap.ker_eq_bot.mpr
      (NumberField.AdeleRing.algebraMap_injective
        (R := 𝓞 K) (K := K))
  let ε :
      NumberField.AdeleRing (𝓞 K) K →ₗ[K] K :=
    η.leftInverse
  have hε :
      ε (1 : NumberField.AdeleRing (𝓞 K) K) = 1 := by
    change ε (algebraMap K
      (NumberField.AdeleRing (𝓞 K) K) 1) = 1
    exact LinearMap.leftInverse_apply_of_inj hη 1
  let q :
      RelativeAdeleRing K L →ₗ[K] L :=
    (TensorProduct.lid K L).toLinearMap.comp
      (TensorProduct.map ε LinearMap.id)
  have hq := congrArg q h
  have hx : x = algebraMap K L (ε a) := by
    simpa [q, adeleInclusion, fieldInclusion, hε,
      Algebra.smul_def] using hq.symm
  refine ⟨ε a, ?_, hx⟩
  apply
    (Algebra.TensorProduct.includeLeft_injective
      (R := K) (S := K)
      (A := NumberField.AdeleRing (𝓞 K) K) (B := L)
      (FaithfulSMul.algebraMap_injective K L))
  change adeleInclusion K L a =
    adeleInclusion K L
      (algebraMap K
        (NumberField.AdeleRing (𝓞 K) K) (ε a))
  rw [h, hx]
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul
    (A := NumberField.AdeleRing (𝓞 K) K)
    (B := L) (ε a)).symm

/-- The subgroup of principal relative ideles. -/
def principalSubgroup :
    Subgroup (RelativeIdeleGroup K L) :=
  (principalIdele K L).range

/-- The relative idele class group in the canonical presentation
`𝔸_L = 𝔸_K ⊗_K L`. -/
abbrev ClassGroup :=
  RelativeIdeleGroup K L ⧸ principalSubgroup K L

omit [NumberField L] [FiniteDimensional K L] in
/-- The preimage of the principal relative ideles under `I_K → I_L` is
exactly the subgroup of principal ideles of `K`. -/
theorem comap_principalSubgroup :
    Subgroup.comap (inclusion K L)
        (principalSubgroup K L) =
      IdeleGroup.principalSubgroup K := by
  ext a
  constructor
  · rintro ⟨x, hx⟩
    have htensor :
        adeleInclusion K L
            ((IdeleGroup.equivAdeleRingUnits (K := K) a :
              (NumberField.AdeleRing (𝓞 K) K)ˣ) :
              NumberField.AdeleRing (𝓞 K) K) =
          fieldInclusion K L (x : L) := by
      exact congrArg Units.val hx.symm
    obtain ⟨k, hkA, hkL⟩ :=
      exists_scalar_of_adeleInclusion_eq_fieldInclusion
        K L _ _ htensor
    have hk : k ≠ 0 := by
      intro hk0
      have : (x : L) = 0 := by
        rw [hkL, hk0, map_zero]
      exact x.ne_zero this
    let y : Kˣ := Units.mk0 k hk
    refine ⟨y, ?_⟩
    apply (IdeleGroup.equivAdeleRingUnits (K := K)).injective
    apply Units.ext
    change
      algebraMap K
          (NumberField.AdeleRing (𝓞 K) K) k =
        ((IdeleGroup.equivAdeleRingUnits (K := K) a :
          (NumberField.AdeleRing (𝓞 K) K)ˣ) :
          NumberField.AdeleRing (𝓞 K) K)
    exact hkA.symm
  · rintro ⟨y, rfl⟩
    refine ⟨Units.map (algebraMap K L) y, ?_⟩
    exact (inclusion_principalIdele K L y).symm

/-- Inclusion of ideles descends to inclusion of idele classes. -/
def classInclusion :
    IdeleClassGroup K →* ClassGroup K L :=
  QuotientGroup.map
    (IdeleGroup.principalSubgroup K)
    (principalSubgroup K L)
    (inclusion K L)
    (by
      rw [← comap_principalSubgroup K L])

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem classInclusion_mk (a : IdeleGroup K) :
    classInclusion K L
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a) =
      QuotientGroup.mk' (principalSubgroup K L)
        (inclusion K L a) :=
  rfl

/-- The determinant norm on relative ideles, descended to their
relative idele-class presentation. -/
noncomputable def classNorm :
    ClassGroup K L →* IdeleClassGroup K :=
  QuotientGroup.map
    (principalSubgroup K L)
    (IdeleGroup.principalSubgroup K)
    (RelativeIdeleGroup.norm K L)
    (by
      rintro _ ⟨x, rfl⟩
      refine
        ⟨Units.map (Algebra.norm K) x, ?_⟩
      exact
        (RelativeIdeleGroup.norm_principalIdele
          K L x).symm)

omit [NumberField L] in
@[simp]
theorem classNorm_mk
    (a : RelativeIdeleGroup K L) :
    classNorm K L
        (QuotientGroup.mk' (principalSubgroup K L) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (RelativeIdeleGroup.norm K L a) :=
  rfl

/-- The norm quotient in the relative idele-class presentation. -/
abbrev ClassNormQuotient :=
  IdeleClassGroup K ⧸ (classNorm K L).range

omit [NumberField L] [FiniteDimensional K L] in
/-- The scalar-extension map `C_K → C_L` is injective. -/
theorem classInclusion_injective :
    Function.Injective (classInclusion K L) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  unfold classInclusion
  rw [QuotientGroup.ker_map,
    comap_principalSubgroup K L]
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (QuotientGroup.eq_one_iff a).2 ha
  · intro hz
    have hz1 : z = 1 := Subgroup.mem_bot.mp hz
    obtain ⟨a, rfl⟩ :=
      QuotientGroup.mk_surjective z
    exact ⟨a, (QuotientGroup.eq_one_iff a).1 hz1, rfl⟩

end RelativeIdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.Tower
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Idele-class norms in a field tower

For a tower `K ⊂ M ⊂ L`, keep the bottom field `K` fixed and write

`𝔸_M = 𝔸_K ⊗[K] M`,
`𝔸_L = (𝔸_K ⊗[K] M) ⊗[M] L`.

This gives an actual norm `C_L → C_M` whose composite with
`C_M → C_K` is the tower norm.  The resulting three concrete norm
quotients form a natural right-exact sequence.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

universe u

variable
    (K M L : Type u)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]

/-- The canonical right-factor `M`-algebra structure on
`𝔸_K ⊗[K] M`. -/
noncomputable instance (priority := 100)
    relativeAdeleRingIntermediateAlgebra :
    Algebra M (RelativeAdeleRing K M) :=
  Algebra.TensorProduct.rightAlgebra

/-- The relative adele algebra of `L`, presented over the intermediate
field while retaining the fixed bottom-field model of `𝔸_M`. -/
abbrev TowerRelativeAdeleRing :=
  RelativeAdeleRing K M ⊗[M] L

/-- The intermediate field acts on the one-step bottom-field model
`𝔸_K ⊗[K] L` through its embedding in `L`. -/
noncomputable instance (priority := 100)
    relativeAdeleRingTopIntermediateAlgebra :
    Algebra M (RelativeAdeleRing K L) :=
  ((Algebra.TensorProduct.includeRight
      (R := K)
      (A := NumberField.AdeleRing (𝓞 K) K)
      (B := L)).toRingHom.comp
        (algebraMap M L)).toAlgebra

/-- Extend the intermediate relative adele algebra along `M → L`. -/
def intermediateAdeleInclusion :
    RelativeAdeleRing K M →ₐ[M]
      RelativeAdeleRing K L where
  __ :=
    (Algebra.TensorProduct.map
      (AlgHom.id
        (NumberField.AdeleRing (𝓞 K) K)
        (NumberField.AdeleRing (𝓞 K) K))
      (IsScalarTower.toAlgHom K M L)).toRingHom
  commutes' m := by
    change
      1 ⊗ₜ[K] algebraMap M L m =
        1 ⊗ₜ[K] algebraMap M L m
    rfl

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem intermediateAdeleInclusion_tmul
    (a : NumberField.AdeleRing (𝓞 K) K)
    (m : M) :
    intermediateAdeleInclusion K M L (a ⊗ₜ[K] m) =
      a ⊗ₜ[K] algebraMap M L m :=
  rfl

/-- The copy of `L` in the one-step relative adele algebra, regarded
as an `M`-algebra map. -/
def topFieldToOneStep :
    L →ₐ[M] RelativeAdeleRing K L where
  __ :=
    (Algebra.TensorProduct.includeRight
      (R := K)
      (A := NumberField.AdeleRing (𝓞 K) K)
      (B := L)).toRingHom
  commutes' _ := rfl

omit [NumberField M] [NumberField L] [Algebra K M]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem topFieldToOneStep_apply
    (x : L) :
    topFieldToOneStep K M L x =
      (1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] x :=
  rfl

/-- Canonical ring equivalence
`(𝔸_K ⊗[K] M) ⊗[M] L ≃+* 𝔸_K ⊗[K] L`.

This is the standard tensor-product cancellation isomorphism: commute
the two outer factors, commute the inner scalar extension, cancel the
base change, and commute the remaining factors back. -/
def towerRelativeAdeleRingEquiv :
    TowerRelativeAdeleRing K M L ≃+*
      RelativeAdeleRing K L := by
  letI : Algebra L (TowerRelativeAdeleRing K M L) :=
    Algebra.TensorProduct.rightAlgebra
  let e₁ :=
    (Algebra.TensorProduct.commRight
      M L (RelativeAdeleRing K M)).symm
  let e₂ :=
    Algebra.TensorProduct.congr
      (AlgEquiv.refl : L ≃ₐ[M] L)
      (Algebra.TensorProduct.commRight K M
        (NumberField.AdeleRing (𝓞 K) K)).symm
  let e₃ :=
    Algebra.TensorProduct.cancelBaseChange
      K M L L (NumberField.AdeleRing (𝓞 K) K)
  let e₄ :=
    Algebra.TensorProduct.commRight
      K L (NumberField.AdeleRing (𝓞 K) K)
  exact
    e₁.toRingEquiv.trans
      (e₂.toRingEquiv.trans
        (e₃.toRingEquiv.trans e₄.toRingEquiv))

/-- Flatten the iterated scalar extension
`(𝔸_K ⊗[K] M) ⊗[M] L` to `𝔸_K ⊗[K] L`. -/
def towerRelativeAdeleFlatten :
    TowerRelativeAdeleRing K M L →ₐ[M]
      RelativeAdeleRing K L :=
  { (towerRelativeAdeleRingEquiv K M L).toRingHom with
    commutes' := by
      intro m
      change _ =
        (1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K]
          algebraMap M L m
      simp [towerRelativeAdeleRingEquiv,
        Algebra.TensorProduct.right_algebraMap_apply,
        Algebra.smul_def] }

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem towerRelativeAdeleFlatten_tmul
    (b : RelativeAdeleRing K M)
    (x : L) :
    towerRelativeAdeleFlatten K M L (b ⊗ₜ[M] x) =
      intermediateAdeleInclusion K M L b *
        topFieldToOneStep K M L x := by
  induction b using TensorProduct.inductionOn with
  | add b₁ b₂ hb₁ hb₂ =>
      simp only [TensorProduct.add_tmul, map_add,
        add_mul, hb₁, hb₂]
  | tmul a m =>
      simp [towerRelativeAdeleFlatten,
        towerRelativeAdeleRingEquiv,
        intermediateAdeleInclusion_tmul,
        topFieldToOneStep_apply,
        Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.smul_def]

/-- Embed the bottom adele algebra into the iterated tensor model. -/
def bottomAdeleToTower :
    NumberField.AdeleRing (𝓞 K) K →ₐ[K]
      TowerRelativeAdeleRing K M L :=
  (Algebra.TensorProduct.includeLeft
      (R := M) (S := K)
      (A := RelativeAdeleRing K M) (B := L)).comp
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K)
      (A := NumberField.AdeleRing (𝓞 K) K) (B := M))

omit [NumberField M] [NumberField L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem bottomAdeleToTower_apply
    (a : NumberField.AdeleRing (𝓞 K) K) :
    bottomAdeleToTower K M L a =
      (a ⊗ₜ[K] (1 : M)) ⊗ₜ[M] (1 : L) :=
  rfl

/-- Embed `L` into the iterated tensor model. -/
def topFieldToTower :
    L →ₐ[K] TowerRelativeAdeleRing K M L :=
  { (Algebra.TensorProduct.includeRight
      (R := M)
      (A := RelativeAdeleRing K M) (B := L)).toRingHom with
    commutes' := by
      intro k
      rw [IsScalarTower.algebraMap_apply K M L]
      change
        1 ⊗ₜ[M]
            algebraMap M L (algebraMap K M k) =
          algebraMap K
            (TowerRelativeAdeleRing K M L) k
      rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul
        (R := M)
        (A := RelativeAdeleRing K M)
        (B := L)]
      change
        ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K]
            algebraMap K M k) ⊗ₜ[M] (1 : L) =
          ((algebraMap K
              (NumberField.AdeleRing (𝓞 K) K) k) ⊗ₜ[K]
                (1 : M)) ⊗ₜ[M] (1 : L)
      rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul
        (R := K)
        (A := NumberField.AdeleRing (𝓞 K) K)
        (B := M)]
      }

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem topFieldToTower_apply
    (x : L) :
    topFieldToTower K M L x =
      (1 : RelativeAdeleRing K M) ⊗ₜ[M] x :=
  rfl

/-- Expand the one-step tensor model back to the iterated tower model. -/
def towerRelativeAdeleUnflatten :
    RelativeAdeleRing K L →ₐ[K]
      TowerRelativeAdeleRing K M L :=
  { (towerRelativeAdeleRingEquiv K M L).symm.toRingHom with
    commutes' := by
      intro k
      simp [towerRelativeAdeleRingEquiv] }

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem towerRelativeAdeleUnflatten_tmul
    (a : NumberField.AdeleRing (𝓞 K) K)
    (x : L) :
    towerRelativeAdeleUnflatten K M L (a ⊗ₜ[K] x) =
      bottomAdeleToTower K M L a *
        topFieldToTower K M L x := by
  simp [towerRelativeAdeleUnflatten,
    towerRelativeAdeleRingEquiv,
    bottomAdeleToTower_apply,
    topFieldToTower_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- The flattening equivalence as an equivalence over the bottom adele
ring.  This is the form needed for invariance of determinant norms. -/
def towerRelativeAdeleAlgEquiv :
    TowerRelativeAdeleRing K M L ≃ₐ[
      NumberField.AdeleRing (𝓞 K) K]
      RelativeAdeleRing K L :=
  { towerRelativeAdeleRingEquiv K M L with
    commutes' := by
      intro a
      change
        towerRelativeAdeleFlatten K M L
            ((a ⊗ₜ[K] (1 : M)) ⊗ₜ[M] (1 : L)) =
          a ⊗ₜ[K] (1 : L)
      simp }

/-- Unit group of the tower presentation of the relative adeles of
`L`. -/
abbrev TowerRelativeIdeleGroup :=
  (TowerRelativeAdeleRing K M L)ˣ

/-- The canonical equivalence from the tower presentation of the
relative ideles of `L` to the one-step presentation over `K`. -/
def towerRelativeIdeleEquiv :
    TowerRelativeIdeleGroup K M L ≃*
      RelativeIdeleGroup K L :=
  Units.mapEquiv
    (towerRelativeAdeleRingEquiv K M L).toMulEquiv

-- Fix the canonical commutativity proof for the tower's tensor-product units.
local instance : IsMulCommutative (TowerRelativeIdeleGroup K M L) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance : IsMulCommutative (RelativeIdeleGroup.ClassGroup K L) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance : IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

namespace TowerRelativeIdeleGroup

/-- The diagonal copy of `Lˣ` in the tower relative idele group. -/
def principalIdele :
    Lˣ →* TowerRelativeIdeleGroup K M L :=
  Units.map
    (Algebra.TensorProduct.includeRight
      (R := M) (A := RelativeAdeleRing K M) (B := L)).toRingHom

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
/-- Flattening the tower presentation preserves the diagonal copy of
`Lˣ`. -/
@[simp]
theorem towerRelativeIdeleEquiv_principalIdele
    (x : Lˣ) :
    towerRelativeIdeleEquiv K M L
        (principalIdele K M L x) =
      RelativeIdeleGroup.principalIdele K L x := by
  apply Units.ext
  change
    towerRelativeAdeleFlatten K M L
        ((1 : RelativeAdeleRing K M) ⊗ₜ[M] (x : L)) =
      (1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] (x : L)
  rw [towerRelativeAdeleFlatten_tmul]
  simp [topFieldToOneStep_apply]

/-- Principal ideles in the tower presentation. -/
def principalSubgroup :
    Subgroup (TowerRelativeIdeleGroup K M L) :=
  (principalIdele K M L).range

/-- The idele class group of `L` in the tower presentation. -/
abbrev ClassGroup :=
  TowerRelativeIdeleGroup K M L ⧸
    principalSubgroup K M L

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
/-- The canonical equivalence maps tower principal ideles exactly onto
the one-step principal-ideles subgroup. -/
theorem principalSubgroup_map_towerRelativeIdeleEquiv :
    (principalSubgroup K M L).map
        (towerRelativeIdeleEquiv K M L) =
      RelativeIdeleGroup.principalSubgroup K L := by
  rw [principalSubgroup,
    RelativeIdeleGroup.principalSubgroup,
    MonoidHom.map_range]
  congr 1
  ext x
  exact congrArg Units.val
    (towerRelativeIdeleEquiv_principalIdele K M L x)

/-- Canonical equivalence between the tower and one-step presentations
of the relative idele class group of `L`. -/
def classGroupEquiv :
    ClassGroup K M L ≃*
      RelativeIdeleGroup.ClassGroup K L :=
  QuotientGroup.congr
    (principalSubgroup K M L)
    (RelativeIdeleGroup.principalSubgroup K L)
    (towerRelativeIdeleEquiv K M L)
    (principalSubgroup_map_towerRelativeIdeleEquiv K M L)

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem classGroupEquiv_mk
    (a : TowerRelativeIdeleGroup K M L) :
    classGroupEquiv K M L
        (QuotientGroup.mk' (principalSubgroup K M L) a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L)
        (towerRelativeIdeleEquiv K M L a) :=
  rfl

/-- Determinant norm from the tower presentation of `𝔸_L` to
`𝔸_M = 𝔸_K ⊗[K] M`. -/
def norm :
    TowerRelativeIdeleGroup K M L →*
      RelativeIdeleGroup K M :=
  Units.map (Algebra.norm (RelativeAdeleRing K M))

omit [NumberField M] [NumberField L] in
/-- Transitivity of determinant norms, after flattening the tower
presentation to the one-step presentation. -/
theorem norm_transitive_flatten
    (a : TowerRelativeIdeleGroup K M L) :
    RelativeIdeleGroup.norm K M (norm K M L a) =
      RelativeIdeleGroup.norm K L
        (towerRelativeIdeleEquiv K M L a) := by
  apply
    (IdeleGroup.equivAdeleRingUnits (K := K)).injective
  apply Units.ext
  change
    Algebra.norm (NumberField.AdeleRing (𝓞 K) K)
        (Algebra.norm (RelativeAdeleRing K M)
          (a : TowerRelativeAdeleRing K M L)) =
      Algebra.norm (NumberField.AdeleRing (𝓞 K) K)
        (towerRelativeAdeleFlatten K M L
          (a : TowerRelativeAdeleRing K M L))
  calc
    _ = Algebra.norm (NumberField.AdeleRing (𝓞 K) K)
          (a : TowerRelativeAdeleRing K M L) :=
      Algebra.norm_norm
    _ = _ :=
      (Algebra.norm_eq_of_algEquiv
        (towerRelativeAdeleAlgEquiv K M L)
        (a : TowerRelativeAdeleRing K M L)).symm

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional K M] in
/-- Base change of the field norm from `M` to the relative adele
algebra `𝔸_K ⊗[K] M`. -/
theorem norm_fieldInclusion
    (x : L) :
    Algebra.norm (RelativeAdeleRing K M)
        (Algebra.TensorProduct.includeRight
          (R := M) (A := RelativeAdeleRing K M) (B := L) x) =
      algebraMap M (RelativeAdeleRing K M)
        (Algebra.norm M x) := by
  classical
  let b := Module.Free.chooseBasis M L
  let bA := b.baseChange (RelativeAdeleRing K M)
  rw [Algebra.norm_eq_matrix_det bA,
    Algebra.norm_eq_matrix_det b,
    (algebraMap M (RelativeAdeleRing K M)).map_det]
  congr 1
  ext i j
  simp [bA, b, Algebra.smul_def,
    Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.TensorProduct.tmul_mul_tmul]

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional K M] in
/-- The tower idele norm carries a principal idele to the principal
idele of the field norm. -/
@[simp]
theorem norm_principalIdele
    (x : Lˣ) :
    norm K M L (principalIdele K M L x) =
      RelativeIdeleGroup.principalIdele K M
        (Units.map (Algebra.norm M) x) := by
  apply Units.ext
  exact norm_fieldInclusion K M L (x : L)

/-- The tower norm descended to actual idele class groups. -/
def classNorm :
    ClassGroup K M L →*
      RelativeIdeleGroup.ClassGroup K M :=
  QuotientGroup.map
    (principalSubgroup K M L)
    (RelativeIdeleGroup.principalSubgroup K M)
    (norm K M L)
    (by
      rintro _ ⟨x, rfl⟩
      exact
        ⟨Units.map (Algebra.norm M) x,
          (norm_principalIdele K M L x).symm⟩)

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional K M] in
@[simp]
theorem classNorm_mk
    (a : TowerRelativeIdeleGroup K M L) :
    classNorm K M L
        (QuotientGroup.mk'
          (principalSubgroup K M L) a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K M)
        (norm K M L a) :=
  rfl

end TowerRelativeIdeleGroup

section NormQuotientSequence

/-- The norm quotient `C_M / N_{L/M} C_L` in the fixed-bottom-field
tower model. -/
abbrev IntermediateClassNormQuotient :=
  RelativeIdeleGroup.ClassGroup K M ⧸
    (TowerRelativeIdeleGroup.classNorm K M L).range

/-- The composite class norm `C_L → C_M → C_K` in the tower model. -/
def towerCompositeClassNorm :
    TowerRelativeIdeleGroup.ClassGroup K M L →*
      IdeleClassGroup K :=
  (RelativeIdeleGroup.classNorm K M).comp
    (TowerRelativeIdeleGroup.classNorm K M L)

omit [NumberField M] in
/-- After identifying the tower presentation with the one-step
presentation, the composite tower norm is the ordinary class norm from
`L` to `K`. -/
theorem towerCompositeClassNorm_eq_ideleClassNorm
    (c : TowerRelativeIdeleGroup.ClassGroup K M L) :
    towerCompositeClassNorm K M L c =
      RelativeIdeleGroup.classNorm K L
        (TowerRelativeIdeleGroup.classGroupEquiv K M L c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  simp only [towerCompositeClassNorm, MonoidHom.comp_apply]
  exact congrArg
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K))
    (TowerRelativeIdeleGroup.norm_transitive_flatten K M L a)

omit [NumberField M] in
/-- The tower composite norm and the ordinary one-step norm have the
same subgroup of norms in `C_K`. -/
theorem towerCompositeClassNorm_range_eq :
    (towerCompositeClassNorm K M L).range =
      (RelativeIdeleGroup.classNorm K L).range := by
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    exact
      ⟨TowerRelativeIdeleGroup.classGroupEquiv K M L d,
        (towerCompositeClassNorm_eq_ideleClassNorm
          K M L d).symm⟩
  · rintro ⟨d, rfl⟩
    refine
      ⟨(TowerRelativeIdeleGroup.classGroupEquiv K M L).symm d,
        ?_⟩
    rw [towerCompositeClassNorm_eq_ideleClassNorm,
      MulEquiv.apply_symm_apply]

/-- The corresponding concrete quotient `C_K / N_{L/K} C_L`, before
identifying the tower presentation of `C_L` with the one-step
presentation. -/
abbrev TowerCompositeClassNormQuotient :=
  IdeleClassGroup K ⧸
    (towerCompositeClassNorm K M L).range

/-- Canonical identification of the tower composite norm quotient with
the existing one-step norm quotient `C_K / N_{L/K}C_L`. -/
def towerCompositeClassNormQuotientEquiv :
    TowerCompositeClassNormQuotient K M L ≃*
      RelativeIdeleGroup.ClassNormQuotient K L :=
  QuotientGroup.congr
    (towerCompositeClassNorm K M L).range
    (RelativeIdeleGroup.classNorm K L).range
    (MulEquiv.refl (IdeleClassGroup K))
    (by
      simpa using towerCompositeClassNorm_range_eq K M L)

/-- The norm-induced first map

`C_M / N_{L/M}C_L → C_K / N_{L/K}C_L`.
-/
def intermediateToCompositeNormQuotient :
    IntermediateClassNormQuotient K M L →*
      TowerCompositeClassNormQuotient K M L :=
  QuotientGroup.map
    (TowerRelativeIdeleGroup.classNorm K M L).range
    (towerCompositeClassNorm K M L).range
    (RelativeIdeleGroup.classNorm K M)
    (by
      rintro _ ⟨c, rfl⟩
      exact ⟨c, rfl⟩)

/-- The quotient map

`C_K / N_{L/K}C_L → C_K / N_{M/K}C_M`.
-/
def compositeToBaseNormQuotient :
    TowerCompositeClassNormQuotient K M L →*
      RelativeIdeleGroup.ClassNormQuotient K M :=
  QuotientGroup.map
    (towerCompositeClassNorm K M L).range
    (RelativeIdeleGroup.classNorm K M).range
    (MonoidHom.id (IdeleClassGroup K))
    (by
      rintro _ ⟨c, rfl⟩
      exact
        ⟨TowerRelativeIdeleGroup.classNorm K M L c, rfl⟩)

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L] in
@[simp]
theorem intermediateToCompositeNormQuotient_mk
    (c : RelativeIdeleGroup.ClassGroup K M) :
    intermediateToCompositeNormQuotient K M L
        (QuotientGroup.mk'
          (TowerRelativeIdeleGroup.classNorm K M L).range c) =
      QuotientGroup.mk'
        (towerCompositeClassNorm K M L).range
        (RelativeIdeleGroup.classNorm K M c) :=
  rfl

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L] in
@[simp]
theorem compositeToBaseNormQuotient_mk
    (c : IdeleClassGroup K) :
    compositeToBaseNormQuotient K M L
        (QuotientGroup.mk'
          (towerCompositeClassNorm K M L).range c) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.classNorm K M).range c :=
  rfl

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L] in
/-- Exactness of the concrete tower norm-quotient sequence. -/
theorem intermediateToCompositeNormQuotient_range_eq_ker :
    MonoidHom.range
        (intermediateToCompositeNormQuotient K M L) =
      MonoidHom.ker
        (compositeToBaseNormQuotient K M L) := by
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    refine QuotientGroup.induction_on a ?_
    intro c
    change
      QuotientGroup.mk'
          (RelativeIdeleGroup.classNorm K M).range
          (RelativeIdeleGroup.classNorm K M c) = 1
    exact
      (QuotientGroup.eq_one_iff
        (RelativeIdeleGroup.classNorm K M c)).2 ⟨c, rfl⟩
  · intro hq
    refine QuotientGroup.induction_on q ?_ hq
    intro c hc
    change
      QuotientGroup.mk'
          (RelativeIdeleGroup.classNorm K M).range c = 1
      at hc
    have hcRange :
        c ∈ (RelativeIdeleGroup.classNorm K M).range :=
      (QuotientGroup.eq_one_iff c).1 hc
    obtain ⟨d, rfl⟩ := hcRange
    refine
      ⟨QuotientGroup.mk'
          (TowerRelativeIdeleGroup.classNorm K M L).range d,
        ?_⟩
    rfl

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L] in
/-- The last map in the tower norm-quotient sequence is onto. -/
theorem compositeToBaseNormQuotient_surjective :
    Function.Surjective
      (compositeToBaseNormQuotient K M L) := by
  intro q
  refine QuotientGroup.induction_on q ?_
  intro c
  exact
    ⟨QuotientGroup.mk'
        (towerCompositeClassNorm K M L).range c,
      rfl⟩

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L] in
/-- Cardinal bound supplied by the actual right-exact tower sequence:

`#(C_K / N_{L/K}C_L) ≤
  #(C_M / N_{L/M}C_L) · #(C_K / N_{M/K}C_M)`.

Only finiteness of the two outer quotients is required; finiteness of
the middle quotient is constructed from exactness. -/
theorem towerCompositeClassNormQuotient_card_le_mul
    [Finite (IntermediateClassNormQuotient K M L)]
    [Finite (RelativeIdeleGroup.ClassNormQuotient K M)] :
    Nat.card (TowerCompositeClassNormQuotient K M L) ≤
      Nat.card (IntermediateClassNormQuotient K M L) *
        Nat.card (RelativeIdeleGroup.ClassNormQuotient K M) := by
  let A := IntermediateClassNormQuotient K M L
  let B := TowerCompositeClassNormQuotient K M L
  let C := RelativeIdeleGroup.ClassNormQuotient K M
  let f : A →* B :=
    intermediateToCompositeNormQuotient K M L
  let g : B →* C :=
    compositeToBaseNormQuotient K M L
  let : Fintype A := Fintype.ofFinite A
  let : Fintype C := Fintype.ofFinite C
  let : Fintype B :=
    Group.fintypeOfKerEqRange f g
      (intermediateToCompositeNormQuotient_range_eq_ker
        K M L).symm
  have hg :
      Function.Surjective g :=
    compositeToBaseNormQuotient_surjective K M L
  have hquot :
      Nat.card (B ⧸ g.ker) = Nat.card C :=
    Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective
        g hg).toEquiv
  have hrange :
      Nat.card f.range ≤ Nat.card A :=
    Nat.card_le_card_of_surjective
      f.rangeRestrict
      f.rangeRestrict_surjective
  calc
    Nat.card B =
        Nat.card (B ⧸ g.ker) *
          Nat.card g.ker :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup
        g.ker
    _ = Nat.card C * Nat.card f.range := by
      rw [hquot,
        ← intermediateToCompositeNormQuotient_range_eq_ker
          K M L]
    _ ≤ Nat.card C * Nat.card A :=
      Nat.mul_le_mul_left (Nat.card C) hrange
    _ = Nat.card A * Nat.card C := Nat.mul_comm _ _

omit [NumberField M] in
/-- The tower cardinal bound in the standard one-step presentation:

`#(C_K / N_{L/K}C_L) ≤
  #(C_M / N_{L/M}C_L) · #(C_K / N_{M/K}C_M)`.
-/
theorem ideleClassNormQuotient_card_le_mul
    [Finite (IntermediateClassNormQuotient K M L)]
    [Finite (RelativeIdeleGroup.ClassNormQuotient K M)] :
    Nat.card (RelativeIdeleGroup.ClassNormQuotient K L) ≤
      Nat.card (IntermediateClassNormQuotient K M L) *
        Nat.card (RelativeIdeleGroup.ClassNormQuotient K M) := by
  calc
    Nat.card (RelativeIdeleGroup.ClassNormQuotient K L) =
        Nat.card (TowerCompositeClassNormQuotient K M L) :=
      Nat.card_congr
        (towerCompositeClassNormQuotientEquiv K M L).symm.toEquiv
    _ ≤ Nat.card (IntermediateClassNormQuotient K M L) *
          Nat.card (RelativeIdeleGroup.ClassNormQuotient K M) :=
      towerCompositeClassNormQuotient_card_le_mul K M L

end NormQuotientSequence

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.BaseChange
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Base change of idele-class norms along a pushout square

For a pushout square of finite extensions

```
K  ─→  M
│       │
↓       ↓
L  ─→  N
```

this file constructs the maps on relative ideles and idele classes
that occur after adjoining roots of unity.
Keeping the bottom adele ring fixed makes the norm square an actual
determinant-norm base-change identity.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

universe u

variable
    (K M L N : Type u)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra K L]
    [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    [Algebra.IsPushout K M L N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N]

-- These canonical commutativity proofs are local to the imported tower
-- module; retain them here for the quotient-group instances.
local instance (A B C : Type u) [Field A] [NumberField A]
    [Field B] [Field C] [Algebra A B] [Algebra B C] :
    IsMulCommutative (TowerRelativeIdeleGroup A B C) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance (A B : Type u) [Field A] [NumberField A]
    [Field B] [Algebra A B] :
    IsMulCommutative (RelativeIdeleGroup.ClassGroup A B) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance (A : Type u) [Field A] [NumberField A] :
    IsMulCommutative (IdeleClassGroup A) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- The scalar extension of the one-step `K`-presentation of the
relative adeles of `L` from the bottom adele ring to
`𝔸_K ⊗[K] M`. -/
abbrev BaseChangedRelativeAdeleRing :=
  RelativeAdeleRing K M ⊗[K] L

/-- For a pushout `N = M ⊗[K] L`, the tower presentation

`(𝔸_K ⊗[K] M) ⊗[M] N`

is canonically the scalar extension

`(𝔸_K ⊗[K] M) ⊗[K] L`.
-/
def pushoutTowerAdeleEquiv :
    TowerRelativeAdeleRing K M N ≃ₐ[
      RelativeAdeleRing K M]
      BaseChangedRelativeAdeleRing K M L := by
  letI : Algebra N (TowerRelativeAdeleRing K M N) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Algebra L (BaseChangedRelativeAdeleRing K M L) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Algebra.IsPushout K L M N :=
    Algebra.IsPushout.symm
      (inferInstance : Algebra.IsPushout K M L N)
  let e₁ :=
    (Algebra.TensorProduct.commRight
      M N (RelativeAdeleRing K M)).symm
  let e₂ :=
    Algebra.IsPushout.cancelBaseChangeAlg
      K L M N (RelativeAdeleRing K M)
  let e₃ :=
    Algebra.TensorProduct.commRight
      K L (RelativeAdeleRing K M)
  refine
    { e₁.toRingEquiv.trans
        (e₂.toRingEquiv.trans e₃.toRingEquiv) with
      commutes' := ?_ }
  intro a
  simp [e₁, e₂, e₃]

/-- Scalar extension of coefficients from the bottom adele ring to
`𝔸_K ⊗[K] M`, while retaining the top field `L`. -/
def baseChangedRelativeAdeleMap :
    RelativeAdeleRing K L →ₐ[K]
      BaseChangedRelativeAdeleRing K M L :=
  Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K)
      (A := NumberField.AdeleRing (𝓞 K) K) (B := M))
    (AlgHom.id K L)

/-- Inclusion from the relative adeles of `L/K` to the tower
presentation of the relative adeles of `N/M`, induced by the pushout
square. -/
def pushoutTowerAdeleInclusion :
    RelativeAdeleRing K L →+*
      TowerRelativeAdeleRing K M N :=
  (pushoutTowerAdeleEquiv K M L N).symm.toRingHom.comp
    (baseChangedRelativeAdeleMap K M L).toRingHom

omit [NumberField M] [NumberField L] [NumberField N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N] in
@[simp]
theorem pushoutTowerAdeleInclusion_tmul
    (a : NumberField.AdeleRing (𝓞 K) K)
    (x : L) :
    pushoutTowerAdeleInclusion K M L N (a ⊗ₜ[K] x) =
      (a ⊗ₜ[K] (1 : M)) ⊗ₜ[M]
        algebraMap L N x := by
  let : Algebra N (RelativeAdeleRing K M ⊗[M] N) :=
    Algebra.TensorProduct.rightAlgebra
  let : Algebra L (RelativeAdeleRing K M ⊗[K] L) :=
    Algebra.TensorProduct.rightAlgebra
  have : Algebra.IsPushout K L M N :=
    Algebra.IsPushout.symm
      (inferInstance : Algebra.IsPushout K M L N)
  change
    Algebra.TensorProduct.commRight M N (RelativeAdeleRing K M)
        ((Algebra.IsPushout.cancelBaseChangeAlg
          K L M N (RelativeAdeleRing K M)).symm
          ((Algebra.TensorProduct.commRight
            K L (RelativeAdeleRing K M)).symm
            ((a ⊗ₜ[K] (1 : M)) ⊗ₜ[K] x))) =
      (a ⊗ₜ[K] (1 : M)) ⊗ₜ[M] algebraMap L N x
  simp only [Algebra.TensorProduct.commRight_symm_tmul,
    Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul,
    Algebra.TensorProduct.commRight_tmul]

/-- Inclusion on unit groups induced by a pushout square of fields. -/
def pushoutTowerIdeleInclusion :
    RelativeIdeleGroup K L →*
      TowerRelativeIdeleGroup K M N :=
  Units.map (pushoutTowerAdeleInclusion K M L N)

omit [NumberField M] [NumberField L] [NumberField N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N] in
/-- The pushout inclusion sends a principal idele of `L` to the
principal idele of its image in `N`. -/
@[simp]
theorem pushoutTowerIdeleInclusion_principalIdele
    (x : Lˣ) :
    pushoutTowerIdeleInclusion K M L N
        (RelativeIdeleGroup.principalIdele K L x) =
      TowerRelativeIdeleGroup.principalIdele K M N
        (Units.map (algebraMap L N) x) := by
  apply Units.ext
  change
    pushoutTowerAdeleInclusion K M L N
        ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] (x : L)) =
      (1 : RelativeAdeleRing K M) ⊗ₜ[M]
        algebraMap L N (x : L)
  rw [pushoutTowerAdeleInclusion_tmul]
  rfl

omit [NumberField M] [NumberField L] [NumberField N]
    [FiniteDimensional K M] [FiniteDimensional M N]
    [FiniteDimensional L N] in
/-- Determinant norms commute with the pushout inclusion.  This is the
idele-level norm square used after adjoining roots of unity. -/
theorem pushoutTowerIdeleNorm_inclusion
    (a : RelativeIdeleGroup K L) :
    TowerRelativeIdeleGroup.norm K M N
        (pushoutTowerIdeleInclusion K M L N a) =
      RelativeIdeleGroup.inclusion K M
        (RelativeIdeleGroup.norm K L a) := by
  apply Units.ext
  let f :
      NumberField.AdeleRing (𝓞 K) K →ₐ[K]
        RelativeAdeleRing K M :=
    Algebra.TensorProduct.includeLeft
      (R := K) (S := K)
      (A := NumberField.AdeleRing (𝓞 K) K) (B := M)
  change
    Algebra.norm (RelativeAdeleRing K M)
        (pushoutTowerAdeleInclusion K M L N
          (a : RelativeAdeleRing K L)) =
      f (Algebra.norm
        (NumberField.AdeleRing (𝓞 K) K)
        (a : RelativeAdeleRing K L))
  calc
    _ = Algebra.norm (RelativeAdeleRing K M)
          (pushoutTowerAdeleEquiv K M L N
            (pushoutTowerAdeleInclusion K M L N
              (a : RelativeAdeleRing K L))) :=
      (Algebra.norm_eq_of_algEquiv
        (pushoutTowerAdeleEquiv K M L N)
        (pushoutTowerAdeleInclusion K M L N
          (a : RelativeAdeleRing K L))).symm
    _ = Algebra.norm (RelativeAdeleRing K M)
          (baseChangedRelativeAdeleMap K M L
            (a : RelativeAdeleRing K L)) := by
      simp [pushoutTowerAdeleInclusion]
    _ = f (Algebra.norm
          (NumberField.AdeleRing (𝓞 K) K)
          (a : RelativeAdeleRing K L)) :=
      (map_norm_tensorProduct_baseChange
        (K := K) (L := L) f
        (a : RelativeAdeleRing K L)).symm

/-- The pushout inclusion descended to relative idele class groups. -/
def pushoutTowerClassInclusion :
    RelativeIdeleGroup.ClassGroup K L →*
      TowerRelativeIdeleGroup.ClassGroup K M N :=
  QuotientGroup.map
    (RelativeIdeleGroup.principalSubgroup K L)
    (TowerRelativeIdeleGroup.principalSubgroup K M N)
    (pushoutTowerIdeleInclusion K M L N)
    (by
      rintro _ ⟨x, rfl⟩
      exact
        ⟨Units.map (algebraMap L N) x,
          (pushoutTowerIdeleInclusion_principalIdele
            K M L N x).symm⟩)

omit [NumberField M] [NumberField L] [NumberField N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N] in
@[simp]
theorem pushoutTowerClassInclusion_mk
    (a : RelativeIdeleGroup K L) :
    pushoutTowerClassInclusion K M L N
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) a) =
      QuotientGroup.mk'
        (TowerRelativeIdeleGroup.principalSubgroup K M N)
        (pushoutTowerIdeleInclusion K M L N a) :=
  rfl

omit [NumberField M] [NumberField L] [NumberField N]
    [FiniteDimensional K M] [FiniteDimensional L N] in
/-- The determinant-norm square after adjoining the pushout field,
descended to actual relative idele class groups. -/
theorem pushoutTowerClassNorm_inclusion
    (c : RelativeIdeleGroup.ClassGroup K L) :
    TowerRelativeIdeleGroup.classNorm K M N
        (pushoutTowerClassInclusion K M L N c) =
      RelativeIdeleGroup.classInclusion K M
        (RelativeIdeleGroup.classNorm K L c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K M)
        (TowerRelativeIdeleGroup.norm K M N
          (pushoutTowerIdeleInclusion K M L N a)) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K M)
        (RelativeIdeleGroup.inclusion K M
          (RelativeIdeleGroup.norm K L a))
  exact congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K M))
    (pushoutTowerIdeleNorm_inclusion K M L N a)

/-- The map on degree-zero class-norm quotients induced by the pushout
inclusion. -/
def pushoutNormQuotientMap :
    RelativeIdeleGroup.ClassNormQuotient K L →*
      IntermediateClassNormQuotient K M N :=
  QuotientGroup.map
    (RelativeIdeleGroup.classNorm K L).range
    (TowerRelativeIdeleGroup.classNorm K M N).range
    (RelativeIdeleGroup.classInclusion K M)
    (by
      rintro _ ⟨c, rfl⟩
      exact
        ⟨pushoutTowerClassInclusion K M L N c,
          pushoutTowerClassNorm_inclusion K M L N c⟩)

omit [NumberField M] [NumberField L] [NumberField N]
    [FiniteDimensional K M] [FiniteDimensional L N] in
@[simp]
theorem pushoutNormQuotientMap_mk
    (c : IdeleClassGroup K) :
    pushoutNormQuotientMap K M L N
        (QuotientGroup.mk' (RelativeIdeleGroup.classNorm K L).range c) =
      QuotientGroup.mk'
        (TowerRelativeIdeleGroup.classNorm K M N).range
        (RelativeIdeleGroup.classInclusion K M c) :=
  rfl

omit [NumberField M] in
/-- Norm followed by class inclusion is the extension-degree power on
the base idele class group. -/
theorem ideleClassNorm_classInclusion
    (c : IdeleClassGroup K) :
    RelativeIdeleGroup.classNorm K M
        (RelativeIdeleGroup.classInclusion K M c) =
      c ^ Module.finrank K M := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (RelativeIdeleGroup.norm K M
          (RelativeIdeleGroup.inclusion K M a)) =
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a) ^
          Module.finrank K M
  rw [RelativeIdeleGroup.norm_inclusion, map_pow]

/-- Change the chosen intermediate field in the tower presentation of
the relative idele class group of `N`, keeping the bottom field `K`
fixed. -/
def changeIntermediateClassGroupEquiv :
    TowerRelativeIdeleGroup.ClassGroup K M N ≃*
      TowerRelativeIdeleGroup.ClassGroup K L N :=
  (TowerRelativeIdeleGroup.classGroupEquiv K M N).trans
    (TowerRelativeIdeleGroup.classGroupEquiv K L N).symm

omit [NumberField M] [NumberField L] [Algebra.IsPushout K M L N] in
/-- Changing the intermediate tower presentation does not change the
composite class norm to `K`. -/
theorem towerCompositeClassNorm_changeIntermediate
    (c : TowerRelativeIdeleGroup.ClassGroup K M N) :
    towerCompositeClassNorm K L N
        (changeIntermediateClassGroupEquiv K M L N c) =
      towerCompositeClassNorm K M N c := by
  rw [towerCompositeClassNorm_eq_ideleClassNorm,
    towerCompositeClassNorm_eq_ideleClassNorm]
  simp [changeIntermediateClassGroupEquiv]

omit [NumberField M] [NumberField L] [Algebra.IsPushout K M L N] in
/-- Every composite norm through `M` is, after changing the tower
presentation, already a norm through `L`. -/
theorem towerCompositeClassNorm_mem_ideleClassNormRange
    (c : TowerRelativeIdeleGroup.ClassGroup K M N) :
    towerCompositeClassNorm K M N c ∈
      (RelativeIdeleGroup.classNorm K L).range := by
  refine
    ⟨TowerRelativeIdeleGroup.classNorm K L N
        (changeIntermediateClassGroupEquiv K M L N c),
      ?_⟩
  exact towerCompositeClassNorm_changeIntermediate K M L N c

/-- Norm back from the pushout target quotient to the original
class-norm quotient. -/
def pushoutNormQuotientNormBack :
    IntermediateClassNormQuotient K M N →*
      RelativeIdeleGroup.ClassNormQuotient K L :=
  QuotientGroup.map
    (TowerRelativeIdeleGroup.classNorm K M N).range
    (RelativeIdeleGroup.classNorm K L).range
    (RelativeIdeleGroup.classNorm K M)
    (by
      rintro _ ⟨c, rfl⟩
      exact
        towerCompositeClassNorm_mem_ideleClassNormRange
          K M L N c)

omit [NumberField M] [NumberField L] [Algebra.IsPushout K M L N] in
@[simp]
theorem pushoutNormQuotientNormBack_mk
    (c : RelativeIdeleGroup.ClassGroup K M) :
    pushoutNormQuotientNormBack K M L N
        (QuotientGroup.mk'
          (TowerRelativeIdeleGroup.classNorm K M N).range c) =
      QuotientGroup.mk' (RelativeIdeleGroup.classNorm K L).range
        (RelativeIdeleGroup.classNorm K M c) :=
  rfl

omit [NumberField M] [NumberField L] in
/-- The norm-back composite is the `[M:K]`-power map on the original
class-norm quotient. -/
theorem pushoutNormQuotientNormBack_comp_map
    (q : RelativeIdeleGroup.ClassNormQuotient K L) :
    pushoutNormQuotientNormBack K M L N
        (pushoutNormQuotientMap K M L N q) =
      q ^ Module.finrank K M := by
  refine QuotientGroup.induction_on q ?_
  intro c
  change
    QuotientGroup.mk' (RelativeIdeleGroup.classNorm K L).range
        (RelativeIdeleGroup.classNorm K M
          (RelativeIdeleGroup.classInclusion K M c)) =
      (QuotientGroup.mk' (RelativeIdeleGroup.classNorm K L).range c) ^
        Module.finrank K M
  rw [ideleClassNorm_classInclusion, map_pow]

omit [NumberField M] [NumberField L] in
/-- If the `[M:K]`-power map on the original norm quotient is
injective, then so is the map induced by the pushout inclusion. -/
theorem pushoutNormQuotientMap_injective_of_pow_injective
    (hpow :
      Function.Injective
        (fun q : RelativeIdeleGroup.ClassNormQuotient K L =>
          q ^ Module.finrank K M)) :
    Function.Injective (pushoutNormQuotientMap K M L N) := by
  intro x y hxy
  apply hpow
  change
    x ^ Module.finrank K M =
      y ^ Module.finrank K M
  rw [← pushoutNormQuotientNormBack_comp_map K M L N x,
    ← pushoutNormQuotientNormBack_comp_map K M L N y,
    hxy]

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Galois.CyclicPrimeDegreeSubextension
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# A prime-degree intermediate field of a finite cyclic extension

This file supplies an induction field for finite cyclic extensions.
If `L / K` is a nontrivial finite cyclic Galois extension, choose a
prime `p ∣ [L : K]`.  For a generator `σ` of its Galois group, the
subgroup generated by `σ ^ p` has index `p`.  Its fixed field is
therefore an actual cyclic Galois extension of `K` of degree `p`, while
the remaining extension has degree `[L : K] / p`.
-/

noncomputable section

variable {K L : Type}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)]

local notation "G" => L ≃ₐ[K] L

/-- A fixed generator of the cyclic Galois group. -/
noncomputable def cyclicGaloisGenerator : G :=
  (IsCyclic.exists_generator (α := G)).choose

omit [FiniteDimensional K L] [IsGalois K L] in
theorem mem_zpowers_cyclicGaloisGenerator (σ : G) :
    σ ∈ Subgroup.zpowers
      (cyclicGaloisGenerator (K := K) (L := L)) :=
  (IsCyclic.exists_generator (α := G)).choose_spec σ

theorem orderOf_cyclicGaloisGenerator :
    orderOf (cyclicGaloisGenerator (K := K) (L := L)) =
      Module.finrank K L := by
  rw [orderOf_eq_card_of_forall_mem_zpowers
    (mem_zpowers_cyclicGaloisGenerator (K := K) (L := L))]
  exact IsGalois.card_aut_eq_finrank K L

/-- A prime divisor of the degree of a nontrivial cyclic extension. -/
noncomputable def cyclicDegreePrime
    (hdegree : 1 < Module.finrank K L) : ℕ :=
  (Nat.exists_prime_and_dvd
    (ne_of_gt hdegree)).choose

omit [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] in
theorem cyclicDegreePrime_prime
    (hdegree : 1 < Module.finrank K L) :
    (cyclicDegreePrime (K := K) (L := L) hdegree).Prime :=
  (Nat.exists_prime_and_dvd
    (ne_of_gt hdegree)).choose_spec.1

omit [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] in
theorem cyclicDegreePrime_dvd_finrank
    (hdegree : 1 < Module.finrank K L) :
    cyclicDegreePrime (K := K) (L := L) hdegree ∣
      Module.finrank K L :=
  (Nat.exists_prime_and_dvd
    (ne_of_gt hdegree)).choose_spec.2

/-- The subgroup generated by `σ ^ p`; it has index `p`. -/
noncomputable def cyclicPrimeDegreeSubgroup
    (hdegree : 1 < Module.finrank K L) :
    Subgroup G :=
  Subgroup.zpowers
    ((cyclicGaloisGenerator (K := K) (L := L)) ^
      cyclicDegreePrime (K := K) (L := L) hdegree)

theorem cyclicPrimeDegreeSubgroup_card
    (hdegree : 1 < Module.finrank K L) :
    Nat.card
        (cyclicPrimeDegreeSubgroup
          (K := K) (L := L) hdegree) =
      Module.finrank K L /
        cyclicDegreePrime (K := K) (L := L) hdegree := by
  rw [cyclicPrimeDegreeSubgroup, Nat.card_zpowers,
    orderOf_pow_of_dvd
      (cyclicDegreePrime_prime
        (K := K) (L := L) hdegree).ne_zero
      (by
        rw [orderOf_cyclicGaloisGenerator]
        exact cyclicDegreePrime_dvd_finrank
          (K := K) (L := L) hdegree),
    orderOf_cyclicGaloisGenerator]

theorem cyclicPrimeDegreeSubgroup_index
    (hdegree : 1 < Module.finrank K L) :
    (cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree).index =
        cyclicDegreePrime (K := K) (L := L) hdegree := by
  let P :=
    cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree
  let p :=
    cyclicDegreePrime (K := K) (L := L) hdegree
  have hp : p.Prime :=
    cyclicDegreePrime_prime
      (K := K) (L := L) hdegree
  have hpDvd : p ∣ Module.finrank K L :=
    cyclicDegreePrime_dvd_finrank
      (K := K) (L := L) hdegree
  have hcardP :
      Nat.card P = Module.finrank K L / p :=
    cyclicPrimeDegreeSubgroup_card
      (K := K) (L := L) hdegree
  have hcardG :
      Nat.card G = Module.finrank K L :=
    IsGalois.card_aut_eq_finrank K L
  have hmul :
      (Module.finrank K L / p) * P.index =
        Module.finrank K L := by
    simpa only [hcardP, ← Nat.card_eq_fintype_card, hcardG] using
      P.card_mul_index
  have hdivpos :
      0 < Module.finrank K L / p :=
    Nat.div_pos
      (Nat.le_of_dvd Module.finrank_pos hpDvd)
      hp.pos
  apply Nat.mul_left_cancel hdivpos
  calc
    (Module.finrank K L / p) * P.index =
        Module.finrank K L := hmul
    _ = (Module.finrank K L / p) * p :=
      (Nat.div_mul_cancel hpDvd).symm

noncomputable instance cyclicPrimeDegreeSubgroup_normal
    (hdegree : 1 < Module.finrank K L) :
    (cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree).Normal :=
  inferInstance

/-- The fixed field of the chosen index-prime subgroup. -/
noncomputable def cyclicPrimeDegreeIntermediate
    (hdegree : 1 < Module.finrank K L) :
    IntermediateField K L :=
  IntermediateField.fixedField
    (cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree)

noncomputable instance cyclicPrimeDegreeIntermediate_isGalois
    (hdegree : 1 < Module.finrank K L) :
    IsGalois K
      (cyclicPrimeDegreeIntermediate
        (K := K) (L := L) hdegree) := by
  unfold cyclicPrimeDegreeIntermediate
  infer_instance

theorem cyclicPrimeDegreeIntermediate_finrank
    (hdegree : 1 < Module.finrank K L) :
    Module.finrank K
        (cyclicPrimeDegreeIntermediate
          (K := K) (L := L) hdegree) =
      cyclicDegreePrime (K := K) (L := L) hdegree := by
  let P :=
    cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree
  let M :=
    cyclicPrimeDegreeIntermediate
      (K := K) (L := L) hdegree
  let : P.Normal :=
    cyclicPrimeDegreeSubgroup_normal
      (K := K) (L := L) hdegree
  let : IsGalois K M :=
    cyclicPrimeDegreeIntermediate_isGalois
      (K := K) (L := L) hdegree
  calc
    Module.finrank K M =
        Nat.card (M ≃ₐ[K] M) :=
      (IsGalois.card_aut_eq_finrank K M).symm
    _ = Nat.card (G ⧸ P) :=
      Nat.card_congr
        (IsGalois.normalAutEquivQuotient P).symm.toEquiv
    _ = P.index := by
      rw [P.index_eq_card]
    _ = cyclicDegreePrime (K := K) (L := L) hdegree :=
      cyclicPrimeDegreeSubgroup_index
        (K := K) (L := L) hdegree

theorem cyclicPrimeDegreeIntermediate_top_finrank
    (hdegree : 1 < Module.finrank K L) :
    Module.finrank
        (cyclicPrimeDegreeIntermediate
          (K := K) (L := L) hdegree)
        L =
      Module.finrank K L /
        cyclicDegreePrime (K := K) (L := L) hdegree := by
  unfold cyclicPrimeDegreeIntermediate
  rw [IntermediateField.finrank_fixedField_eq_card,
    cyclicPrimeDegreeSubgroup_card]

noncomputable instance cyclicPrimeDegreeIntermediate_top_isGalois
    (hdegree : 1 < Module.finrank K L) :
    IsGalois
      (cyclicPrimeDegreeIntermediate
        (K := K) (L := L) hdegree)
      L := by
  unfold cyclicPrimeDegreeIntermediate
  exact
    IsGalois.of_fixed_field L
      (cyclicPrimeDegreeSubgroup
        (K := K) (L := L) hdegree)

noncomputable instance cyclicPrimeDegreeIntermediate_base_isCyclic
    (hdegree : 1 < Module.finrank K L) :
    IsCyclic
      (cyclicPrimeDegreeIntermediate
          (K := K) (L := L) hdegree ≃ₐ[K]
        cyclicPrimeDegreeIntermediate
          (K := K) (L := L) hdegree) := by
  let P :=
    cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree
  let : P.Normal :=
    cyclicPrimeDegreeSubgroup_normal
      (K := K) (L := L) hdegree
  exact
    (IsGalois.normalAutEquivQuotient P).isCyclic.mp
      (isCyclic_of_surjective
        (QuotientGroup.mk' P)
        (QuotientGroup.mk'_surjective P))

noncomputable instance cyclicPrimeDegreeIntermediate_top_isCyclic
    (hdegree : 1 < Module.finrank K L) :
    IsCyclic
      (L ≃ₐ[
        cyclicPrimeDegreeIntermediate
          (K := K) (L := L) hdegree] L) := by
  let P :=
    cyclicPrimeDegreeSubgroup
      (K := K) (L := L) hdegree
  exact
    (IntermediateField.subgroupEquivAlgEquiv P).isCyclic.mp
      (inferInstance : IsCyclic P)

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Topology
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The idele topology

The idele group `I_K` carries the restricted-product topology. This file records
the topological-group structure and the continuity of every local
component map.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section


variable (K : Type*) [Field K] [NumberField K]

/-- The local integral-unit subgroup is open in the multiplicative group of a
finite completion. -/
theorem isOpen_finiteLocalUnits (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen
      ((v.adicCompletionIntegers K).units :
        Set (v.adicCompletion K)ˣ) :=
  Submonoid.isOpen_units (Valued.isOpen_valuationSubring _)

instance finiteLocalUnitsOpen :
    Fact (∀ v : HeightOneSpectrum (𝓞 K),
      IsOpen
        ((v.adicCompletionIntegers K).units :
          Set (v.adicCompletion K)ˣ)) :=
  ⟨isOpen_finiteLocalUnits K⟩

instance finiteIdeleGroupIsTopologicalGroup :
    IsTopologicalGroup (FiniteIdeleGroup K) :=
  inferInstance

instance ideleGroupIsTopologicalGroup :
    IsTopologicalGroup (IdeleGroup K) :=
  inferInstance

instance finiteIdeleGroupT2Space :
    T2Space (FiniteIdeleGroup K) :=
  inferInstance

instance infiniteAdeleRingT2Space :
    T2Space (NumberField.InfiniteAdeleRing K) := by
  change T2Space ((v : InfinitePlace K) → v.Completion)
  infer_instance

instance infiniteIdeleGroupT2Space :
    T2Space (InfiniteIdeleGroup K) :=
  inferInstance

instance ideleGroupT2Space :
    T2Space (IdeleGroup K) :=
  inferInstance

namespace IdeleGroup

variable {K}

/-- Evaluation at an archimedean place is a continuous homomorphism. -/
def infiniteComponentContinuous (v : InfinitePlace K) :
    IdeleGroup K →ₜ* v.Completionˣ where
  __ := infiniteComponent v
  continuous_toFun :=
    (continuous_apply v).comp
      (ContinuousMulEquiv.piUnits.continuous.comp continuous_fst)

/-- Evaluation at a finite place is a continuous homomorphism. -/
def finiteComponentContinuous (v : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup K →ₜ* (v.adicCompletion K)ˣ where
  __ := finiteComponent v
  continuous_toFun :=
    (RestrictedProduct.continuous_eval v).comp continuous_snd

@[simp]
theorem infiniteComponentContinuous_apply
    (a : IdeleGroup K) (v : InfinitePlace K) :
    infiniteComponentContinuous v a =
      ContinuousMulEquiv.piUnits a.1 v :=
  rfl

@[simp]
theorem finiteComponentContinuous_apply
    (a : IdeleGroup K) (v : HeightOneSpectrum (𝓞 K)) :
    finiteComponentContinuous v a = a.2 v :=
  rfl

end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.SPlaces
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Ideles and units with finite support

This file formalizes finite-support objects for ideles and units. Since every
archimedean place is always included, a finite set
`S` below records only its finite places.
-/

open scoped NumberField RestrictedProduct
open NumberField IsDedekindDomain

noncomputable section


variable {K : Type*} [Field K] [NumberField K]

namespace FiniteIdeleGroup

/-- The finite ideles that are integral units away from `S`. -/
def supportedAt (S : Set (HeightOneSpectrum (𝓞 K))) :
    Subgroup (FiniteIdeleGroup K) where
  carrier := {a | ∀ v, v ∉ S →
    a v ∈ (v.adicCompletionIntegers K).units}
  one_mem' _ _ := Submonoid.one_mem _
  mul_mem' ha hb v hv := Submonoid.mul_mem _
    (ha v hv) (hb v hv)
  inv_mem' ha v hv := Subgroup.inv_mem _
    (ha v hv)

@[simp]
theorem mem_supportedAt_iff
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (a : FiniteIdeleGroup K) :
    a ∈ supportedAt (K := K) S ↔
      ∀ v, v ∉ S →
        a v ∈ (v.adicCompletionIntegers K).units :=
  Iff.rfl

theorem supportedAt_mono {S T : Set (HeightOneSpectrum (𝓞 K))}
    (hST : S ⊆ T) :
    supportedAt (K := K) S ≤ supportedAt (K := K) T := by
  intro a ha v hv
  exact ha v (fun h => hv (hST h))

theorem mem_supportedAt_nonLocalUnits
    (a : FiniteIdeleGroup K) :
    a ∈ supportedAt (K := K)
      {v | a v ∉ (v.adicCompletionIntegers K).units} := by
  intro v hv
  simpa using hv

/-- Every finite idele is supported at some finite set of finite places. -/
theorem exists_finset_supportedAt (a : FiniteIdeleGroup K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      a ∈ supportedAt (K := K) (S : Set _) := by
  let T : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | a v ∉ (v.adicCompletionIntegers K).units}
  have hT : T.Finite := Filter.eventually_cofinite.mp a.2
  exact ⟨hT.toFinset, by
    rw [Set.Finite.coe_toFinset]
    exact mem_supportedAt_nonLocalUnits a⟩

/-- The union of the finite-support subgroups is the full finite idele
group. -/
theorem iSup_finset_supportedAt :
    ⨆ S : Finset (HeightOneSpectrum (𝓞 K)),
      supportedAt (K := K) (S : Set _) = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨S, ha⟩ := exists_finset_supportedAt a
  exact Subgroup.mem_iSup_of_mem S ha

/-- The everywhere-integral subgroup is the subgroup supported at the empty
set. -/
theorem supportedAt_empty :
    supportedAt (K := K)
      (∅ : Set (HeightOneSpectrum (𝓞 K))) =
      integralSubgroup (K := K) :=
  by
    ext a
    simp only [mem_supportedAt_iff, Set.mem_empty_iff_false,
      not_false_eq_true, forall_const, mem_integralSubgroup_iff]

/-- For a finite set `S`, the `S`-finite-ideles form an open subgroup. -/
theorem isOpen_supportedAt (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsOpen
      ((supportedAt (K := K) (S : Set _) :
        Subgroup (FiniteIdeleGroup K)) : Set (FiniteIdeleGroup K)) := by
  change IsOpen {a : FiniteIdeleGroup K | ∀ v, v ∉ (S : Set _) →
    a v ∈ (v.adicCompletionIntegers K).units}
  exact RestrictedProduct.isOpen_forall_imp_mem
    (fun v => isOpen_finiteLocalUnits K v)

end FiniteIdeleGroup

namespace IdeleGroup

/-- The group `I_K^S`, with all infinite places included and finite
components integral away from `S`. -/
def supportedAt (S : Set (HeightOneSpectrum (𝓞 K))) :
    Subgroup (IdeleGroup K) :=
  Subgroup.comap (MonoidHom.snd _ _)
    (FiniteIdeleGroup.supportedAt S)

@[simp]
theorem mem_supportedAt_iff
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (a : IdeleGroup K) :
    a ∈ supportedAt (K := K) S ↔
      ∀ v, v ∉ S →
        a.2 v ∈ (v.adicCompletionIntegers K).units :=
  Iff.rfl

theorem supportedAt_mono {S T : Set (HeightOneSpectrum (𝓞 K))}
    (hST : S ⊆ T) :
    supportedAt (K := K) S ≤ supportedAt (K := K) T :=
  Subgroup.comap_mono
    (FiniteIdeleGroup.supportedAt_mono hST)

/-- Every idele lies in `I_K^S` for some finite set `S`. -/
theorem exists_finset_supportedAt (a : IdeleGroup K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      a ∈ supportedAt (K := K) (S : Set _) :=
  FiniteIdeleGroup.exists_finset_supportedAt a.2

theorem iSup_finset_supportedAt :
    ⨆ S : Finset (HeightOneSpectrum (𝓞 K)),
      supportedAt (K := K) (S : Set _) = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨S, ha⟩ := exists_finset_supportedAt a
  exact Subgroup.mem_iSup_of_mem S ha

theorem supportedAt_empty :
    supportedAt (K := K)
      (∅ : Set (HeightOneSpectrum (𝓞 K))) =
      integralAtFinitePlaces (K := K) :=
  by
    ext a
    simp only [mem_supportedAt_iff, Set.mem_empty_iff_false,
      not_false_eq_true, forall_const]
    rfl

theorem isOpen_supportedAt
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsOpen
      ((supportedAt (K := K) (S : Set _) :
        Subgroup (IdeleGroup K)) : Set (IdeleGroup K)) :=
  (FiniteIdeleGroup.isOpen_supportedAt S).preimage continuous_snd

end IdeleGroup

/-- The group of `S`-units of `K`, for a finite set of finite places.
All infinite places are understood to lie in `S`. -/
abbrev SUnitGroup
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  (S : Set (HeightOneSpectrum (𝓞 K))).unit K

@[simp]
theorem mem_SUnitGroup_iff
    (S : Finset (HeightOneSpectrum (𝓞 K))) (x : Kˣ) :
    x ∈ SUnitGroup (K := K) S ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        v.valuation K x = 1 :=
  Iff.rfl

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.LocallyCompact
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Local compactness of the idele group

The topology on the finite ideles is the restricted-product topology from
`AlgebraicNumberTheory.Idele.Topology`.  We prove local compactness by showing
that every finite completion is proper, that its integral unit group is
compact, and then applying the restricted-product theorem.
-/

open scoped NumberField RestrictedProduct Valued
open NumberField IsDedekindDomain

noncomputable section


variable (K : Type*) [Field K] [NumberField K]

/-- An element integral at a finite place can be approximated by an
algebraic integer to positive valuation. -/
theorem exists_ringOfIntegers_approximation
    (v : HeightOneSpectrum (𝓞 K)) (y : K)
    (hy : v.valuation K y ≤ 1) :
    ∃ r : 𝓞 K, v.valuation K (y - algebraMap (𝓞 K) K r) < 1 := by
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hy' : y ∈ v.valuationSubringAtPrime K := by
    rw [v.valuationSubringAtPrime_eq_valuationSubring]
    exact hy
  let y' : v.valuationSubringAtPrime K := ⟨y, hy'⟩
  obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj v.asIdeal.primeCompl y'
  have hd : d.1 ∉ v.asIdeal := d.2
  have hdmk : Ideal.Quotient.mk v.asIdeal d.1 ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk v.asIdeal a /
      Ideal.Quotient.mk v.asIdeal d.1)
  refine ⟨r, ?_⟩
  have hard : a - r * d.1 ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [map_sub, map_mul, hr]
    field_simp
    simp
  have hvalard :
      v.valuation K (algebraMap (𝓞 K) K (a - r * d.1)) < 1 :=
    (v.valuation_lt_one_iff_mem (K := K) (a - r * d.1)).2 hard
  have hdval : v.valuation K (algebraMap (𝓞 K) K d.1) = 1 := by
    exact le_antisymm (v.valuation_le_one d.1)
      (not_lt.mp ((v.valuation_lt_one_iff_mem (K := K) d.1).not.mpr hd))
  have hadK :
      y * algebraMap (𝓞 K) K d.1 = algebraMap (𝓞 K) K a := by
    exact congrArg Subtype.val had
  rw [← mul_lt_mul_iff_right₀ (show
    0 < v.valuation K (algebraMap (𝓞 K) K d.1) by simp [hdval])]
  rw [← map_mul, mul_sub, mul_comm _ y, hadK, mul_comm _ (algebraMap (𝓞 K) K r),
    ← map_mul, ← map_sub, hdval, mul_one]
  exact hvalard

namespace GlobalClassFieldTheory.ClassFieldAxiom

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The residue field of the adic completion at `v` is the global
ring-of-integers quotient by `v`. -/
noncomputable def ringOfIntegersQuotientEquivAdicResidueField
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+*
      Valued.ResidueField (v.adicCompletion K) := by
  let integerMap :
      𝓞 K →+* Valued.integer (v.adicCompletion K) := {
    toFun r :=
      ⟨algebraMap (𝓞 K) (v.adicCompletion K) r, by
        change
          Valued.v
            (algebraMap
              (𝓞 K) (v.adicCompletion K) r) ≤ 1
        rw [show
          Valued.v
              (algebraMap
                (𝓞 K) (v.adicCompletion K) r) =
            v.valuation K
              (algebraMap (𝓞 K) K r) from
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation
            (v := v) r]
        exact v.valuation_le_one r⟩
    map_one' := by
      ext
      simp
    map_mul' _ _ := by
      ext
      simp
    map_zero' := by
      ext
      simp
    map_add' _ _ := by
      ext
      simp
  }
  let residueMap :
      𝓞 K →+*
        Valued.ResidueField (v.adicCompletion K) :=
    (IsLocalRing.residue
      (Valued.integer
        (v.adicCompletion K))).comp integerMap
  have hker :
      RingHom.ker residueMap = v.asIdeal := by
    ext r
    change residueMap r = 0 ↔ r ∈ v.asIdeal
    change
      IsLocalRing.residue
          (Valued.integer (v.adicCompletion K))
          (integerMap r) = 0 ↔
        r ∈ v.asIdeal
    rw [IsLocalRing.residue_eq_zero_iff]
    rw [IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (integerMap r) ↔ r ∈ v.asIdeal
    rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    change
      Valued.v
          (algebraMap
            (𝓞 K) (v.adicCompletion K) r) < 1 ↔
        r ∈ v.asIdeal
    rw [show
      Valued.v
          (algebraMap
            (𝓞 K) (v.adicCompletion K) r) =
        v.valuation K
          (algebraMap (𝓞 K) K r) from
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation
        (v := v) r]
    exact v.valuation_lt_one_iff_mem (K := K) r
  have hsur : Function.Surjective residueMap := by
    intro z
    obtain ⟨x, hx⟩ :=
      (IsLocalRing.residue_surjective
        (R :=
          Valued.integer
            (v.adicCompletion K))) z
    obtain ⟨y, hy⟩ :=
      (v.denseRange_algebraMap K).exists_dist_lt
        (x : v.adicCompletion K) zero_lt_one
    have hxy :
        Valued.v
            ((x : v.adicCompletion K) -
              algebraMap K
                (v.adicCompletion K) y) < 1 := by
      rw [← Valued.toNormedField.norm_lt_one_iff]
      simpa only [dist_eq_norm] using hy
    have hy_integral : v.valuation K y ≤ 1 := by
      rw [show
        v.valuation K y =
          Valued.v
            (algebraMap K
              (v.adicCompletion K) y) from
        (HeightOneSpectrum.valuedAdicCompletion_eq_valuation'
          (v := v) y).symm]
      rw [show
        algebraMap K (v.adicCompletion K) y =
          (x : v.adicCompletion K) -
            ((x : v.adicCompletion K) -
              algebraMap K
                (v.adicCompletion K) y) by
        ring]
      exact Valued.v.map_sub_le x.2 hxy.le
    obtain ⟨r, hyr⟩ :=
      _root_.exists_ringOfIntegers_approximation
        K v y hy_integral
    have hyr' :
        Valued.v
            (algebraMap K
                (v.adicCompletion K) y -
              algebraMap (𝓞 K)
                (v.adicCompletion K) r) < 1 := by
      rw [IsScalarTower.algebraMap_apply
        (𝓞 K) K, ← map_sub]
      rw [show
        Valued.v
            (algebraMap K
              (v.adicCompletion K)
              (y - algebraMap (𝓞 K) K r)) =
          v.valuation K
            (y - algebraMap (𝓞 K) K r) from
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation'
          (v := v)
          (y - algebraMap (𝓞 K) K r)]
      exact hyr
    have hxr :
        Valued.v
            ((x : v.adicCompletion K) -
              algebraMap (𝓞 K)
                (v.adicCompletion K) r) < 1 := by
      rw [show
        (x : v.adicCompletion K) -
            algebraMap (𝓞 K)
              (v.adicCompletion K) r =
          ((x : v.adicCompletion K) -
              algebraMap K
                (v.adicCompletion K) y) +
            (algebraMap K
                (v.adicCompletion K) y -
              algebraMap (𝓞 K)
                (v.adicCompletion K) r) by
        ring]
      exact Valued.v.map_add_lt hxy hyr'
    refine ⟨r, ?_⟩
    rw [← hx]
    change
      IsLocalRing.residue
          (Valued.integer
            (v.adicCompletion K))
          (integerMap r) =
        IsLocalRing.residue
          (Valued.integer
            (v.adicCompletion K)) x
    apply sub_eq_zero.mp
    rw [← map_sub, IsLocalRing.residue_eq_zero_iff]
    rw [IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (integerMap r - x)
    rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    change
      Valued.v
          ((integerMap r : v.adicCompletion K) -
            (x : v.adicCompletion K)) < 1
    rw [Valued.v.map_sub_swap]
    exact hxr
  exact
    (Ideal.quotEquivOfEq hker).symm.trans
      (RingHom.quotientKerEquivOfSurjective hsur)

end GlobalClassFieldTheory.ClassFieldAxiom

/-- The residue field of a number-field completion at a finite place is
finite. -/
theorem finite_adicCompletion_residueField
    (v : HeightOneSpectrum (𝓞 K)) :
    Finite (Valued.ResidueField (v.adicCompletion K)) := by
  let : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal)
    (GlobalClassFieldTheory.ClassFieldAxiom.ringOfIntegersQuotientEquivAdicResidueField
      (K := K) v).toEquiv

/-- Every nonarchimedean completion of a number field is a proper metric
space. -/
instance adicCompletionProperSpace
    (v : HeightOneSpectrum (𝓞 K)) :
    ProperSpace (v.adicCompletion K) := by
  apply
    Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
  refine ⟨inferInstance, ?_, finite_adicCompletion_residueField K v⟩
  change IsDiscreteValuationRing (v.adicCompletionIntegers K)
  infer_instance

/-- The integral unit group in a finite completion is compact. -/
theorem isCompact_finiteLocalUnits
    (v : HeightOneSpectrum (𝓞 K)) :
    IsCompact
      ((v.adicCompletionIntegers K).units :
        Set (v.adicCompletion K)ˣ) := by
  apply Submonoid.units_isCompact
  change IsCompact
    ((Valued.integer (v.adicCompletion K)) :
      Set (v.adicCompletion K))
  exact isCompact_iff_compactSpace.mpr
    (Valued.integer.properSpace_iff_compactSpace_integer.mp inferInstance)

/-- The correctly topologized finite idele group is locally compact. -/
instance finiteIdeleGroupLocallyCompactSpace :
    LocallyCompactSpace (FiniteIdeleGroup K) := by
  apply RestrictedProduct.locallyCompactSpace_of_group
    (fun v : HeightOneSpectrum (𝓞 K) ↦ (v.adicCompletion K)ˣ)
  exact Filter.Eventually.of_forall (isCompact_finiteLocalUnits K)

/-- The archimedean factor of the idele group is locally compact. -/
instance infiniteIdeleGroupLocallyCompactSpace :
    LocallyCompactSpace (InfiniteIdeleGroup K) :=
  inferInstance

/-- The idele group, with its restricted-product topology, is
locally compact. -/
instance ideleGroupLocallyCompactSpace :
    LocallyCompactSpace (IdeleGroup K) :=
  inferInstance

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.SUnit.Rank
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Torsion and rank sources for `S`-units

This file supplies the algebraic rank and torsion input for `S`-units.
The finite set `S` contains the finite places; all infinite places are
understood to be present.
-/

noncomputable section

open IsDedekindDomain
open scoped NumberField nonZeroDivisors


variable {K : Type*} [Field K] [NumberField K]

namespace SUnitGroup

/-- The group of ordinary units, expressed as `S`-units for the empty set. -/
noncomputable def emptyEquivNumberFieldUnits :
    ((∅ : Set (HeightOneSpectrum (𝓞 K))).unit K) ≃* (𝓞 K)ˣ :=
  let eInteger :
      ((∅ : Set (HeightOneSpectrum (𝓞 K))).integer K)ˣ ≃*
        (⊥ : Subalgebra (𝓞 K) K)ˣ :=
    Units.mapEquiv
      ((Subalgebra.equivOfEq
        ((∅ : Set (HeightOneSpectrum (𝓞 K))).integer K)
        (⊥ : Subalgebra (𝓞 K) K)
        (IsDedekindDomain.integer_empty (𝓞 K) K) : _ ≃ₐ[𝓞 K] _) : _ ≃* _)
  let eBot :
      (⊥ : Subalgebra (𝓞 K) K)ˣ ≃* (𝓞 K)ˣ :=
    Units.mapEquiv
      ((Algebra.botEquivOfInjective
        (IsFractionRing.injective (𝓞 K) K) : _ ≃ₐ[𝓞 K] _) : _ ≃* _)
  (Set.unitEquivUnitsInteger
    (∅ : Set (HeightOneSpectrum (𝓞 K))) K).trans
      (eInteger.trans eBot)

/-- The canonical embedding of ordinary units into the `S`-unit group. -/
noncomputable def fromNumberFieldUnits
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (𝓞 K)ˣ →* SUnitGroup (K := K) S where
  toFun u :=
    ⟨((emptyEquivNumberFieldUnits (K := K)).symm u : Kˣ),
      fun v _ =>
        Set.unit_valuation_eq_one
          (∅ : Set (HeightOneSpectrum (𝓞 K))) K
          ((emptyEquivNumberFieldUnits (K := K)).symm u) (by simp)⟩
  map_one' := by
    ext
    simp
  map_mul' u v := by
    ext
    simp

theorem fromNumberFieldUnits_injective
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (fromNumberFieldUnits (K := K) S) := by
  intro u v huv
  apply (emptyEquivNumberFieldUnits (K := K)).symm.injective
  ext
  exact congrArg (fun x : SUnitGroup (K := K) S => ((x : Kˣ) : K)) huv

/-- Torsion in an `S`-unit group consists exactly of the ordinary roots of
unity. -/
theorem torsion_eq_rootsOfUnity_range
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    CommGroup.torsion (SUnitGroup (K := K) S) =
      Subgroup.map (fromNumberFieldUnits (K := K) S)
        (NumberField.Units.torsion K) := by
  ext x
  constructor
  · intro hx
    have hxfin : IsOfFinOrder x :=
      (CommGroup.mem_torsion (G := SUnitGroup (K := K) S) x).mp hx
    obtain ⟨n, hnpos, hxpow⟩ := hxfin.exists_pow_eq_one
    have hxK : (((x : Kˣ) : K) ^ n) = 1 := by
      simpa using congrArg
        (fun y : SUnitGroup (K := K) S => ((y : Kˣ) : K)) hxpow
    let y : ((∅ : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
      ⟨(x : Kˣ), fun v _ => by
        have hvpow :
            (v.valuation K ((x : Kˣ) : K)) ^ n = 1 := by
          rw [← map_pow, hxK, map_one]
        exact (pow_eq_one_iff_left
          (a := v.valuation K ((x : Kˣ) : K))
          (Nat.ne_of_gt hnpos)).mp hvpow⟩
    let u : (𝓞 K)ˣ := emptyEquivNumberFieldUnits y
    have hufin : IsOfFinOrder u := by
      exact (emptyEquivNumberFieldUnits (K := K)).toMonoidHom.isOfFinOrder
        ((show IsOfFinOrder y from by
          refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hnpos, ?_⟩
          ext
          exact hxK))
    refine ⟨u, ?_, ?_⟩
    · exact (CommGroup.mem_torsion (G := (𝓞 K)ˣ) u).2 hufin
    · ext
      change
        (((emptyEquivNumberFieldUnits (K := K)).symm
          (emptyEquivNumberFieldUnits (K := K) y) : Kˣ) : K) =
            ((x : Kˣ) : K)
      rw [MulEquiv.symm_apply_apply]
  · rintro ⟨u, hu, rfl⟩
    exact (CommGroup.mem_torsion
      (G := SUnitGroup (K := K) S)
      (fromNumberFieldUnits (K := K) S u)).2
        ((fromNumberFieldUnits (K := K) S).isOfFinOrder
          ((CommGroup.mem_torsion (G := (𝓞 K)ˣ) u).1 hu))

section DivisorMap

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The exponent of the principal fractional ideal of an `S`-unit at a
finite place in `S`. -/
noncomputable def divisorCoordinate
    (x : SUnitGroup (K := K) S) (v : S) : ℤ :=
  FractionalIdeal.count K (v : HeightOneSpectrum (𝓞 K))
    (FractionalIdeal.spanSingleton (𝓞 K)⁰ ((x : Kˣ) : K))

/-- The valuation of a localization fraction is the exponential of the
negative exponent of its principal fractional ideal. -/
theorem valuation_mk'_eq_exp_neg_count
    (v : HeightOneSpectrum (𝓞 K)) {n : 𝓞 K} (hn : n ≠ 0)
    (d : (𝓞 K)⁰) :
    v.valuation K (IsLocalization.mk' K n d) =
      WithZero.exp
        (-FractionalIdeal.count K v
          (FractionalIdeal.spanSingleton (𝓞 K)⁰
            (IsLocalization.mk' K n d))) := by
  classical
  have hI :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (IsLocalization.mk' K n d) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰
            ((algebraMap (𝓞 K) K) (d : 𝓞 K))⁻¹ *
          ↑(Ideal.span {n} : Ideal (𝓞 K)) := by
    rw [FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton]
    apply congr_arg
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  have hx :
      FractionalIdeal.spanSingleton (𝓞 K)⁰
          (IsLocalization.mk' K n d) ≠ 0 := by
    rw [FractionalIdeal.spanSingleton_ne_zero_iff,
      IsFractionRing.mk'_eq_div, ne_eq, div_eq_zero_iff, not_or]
    exact
      ⟨(map_ne_zero_iff (algebraMap (𝓞 K) K)
          (IsFractionRing.injective (𝓞 K) K)).mpr hn,
        map_ne_zero_of_mem_nonZeroDivisors _
          (IsFractionRing.injective (𝓞 K) K) d.property⟩
  have hcount :
      FractionalIdeal.count K v
          (FractionalIdeal.spanSingleton (𝓞 K)⁰
            (IsLocalization.mk' K n d)) =
        ((Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {n} : Ideal (𝓞 K))).factors -
          (Associates.mk v.asIdeal).count
            (Associates.mk
              (Ideal.span {(d : 𝓞 K)} : Ideal (𝓞 K))).factors : ℤ) := by
    exact FractionalIdeal.count_well_defined (K := K) v hx hI
  rw [v.valuation_of_mk', v.intValuation_if_neg hn,
    v.intValuation_if_neg (nonZeroDivisors.coe_ne_zero d), hcount]
  rw [div_eq_mul_inv, ← WithZero.exp_neg, ← WithZero.exp_add]
  congr
  simp [sub_eq_add_neg, add_comm]

/-- The adic valuation of a field unit is the exponential of the
negative exponent of its principal fractional ideal. -/
theorem valuation_eq_exp_neg_count
    (x : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    v.valuation K (x : K) =
      WithZero.exp
        (-FractionalIdeal.count K v
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K))) := by
  obtain ⟨n, d, hnd⟩ :=
    IsLocalization.exists_mk'_eq (𝓞 K)⁰ (x : K)
  have hn : n ≠ 0 := by
    intro hn0
    apply Units.ne_zero x
    rw [← hnd, hn0, IsFractionRing.mk'_eq_div, map_zero, zero_div]
  rw [← hnd]
  exact valuation_mk'_eq_exp_neg_count (K := K) v hn d

/-- A field unit has valuation one exactly when its principal fractional
ideal has exponent zero at the place. -/
theorem valuation_eq_one_iff_count_eq_zero
    (x : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    v.valuation K (x : K) = 1 ↔
      FractionalIdeal.count K v
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)) = 0 := by
  rw [valuation_eq_exp_neg_count (K := K) x v]
  constructor
  · intro h
    exact neg_eq_zero.mp (WithZero.exp_eq_one.mp h)
  · intro h
    simp [h]

theorem divisorCoordinate_eq_zero_iff
    (x : SUnitGroup (K := K) S) (v : S) :
    divisorCoordinate (K := K) S x v = 0 ↔
      (v : HeightOneSpectrum (𝓞 K)).valuation K ((x : Kˣ) : K) = 1 := by
  exact (valuation_eq_one_iff_count_eq_zero
    (K := K) (x : Kˣ) (v : HeightOneSpectrum (𝓞 K))).symm

theorem divisorCoordinate_mul
    (x y : SUnitGroup (K := K) S) (v : S) :
    divisorCoordinate (K := K) S (x * y) v =
      divisorCoordinate (K := K) S x v +
        divisorCoordinate (K := K) S y v := by
  change
    FractionalIdeal.count K (v : HeightOneSpectrum (𝓞 K))
        (FractionalIdeal.spanSingleton (𝓞 K)⁰
          ((((x : Kˣ) : K) * ((y : Kˣ) : K)))) =
      FractionalIdeal.count K (v : HeightOneSpectrum (𝓞 K))
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ ((x : Kˣ) : K)) +
        FractionalIdeal.count K (v : HeightOneSpectrum (𝓞 K))
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ ((y : Kˣ) : K))
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul]
  · exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (Units.ne_zero (x : Kˣ))
  · exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (Units.ne_zero (y : Kˣ))

theorem divisorCoordinate_one (v : S) :
    divisorCoordinate (K := K) S 1 v = 0 := by
  simp [divisorCoordinate, FractionalIdeal.count_one]

/-- The additive principal-divisor map on `S`-units. -/
noncomputable def divisor :
    Additive (SUnitGroup (K := K) S) →+
      (S → ℤ) where
  toFun x v := divisorCoordinate (K := K) S (Additive.toMul x) v
  map_zero' := by
    ext v
    exact divisorCoordinate_one (K := K) S v
  map_add' x y := by
    ext v
    exact divisorCoordinate_mul (K := K) S
      (Additive.toMul x) (Additive.toMul y) v

/-- The `ℤ`-linear principal-divisor map on `S`-units. -/
noncomputable def divisorLinearMap :
    Additive (SUnitGroup (K := K) S) →ₗ[ℤ] (S → ℤ) :=
  (divisor (K := K) S).toIntLinearMap

/-- The additive linearization of the ordinary-unit embedding. -/
noncomputable def fromNumberFieldUnitsLinearMap :
    Additive (𝓞 K)ˣ →ₗ[ℤ]
      Additive (SUnitGroup (K := K) S) :=
  (MonoidHom.toAdditive
    (fromNumberFieldUnits (K := K) S)).toIntLinearMap

theorem fromNumberFieldUnitsLinearMap_injective :
    Function.Injective (fromNumberFieldUnitsLinearMap (K := K) S) := by
  intro x y hxy
  apply Additive.toMul.injective
  exact fromNumberFieldUnits_injective (K := K) S
    (congrArg Additive.toMul hxy)

/-- An `S`-unit in the kernel of the divisor map has valuation one at every
finite place. -/
theorem valuation_eq_one_of_mem_ker_divisorLinearMap
    {x : Additive (SUnitGroup (K := K) S)}
    (hx : x ∈ LinearMap.ker (divisorLinearMap (K := K) S))
    (v : HeightOneSpectrum (𝓞 K)) :
    v.valuation K
      ((((Additive.toMul x :
        SUnitGroup (K := K) S) : Kˣ) : K)) = 1 := by
  by_cases hv : v ∈ S
  · let vv : S := ⟨v, hv⟩
    apply (divisorCoordinate_eq_zero_iff (K := K) S
      (Additive.toMul x) vv).1
    have hxzero :
        divisorLinearMap (K := K) S x = 0 :=
      LinearMap.mem_ker.mp hx
    simpa [divisorLinearMap, divisor] using congrFun hxzero vv
  · exact (Additive.toMul x :
      SUnitGroup (K := K) S).property v hv

/-- An `S`-unit in the divisor kernel, regarded as an `S`-unit for the
empty set. -/
noncomputable def kerDivisorToEmptySUnits
    (x : LinearMap.ker (divisorLinearMap (K := K) S)) :
    ((∅ : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
  ⟨((Additive.toMul (x : Additive (SUnitGroup (K := K) S)) :
      SUnitGroup (K := K) S) : Kˣ),
    fun v _ =>
      valuation_eq_one_of_mem_ker_divisorLinearMap
        (K := K) S x.property v⟩

/-- Ordinary units are exactly the kernel of the `S`-unit divisor map. -/
theorem range_fromNumberFieldUnitsLinearMap_eq_ker_divisorLinearMap :
    LinearMap.range (fromNumberFieldUnitsLinearMap (K := K) S) =
      LinearMap.ker (divisorLinearMap (K := K) S) := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext v
    apply (divisorCoordinate_eq_zero_iff (K := K) S
      (fromNumberFieldUnits (K := K) S (Additive.toMul u)) v).2
    exact Set.unit_valuation_eq_one
      (∅ : Set (HeightOneSpectrum (𝓞 K))) K
      ((emptyEquivNumberFieldUnits (K := K)).symm (Additive.toMul u))
      (by simp)
  · intro hx
    let y := kerDivisorToEmptySUnits (K := K) S ⟨x, hx⟩
    let u : (𝓞 K)ˣ := emptyEquivNumberFieldUnits y
    refine ⟨Additive.ofMul u, ?_⟩
    apply Additive.toMul.injective
    change
      fromNumberFieldUnits (K := K) S u = Additive.toMul x
    apply Subtype.ext
    change
      ((emptyEquivNumberFieldUnits (K := K)).symm u : Kˣ) =
        ((Additive.toMul x : SUnitGroup (K := K) S) : Kˣ)
    dsimp [u]
    rw [MulEquiv.symm_apply_apply]
    rfl

end DivisorMap

section PrimePowerSources

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The class-number power of a prime ideal is principal. -/
theorem primeIdealPower_classNumber_isPrincipal (v : S) :
    ((v : HeightOneSpectrum (𝓞 K)).asIdeal ^
      NumberField.classNumber K).IsPrincipal := by
  have hv0 :
      (v : HeightOneSpectrum (𝓞 K)).asIdeal ^
          NumberField.classNumber K ≠ 0 :=
    pow_ne_zero _ (v : HeightOneSpectrum (𝓞 K)).ne_bot
  apply (ClassGroup.mk0_eq_one_iff
    (mem_nonZeroDivisors_iff_ne_zero.mpr hv0)).mp
  have hpow :
      (ClassGroup.mk0
        ⟨(v : HeightOneSpectrum (𝓞 K)).asIdeal,
          mem_nonZeroDivisors_iff_ne_zero.mpr
            (v : HeightOneSpectrum (𝓞 K)).ne_bot⟩) ^
          Fintype.card (ClassGroup (𝓞 K)) = 1 :=
    pow_card_eq_one
      (x := ClassGroup.mk0
        ⟨(v : HeightOneSpectrum (𝓞 K)).asIdeal,
          mem_nonZeroDivisors_iff_ne_zero.mpr
            (v : HeightOneSpectrum (𝓞 K)).ne_bot⟩)
  let I : (Ideal (𝓞 K))⁰ :=
    ⟨(v : HeightOneSpectrum (𝓞 K)).asIdeal,
      mem_nonZeroDivisors_iff_ne_zero.mpr
        (v : HeightOneSpectrum (𝓞 K)).ne_bot⟩
  have hsub :
      (⟨(v : HeightOneSpectrum (𝓞 K)).asIdeal ^
          NumberField.classNumber K,
        mem_nonZeroDivisors_iff_ne_zero.mpr hv0⟩ :
          (Ideal (𝓞 K))⁰) =
        I ^ NumberField.classNumber K := by
    rfl
  rw [hsub, map_pow]
  exact hpow

/-- A generator of the principal `classNumber K`-th power of a prime ideal. -/
 noncomputable def primePowerGenerator (v : S) : 𝓞 K :=
  let I :=
    (v : HeightOneSpectrum (𝓞 K)).asIdeal ^
      NumberField.classNumber K
  letI : I.IsPrincipal :=
    primeIdealPower_classNumber_isPrincipal (K := K) S v
  Submodule.IsPrincipal.generator I

private theorem span_primePowerGenerator (v : S) :
    Ideal.span {primePowerGenerator (K := K) S v} =
      (v : HeightOneSpectrum (𝓞 K)).asIdeal ^
        NumberField.classNumber K := by
  let I :=
    (v : HeightOneSpectrum (𝓞 K)).asIdeal ^
      NumberField.classNumber K
  let : I.IsPrincipal :=
    primeIdealPower_classNumber_isPrincipal (K := K) S v
  simp [primePowerGenerator]

 theorem primePowerGenerator_ne_zero (v : S) :
    primePowerGenerator (K := K) S v ≠ 0 := by
  intro hzero
  have hv0 :
      (v : HeightOneSpectrum (𝓞 K)).asIdeal ^
          NumberField.classNumber K ≠ 0 :=
    pow_ne_zero _ (v : HeightOneSpectrum (𝓞 K)).ne_bot
  apply hv0
  rw [← span_primePowerGenerator (K := K) S v, hzero]
  simp

 theorem spanSingleton_primePowerGenerator (v : S) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰
        (algebraMap (𝓞 K) K (primePowerGenerator (K := K) S v)) =
      ((v : HeightOneSpectrum (𝓞 K)).asIdeal :
        FractionalIdeal (𝓞 K)⁰ K) ^ NumberField.classNumber K := by
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    span_primePowerGenerator (K := K) S v,
    FractionalIdeal.coeIdeal_pow]

/-- An `S`-unit whose divisor is `classNumber K` times the basis divisor at
`v`. -/
 noncomputable def primePowerSUnit (v : S) :
    SUnitGroup (K := K) S :=
  ⟨Units.mk0
      (algebraMap (𝓞 K) K (primePowerGenerator (K := K) S v))
      ((map_ne_zero_iff (algebraMap (𝓞 K) K)
        (IsFractionRing.injective (𝓞 K) K)).mpr
          (primePowerGenerator_ne_zero (K := K) S v)),
    fun w hw => by
      apply (valuation_eq_one_iff_count_eq_zero (K := K)
        (Units.mk0
          (algebraMap (𝓞 K) K (primePowerGenerator (K := K) S v))
          ((map_ne_zero_iff (algebraMap (𝓞 K) K)
            (IsFractionRing.injective (𝓞 K) K)).mpr
              (primePowerGenerator_ne_zero (K := K) S v))) w).2
      change
        FractionalIdeal.count K w
          (FractionalIdeal.spanSingleton (𝓞 K)⁰
            (algebraMap (𝓞 K) K
              (primePowerGenerator (K := K) S v))) = 0
      rw [spanSingleton_primePowerGenerator (K := K) S v,
        FractionalIdeal.count_pow]
      have hwv :
          (v : HeightOneSpectrum (𝓞 K)) ≠ w := by
        intro hvw
        exact hw (hvw ▸ v.property)
      rw [FractionalIdeal.count_maximal_coprime K w hwv]
      simp⟩

 noncomputable def classNumberBasisVector (v : S) : S → ℤ := by
  classical
  exact fun w =>
    if w = v then (NumberField.classNumber K : ℤ) else 0

 theorem divisorCoordinate_primePowerSUnit
    (v w : S) :
    divisorCoordinate (K := K) S (primePowerSUnit (K := K) S v) w =
      classNumberBasisVector (K := K) S v w := by
  classical
  change
    FractionalIdeal.count K (w : HeightOneSpectrum (𝓞 K))
        (FractionalIdeal.spanSingleton (𝓞 K)⁰
          (algebraMap (𝓞 K) K
            (primePowerGenerator (K := K) S v))) =
      classNumberBasisVector (K := K) S v w
  simp only [classNumberBasisVector]
  rw [spanSingleton_primePowerGenerator (K := K) S v]
  split_ifs with hwv
  · subst w
    simpa using
      FractionalIdeal.count_pow_self K
        (v : HeightOneSpectrum (𝓞 K))
        (NumberField.classNumber K)
  · rw [FractionalIdeal.count_pow]
    have hvw :
        (v : HeightOneSpectrum (𝓞 K)) ≠
          (w : HeightOneSpectrum (𝓞 K)) := by
      intro h
      exact hwv (Subtype.ext h.symm)
    rw [FractionalIdeal.count_maximal_coprime K
      (w : HeightOneSpectrum (𝓞 K)) hvw]
    simp

end PrimePowerSources

section Rank

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

 noncomputable def divisorRangeVector (v : S) :
    LinearMap.range (divisorLinearMap (K := K) S) :=
  ⟨classNumberBasisVector (K := K) S v,
    ⟨Additive.ofMul (primePowerSUnit (K := K) S v), by
      ext w
      exact divisorCoordinate_primePowerSUnit (K := K) S v w⟩⟩

private theorem divisorRangeVector_linearIndependent :
    LinearIndependent ℤ (divisorRangeVector (K := K) S) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg v
  have hv := congrArg
    (fun z : LinearMap.range (divisorLinearMap (K := K) S) =>
      ((z : S → ℤ) v)) hg
  simp [divisorRangeVector, classNumberBasisVector] at hv
  exact hv.resolve_right (NumberField.classNumber_ne_zero K)

/-- The divisor-map range on `S`-units has rank equal to the number of
places in `S`. -/
theorem finrank_divisor_range :
    Module.finrank ℤ
        (LinearMap.range (divisorLinearMap (K := K) S)) =
      S.card := by
  let : Module.Finite ℤ (S → ℤ) := inferInstance
  let : Module.Finite ℤ
      (LinearMap.range (divisorLinearMap (K := K) S)) :=
    Module.Finite.of_fg
      (IsNoetherian.noetherian
        (LinearMap.range (divisorLinearMap (K := K) S)))
  apply le_antisymm
  · calc
      Module.finrank ℤ
          (LinearMap.range (divisorLinearMap (K := K) S)) ≤
          Module.finrank ℤ (S → ℤ) :=
        Submodule.finrank_le
          (LinearMap.range (divisorLinearMap (K := K) S))
      _ = S.card := by simp
  · simpa using
      (divisorRangeVector_linearIndependent (K := K) S).fintype_card_le_finrank

/-- The additive group of `S`-units is finitely generated over `ℤ`. -/
theorem moduleFinite :
    Module.Finite ℤ (Additive (SUnitGroup (K := K) S)) := by
  let : Module.Finite ℤ (S → ℤ) := inferInstance
  have : Module.Finite ℤ
      (LinearMap.range (divisorLinearMap (K := K) S)) :=
    Module.Finite.of_fg
      (IsNoetherian.noetherian
        (LinearMap.range (divisorLinearMap (K := K) S)))
  rw [Module.finite_def]
  refine Submodule.fg_of_fg_map_of_fg_inf_ker
    (divisorLinearMap (K := K) S) ?_ ?_
  · rw [Submodule.map_top]
    exact IsNoetherian.noetherian
      (LinearMap.range (divisorLinearMap (K := K) S))
  · rw [inf_of_le_right le_top,
      ← range_fromNumberFieldUnitsLinearMap_eq_ker_divisorLinearMap
        (K := K) S]
    exact Submodule.fg_range
      (fromNumberFieldUnitsLinearMap (K := K) S)

/-- The kernel of the `S`-unit divisor map has the ordinary unit rank. -/
theorem finrank_divisor_ker :
    Module.finrank ℤ
        (LinearMap.ker (divisorLinearMap (K := K) S)) =
      NumberField.Units.rank K := by
  calc
    Module.finrank ℤ
        (LinearMap.ker (divisorLinearMap (K := K) S)) =
        Module.finrank ℤ
          (LinearMap.range
            (fromNumberFieldUnitsLinearMap (K := K) S)) :=
      (LinearEquiv.ofEq _ _
        (range_fromNumberFieldUnitsLinearMap_eq_ker_divisorLinearMap
          (K := K) S).symm).finrank_eq
    _ = Module.finrank ℤ (Additive (𝓞 K)ˣ) :=
      (LinearEquiv.ofInjective
        (fromNumberFieldUnitsLinearMap (K := K) S)
        (fromNumberFieldUnitsLinearMap_injective (K := K) S)).symm.finrank_eq
    _ = NumberField.Units.rank K :=
      NumberField.Units.finrank_eq K

/-- The free rank of the `S`-unit group is the ordinary Dirichlet rank plus
the number of finite places in `S`. -/
theorem finrank :
    Module.finrank ℤ (Additive (SUnitGroup (K := K) S)) =
      NumberField.Units.rank K + S.card := by
  let : Module.Finite ℤ
      (Additive (SUnitGroup (K := K) S)) :=
    moduleFinite (K := K) S
  let : Module.Finite ℤ (S → ℤ) := inferInstance
  let : Module.Finite ℤ
      (LinearMap.range (divisorLinearMap (K := K) S)) :=
    Module.Finite.of_fg
      (IsNoetherian.noetherian
        (LinearMap.range (divisorLinearMap (K := K) S)))
  let : Module.Finite ℤ
      (LinearMap.ker (divisorLinearMap (K := K) S)) :=
    Module.Finite.of_fg
      (IsNoetherian.noetherian
        (LinearMap.ker (divisorLinearMap (K := K) S)))
  have hrank :
      Module.rank ℤ (Additive (SUnitGroup (K := K) S)) =
        Module.rank ℤ
            (LinearMap.range (divisorLinearMap (K := K) S)) +
          Module.rank ℤ
            (LinearMap.ker (divisorLinearMap (K := K) S)) := by
    have h :=
      LinearMap.rank_eq_of_surjective
        (f := (divisorLinearMap (K := K) S).rangeRestrict)
        (divisorLinearMap (K := K) S).surjective_rangeRestrict
    rw [LinearMap.ker_rangeRestrict] at h
    exact h
  have hcard :
      (Module.finrank ℤ
          (Additive (SUnitGroup (K := K) S)) : Cardinal) =
        (Module.finrank ℤ
            (LinearMap.range (divisorLinearMap (K := K) S)) : Cardinal) +
          (Module.finrank ℤ
            (LinearMap.ker (divisorLinearMap (K := K) S)) : Cardinal) := by
    rw [Module.finrank_eq_rank, Module.finrank_eq_rank,
      (LinearMap.ker (divisorLinearMap (K := K) S)).finrank_eq_rank]
    exact hrank
  rw [← Nat.cast_inj (R := Cardinal), Nat.cast_add]
  calc
    (Module.finrank ℤ
        (Additive (SUnitGroup (K := K) S)) : Cardinal) =
      (Module.finrank ℤ
          (LinearMap.range (divisorLinearMap (K := K) S)) : Cardinal) +
        (Module.finrank ℤ
          (LinearMap.ker (divisorLinearMap (K := K) S)) : Cardinal) :=
      hcard
    _ = (S.card : Cardinal) +
        (NumberField.Units.rank K : Cardinal) := by
      rw [finrank_divisor_range (K := K) S,
        finrank_divisor_ker (K := K) S]
    _ = (NumberField.Units.rank K : Cardinal) +
        (S.card : Cardinal) := by rw [add_comm]

/-- The `S`-unit rank in quotient-by-torsion form. -/
theorem finrank_modTorsion :
    Module.finrank ℤ
        (Additive
          (SUnitGroup (K := K) S ⧸
            CommGroup.torsion (SUnitGroup (K := K) S))) =
      NumberField.Units.rank K + S.card := by
  calc
    Module.finrank ℤ
        (Additive
          (SUnitGroup (K := K) S ⧸
            CommGroup.torsion (SUnitGroup (K := K) S))) =
        Module.finrank ℤ (Additive (SUnitGroup (K := K) S)) := by
      simpa using!
        (finrank_quotient_torsion_eq
          (M := Additive (SUnitGroup (K := K) S)))
    _ = NumberField.Units.rank K + S.card :=
      finrank (K := K) S

/-- Cardinality form of the `S`-unit rank:
`#S_infinite + #S_finite - 1`. -/
theorem finrank_modTorsion_eq_card_infinitePlaces_add_card_sub_one :
    Module.finrank ℤ
        (Additive
          (SUnitGroup (K := K) S ⧸
            CommGroup.torsion (SUnitGroup (K := K) S))) =
      Fintype.card (NumberField.InfinitePlace K) + S.card - 1 := by
  rw [finrank_modTorsion (K := K) S, NumberField.Units.rank]
  have hpos :
      0 < Fintype.card (NumberField.InfinitePlace K) :=
    Fintype.card_pos
  omega

end Rank

end SUnitGroup

end

end
