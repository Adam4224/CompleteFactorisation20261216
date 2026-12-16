-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0171
public import DZ436.P0212
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianReciprocityData
public import DZ436.P0213
public import DZ436.P0196
public import DZ436.P0218
public import DZ436.P0187
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.FieldTheory.Galois.Basic
public import DZ436.P0142
public import DZ436.P0138
public import DZ436.P0145
public import DZ436.P0125
public import DZ436.P0119
public import DZ436.P0146
public import DZ436.P0117
public import DZ436.P0140
public import DZ436.P0116
public import DZ436.P0130
public import DZ436.P0152
public import DZ436.P0200
public import DZ436.P0195
public import DZ436.P0073
public import Mathlib.Data.Finsupp.Order
public import DZ436.P0181
public import DZ436.P0159
public import DZ436.P0208
public import DZ436.P0207
public import DZ436.P0177
public import DZ436.P0157
public import DZ436.P0162
public import DZ436.P0153
public import DZ436.P0173
public import DZ436.P0129
public import DZ436.P0192
public import DZ436.P0186
public import DZ436.P0210
public import DZ436.P0217
public import DZ436.P0204
public import DZ436.P0150

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.PublicIdealNormQuotientComparison
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Comparing source and public ideal-norm subgroups

The source ideal norm is defined before quotienting by principal ray ideals.
The public ideal-norm image is its image in the ideal ray class group.  This
file records the exact comparison, including the principal-ray kernel.
-/

open scoped Classical NumberField IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory.GlobalClassFieldComparison

private theorem publicIdealNormDomain_eq_source'
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (m : RayClassModulus K) :
    rayClassPrimeToIdealNormDomain K L m =
      RayClass.primeToModulusIdeals
        (RayClass.idealNormLiftedModulus (K := K) (L := L)
          (rayClassModulusToOriginal K m)) := by
  apply Subgroup.ext
  intro I
  change (∀ W, fractionalIdealNormPrimeBelow K L W ∈
      m.finitePart.support →
        FractionalIdeal.count L W
          (I : FractionalIdeal (nonZeroDivisors (𝓞 L)) L) = 0) ↔
    (∀ W, W ∈ (RayClass.idealNormLiftedModulus
      (K := K) (L := L) (rayClassModulusToOriginal K m)).finitePart.support →
        FractionalIdeal.count L W
          (I : FractionalIdeal (nonZeroDivisors (𝓞 L)) L) = 0)
  have hbelow (W : HeightOneSpectrum (𝓞 L)) :
      fractionalIdealNormPrimeBelow K L W =
        _root_.finitePlaceBelow (K := K) W := by
    ext
    rfl
  constructor
  · intro h W hW
    apply h W
    rw [hbelow]
    exact (RayClass.mem_idealNormLiftedModulus_support_iff
      (K := K) (L := L) (rayClassModulusToOriginal K m) W).mp hW
  · intro h W hW
    apply h W
    rw [RayClass.mem_idealNormLiftedModulus_support_iff, ← hbelow]
    exact hW

/-- The preimage of the public ideal-norm image under the ray quotient is
exactly the original norm subgroup, including principal ray ideals. -/
theorem publicIdealNormImage_comap_rayQuotient
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (m : RayClassModulus K) :
    (rayClassIdealNormImage K L m).comap
        (QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo m)) =
      RayClass.idealNormSubgroup (K := K) (L := L)
        (rayClassModulusToOriginal K m) := by
  let m' := rayClassModulusToOriginal K m
  let q : RayClass.primeToModulusIdeals m' →* RayClassGroup m :=
    QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo m)
  let N := (RayClass.primeToModulusIdealNorm (K := K) (L := L) m').range
  have hdomain := publicIdealNormDomain_eq_source' K L m
  have hnorm : rayClassIdealNormImage K L m = N.map q := by
    apply Subgroup.ext
    intro x
    constructor
    · rintro ⟨I, rfl⟩
      let J : RayClass.primeToModulusIdeals
          (RayClass.idealNormLiftedModulus (K := K) (L := L) m') :=
        ⟨I, by rw [← hdomain]; exact I.property⟩
      refine ⟨RayClass.primeToModulusIdealNorm (K := K) (L := L) m' J,
        ⟨J, rfl⟩, ?_⟩
      apply congrArg (QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo m))
      apply Subtype.ext
      change RayClass.fractionalIdealNorm (K := K) (L := L) (J : _) =
        fractionalIdealNorm K L (I : _)
      exact congrArg (fun f => f (I : _))
        (RayClass.fractionalIdealNorm_eq_public (K := K) (L := L))
    · rintro ⟨I, ⟨J, rfl⟩, rfl⟩
      let J' : rayClassPrimeToIdealNormDomain K L m :=
        ⟨J, by rw [hdomain]; exact J.property⟩
      refine ⟨J', ?_⟩
      apply congrArg (QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo m))
      apply Subtype.ext
      change fractionalIdealNorm K L (J' : _) =
        RayClass.fractionalIdealNorm (K := K) (L := L) (J : _)
      exact (congrArg (fun f => f (J : _))
        (RayClass.fractionalIdealNorm_eq_public (K := K) (L := L))).symm
  rw [hnorm]
  change (N.map q).comap q = N ⊔
    RayClass.principalRayIdealSubgroup m'
  rw [Subgroup.comap_map_eq]
  rw [show q.ker = rayPrincipalIdealSubgroupInPrimeTo m by
    exact QuotientGroup.ker_mk' (rayPrincipalIdealSubgroupInPrimeTo m)]
  rw [rayPrincipalIdealSubgroup_eq]

end ClassFieldTheory.GlobalClassFieldComparison

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassIdealNormImageEqArtinKer
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The ideal norm subgroup is the Artin kernel

This is the ideal-theoretic norm-kernel form of finite abelian reciprocity.
The ideal norms are norms of fractional ideals prime to the modulus; the
principal ray ideals are absorbed by the ray quotient.
-/

open scoped Classical NumberField IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- For finite abelian reciprocity data, the image of genuine ideal norms
in the ideal ray class group equals the normalized Artin kernel. -/
theorem rayClassIdealNormImage_eq_artinKer
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L) :
    rayClassIdealNormImage K L D.modulus = D.artin.ker := by
  let m := GlobalClassFieldComparison.rayClassModulusToOriginal K D.modulus
  have hsource :=
    GlobalClassFieldTheory.IdealClassFieldTheory.idealArtinKernel_eq_idealNormSubgroup_of_finiteExtension
      (K := K) (L := L) m
      (GlobalClassFieldComparison.finiteAbelianReciprocity_modulus_isDefining K L D)
  have hquot :=
    GlobalClassFieldComparison.publicIdealNormImage_comap_rayQuotient
      K L D.modulus
  apply Subgroup.ext
  intro x
  obtain ⟨I, rfl⟩ := QuotientGroup.mk'_surjective
    (rayPrincipalIdealSubgroupInPrimeTo D.modulus) x
  have hnorm :
      (QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo D.modulus) I) ∈
        rayClassIdealNormImage K L D.modulus ↔
      I ∈ RayClass.idealNormSubgroup (K := K) (L := L) m := by
    exact Subgroup.ext_iff.mp hquot I
  rw [hnorm, ← hsource]
  exact (GlobalClassFieldComparison.publicArtinKer_iff_idealArtinKernel
    K L D I).symm

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassIdealArtinKerEqNormRangeSupPrincipal
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Ideal Artin kernel before passage to ray classes

The kernel in prime-to-modulus ideals is the product of the genuine ideal
norm image and the principal ray-ideal subgroup.
-/

open scoped Classical NumberField IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- Before passing to ray classes, the Artin kernel is the product of the
genuine ideal-norm subgroup and the principal ray-ideal subgroup. -/
theorem rayClassIdealArtinKer_eq_normRange_sup_principal
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L) :
    (D.artin.comp
      (QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo D.modulus))).ker =
      (rayClassPrimeToIdealNorm K L D.modulus).range ⊔
        rayPrincipalIdealSubgroupInPrimeTo D.modulus := by
  let q : rayClassPrimeToIdeals D.modulus →* RayClassGroup D.modulus :=
    QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo D.modulus)
  let N := (rayClassPrimeToIdealNorm K L D.modulus).range
  change (D.artin.comp q).ker = N ⊔
    rayPrincipalIdealSubgroupInPrimeTo D.modulus
  calc
    (D.artin.comp q).ker = D.artin.ker.comap q := by
      exact (MonoidHom.comap_ker D.artin q).symm
    _ = (rayClassIdealNormImage K L D.modulus).comap q := by
      rw [rayClassIdealNormImage_eq_artinKer K L D]
    _ = (N.map q).comap q := by
      rw [← MonoidHom.range_comp]
      rfl
    _ = N ⊔ rayPrincipalIdealSubgroupInPrimeTo D.modulus := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.MathlibNormInterface
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Mathlib-facing Hasse norm theorem

This module translates the idele-theoretic implementation of the cyclic
Hasse norm theorem into the implementation-independent predicates in
`ClassFieldTheory.Definitions.NormTheorems`.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

private theorem isFieldNorm_iff_mem_globalFieldNormSubgroup
    (K L : Type)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (x : Kˣ) :
    ClassFieldTheory.IsFieldNorm K L x ↔
      x ∈ GlobalClassFieldTheory.ClassFieldAxiom.globalFieldNormSubgroup K L := by
  change x ∈ (ClassFieldTheory.fieldNormHom K L).range ↔
    x ∈ (Units.map (Algebra.norm K)).range
  rfl

private theorem isNormAtFinitePlace_iff
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (w : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    ClassFieldTheory.IsNormAtFinitePlace K L w x ↔
      IdeleGroup.finiteComponent w (IdeleGroup.principalIdele K x) ∈
        chosenFinitePlaceLocalNormSubgroup (K := K) (L := L) w := by
  rw [← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
    (K := K) (L := L) w]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    apply Units.ext
    calc
      Algebra.norm (w.adicCompletion K)
          (y : w.adicCompletion K ⊗[K] L) =
          algebraMap K (w.adicCompletion K) (x : K) := hy
      _ = (IdeleGroup.finiteComponent w
          (IdeleGroup.principalIdele K x) : w.adicCompletion K) :=
        (IdeleGroup.finiteComponent_principalIdele x w).symm
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    calc
      Algebra.norm (w.adicCompletion K)
          (y : w.adicCompletion K ⊗[K] L) =
          (IdeleGroup.finiteComponent w
            (IdeleGroup.principalIdele K x) : w.adicCompletion K) :=
        congrArg Units.val hy
      _ = algebraMap K (w.adicCompletion K) (x : K) :=
        IdeleGroup.finiteComponent_principalIdele x w

private theorem isNormAtInfinitePlace_iff
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (w : InfinitePlace K) (x : Kˣ) :
    ClassFieldTheory.IsNormAtInfinitePlace K L w x ↔
      IdeleGroup.infiniteComponent w (IdeleGroup.principalIdele K x) ∈
        (Units.map
          (Algebra.norm w.Completion :
            (w.Completion ⊗[K] L) →* w.Completion)).range := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    apply Units.ext
    calc
      Algebra.norm w.Completion (y : w.Completion ⊗[K] L) =
          algebraMap K w.Completion (x : K) := hy
      _ = (IdeleGroup.infiniteComponent w
          (IdeleGroup.principalIdele K x) : w.Completion) :=
        (show algebraMap K w.Completion (x : K) = ((x : K) : w.Completion) by
          rw [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
            Algebra.algebraMap_self_apply]).trans
          (IdeleGroup.infiniteComponent_principalIdele x w).symm
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    calc
      Algebra.norm w.Completion (y : w.Completion ⊗[K] L) =
          (IdeleGroup.infiniteComponent w
            (IdeleGroup.principalIdele K x) : w.Completion) :=
        congrArg Units.val hy
      _ = algebraMap K w.Completion (x : K) :=
        (IdeleGroup.infiniteComponent_principalIdele x w).trans
          (show ((x : K) : w.Completion) = algebraMap K w.Completion (x : K) by
            rw [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
              Algebra.algebraMap_self_apply])

private theorem isEverywhereLocalNorm_iff_mem_everywhereLocalFieldNormSubgroup
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (x : Kˣ) :
    ClassFieldTheory.IsEverywhereLocalNorm K L x ↔
      x ∈ GlobalClassFieldTheory.ClassFieldAxiom.everywhereLocalFieldNormSubgroup K L := by
  constructor
  · rintro ⟨hfinite, hinfinite⟩
    change IdeleGroup.principalIdele K x ∈
      GlobalClassFieldTheory.ClassFieldAxiom.allPlaceLocalNormCondition
        (K := K) (L := L)
    constructor
    · rw [GlobalClassFieldTheory.ClassFieldAxiom.allFinitePlaceLocalNormCondition]
      apply Subgroup.mem_iInf.mpr
      intro w
      exact (isNormAtFinitePlace_iff K L w x).mp (hfinite w)
    · rw [GlobalClassFieldTheory.ClassFieldAxiom.allInfinitePlaceLocalNormCondition]
      apply Subgroup.mem_iInf.mpr
      intro w
      exact (isNormAtInfinitePlace_iff K L w x).mp (hinfinite w)
  · intro hx
    change IdeleGroup.principalIdele K x ∈
      GlobalClassFieldTheory.ClassFieldAxiom.allPlaceLocalNormCondition
        (K := K) (L := L) at hx
    constructor
    · intro w
      apply (isNormAtFinitePlace_iff K L w x).mpr
      exact Subgroup.mem_iInf.mp
        (show IdeleGroup.principalIdele K x ∈
          GlobalClassFieldTheory.ClassFieldAxiom.allFinitePlaceLocalNormCondition
            (K := K) (L := L) from hx.1) w
    · intro w
      apply (isNormAtInfinitePlace_iff K L w x).mpr
      exact Subgroup.mem_iInf.mp
        (show IdeleGroup.principalIdele K x ∈
          GlobalClassFieldTheory.ClassFieldAxiom.allInfinitePlaceLocalNormCondition
            (K := K) (L := L) from hx.2) w

private theorem norm_includeRight
    (K L A : Type)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [CommRing A] [Algebra K A] [Nontrivial A]
    (y : L) :
    Algebra.norm A
        (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := L) y) =
      algebraMap K A (Algebra.norm K y) := by
  classical
  let b := Module.Free.chooseBasis K L
  let bA := b.baseChange A
  rw [Algebra.norm_eq_matrix_det bA,
    Algebra.norm_eq_matrix_det b, (algebraMap K A).map_det]
  congr 1
  ext i j
  simp [bA, b, Algebra.TensorProduct.includeRight,
    Algebra.smul_def, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- A global determinant norm remains a determinant norm after scalar
extension to any completion.  No Galois hypothesis is needed. -/
theorem globalNorm_isEverywhereLocalNorm
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (x : Kˣ) :
    ClassFieldTheory.IsFieldNorm K L x →
      ClassFieldTheory.IsEverywhereLocalNorm K L x := by
  rintro ⟨y, rfl⟩
  constructor
  · intro w
    refine ⟨Units.map
      (Algebra.TensorProduct.includeRight
        (R := K) (A := w.adicCompletion K) (B := L)).toRingHom y, ?_⟩
    change Algebra.norm (w.adicCompletion K)
      (Algebra.TensorProduct.includeRight
        (R := K) (A := w.adicCompletion K) (B := L) (y : L)) =
        algebraMap K (w.adicCompletion K) (Algebra.norm K (y : L))
    exact norm_includeRight K L (w.adicCompletion K) y
  · intro w
    refine ⟨Units.map
      (Algebra.TensorProduct.includeRight
        (R := K) (A := w.Completion) (B := L)).toRingHom y, ?_⟩
    change Algebra.norm w.Completion
      (Algebra.TensorProduct.includeRight
        (R := K) (A := w.Completion) (B := L) (y : L)) =
        algebraMap K w.Completion (Algebra.norm K (y : L))
    exact norm_includeRight K L w.Completion y

/-- Implementation bridge for Hasse's norm theorem for finite cyclic
extensions. -/
theorem cyclicHasseNormTheorem
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)]
    (x : Kˣ) :
    ClassFieldTheory.IsFieldNorm K L x ↔
      ClassFieldTheory.IsEverywhereLocalNorm K L x := by
  rw [isFieldNorm_iff_mem_globalFieldNormSubgroup,
    isEverywhereLocalNorm_iff_mem_everywhereLocalFieldNormSubgroup,
    GlobalClassFieldTheory.ClassFieldAxiom.hasseNormPrinciple_cyclic K L]

end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.Theorems.NormTheorems.CyclicHasseNormTheorem
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The cyclic Hasse norm theorem

This module states the local-to-global norm principle for a finite cyclic
Galois extension `L / K` of number fields.  For a unit `x` of `K`, the
conclusion identifies membership in the global field-norm subgroup with the
condition of being a norm after base change to every finite and infinite
completion of `K`.
-/

open scoped NumberField

namespace ClassFieldTheory

/-- For a finite cyclic number-field extension, a unit is a global norm if
and only if it is a norm at every completion. -/
theorem cyclicHasseNormTheorem
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)]
    (x : Kˣ) :
    IsFieldNorm K L x ↔ IsEverywhereLocalNorm K L x := by
  exact GlobalClassFieldTheory.ClassFieldAxiom.cyclicHasseNormTheorem K L x

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.All
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Idele-class power-local-unit quotient

This aggregate preserves the public import path while the implementation is
organized by the mathematical stages of the norm-index argument.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.All
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# S-unit Kummer prime selection

This aggregate module exposes the restriction-kernel construction, prime
selection, decomposition-field identifications, and the final local-power
kernel theorem.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.All
section
















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/













set_option autoImplicit false

/-!
# The global class-field axiom and its arithmetic consequences

This aggregate exports the cyclic idele-class norm-index calculation, the
Hasse norm principle, and the rational idele-class formation.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.CyclicNormTower
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Exact norm quotients in a cyclic tower

For a tower of cyclic Galois extensions, the first map in the concrete
idele-class norm-quotient sequence is injective.  Together with the
already available right exactness, this gives the short exact norm
sequence and its exact cardinal factorization.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField
open RelativeIdeleGroup.Cohomology

theorem cyclicNormTower_relativeClassGroupIsMulCommutative
    (A B : Type) [Field A] [NumberField A] [Field B] [Algebra A B] :
    IsMulCommutative (RelativeIdeleGroup.ClassGroup A B) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] cyclicNormTower_relativeClassGroupIsMulCommutative

theorem cyclicNormTower_ideleClassGroupIsMulCommutative
    (A : Type) [Field A] [NumberField A] :
    IsMulCommutative (IdeleClassGroup A) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] cyclicNormTower_ideleClassGroupIsMulCommutative

variable
    (K M L : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    [IsGalois K M] [IsGalois M L] [IsGalois K L]
    [IsCyclic (M ≃ₐ[K] M)]
    [IsCyclic (L ≃ₐ[M] L)]
    [IsCyclic (L ≃ₐ[K] L)]

/-- In a cyclic Galois tower, the norm-induced map

`C_M / N_{L/M} C_L → C_K / N_{L/K} C_L`

is injective. -/
theorem intermediateToCompositeNormQuotient_injective_of_cyclicTower :
    Function.Injective
      (intermediateToCompositeNormQuotient K M L) := by
  let A := IntermediateClassNormQuotient K M L
  let B := TowerCompositeClassNormQuotient K M L
  let C := IdeleClassNormQuotient K M
  let f : A →* B :=
    intermediateToCompositeNormQuotient K M L
  let g : B →* C :=
    compositeToBaseNormQuotient K M L
  have hA :
      Nat.card A = Module.finrank M L := by
    calc
      Nat.card A =
          Nat.card (IdeleClassNormQuotient M L) :=
        Nat.card_congr
          (intermediateClassNormQuotientBaseChangeMulEquiv
            K M L).toEquiv
      _ =
          (RelativeIdeleGroup.Cohomology.ideleClassNorm
            M L).range.index := by
        rw [Subgroup.index_eq_card]
      _ = Module.finrank M L :=
        GlobalClassFieldTheory.ClassFieldAxiom.relativeIdeleClassNorm_index_eq_finrank_cyclic
          M L
  have hB :
      Nat.card B = Module.finrank K L := by
    calc
      Nat.card B =
          Nat.card (IdeleClassNormQuotient K L) :=
        Nat.card_congr
          (towerCompositeClassNormQuotientEquiv
            K M L).toEquiv
      _ =
          (RelativeIdeleGroup.Cohomology.ideleClassNorm
            K L).range.index := by
        rw [Subgroup.index_eq_card]
      _ = Module.finrank K L :=
        GlobalClassFieldTheory.ClassFieldAxiom.relativeIdeleClassNorm_index_eq_finrank_cyclic
          K L
  have hC :
      Nat.card C = Module.finrank K M := by
    calc
      Nat.card C =
          (RelativeIdeleGroup.Cohomology.ideleClassNorm
            K M).range.index := by
        rw [Subgroup.index_eq_card]
      _ = Module.finrank K M :=
        GlobalClassFieldTheory.ClassFieldAxiom.relativeIdeleClassNorm_index_eq_finrank_cyclic
          K M
  let : Finite A :=
    Nat.finite_of_card_ne_zero (by
      rw [hA]
      exact Nat.ne_of_gt Module.finrank_pos)
  let : Finite B :=
    Nat.finite_of_card_ne_zero (by
      rw [hB]
      exact Nat.ne_of_gt Module.finrank_pos)
  let : Finite C :=
    Nat.finite_of_card_ne_zero (by
      rw [hC]
      exact Nat.ne_of_gt Module.finrank_pos)
  have hgSurjective : Function.Surjective g :=
    compositeToBaseNormQuotient_surjective K M L
  have hquotient :
      Nat.card (B ⧸ g.ker) = Nat.card C :=
    Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective
        g hgSurjective).toEquiv
  have hfactor :
      Nat.card B =
        Nat.card C * Nat.card f.range := by
    calc
      Nat.card B =
          Nat.card (B ⧸ g.ker) *
            Nat.card g.ker :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup
          g.ker
      _ = Nat.card C * Nat.card f.range := by
        rw [hquotient]
        change
          Nat.card C *
              Nat.card (compositeToBaseNormQuotient K M L).ker =
            Nat.card C *
              Nat.card (intermediateToCompositeNormQuotient K M L).range
        rw [← intermediateToCompositeNormQuotient_range_eq_ker K M L]
  have hmul :
      Module.finrank K M * Nat.card f.range =
        Module.finrank K M * Module.finrank M L := by
    calc
      Module.finrank K M * Nat.card f.range =
          Nat.card C * Nat.card f.range := by
        rw [hC]
      _ = Nat.card B := hfactor.symm
      _ = Module.finrank K L := hB
      _ =
          Module.finrank K M * Module.finrank M L :=
        (Module.finrank_mul_finrank K M L).symm
  have hRangeDegree :
      Nat.card f.range = Module.finrank M L :=
    Nat.mul_left_cancel Module.finrank_pos hmul
  have hRangeCard :
      Nat.card f.range = Nat.card A :=
    hRangeDegree.trans hA.symm
  have hfRangeBijective :
      Function.Bijective f.rangeRestrict :=
    f.rangeRestrict_surjective.bijective_of_nat_card_le
      hRangeCard.symm.le
  intro x y hxy
  apply hfRangeBijective.1
  apply Subtype.ext
  exact hxy

/-- The concrete norm-quotient sequence of a cyclic Galois tower is
short exact: its first map is injective, its middle image is the final
kernel, and its last map is surjective. -/
theorem cyclicTowerNormQuotient_shortExact :
    Function.Injective
        (intermediateToCompositeNormQuotient K M L) ∧
      MonoidHom.range
          (intermediateToCompositeNormQuotient K M L) =
        MonoidHom.ker
          (compositeToBaseNormQuotient K M L) ∧
      Function.Surjective
        (compositeToBaseNormQuotient K M L) := by
  exact
    ⟨intermediateToCompositeNormQuotient_injective_of_cyclicTower
        K M L,
      intermediateToCompositeNormQuotient_range_eq_ker
        K M L,
      compositeToBaseNormQuotient_surjective K M L⟩

/-- Orders in the cyclic tower norm sequence multiply exactly. -/
theorem cyclicTowerNormQuotient_card_eq_mul :
    Nat.card (TowerCompositeClassNormQuotient K M L) =
      Nat.card (IntermediateClassNormQuotient K M L) *
        Nat.card (IdeleClassNormQuotient K M) := by
  calc
    Nat.card (TowerCompositeClassNormQuotient K M L) =
        Nat.card (IdeleClassNormQuotient K L) :=
      Nat.card_congr
        (towerCompositeClassNormQuotientEquiv
          K M L).toEquiv
    _ =
        (RelativeIdeleGroup.Cohomology.ideleClassNorm
          K L).range.index := by
      rw [Subgroup.index_eq_card]
    _ = Module.finrank K L :=
      GlobalClassFieldTheory.ClassFieldAxiom.relativeIdeleClassNorm_index_eq_finrank_cyclic
        K L
    _ =
        Module.finrank K M * Module.finrank M L :=
      (Module.finrank_mul_finrank K M L).symm
    _ =
        Nat.card (IdeleClassNormQuotient K M) *
          Nat.card (IdeleClassNormQuotient M L) := by
      rw [←
          GlobalClassFieldTheory.ClassFieldAxiom.relativeIdeleClassNorm_index_eq_finrank_cyclic
            K M,
        ←
          GlobalClassFieldTheory.ClassFieldAxiom.relativeIdeleClassNorm_index_eq_finrank_cyclic
            M L,
        Subgroup.index_eq_card,
        Subgroup.index_eq_card]
    _ =
        Nat.card (IdeleClassNormQuotient M L) *
          Nat.card (IdeleClassNormQuotient K M) := by
      rw [Nat.mul_comm]
    _ =
        Nat.card (IntermediateClassNormQuotient K M L) *
          Nat.card (IdeleClassNormQuotient K M) := by
      rw [Nat.card_congr
        (intermediateClassNormQuotientBaseChangeMulEquiv
          K M L).toEquiv]
      rfl

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorPrimeArtin
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Prime Artin classes at an exact narrow finite conductor

For a conductorial idèle-class subgroup `H`, a normalized one-place prime
idèle determines compatible classes in the ray class group at
`H.narrowFiniteConductor`, in `C_K / H`, and—away from that finite
conductor—in the ideal Artin quotient.  This file proves their
compatibility, order relations, and maximal ray-class criteria.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain IdeleGroup

variable {K : Type} [Field K] [NumberField K]

-- Keep quotient witnesses definitionally aligned with the imported
-- ideal-Artin construction and avoid repeating generic normality search.
attribute [local instance]
  IdealClassFieldTheory.ideleClassSubgroupNormal

/-- The class of a normalized one-place prime idèle in an arbitrary
idèle-class quotient. -/
def subgroupQuotientPrimeClass
    (H : Subgroup (IdeleClassGroup K))
    (v : HeightOneSpectrum (𝓞 K)) :
    IdeleClassGroup K ⧸ H :=
  QuotientGroup.mk' H
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K)
      (finitePrimeIdele v))

namespace ConductorialSubgroup

/-- The ray class of a normalized one-place prime idèle at the exact
narrow finite conductor of `H`. -/
def narrowFiniteConductorRayPrimeClass
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    RayClass.RayClassGroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) :=
  QuotientGroup.mk'
    (RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor))
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K)
      (finitePrimeIdele v))

/-- The exact narrow finite conductor ray-class map sends the ray prime
class to the corresponding class in `C_K / H`. -/
@[simp]
theorem narrowFiniteConductorRayClassGroupToQuotient_rayPrimeClass
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    H.narrowFiniteConductorRayClassGroupToQuotient
        (H.narrowFiniteConductorRayPrimeClass v) =
      subgroupQuotientPrimeClass H.1 v :=
  rfl

/-- Under maximal exact narrow finite conductor cardinality, the canonical
ray-class equivalence sends the ray prime class to its class in `C_K / H`.
-/
@[simp]
theorem narrowFiniteConductorRayClassGroupEquivQuotientOfCardEq_rayPrimeClass
    (H : ConductorialSubgroup K)
    (hcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1))
    (v : HeightOneSpectrum (𝓞 K)) :
    H.narrowFiniteConductorRayClassGroupEquivQuotientOfCardEq
        hcard
        (H.narrowFiniteConductorRayPrimeClass v) =
      subgroupQuotientPrimeClass H.1 v :=
  rfl

/-- Away from the exact narrow finite conductor of `H`, the ideal Artin
Frobenius class equals the normalized prime idèle class in `C_K / H`. -/
theorem narrowFiniteConductorIdealFrobeniusClass_eq_quotientPrimeClass
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ H.narrowFiniteConductor.support) :
    IdealClassFieldTheory.idealFrobeniusClass
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) H.1
        H.narrowFiniteConductor_isDefiningModulus
        v hv =
      subgroupQuotientPrimeClass H.1 v := by
  let m : RayClass.Modulus K :=
    RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor
  let hm : RayClass.Modulus.congruenceSubgroup m ≤ H.1 :=
    H.narrowFiniteConductor_isDefiningModulus
  let a : RayClass.idelePrimeToModulusSubgroup m :=
    ⟨finitePrimeIdele v,
      finitePrimeIdele_mem_idelePrimeToModulusSubgroup
        m v hv⟩
  have hIdeal :
      RayClass.primeToIdealMap m a =
        RayClass.primeToModulusIdeal m v hv :=
    primeToIdealMap_finitePrimeIdele m v hv
  have hArtin :
      IdealClassFieldTheory.idealArtinMap m H.1 hm
          (RayClass.primeToIdealMap m a) =
        QuotientGroup.mk' H.1
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (a : IdeleGroup K)) :=
    idealArtinMap_primeToIdealMap m H.1 hm a
  change
    IdealClassFieldTheory.idealArtinMap m H.1 hm
        (RayClass.primeToModulusIdeal m v hv) =
      QuotientGroup.mk' H.1
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (finitePrimeIdele v))
  calc
    _ = IdealClassFieldTheory.idealArtinMap m H.1 hm
          (RayClass.primeToIdealMap m a) :=
      congrArg
        (IdealClassFieldTheory.idealArtinMap m H.1 hm)
        hIdeal.symm
    _ = QuotientGroup.mk' H.1
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (a : IdeleGroup K)) := hArtin
    _ = QuotientGroup.mk' H.1
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (finitePrimeIdele v)) := rfl

/-- Triviality of the prime class in `C_K / H` is equivalent to
membership of its prime ideal in the ideal Artin kernel. -/
theorem subgroupQuotientPrimeClass_eq_one_iff_primeIdeal_mem_idealArtinKernel
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ H.narrowFiniteConductor.support) :
    subgroupQuotientPrimeClass H.1 v = 1 ↔
      RayClass.primeToModulusIdeal
          (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)
          v hv ∈
        IdealClassFieldTheory.idealArtinKernel
          (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) H.1
          H.narrowFiniteConductor_isDefiningModulus := by
  rw [← H.narrowFiniteConductorIdealFrobeniusClass_eq_quotientPrimeClass v hv]
  rfl

/-- The order of the prime class in `C_K / H` is the order of its prime
ideal modulo the ideal Artin kernel. -/
theorem orderOf_subgroupQuotientPrimeClass_eq_orderOf_idealArtinPrimeClass
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ H.narrowFiniteConductor.support) :
    orderOf (subgroupQuotientPrimeClass H.1 v) =
      orderOf
        (QuotientGroup.mk'
          (IdealClassFieldTheory.idealArtinKernel
            (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) H.1
            H.narrowFiniteConductor_isDefiningModulus)
          (RayClass.primeToModulusIdeal
            (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)
            v hv)) := by
  rw [← H.narrowFiniteConductorIdealFrobeniusClass_eq_quotientPrimeClass v hv]
  exact
    IdealClassFieldTheory.orderOf_idealFrobeniusClass
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) H.1
      H.narrowFiniteConductor_isDefiningModulus
      v hv

/-- The order of the prime class in `C_K / H` divides the order of its
lift to the exact narrow finite conductor ray class group. -/
theorem orderOf_subgroupQuotientPrimeClass_dvd_orderOf_narrowFiniteConductorRayPrimeClass
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    orderOf (subgroupQuotientPrimeClass H.1 v) ∣
      orderOf (H.narrowFiniteConductorRayPrimeClass v) := by
  rw [← H.narrowFiniteConductorRayClassGroupToQuotient_rayPrimeClass v]
  exact
    orderOf_map_dvd H.narrowFiniteConductorRayClassGroupToQuotient
      (H.narrowFiniteConductorRayPrimeClass v)

/-- Under maximal exact narrow finite conductor ray-class cardinality,
triviality of the ray prime class is equivalent to triviality of its class
in `C_K / H`. -/
theorem narrowFiniteConductorRayPrimeClass_eq_one_iff_quotientPrimeClass_eq_one
    (H : ConductorialSubgroup K)
    (hcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1))
    (v : HeightOneSpectrum (𝓞 K)) :
    H.narrowFiniteConductorRayPrimeClass v = 1 ↔
      subgroupQuotientPrimeClass H.1 v = 1 := by
  let f := H.narrowFiniteConductorRayClassGroupToQuotient
  have hfInjective : Function.Injective f :=
    H.narrowFiniteConductorRayClassGroupToQuotient_injective_iff_card_eq.2
      hcard
  constructor
  · intro hprime
    calc
      subgroupQuotientPrimeClass H.1 v =
          f (H.narrowFiniteConductorRayPrimeClass v) := by
        rw [H.narrowFiniteConductorRayClassGroupToQuotient_rayPrimeClass]
      _ = f 1 := congrArg f hprime
      _ = 1 := map_one f
  · intro hquotient
    apply hfInjective
    rw [H.narrowFiniteConductorRayClassGroupToQuotient_rayPrimeClass,
      hquotient, map_one]

/-- Under maximal exact narrow finite conductor ray-class cardinality, the
ray prime class and its image in `C_K / H` have the same order. -/
theorem orderOf_narrowFiniteConductorRayPrimeClass_eq_orderOf_quotientPrimeClass
    (H : ConductorialSubgroup K)
    (hcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1))
    (v : HeightOneSpectrum (𝓞 K)) :
    orderOf (H.narrowFiniteConductorRayPrimeClass v) =
      orderOf (subgroupQuotientPrimeClass H.1 v) := by
  let f := H.narrowFiniteConductorRayClassGroupToQuotient
  have hfInjective : Function.Injective f :=
    H.narrowFiniteConductorRayClassGroupToQuotient_injective_iff_card_eq.2
      hcard
  have horder :=
    orderOf_injective f hfInjective
      (H.narrowFiniteConductorRayPrimeClass v)
  rw [H.narrowFiniteConductorRayClassGroupToQuotient_rayPrimeClass v] at horder
  exact horder.symm

/-- Under maximal exact narrow finite conductor ray-class cardinality,
triviality of the ray prime class is equivalent to membership of the
corresponding prime ideal in the ideal Artin kernel. -/
theorem narrowFiniteConductorRayPrimeClass_eq_one_iff_primeIdeal_mem_idealArtinKernel
    (H : ConductorialSubgroup K)
    (hcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1))
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ H.narrowFiniteConductor.support) :
    H.narrowFiniteConductorRayPrimeClass v = 1 ↔
      RayClass.primeToModulusIdeal
          (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)
          v hv ∈
        IdealClassFieldTheory.idealArtinKernel
          (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) H.1
          H.narrowFiniteConductor_isDefiningModulus := by
  rw [H.narrowFiniteConductorRayPrimeClass_eq_one_iff_quotientPrimeClass_eq_one
      hcard v,
    H.subgroupQuotientPrimeClass_eq_one_iff_primeIdeal_mem_idealArtinKernel v hv]

end ConductorialSubgroup

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.RayClassModulusProjection
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Projection between ray class groups

The idèle-class quotient gives the canonical map from a larger ray modulus
to a smaller one. The public ray-class groups use the comparison equivalence
to transport this map.
-/

open scoped NumberField Classical

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

variable (K : Type) [Field K] [NumberField K]

local instance ideleClassIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance rayCongruenceNormal (m : RayClass.Modulus K) :
    (RayClass.Modulus.congruenceSubgroup m).Normal :=
  Subgroup.normal_of_isMulCommutative _

/-- The quotient projection between the original idèle-class ray groups. -/
def originalRayClassModulusProjection
    {m n : RayClass.Modulus K} (hmn : m ≤ n) :
    RayClass.RayClassGroup n →* RayClass.RayClassGroup m :=
  QuotientGroup.map
    (RayClass.Modulus.congruenceSubgroup n)
    (RayClass.Modulus.congruenceSubgroup m)
    (MonoidHom.id (IdeleClassGroup K))
    (RayClass.Modulus.congruenceSubgroup_antitone hmn)

/-- The projection of the original idèle-class ray groups is onto. -/
theorem originalRayClassModulusProjection_surjective
    {m n : RayClass.Modulus K} (hmn : m ≤ n) :
    Function.Surjective (originalRayClassModulusProjection K hmn) := by
  intro q
  obtain ⟨c, rfl⟩ :=
    QuotientGroup.mk'_surjective (RayClass.Modulus.congruenceSubgroup m) q
  exact
    ⟨QuotientGroup.mk' (RayClass.Modulus.congruenceSubgroup n) c, rfl⟩

/-- For `m ≤ n`, the natural quotient map from the ray class group modulo
`n` onto the ray class group modulo `m`. -/
noncomputable def rayClassModulusProjection
    {m n : RayClassModulus K} (hmn : m ≤ n) :
    RayClassGroup n →* RayClassGroup m := by
  let m' := GlobalClassFieldComparison.rayClassModulusToOriginal K m
  let n' := GlobalClassFieldComparison.rayClassModulusToOriginal K n
  have hmn' : m' ≤ n' := hmn
  exact
    (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm.toMonoidHom.comp
      ((originalRayClassModulusProjection K hmn').comp
        (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K n).toMonoidHom)

/-- Evaluate the public projection through the original idèle-class quotient. -/
theorem rayClassModulusProjection_apply
    {m n : RayClassModulus K} (hmn : m ≤ n)
    (a : RayClassGroup n) :
    rayClassModulusProjection K hmn a =
      (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm
        (originalRayClassModulusProjection K
          (show GlobalClassFieldComparison.rayClassModulusToOriginal K m ≤
            GlobalClassFieldComparison.rayClassModulusToOriginal K n from hmn)
          (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K n a)) :=
  rfl

/-- The modulus-change projection is onto. -/
theorem rayClassModulusProjection_surjective
    {m n : RayClassModulus K} (hmn : m ≤ n) :
    Function.Surjective (rayClassModulusProjection K hmn) := by
  let m' := GlobalClassFieldComparison.rayClassModulusToOriginal K m
  let n' := GlobalClassFieldComparison.rayClassModulusToOriginal K n
  have hmn' : m' ≤ n' := hmn
  intro y
  obtain ⟨z, hz⟩ :=
    originalRayClassModulusProjection_surjective K hmn'
      (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m y)
  refine ⟨(GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K n).symm z, ?_⟩
  calc
    rayClassModulusProjection K hmn
        ((GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K n).symm z) =
      (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm
        (originalRayClassModulusProjection K hmn'
          (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K n
            ((GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K n).symm z))) :=
      rayClassModulusProjection_apply K hmn _
    _ =
      (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm
        (originalRayClassModulusProjection K hmn' z) := by
      rw [(GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K n).apply_symm_apply]
    _ =
      (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm
        (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m y) :=
      congrArg
        (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm hz
    _ = y :=
      (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm_apply_apply y

/-- The image of a prime ray class under modulus change is the same prime
ray class, provided the prime is outside the larger modulus. -/
theorem rayClassModulusProjection_prime
    {m n : RayClassModulus K} (hmn : m ≤ n)
    (v : HeightOneSpectrum (𝓞 K))
    (hvn : v ∉ n.finitePart.support) :
    rayClassModulusProjection K hmn
        (rayClassOfFinitePrime n v hvn) =
      rayClassOfFinitePrime m v
        (by
          intro hvm
          exact hvn (Finsupp.support_mono hmn.1 hvm)) := by
  have hvm : v ∉ m.finitePart.support := by
    intro hv
    exact hvn (Finsupp.support_mono hmn.1 hv)
  let m' := GlobalClassFieldComparison.rayClassModulusToOriginal K m
  let n' := GlobalClassFieldComparison.rayClassModulusToOriginal K n
  have hmn' : m' ≤ n' := hmn
  apply (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).injective
  change
    (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m)
      ((GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm
        (originalRayClassModulusProjection K hmn'
          (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K n
            (rayClassOfFinitePrime n v hvn)))) =
      GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m
        (rayClassOfFinitePrime m v hvm)
  rw [(GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).apply_symm_apply]
  rw [GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele_prime K n v hvn]
  rw [GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele_prime K m v hvm]
  rfl

/-- Enlarging the public modulus gives literal containment of the selected
ray class fields inside the fixed separable closure. -/
theorem chosenRayClassFieldSubfield_mono
    {m n : RayClassModulus K} (hmn : m ≤ n) :
    GlobalClassFieldTheory.GlobalClassFields.rayClassFieldSubfield K
        (GlobalClassFieldComparison.rayClassModulusToOriginal K m) ≤
      GlobalClassFieldTheory.GlobalClassFields.rayClassFieldSubfield K
        (GlobalClassFieldComparison.rayClassModulusToOriginal K n) := by
  apply GlobalClassFieldTheory.GlobalClassFields.rayClassFieldSubfield_mono
  exact hmn

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.RayClassSubgroupFieldAntitone
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Subgroup order and chosen ray class fields

The selected field of a larger ray-class subgroup is contained in that of
a smaller subgroup, as actual subfields of the fixed separable closure.
-/

open scoped NumberField Classical

noncomputable section

namespace ClassFieldTheory

set_option maxRecDepth 2000 in
/-- For one modulus, inclusion of ray-class subgroups reverses inclusion of
their selected class fields inside the fixed separable closure. -/
theorem chosenRayClassSubgroupSubfield_antitone
    (K : Type) [Field K] [NumberField K]
    (m : RayClassModulus K)
    {H J : Subgroup (RayClassGroup m)} (hHJ : H ≤ J) :
    GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupSubfield
        (K := K) (GlobalClassFieldComparison.rayClassModulusToOriginal K m)
        (J.map (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).toMonoidHom) ≤
      GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupSubfield
        (K := K) (GlobalClassFieldComparison.rayClassModulusToOriginal K m)
        (H.map (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).toMonoidHom) := by
  let m' := GlobalClassFieldComparison.rayClassModulusToOriginal K m
  let e := GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m
  have hmap : H.map e.toMonoidHom ≤ J.map e.toMonoidHom :=
    Subgroup.map_mono hHJ
  have hfixed :
      GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupFixedField
          (K := K) m' (J.map e.toMonoidHom) ≤
        GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupFixedField
          (K := K) m' (H.map e.toMonoidHom) := by
    exact IntermediateField.fixedField_le (Subgroup.map_mono hmap)
  exact
    IntermediateField.map_mono
      (GlobalClassFieldTheory.GlobalClassFields.rayClassFieldEmbedding K m')
      hfixed

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.All
section


















































































/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/















































































set_option autoImplicit false

/-!
# Global class fields

This public root exports the finite abelian class-field correspondence for
closed finite-index idèle-class subgroups, exact conductor and ramification
theory, and the actual big and small Hilbert class fields with their maximality
and reciprocity characterizations.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicArithmeticProduct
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
# The rational cyclotomic product formula in arithmetic normalization

The arithmetic norm-residue symbol sends an ordinary unramified
uniformizer to arithmetic Frobenius.  At the ramified prime of a
prime-power cyclotomic layer, a local unit `u` therefore acts by
`u⁻¹`.  This file records those two signs on the actual chosen local
Artin maps and proves the finite principal-idèle product formula in
that normalization.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (q : Nat.Primes) : Fact q.1.Prime :=
  ⟨q.2⟩

local instance (m : ℕ+) : NeZero (m : ℕ) :=
  ⟨m.ne_zero⟩

section ArbitraryCyclotomicLevel

noncomputable local instance
    rationalCyclotomicArithmeticLevelFiniteDimensional
    (m : ℕ+) :
    FiniteDimensional ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
  IsCyclotomicExtension.finiteDimensional
    {(m : ℕ)} ℚ (KummerTheory.rationalCyclotomicLevel m)

noncomputable local instance
    rationalCyclotomicArithmeticLevelIsAbelianGalois
    (m : ℕ+) :
    IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
  rationalCyclotomicLevelIsAbelianGalois m

/-- Mapping an arithmetic chosen local symbol to a cyclotomic
coordinate only inverts the corresponding geometric coordinate.  This
small opaque boundary keeps the full chosen-Artin expressions out of
the finite-product congruence below. -/
private theorem
    galEquivZMod_arithmeticChosenFinitePlaceArtinMonoidHom_eq_inv
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ))
    (x : (v.adicCompletion ℚ)ˣ) :
    IsCyclotomicExtension.Rat.galEquivZMod
        (m : ℕ)
        (KummerTheory.rationalCyclotomicLevel m)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension m)
        (arithmeticChosenFinitePlaceArtinMonoidHom
          ℚ (KummerTheory.rationalCyclotomicLevel m) v x) =
      (IsCyclotomicExtension.Rat.galEquivZMod
        (m : ℕ)
        (KummerTheory.rationalCyclotomicLevel m)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension m)
        (chosenFinitePlaceArtinMonoidHom
          (K := ℚ)
          (L := KummerTheory.rationalCyclotomicLevel m)
          v x))⁻¹ := by
  rw [arithmeticChosenFinitePlaceArtinMonoidHom_apply, map_inv]

/-- For an arbitrary chosen local input away from the conductor, the
arithmetic cyclotomic character is `q` raised to the negative of the
absolute-value logarithmic valuation.  Thus an ordinary DVR
uniformizer, whose logarithmic value is `-1`, maps to `q`. -/
theorem
    galEquivZMod_arithmeticChosenFinitePlaceArtinMonoidHom_of_not_dvd
    (m : ℕ+) (q : Nat.Primes)
    (hq : ¬ q.1 ∣ (m : ℕ))
    (x : ((RayClass.rationalPrime q).adicCompletion ℚ)ˣ) :
    IsCyclotomicExtension.Rat.galEquivZMod
        (m : ℕ)
        (KummerTheory.rationalCyclotomicLevel m)
        (arithmeticChosenFinitePlaceArtinMonoidHom
          ℚ (KummerTheory.rationalCyclotomicLevel m)
          (RayClass.rationalPrime q) x) =
      (ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq)) ^
        (-
          LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap
            (HeightOneSpectrum.adicAbv ℚ
              (RayClass.rationalPrime q)).Completion
            (Additive.ofMul
              ((finitePlaceCompletionUnitsContinuousMulEquiv
                (RayClass.rationalPrime q)).symm x))) := by
  rw [arithmeticChosenFinitePlaceArtinMonoidHom_apply,
    map_inv,
    galEquivZMod_chosenFinitePlaceArtinMonoidHom_of_not_dvd
      m q hq x,
    ← zpow_neg]

/-- Away from the conductor, the arithmetic local Artin character of
a rational principal component is the usual positive valuation power
of arithmetic Frobenius. -/
theorem
    galEquivZMod_arithmeticChosenFinitePlaceArtinMonoidHom_principal_of_not_dvd
    (m : ℕ+) (q : Nat.Primes)
    (hq : ¬ q.1 ∣ (m : ℕ)) (x : ℚˣ) :
    IsCyclotomicExtension.Rat.galEquivZMod
        (m : ℕ)
        (KummerTheory.rationalCyclotomicLevel m)
        (arithmeticChosenFinitePlaceArtinMonoidHom
          ℚ (KummerTheory.rationalCyclotomicLevel m)
          (RayClass.rationalPrime q)
          (IdeleGroup.finiteComponent
            (RayClass.rationalPrime q)
            (IdeleGroup.principalIdele ℚ x))) =
      (ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr hq)) ^
          padicValRat q.1 (x : ℚ) := by
  rw [arithmeticChosenFinitePlaceArtinMonoidHom_apply,
    map_inv,
    galEquivZMod_chosenFinitePlaceArtinMonoidHom_principal_of_not_dvd
      m q hq x]
  rw [← zpow_neg, neg_neg]

end ArbitraryCyclotomicLevel

/-- The arithmetic chosen finite-place character of a rational
principal idèle at the prime `q`. -/
noncomputable def
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) (q : Nat.Primes) :
    (ZMod (p.1 ^ k))ˣ :=
  (rationalCyclotomicPrincipalFinitePlaceCharacter p k x q)⁻¹

/-- Arithmetic and geometric finite-place characters differ exactly
by inversion. -/
@[simp]
theorem
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter_eq_inv
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) (q : Nat.Primes) :
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter
        p k x q =
      (rationalCyclotomicPrincipalFinitePlaceCharacter
        p k x q)⁻¹ := by
  rfl

/-- Outside the ordinary rational prime-factorization support, the
arithmetic local factor is trivial. -/
@[simp]
theorem
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter_eq_one_of_not_mem_support
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) (q : Nat.Primes)
    (hq :
      q ∉ rationalPrimeFactorizationPrimeSupport x p) :
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter
        p k x q =
      1 := by
  rw [
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter_eq_inv,
    rationalCyclotomicPrincipalFinitePlaceCharacter_eq_one_of_not_mem_support
      p k x q hq,
    inv_one]

/-- The arithmetic rational principal finite-place characters have
finite multiplicative support. -/
theorem
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacters_hasFiniteMulSupport
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    Function.HasFiniteMulSupport
      (rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter
        p k x) := by
  rw [Function.HasFiniteMulSupport]
  apply
    (rationalPrimeFactorizationPrimeSupport x p).finite_toSet.subset
  intro q hq
  by_contra hqSupport
  exact hq
    (rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter_eq_one_of_not_mem_support
      p k x q hqSupport)

/-- At a prime away from `p`, the arithmetic character is the direct
Frobenius power `q ^ v_q(x)`. -/
theorem
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter_of_ne
    (p q : Nat.Primes) (hqp : q ≠ p)
    (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter
        p k x q =
      (ZMod.unitOfCoprime q.1
        (q.2.coprime_iff_not_dvd.mpr
          (rationalPrime_not_dvd_pow_of_ne q p hqp k))) ^
        padicValRat q.1 (x : ℚ) := by
  rw [
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter_eq_inv,
    rationalCyclotomicPrincipalFinitePlaceCharacter_of_ne p q hqp k x,
    zpow_neg,
    inv_inv]

/-- At the ramified prime `p`, the arithmetic character is the inverse
of the actual reduced `p`-adic unit. -/
theorem
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter_at_prime
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter
        p k x p =
      (Units.map (PadicInt.toZModPow k).toMonoidHom
        (padicIntUnitOfRat p
          (rationalPrimeUnit x p : ℚ)
          (rationalPrimeUnit x p).ne_zero
          (padicValRat_rationalPrimeUnit x p)))⁻¹ := by
  rw [
    rationalCyclotomicArithmeticPrincipalFinitePlaceCharacter_eq_inv,
    rationalCyclotomicPrincipalFinitePlaceCharacter_at_prime]

local instance (p : Nat.Primes) (k : ℕ) :
    NumberField
      (KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  KummerTheory.rationalCyclotomicLevel_numberField
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance (p : Nat.Primes) (k : ℕ) :
    FiniteDimensional ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  rationalCyclotomicPrincipalPrimeLevelFiniteDimensional
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance (p : Nat.Primes) (k : ℕ) :
    IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  rationalCyclotomicLevelIsAbelianGalois
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

/-- Pointwise inversion of the chosen local characters, assembled before
the public product formula so that its proof does not unfold the full
finite-product expressions during definitional equality checking. -/
private theorem
    rationalCyclotomicArithmeticPrincipalFinitePlaceProduct_eq_inv_geometric
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.1 ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (arithmeticChosenFinitePlaceArtinMonoidHom
            ℚ
            (KummerTheory.rationalCyclotomicLevel
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x)))) =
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
              (IdeleGroup.principalIdele ℚ x))))⁻¹ := by
  calc
    (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.1 ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (arithmeticChosenFinitePlaceArtinMonoidHom
            ℚ
            (KummerTheory.rationalCyclotomicLevel
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x)))) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          (IsCyclotomicExtension.Rat.galEquivZMod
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
                (IdeleGroup.principalIdele ℚ x))))⁻¹ := by
      apply finprod_congr
      intro v
      exact
        galEquivZMod_arithmeticChosenFinitePlaceArtinMonoidHom_eq_inv
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩ v
          (IdeleGroup.finiteComponent v
            (IdeleGroup.principalIdele ℚ x))
    _ =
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
                (IdeleGroup.principalIdele ℚ x))))⁻¹ := by
      rw [finprod_inv_distrib]

/-- The reduction of a rational sign is fixed by inversion. -/
private theorem rationalSignPadicUnit_toZModPow_inv_eq_self
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    (Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p))⁻¹ =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
  have hs :
      Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p) *
        Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p) = 1 := by
    simpa only [pow_two] using
      rationalSignPadicUnit_toZModPow_sq x p k
  calc
    (Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p))⁻¹ =
        (Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p))⁻¹ * 1 := by
      rw [mul_one]
    _ =
        (Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p))⁻¹ *
          (Units.map (PadicInt.toZModPow k).toMonoidHom
            (rationalSignPadicUnit x p) *
            Units.map (PadicInt.toZModPow k).toMonoidHom
              (rationalSignPadicUnit x p)) := by
      rw [hs]
    _ =
        ((Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p))⁻¹ *
          Units.map (PadicInt.toZModPow k).toMonoidHom
            (rationalSignPadicUnit x p)) *
          Units.map (PadicInt.toZModPow k).toMonoidHom
            (rationalSignPadicUnit x p) := by
      rw [mul_assoc]
    _ = Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
      rw [inv_mul_cancel, one_mul]

/-- At every prime-power cyclotomic level, the product of the actual
arithmetic finite-place characters of a rational principal idèle is
the reduction of its sign. -/
theorem
    rationalCyclotomicArithmeticPrincipalFinitePlaceProduct_eq_sign
    (p : Nat.Primes) (k : ℕ) (x : ℚˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.1 ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (arithmeticChosenFinitePlaceArtinMonoidHom
            ℚ
            (KummerTheory.rationalCyclotomicLevel
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
            v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele ℚ x)))) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
  exact
    (rationalCyclotomicArithmeticPrincipalFinitePlaceProduct_eq_inv_geometric
      p k x).trans
      ((congrArg (fun u => u⁻¹)
        (rationalCyclotomicPrincipalFinitePlaceProduct_eq_sign p k x)).trans
        (rationalSignPadicUnit_toZModPow_inv_eq_self p k x))

end Reciprocity
end GlobalClassFieldTheory

end

end
