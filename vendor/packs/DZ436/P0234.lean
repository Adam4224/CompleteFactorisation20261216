-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import DZ436.P0196
public import DZ436.P0218
public import DZ436.P0224
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassGroup
public import DZ436.P0073
public import DZ436.P0212
public import DZ436.P0211
public import DZ436.P0204
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianReciprocityData
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FinitePlaceTensorNormSubgroup
public import DZ436.P0207
public import DZ436.P0178
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayLocalHigherUnitGroup
public import DZ436.P0222
public import DZ436.P0226
public import DZ436.P0227
public import DZ436.P0223
public import DZ436.P0205
public import DZ436.P0232
public import DZ436.P0230
public import DZ436.P0217
public import DZ436.P0171
public import DZ436.P0213
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianReciprocityQuotientEquiv
public import DZ436.P0221
public import DZ436.P0191
public import DZ436.P0215

@[expose] public section

-- Begin source: ClassFieldTheory.Theorems.NormTheorems.TensorNormBaseChange
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Determinant norm and scalar extension

For a finite field extension `L / K`, the norm of `y : L` is unchanged by
base change, in the sense that the determinant norm of `1 ⊗ y` over a
commutative `K`-algebra `A` is the image of its field norm over `K`.
This applies to the whole tensor algebra, whether or not it is a field.
-/

open scoped TensorProduct

namespace ClassFieldTheory

universe u v w

/-- The determinant norm on `A ⊗[K] L` of a globally defined element is the
base change of its field norm. In particular, no Galois assumption or choice
of a factor of the tensor algebra is required. -/
theorem tensorNorm_includeRight
    (K : Type u) (L : Type v) (A : Type w)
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

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.NormTheorems.GlobalNormIsEverywhereLocalNorm
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Global norms are local norms everywhere

This module states the elementary local consequence of being a global field
norm.  The assumptions give a finite extension `L / K` of number fields and
a unit `x` of `K`.  The conclusion says that if `x` lies in the
global norm subgroup, then after scalar extension it is a determinant norm
at every finite and every infinite completion of `K`.
-/

open scoped NumberField

namespace ClassFieldTheory

universe u v

/-- Every global field norm is a norm over every completion. -/
theorem globalNorm_isEverywhereLocalNorm
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (x : Kˣ) :
    IsFieldNorm K L x → IsEverywhereLocalNorm K L x := by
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
    exact tensorNorm_includeRight K L (w.adicCompletion K) y
  · intro w
    refine ⟨Units.map
      (Algebra.TensorProduct.includeRight
        (R := K) (A := w.Completion) (B := L)).toRingHom y, ?_⟩
    change Algebra.norm w.Completion
      (Algebra.TensorProduct.includeRight
        (R := K) (A := w.Completion) (B := L) (y : L)) =
        algebraMap K w.Completion (Algebra.norm K (y : L))
    exact tensorNorm_includeRight K L w.Completion y

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.NormTheorems.All
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Local-to-global norm theorems

This module gathers the public local-global principles for field norms.
-/

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassGroupFinite
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Finiteness of the ideal-theoretic ray class group

The comparison with the idèlic ray class group identifies this group with a
quotient by a finite-index congruence subgroup, so it is finite for every
modulus.
-/

namespace ClassFieldTheory

universe u

/-- Every ray class group of a number field is finite. -/
theorem rayClassGroup_finite
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) :
    Finite (RayClassGroup m) := by
  let m' := GlobalClassFieldComparison.rayClassModulusToOriginal K m
  let : Finite (RayClass.RayClassGroup m') := inferInstance
  exact Finite.of_equiv (RayClass.RayClassGroup m')
    (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm.toEquiv

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassIdealModulusProjectionSurjective
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Surjectivity of the ideal-theoretic modulus projection

The direct ideal-quotient projection agrees with the natural idelic quotient
projection because both preserve every prime class outside the larger modulus.
The latter projection is directly surjective since both ray class groups are
quotients of the same idèle class group.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u

 local instance rayClassIdealModulusProjectionSurjective_rayClassGroupCommGroup
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) : CommGroup (RayClassGroup m) :=
  { (inferInstance : Group (RayClassGroup m)) with mul_comm := mul_comm' }

private theorem rayClassGroup_hom_ext_of_prime
    (K : Type u) [Field K] [NumberField K]
    (n m : RayClassModulus K)
    (f g : RayClassGroup n →* RayClassGroup m)
    (hprime : ∀ (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∉ n.finitePart.support),
        f (rayClassOfFinitePrime n v hv) =
          g (rayClassOfFinitePrime n v hv)) :
    f = g := by
  let n' := GlobalClassFieldComparison.rayClassModulusToOriginal K n
  let e := GlobalClassFieldComparison.rayClassGroupEquivOriginal K n
  let ι : RayClass.primeToModulusIdeals n' →* RayClassGroup n :=
    e.symm.toMonoidHom.comp
      (QuotientGroup.mk' (RayClass.principalRayIdealSubgroup n'))
  have hιprime (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∉ n.finitePart.support) :
      ι (RayClass.primeToModulusIdeal n' v hv) =
        rayClassOfFinitePrime n v hv := by
    apply e.injective
    calc
      e (ι (RayClass.primeToModulusIdeal n' v hv)) =
          QuotientGroup.mk' (RayClass.principalRayIdealSubgroup n')
            (RayClass.primeToModulusIdeal n' v hv) := by
        change e (e.symm
          (QuotientGroup.mk' (RayClass.principalRayIdealSubgroup n')
            (RayClass.primeToModulusIdeal n' v hv))) = _
        exact e.apply_symm_apply _
      _ = e (rayClassOfFinitePrime n v hv) :=
        (GlobalClassFieldComparison.rayClassGroupEquivOriginal_prime
          K n v hv).symm
  have hι : Function.Surjective ι := by
    intro q
    obtain ⟨I, hI⟩ :=
      QuotientGroup.mk'_surjective
        (RayClass.principalRayIdealSubgroup n') (e q)
    refine ⟨I, ?_⟩
    apply e.injective
    change e (e.symm
      (QuotientGroup.mk' (RayClass.principalRayIdealSubgroup n') I)) = e q
    rw [e.apply_symm_apply]
    exact hI
  have hcomp : f.comp ι = g.comp ι := by
    refine RayClass.primeToModulusIdeals_hom_ext
      (G := RayClassGroup m) n' (f.comp ι) (g.comp ι) ?_
    intro v hv
    change f (ι (RayClass.primeToModulusIdeal n' v hv)) =
      g (ι (RayClass.primeToModulusIdeal n' v hv))
    rw [hιprime v hv]
    exact hprime v hv
  apply MonoidHom.ext
  intro q
  obtain ⟨I, rfl⟩ := hι q
  exact congrArg
    (fun h : RayClass.primeToModulusIdeals n' →* RayClassGroup m => h I) hcomp

/-- Reducing a ray modulus gives a surjection of ideal-theoretic ray class
groups. -/
theorem rayClassIdealModulusProjection_surjective
    (K : Type u) [Field K] [NumberField K]
    {m n : RayClassModulus K} (hmn : m ≤ n) :
    Function.Surjective (rayClassIdealModulusProjection K hmn) := by
  let m' := GlobalClassFieldComparison.rayClassModulusToOriginal K m
  let n' := GlobalClassFieldComparison.rayClassModulusToOriginal K n
  have hmn' : m' ≤ n' := hmn
  let : IsMulCommutative (IdeleClassGroup K) :=
    ⟨⟨fun a b => mul_comm a b⟩⟩
  let : (RayClass.Modulus.congruenceSubgroup m').Normal :=
    Subgroup.normal_of_isMulCommutative _
  let : (RayClass.Modulus.congruenceSubgroup n').Normal :=
    Subgroup.normal_of_isMulCommutative _
  let projection : RayClass.RayClassGroup n' →* RayClass.RayClassGroup m' :=
    QuotientGroup.map
      (RayClass.Modulus.congruenceSubgroup n')
      (RayClass.Modulus.congruenceSubgroup m')
      (MonoidHom.id (IdeleClassGroup K))
      (RayClass.Modulus.congruenceSubgroup_antitone hmn')
  have hprojection : Function.Surjective projection := by
    intro q
    obtain ⟨c, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (RayClass.Modulus.congruenceSubgroup m') q
    exact
      ⟨QuotientGroup.mk' (RayClass.Modulus.congruenceSubgroup n') c, rfl⟩
  let eM := GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m
  let eN := GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K n
  let transported : RayClassGroup n →* RayClassGroup m :=
    eM.symm.toMonoidHom.comp (projection.comp eN.toMonoidHom)
  have htransported : Function.Surjective transported := by
    intro y
    obtain ⟨z, hz⟩ := eM.symm.surjective y
    obtain ⟨w, hw⟩ := hprojection z
    obtain ⟨x, hx⟩ := eN.surjective w
    refine ⟨x, ?_⟩
    change eM.symm (projection (eN x)) = y
    rw [hx, hw, hz]
  have hmap : rayClassIdealModulusProjection K hmn = transported := by
    apply rayClassGroup_hom_ext_of_prime K n m
    intro v hvn
    rw [rayClassIdealModulusProjection_prime K hmn v hvn]
    apply eM.injective
    change
      eM (rayClassOfFinitePrime m v _) =
        eM (eM.symm (projection (eN (rayClassOfFinitePrime n v hvn))))
    rw [eM.apply_symm_apply,
      GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele_prime K m v,
      GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele_prime K n v hvn]
    rfl
  rw [hmap]
  exact htransported

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.GlobalClassFieldTheory.FinitePlaceRayArtinNormKernel
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The local kernel of a ray-class Artin map

The local-to-ray map is constructed from a one-place idèle class.  This
statement compares the kernel of the resulting ray-class Artin map with the
determinant norm of the entire local tensor algebra, at every finite place,
including places in the modulus.  It is a kernel comparison; the stronger
equality of the Artin values is a separate normalization question.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- At every finite place, including a ramified place, the ray-class Artin
map has the local tensor-norm subgroup as its kernel after the canonical
one-place map into the ray class group. -/
theorem exists_finitePlaceRayArtin_normKernel
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ ι : (v.adicCompletion K)ˣ →* RayClassGroup D.modulus,
      (D.artin.comp ι).ker = finitePlaceTensorNormSubgroup K L v := by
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
  have hNorm :=
    GlobalClassFieldTheory.GlobalClassFields.rayModulus_normSubgroup_eq_artinKer_preimage
      m a hprime
  let ι : (v.adicCompletion K)ˣ →* RayClassGroup D.modulus :=
    e.symm.toMonoidHom.comp
      ((QuotientGroup.mk' m.congruenceSubgroup).comp
        (IdeleGroup.finitePlaceIdeleClass v))
  refine ⟨ι, ?_⟩
  ext x
  change D.artin
      (e.symm (QuotientGroup.mk' m.congruenceSubgroup
        (IdeleGroup.finitePlaceIdeleClass v x))) = 1 ↔
    x ∈ finitePlaceTensorNormSubgroup K L v
  have hRay :
      D.artin
          (e.symm (QuotientGroup.mk' m.congruenceSubgroup
            (IdeleGroup.finitePlaceIdeleClass v x))) = 1 ↔
        IdeleGroup.finitePlaceIdeleClass v x ∈
          (_root_.ideleClassNorm K L).range := by
    rw [hNorm]
    change a (QuotientGroup.mk' m.congruenceSubgroup
      (IdeleGroup.finitePlaceIdeleClass v x)) = 1 ↔ _
    rfl
  have hLocal :
      IdeleGroup.finitePlaceIdeleClass v x ∈
          (_root_.ideleClassNorm K L).range ↔
        x ∈ finitePlaceTensorNormSubgroup K L v := by
    rw [← GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom_ker]
    change GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom K L
        (IdeleGroup.finitePlaceIdeleClass v x) = 1 ↔ _
    have hcompat := DFunLike.congr_fun
      (GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom_comp_finitePlaceIdeleClass
        (K := K) (L := L) v) x
    rw [show GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom K L
        (IdeleGroup.finitePlaceIdeleClass v x) =
          GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom
            (K := K) (L := L) v x from hcompat]
    rw [GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom_eq_one_iff_chosenLocalNorm,
      ← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
        (K := K) (L := L) v]
    change x ∈ (localTensorNorm (K := K) (L := L) v).range ↔
      x ∈ finitePlaceTensorNormSubgroup K L v
    rfl
  exact hRay.trans hLocal

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayLocalHigherUnitOpen
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Openness of local higher-unit groups

For every depth, including zero, the higher-unit subgroup is open in the
multiplicative group of the finite completion.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u

open NumberField IsDedekindDomain

/-- Every local higher-unit group is open in the local multiplicative group. -/
theorem isOpen_rayLocalHigherUnitGroup
    {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    IsOpen ((rayLocalHigherUnitGroup v n :
      Subgroup (v.adicCompletion K)ˣ) : Set (v.adicCompletion K)ˣ) := by
  change IsOpen ((RayClass.localHigherUnitGroup v n :
    Subgroup (v.adicCompletion K)ˣ) : Set (v.adicCompletion K)ˣ)
  exact RayClass.isOpen_localHigherUnitGroup v n

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.All
section




















































/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

















































set_option autoImplicit false

/-!
# Conductors and ray class fields

This `All` module collects the implementation-independent finite class-field
correspondence for ray-class subgroups, full ray class fields, their degree
and prime-splitting formulas, and conductor minimality.  Each theorem has its
own leaf module.
-/

end

-- Begin source: ClassFieldTheory.Theorems.GlobalClassFieldTheory.FiniteAbelianGlobalReciprocityQuotient
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Quotient form of finite abelian global reciprocity

The kernel of a finite ray-class Artin map is exactly the relation that must
be divided out to obtain the Galois group.  The modulus and Frobenius
normalization are carried by `FiniteAbelianReciprocityData`.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u v

/-- A finite Artin map induces an isomorphism from its ray-class quotient to
the finite abelian Galois group. -/
theorem finiteAbelianGlobalReciprocity_quotient
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L) :
    Nonempty
      ((RayClassGroup D.modulus ⧸ D.artin.ker) ≃* (L ≃ₐ[K] L)) := by
  exact ⟨finiteAbelianReciprocityQuotientEquiv K L D⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.GlobalClassFieldTheory.FiniteAbelianReciprocityQuotientEquivMk
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Evaluation of the finite Artin quotient isomorphism

The induced isomorphism maps the class of a ray class to its Artin value.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The quotient isomorphism evaluates to the original Artin map. -/
@[simp]
theorem finiteAbelianReciprocityQuotientEquiv_mk
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L)
    (x : RayClassGroup D.modulus) :
    finiteAbelianReciprocityQuotientEquiv K L D
        (QuotientGroup.mk' D.artin.ker x) = D.artin x := by
  rfl

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.GlobalClassFieldTheory.All
section















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/












set_option autoImplicit false

/-!
# Global class field theory

This module collects finite ideal-theoretic reciprocity and the topological
maximal-abelian statements. The latter are proved via topological comparison
with the existing restricted-product implementation.
-/

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.HerbrandFunctionNat
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-! # Herbrand values at natural lower indices -/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- At a natural lower index, the real piecewise Herbrand function equals
the rational finite-sum value after casting to reals. -/
theorem herbrandFunction_nat
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (n : ℕ) :
    ClassFieldTheory.herbrandFunction K A (n : ℝ) =
      (herbrandFunctionAtLowerIndex K A n : ℝ) := by
  unfold ClassFieldTheory.herbrandFunction
  rw [ite_eq_left (Nat.cast_nonneg n)]
  dsimp only
  rw [Nat.floor_natCast, sub_self, zero_mul, add_zero]

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.UpperRamificationGroupEventuallyBot
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Eventual triviality of upper ramification groups

The public real lower group agrees with the original natural-index lower
group at each integer. Eventual triviality then passes to upper numbering
through the Herbrand-index identity and antitonicity.
-/

noncomputable section

namespace ClassFieldTheory

/-- The canonical upper ramification groups of a finite Abelian local
extension are trivial above some real upper index. -/
theorem upperRamificationGroup_eventually_bot
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → upperRamificationGroup K L t = ⊥ := by
  let A := (ValuativeRel.valuation L).valuationSubring
  let : IsNoetherianRing A := by
    change IsNoetherianRing ((ValuativeRel.valuation L).valuationSubring)
    rw [← HasseArf.chosenLocalExtension_valuationSubring_eq_canonical K L]
    exact ((LocalFieldTheory.chosenLocalExtensionCompleteDVF K L).toDVF).valuationSubring_isNoetherianRing
  obtain ⟨N, hN⟩ := lowerRamificationGroup_eventually_bot K A
  refine ⟨herbrandFunction K A (N : ℝ), ?_⟩
  intro t ht
  have hAt :
      upperRamificationGroup K L (herbrandFunction K A (N : ℝ)) = ⊥ := by
    rw [upperRamificationGroup_herbrandFunction K L (N : ℝ),
      realLowerRamificationGroup_nat K A N]
    exact hN N le_rfl
  apply le_antisymm _ bot_le
  exact (upperRamificationGroup_antitone K L ht).trans (le_of_eq hAt)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.All
section


























/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/























set_option autoImplicit false

/-! Public Hasse--Arf theorem and basic lower-filtration identities. -/

end
