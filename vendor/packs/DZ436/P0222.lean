-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassOfFinitePrime
public import DZ436.P0212
public import DZ436.P0204
public import DZ436.P0211
public import DZ436.P0207
public import DZ436.P0181
public import DZ436.P0134
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassGroup
public import DZ436.P0205
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusAt
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.Frobenius
public import DZ436.P0206

@[expose] public section

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassGroupHomExtFinitePrime
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Prime classes determine maps out of a ray class group

Finite primes away from the modulus generate enough of the ideal-theoretic
ray class group to determine any homomorphism into a commutative group.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u v

/-- Two homomorphisms from a ray class group agree if they have the same
value on every prime class away from the modulus. -/
theorem rayClassGroup_hom_ext_finitePrime
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K)
    {G : Type v} [CommGroup G]
    (f g : RayClassGroup m →* G)
    (hprime : ∀ (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∉ m.finitePart.support),
        f (rayClassOfFinitePrime m v hv) =
          g (rayClassOfFinitePrime m v hv)) :
    f = g := by
  let m' := GlobalClassFieldComparison.rayClassModulusToOriginal K m
  let e := GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m
  have hcomp : f.comp e.symm.toMonoidHom = g.comp e.symm.toMonoidHom := by
    apply GlobalClassFieldTheory.GlobalClassFields.rayClassGroup_hom_ext_finitePrime m'
    intro v hv
    have hv' : v ∉ m.finitePart.support := hv
    change f (e.symm (QuotientGroup.mk' m'.congruenceSubgroup
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
          (IdeleGroup.finitePrimeIdele v)))) =
      g (e.symm (QuotientGroup.mk' m'.congruenceSubgroup
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
          (IdeleGroup.finitePrimeIdele v))))
    rw [← GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele_prime
      K m v hv']
    simpa only [e, MulEquiv.symm_apply_apply] using hprime v hv'
  apply MonoidHom.ext
  intro x
  have hx := DFunLike.congr_fun hcomp (e x)
  change f (e.symm (e x)) = g (e.symm (e x)) at hx
  simpa only [MulEquiv.symm_apply_apply] using hx

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassSubgroupEmbedding
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Antitone class fields of ray-class subgroups

For a fixed modulus, inclusion of ray-class subgroups reverses inclusion of
their finite abelian class fields.  The embedding between arbitrary
Frobenius-normalized realizations intertwines both Artin actions.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

private theorem subgroupArtin_prime_eq_arithmeticPrimeArtin
    {K : Type} [Field K] [NumberField K]
    {m : RayClassModulus K} {H : Subgroup (RayClassGroup m)}
    (R : RayClassSubgroupRealization K m H)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    R.artin (rayClassOfFinitePrime m v hv) =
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
    R.artin (rayClassOfFinitePrime m v hv) =
        arithmeticFrobeniusAt (K := K) w := R.artin_frobenius v hv w hw
    _ = GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := R.extension) v :=
      (GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
        (K := K) (L := R.extension) v w hw hunram).symm

private theorem subgroupRealization_mem_norm_range_iff
    {K : Type} [Field K] [NumberField K]
    {m : RayClassModulus K} {H : Subgroup (RayClassGroup m)}
    (R : RayClassSubgroupRealization K m H)
    (x : IdeleClassGroup K) :
    x ∈ (_root_.ideleClassNorm K R.extension).range ↔
      (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm
        (QuotientGroup.mk'
          (GlobalClassFieldComparison.rayClassModulusToOriginal K m).congruenceSubgroup
          x) ∈ H := by
  let m' := GlobalClassFieldComparison.rayClassModulusToOriginal K m
  let e := GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m
  let a : RayClass.RayClassGroup m' →* (R.extension ≃ₐ[K] R.extension) :=
    R.artin.comp e.symm.toMonoidHom
  have hprime : ∀ (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∉ m'.finitePart.support),
      a (QuotientGroup.mk' m'.congruenceSubgroup
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
          (IdeleGroup.finitePrimeIdele v))) =
        GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := R.extension) v := by
    intro v hv
    have hvm : v ∉ m.finitePart.support := hv
    change R.artin (e.symm (QuotientGroup.mk' m'.congruenceSubgroup
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
          (IdeleGroup.finitePrimeIdele v)))) = _
    rw [← GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele_prime
      K m v hvm]
    simpa only [e, MulEquiv.symm_apply_apply] using
      subgroupArtin_prime_eq_arithmeticPrimeArtin R v hvm
  have hnorm :=
    GlobalClassFieldTheory.GlobalClassFields.rayModulus_normSubgroup_eq_artinKer_preimage
      m' a hprime
  rw [hnorm]
  change a (QuotientGroup.mk' m'.congruenceSubgroup x) = 1 ↔ _
  change R.artin (e.symm (QuotientGroup.mk' m'.congruenceSubgroup x)) = 1 ↔ _
  rw [← MonoidHom.mem_ker, R.artin_ker]

private theorem arithmeticPrimeArtin_restrict_tower
    {K E L : Type}
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Field L] [NumberField L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    AlgEquiv.restrictNormalHom E
        (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v) =
      GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := E) v := by
  open GlobalClassFieldTheory.GlobalClassFields in
  rw [arithmeticFinitePlacePrimeArtin_eq_inv (K := K) (L := L) v,
    arithmeticFinitePlacePrimeArtin_eq_inv (K := K) (L := E) v, map_inv]
  simpa only [GlobalClassFieldTheory.GlobalClassFields.finitePlacePrimeArtin,
    MonoidHom.comp_apply] using
    congrArg Inv.inv
      (DFunLike.congr_fun
        (GlobalClassFieldTheory.Reciprocity.globalArtinMonoidHom_restrict_tower
          (K := K) (L := L) (E := E))
        (IdeleGroup.finitePrimeIdele v))

/-- If `H ≤ J`, every Frobenius-normalized realization of the class field
of `J` embeds into every such realization for `H`; the embedding commutes
with their Artin actions. -/
theorem exists_rayClassSubgroupEmbedding_artinNaturality
    (K : Type) [Field K] [NumberField K]
    (m : RayClassModulus K)
    {H J : Subgroup (RayClassGroup m)} (hHJ : H ≤ J)
    (RH : RayClassSubgroupRealization K m H)
    (RJ : RayClassSubgroupRealization K m J) :
    ∃ f : RJ.extension →ₐ[K] RH.extension,
      ∀ (x : RayClassGroup m) (y : RJ.extension),
        RH.artin x (f y) = f (RJ.artin x y) := by
  have hnorm : (_root_.ideleClassNorm K RH.extension).range ≤
      (_root_.ideleClassNorm K RJ.extension).range := by
    intro c hc
    apply (subgroupRealization_mem_norm_range_iff RJ c).2
    exact hHJ ((subgroupRealization_mem_norm_range_iff RH c).1 hc)
  obtain ⟨f⟩ :=
    GlobalClassFieldTheory.GlobalClassFields.finiteAbelianExtension_nonempty_algHom_of_normRange_le
      (K := K) RJ.extension RH.extension hnorm
  let : Algebra RJ.extension RH.extension := f.toRingHom.toAlgebra
  let : IsScalarTower K RJ.extension RH.extension :=
    IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  let : CommGroup (RJ.extension ≃ₐ[K] RJ.extension) :=
    { (inferInstance : Group (RJ.extension ≃ₐ[K] RJ.extension)) with
      mul_comm := mul_comm' }
  have hnat :
      (AlgEquiv.restrictNormalHom RJ.extension).comp RH.artin = RJ.artin := by
    apply rayClassGroup_hom_ext_finitePrime K m
    intro v hv
    change AlgEquiv.restrictNormalHom RJ.extension
      (RH.artin (rayClassOfFinitePrime m v hv)) =
        RJ.artin (rayClassOfFinitePrime m v hv)
    rw [subgroupArtin_prime_eq_arithmeticPrimeArtin RH v hv,
      subgroupArtin_prime_eq_arithmeticPrimeArtin RJ v hv]
    exact arithmeticPrimeArtin_restrict_tower v
  refine ⟨f, ?_⟩
  intro x y
  have hx := DFunLike.congr_fun hnat x
  change AlgEquiv.restrictNormalHom RJ.extension (RH.artin x) = RJ.artin x at hx
  have hy := congrArg (fun σ : RJ.extension ≃ₐ[K] RJ.extension => f (σ y)) hx
  exact (AlgEquiv.restrictNormal_commutes (RH.artin x) RJ.extension y).symm.trans hy

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassSubgroupRealizationEquiv
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Independence of the realization of a ray-class subgroup

The field attached to a fixed modulus and subgroup is well-defined up to
`K`-algebra equivalence.  The equivalence is not claimed to be unique.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

/-- Two Frobenius-normalized class-field realizations for the same modulus
and ray-class subgroup are isomorphic over the base number field. -/
theorem rayClassSubgroupRealizations_equiv
    (K : Type) [Field K] [NumberField K]
    (m : RayClassModulus K) (H : Subgroup (RayClassGroup m))
    (R₁ R₂ : RayClassSubgroupRealization K m H) :
    Nonempty (R₁.extension ≃ₐ[K] R₂.extension) := by
  obtain ⟨f, _⟩ :=
    exists_rayClassSubgroupEmbedding_artinNaturality K m
      (le_refl H) R₂ R₁
  obtain ⟨g, _⟩ :=
    exists_rayClassSubgroupEmbedding_artinNaturality K m
      (le_refl H) R₁ R₂
  have h₁₂ : (_root_.ideleClassNorm K R₁.extension).range ≤
      (_root_.ideleClassNorm K R₂.extension).range :=
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNorm_range_le_of_algHom
      (K := K) R₂.extension R₁.extension g
  have h₂₁ : (_root_.ideleClassNorm K R₂.extension).range ≤
      (_root_.ideleClassNorm K R₁.extension).range :=
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNorm_range_le_of_algHom
      (K := K) R₁.extension R₂.extension f
  exact
    (GlobalClassFieldTheory.GlobalClassFields.nonempty_algEquiv_iff_ideleClassNorm_range_eq
      (K := K) R₁.extension R₂.extension).2 (le_antisymm h₁₂ h₂₁)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassSubgroupFieldAntitone
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Inclusion of ray-class subgroup class fields

The fields are intermediate fields of one fixed separable closure, so the
conclusion is literal inclusion rather than merely an abstract embedding.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

/-- For one modulus, a larger ray-class subgroup gives a smaller class
field inside the fixed separable closure.  This holds for any choices of
Frobenius-normalized realizations. -/
theorem rayClassSubgroupField_antitone
    (K : Type) [Field K] [NumberField K]
    (m : RayClassModulus K)
    {H J : Subgroup (RayClassGroup m)} (hHJ : H ≤ J)
    (RH : RayClassSubgroupRealization K m H)
    (RJ : RayClassSubgroupRealization K m J) :
    RJ.extension.1 ≤ RH.extension.1 := by
  obtain ⟨f, _⟩ :=
    exists_rayClassSubgroupEmbedding_artinNaturality K m hHJ RH RJ
  let σ : RJ.extension →ₐ[K] SeparableClosure K :=
    (IntermediateField.val RH.extension.1).comp f
  have hσ : σ.fieldRange = RJ.extension.1 :=
    AlgHom.fieldRange_of_normal σ
  rw [← hσ]
  intro x hx
  obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
  exact (f y).property

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassSubgroupRealizationEq
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Uniqueness of a ray-class subgroup field inside the fixed closure

The class field is independent of the Frobenius-normalized realization as an
actual intermediate field, not just up to abstract isomorphism.  This does
not assert uniqueness of the embedding or of the Artin map.
-/

namespace ClassFieldTheory

/-- Two realizations for the same modulus and subgroup have the same
intermediate field in the chosen separable closure. -/
theorem rayClassSubgroupRealizations_eq
    (K : Type) [Field K] [NumberField K]
    (m : RayClassModulus K) (H : Subgroup (RayClassGroup m))
    (R₁ R₂ : RayClassSubgroupRealization K m H) :
    R₁.extension.1 = R₂.extension.1 := by
  apply le_antisymm
  · exact rayClassSubgroupField_antitone K m (le_refl H) R₂ R₁
  · exact rayClassSubgroupField_antitone K m (le_refl H) R₁ R₂

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassSubgroupExistence
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Existence of the class field of a ray-class subgroup

Every subgroup of an ideal-theoretic ray class group is the kernel of the
Frobenius-normalized Artin map of a finite abelian extension.  The statement
uses ideal classes; the proof transports the existing idelic reciprocity
construction to that interface.
-/

open scoped Classical NumberField

noncomputable section

namespace ClassFieldTheory

/-- Every ray-class subgroup has a finite abelian class-field realization. -/
theorem rayClassSubgroup_existence
    (K : Type) [Field K] [NumberField K]
    (m : RayClassModulus K) (H : Subgroup (RayClassGroup m)) :
    Nonempty (RayClassSubgroupRealization K m H) := by
  exact GlobalClassFieldComparison.rayClassSubgroup_existence K m H

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassFieldReciprocity
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Ray class reciprocity

For a modulus `m`, there exists a finite abelian extension whose Galois group
is the ideal-theoretic ray class group modulo `m`, compatibly with finite
global reciprocity.  No global choice of ray class field is exposed.
-/

open scoped Classical NumberField

noncomputable section

namespace ClassFieldTheory

/-- A ray class field realization exists for every modulus. -/
theorem rayClassField_reciprocity
    (K : Type) [Field K] [NumberField K]
    (m : RayClassModulus K) :
    Nonempty (RayClassFieldRealization K m) := by
  obtain ⟨R⟩ := rayClassSubgroup_existence K m ⊥
  have hinj : Function.Injective R.artin :=
    (MonoidHom.ker_eq_bot_iff R.artin).mp R.artin_ker
  let e : RayClassGroup m ≃* (R.extension ≃ₐ[K] R.extension) :=
    MulEquiv.ofBijective R.artin ⟨hinj, R.artin_surjective⟩
  refine ⟨{
    extension := R.extension
    unramifiedOutsideModulus := R.unramifiedOutsideModulus
    artinEquiv := e
    artin_frobenius := ?_ }⟩
  intro v hv w hlie
  exact R.artin_frobenius v hv w hlie

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusOrder
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Order of arithmetic Frobenius at an unramified prime

For a prime `w` of `L` above `v` of `K`, unramifiedness kills the inertia
subgroup.  The arithmetic Frobenius therefore has order equal to the residue
degree at `w`.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain
open scoped Pointwise

universe u v

/-- At an unramified prime, the order of arithmetic Frobenius is the inertia
(residue) degree. -/
theorem orderOf_arithmeticFrobeniusAt_eq_inertiaDegree
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    orderOf (arithmeticFrobeniusAt (K := K) w) =
      w.asIdeal.inertiaDeg (𝓞 K) := by
  classical
  let P : Ideal (𝓞 K) := v.asIdeal
  let Q : Ideal (𝓞 L) := w.asIdeal
  let G := L ≃ₐ[K] L
  let g : G := arithmeticFrobeniusAt (K := K) w
  let : Q.LiesOver P := hw
  let : Algebra.IsUnramifiedAt (𝓞 K) Q := hunram
  let : Field ((𝓞 K) ⧸ P) := Ideal.Quotient.field P
  let : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
  let : Finite ((𝓞 K) ⧸ P) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let : Finite ((𝓞 L) ⧸ Q) :=
    Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let : Fintype ((𝓞 K) ⧸ P) := Fintype.ofFinite _
  have hF : IsArithFrobAt (𝓞 K) g Q := by
    change IsArithFrobAt (𝓞 K) (arithFrobAt (𝓞 K) G Q) Q
    exact IsArithFrobAt.arithFrobAt (𝓞 K) G Q
  let gs : MulAction.stabilizer G Q := ⟨g, hF.mem_stabilizer⟩
  have hImage :
      Ideal.Quotient.stabilizerHom Q P G gs =
        FiniteField.frobeniusAlgEquivOfAlgebraic
          ((𝓞 K) ⧸ P) ((𝓞 L) ⧸ Q) := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.stabilizerHom_apply]
    simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    have h := hF.mk_apply y
    have hQP : Q.under (𝓞 K) = P := hw.over.symm
    rw [hQP, Nat.card_eq_fintype_card] at h
    exact h
  have hImageOrder :
      orderOf (Ideal.Quotient.stabilizerHom Q P G gs) =
        Q.inertiaDeg (𝓞 K) := by
    rw [hImage, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    exact (Ideal.inertiaDeg_eq_of_isMaximal P Q).symm
  have hCard : Nat.card (MulAction.stabilizer G Q) =
      Q.inertiaDeg (𝓞 K) := by
    rw [Ideal.card_stabilizer_eq (G := G) P Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx P Q G,
      Ideal.inertiaDegIn_eq_inertiaDeg P Q G,
      Ideal.ramificationIdx_eq_one Q (𝓞 K), one_mul]
  have hUpper : orderOf gs ∣ Q.inertiaDeg (𝓞 K) := by
    rw [← hCard]
    exact orderOf_dvd_natCard gs
  have hLower : Q.inertiaDeg (𝓞 K) ∣ orderOf gs := by
    rw [← hImageOrder]
    exact orderOf_map_dvd (Ideal.Quotient.stabilizerHom Q P G) gs
  change orderOf g = Q.inertiaDeg (𝓞 K)
  exact (Subgroup.orderOf_coe gs).trans
    (Nat.dvd_antisymm hUpper hLower)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusEqOneIffSplitsCompletely
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Trivial arithmetic Frobenius and complete splitting

In a finite abelian extension, the Frobenius at an unramified prime is the
identity exactly when the base prime splits completely.  Complete splitting
is expressed only with Mathlib's ramification indices and residue degrees.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

universe u v

/-- An unramified finite prime splits completely exactly when its arithmetic
Frobenius is trivial. -/
theorem arithmeticFrobeniusAt_eq_one_iff_splitsCompletely
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hunram : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    arithmeticFrobeniusAt (K := K) w = 1 ↔
      FinitePrimeSplitsCompletely K L v := by
  have hunramw : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    hunram w.asIdeal inferInstance hw
  have horder :=
    orderOf_arithmeticFrobeniusAt_eq_inertiaDegree v w hw hunramw
  constructor
  · intro h
    have hdeg : w.asIdeal.inertiaDeg (𝓞 K) = 1 :=
      horder.symm.trans (orderOf_eq_one_iff.mpr h)
    intro w' hw'
    let : w.asIdeal.LiesOver v.asIdeal := hw
    let : w'.asIdeal.LiesOver v.asIdeal := hw'
    have hsame : w'.asIdeal.inertiaDeg (𝓞 K) =
        w.asIdeal.inertiaDeg (𝓞 K) :=
      Ideal.inertiaDeg_eq_of_isGaloisGroup
        v.asIdeal w'.asIdeal w.asIdeal (L ≃ₐ[K] L)
    exact ⟨hunram.ramificationIdx_eq_one hw', hsame.trans hdeg⟩
  · intro h
    exact orderOf_eq_one_iff.mp (horder.trans (h w hw).2)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassFieldPrimeSplitting
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Prime splitting in a ray class field

For a prime away from the modulus, the Frobenius-normalized Artin
isomorphism identifies complete splitting with triviality of the
corresponding ray class.
-/

open scoped Classical NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

universe u

/-- A prime away from the modulus splits completely in its ray class field
exactly when its ray class is trivial. -/
theorem finitePrime_splitsCompletelyInRayClassField_iff
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K)
    (R : RayClassFieldRealization K m)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    FinitePrimeSplitsCompletely K R.extension v ↔
      rayClassOfFinitePrime m v hv = 1 := by
  have hunram : Algebra.IsUnramifiedIn (𝓞 R.extension) v.asIdeal :=
    R.unramifiedOutsideModulus.1 v hv
  obtain ⟨Q, hQmax, hQover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := 𝓞 R.extension) v.asIdeal
  let : Q.LiesOver v.asIdeal := hQover
  let w : HeightOneSpectrum (𝓞 R.extension) :=
    ⟨Q, hQmax.isPrime,
      Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have hw : w.asIdeal.LiesOver v.asIdeal := hQover
  constructor
  · intro hsplit
    have hfrob : arithmeticFrobeniusAt (K := K) w = 1 :=
      (arithmeticFrobeniusAt_eq_one_iff_splitsCompletely
        v w hw hunram).2 hsplit
    apply R.artinEquiv.injective
    rw [map_one, R.artin_frobenius v hv w hw]
    exact hfrob
  · intro hclass
    apply (arithmeticFrobeniusAt_eq_one_iff_splitsCompletely
      v w hw hunram).1
    rw [← R.artin_frobenius v hv w hw, hclass, map_one]

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassSubgroupPrimeSplitting
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Prime splitting in a ray-class subgroup class field

At a prime away from the modulus, complete splitting is equivalent to
membership of the prime's ray class in the defining subgroup.
-/

open scoped Classical NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

universe u

/-- A prime away from the modulus splits completely in the class field of
`H` exactly when its ray class belongs to `H`. -/
theorem finitePrime_splitsCompletelyInRayClassSubgroupField_iff
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) (H : Subgroup (RayClassGroup m))
    (R : RayClassSubgroupRealization K m H)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    FinitePrimeSplitsCompletely K R.extension v ↔
      rayClassOfFinitePrime m v hv ∈ H := by
  have hunram : Algebra.IsUnramifiedIn (𝓞 R.extension) v.asIdeal :=
    R.unramifiedOutsideModulus.1 v hv
  obtain ⟨Q, hQmax, hQover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := 𝓞 R.extension) v.asIdeal
  let : Q.LiesOver v.asIdeal := hQover
  let w : HeightOneSpectrum (𝓞 R.extension) :=
    ⟨Q, hQmax.isPrime,
      Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have hw : w.asIdeal.LiesOver v.asIdeal := hQover
  have hmem : rayClassOfFinitePrime m v hv ∈ H ↔
      R.artin (rayClassOfFinitePrime m v hv) = 1 := by
    simpa only [R.artin_ker] using
      (MonoidHom.mem_ker : rayClassOfFinitePrime m v hv ∈ R.artin.ker ↔
        R.artin (rayClassOfFinitePrime m v hv) = 1)
  rw [hmem, R.artin_frobenius v hv w hw]
  exact (arithmeticFrobeniusAt_eq_one_iff_splitsCompletely
    v w hw hunram).symm

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassSubgroupPrimeInertiaDegree
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Residue degrees in a ray-class subgroup class field

Away from the modulus, the residue degree is the order of the prime ray
class modulo the subgroup defining the extension.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

universe u

/-- The residue degree above a prime away from the modulus is the order of
its ray class in the quotient by the defining subgroup. -/
theorem finitePrime_inertiaDegreeInRayClassSubgroupField_eq_orderOf
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) (H : Subgroup (RayClassGroup m))
    (R : RayClassSubgroupRealization K m H)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (w : HeightOneSpectrum (𝓞 R.extension))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    w.asIdeal.inertiaDeg (𝓞 K) =
      orderOf (QuotientGroup.mk' H (rayClassOfFinitePrime m v hv)) := by
  have hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    (R.unramifiedOutsideModulus.1 v hv) w.asIdeal inferInstance hw
  have horder :=
    orderOf_arithmeticFrobeniusAt_eq_inertiaDegree v w hw hunram
  calc
    w.asIdeal.inertiaDeg (𝓞 K) =
        orderOf (arithmeticFrobeniusAt (K := K) w) := horder.symm
    _ = orderOf (R.artin (rayClassOfFinitePrime m v hv)) := by
      rw [R.artin_frobenius v hv w hw]
    _ = orderOf
          (rayClassSubgroupQuotientEquiv K m H R
            (QuotientGroup.mk' H (rayClassOfFinitePrime m v hv))) := by
      rw [rayClassSubgroupQuotientEquiv_mk]
    _ = orderOf (QuotientGroup.mk' H (rayClassOfFinitePrime m v hv)) :=
      (rayClassSubgroupQuotientEquiv K m H R).orderOf_eq _

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.EmbedsInRayClassFieldIffConductorLe
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The full conductor as a minimal modulus

Let `L/K` be finite abelian.  Its conductor is the least modulus whose ray
class field contains `L`.  Since the public interface makes no global choice
of ray class fields, the theorem asserts existence of this least modulus.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- A finite abelian extension has a conductor characterized by containment
in ray class fields. -/
theorem embedsInRayClassField_iff_conductor_le
    (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] :
    ∃ c : RayClassModulus K, IsAbelianConductor K L c := by
  let H := GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
    (K := K) (L := L)
  let c : RayClassModulus K :=
    { finitePart := H.fullConductor.finitePart
      infinitePart := H.fullConductor.infinitePart }
  exact ⟨c, normFullConductor_isAbelianConductor K L⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.AbelianConductorFiniteUnramified
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Zero finite exponent and unramifiedness
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- A finite place has exponent zero in the public conductor exactly when
every place above it is unramified. -/
theorem IsAbelianConductor.finiteExponent_eq_zero_iff_unramified
    {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    {c : RayClassModulus K}
    (hc : IsAbelianConductor K L c)
    (v : HeightOneSpectrum (𝓞 K)) :
    c.finitePart v = 0 ↔
      ∀ W : HeightOneSpectrum (𝓞 L),
        W.asIdeal.LiesOver v.asIdeal →
          Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := by
  let H := GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
    (K := K) (L := L)
  have heq : c =
      ({ finitePart := H.fullConductor.finitePart
         infinitePart := H.fullConductor.infinitePart } : RayClassModulus K) :=
    hc.unique (normFullConductor_isAbelianConductor K L)
  have hsupport : c.finitePart.support =
      _root_.ramifiedBaseFinitePlaces (K := K) (L := L) := by
    rw [heq]
    change H.narrowFiniteConductor.support = _
    exact
      GlobalClassFieldTheory.GlobalClassFields.ideleClassNorm_narrowFiniteConductor_support_eq_ramifiedBaseFinitePlaces
        (K := K) (L := L)
  calc
    c.finitePart v = 0 ↔ v ∉ c.finitePart.support :=
      (Finsupp.notMem_support_iff).symm
    _ ↔ v ∉ _root_.ramifiedBaseFinitePlaces (K := K) (L := L) := by
      rw [hsupport]
    _ ↔
        ∀ W : HeightOneSpectrum (𝓞 L),
          W.asIdeal.LiesOver v.asIdeal →
            Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := by
      rw [_root_.mem_ramifiedBaseFinitePlaces_iff]
      constructor
      · intro h W hW
        by_contra hram
        exact h ⟨W, hW, hram⟩
      · intro h hram
        obtain ⟨W, hW, hnot⟩ := hram
        exact hnot (h W hW)

end ClassFieldTheory

end

end
