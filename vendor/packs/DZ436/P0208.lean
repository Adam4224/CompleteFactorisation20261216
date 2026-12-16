-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0105
public import DZ436.P0152
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import DZ436.P0200
public import DZ436.P0188
public import DZ436.P0118
public import DZ436.P0050
public import DZ436.P0130
public import Mathlib.Algebra.FiniteSupport.Basic
public import DZ436.P0177
public import DZ436.P0187
public import DZ436.P0205
public import Mathlib.Algebra.BigOperators.Finprod
public import DZ436.P0168
public import DZ436.P0181

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.PrincipalIdealTheorem
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The principal ideal theorem

This file descends genuine idele extension to the reciprocity quotients
defining the two small Hilbert class fields and proves that the resulting
map forms the naturality square with the existing ideal-class extension
`ClassGroup.extendedHom`.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open NumberField

/-- Canonical class-group commutativity supplies normality for the quotient. -/
theorem principalIdealTheoremClassGroupIsMulCommutative
    (F : Type*) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] principalIdealTheoremClassGroupIsMulCommutative

section SmallHilbertIdeleExtension

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [IsGalois K L] in
/-- The map on small-Hilbert reciprocity quotients induced by the
concrete extension map on ideles. -/
noncomputable def smallHilbertClassFieldIdeleExtensionMap :
    (IdeleClassGroup K ⧸
        GlobalClassFields.smallHilbertClassFieldNormSubgroup) →*
      (IdeleClassGroup L ⧸
        GlobalClassFields.smallHilbertClassFieldNormSubgroup) :=
  QuotientGroup.map
    GlobalClassFields.smallHilbertClassFieldNormSubgroup
    GlobalClassFields.smallHilbertClassFieldNormSubgroup
    (ideleClassExtension K L)
    (by
      rintro _ ⟨a, ha, rfl⟩
      change
        ideleClassExtension K L
            (QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K) a) ∈
          GlobalClassFields.smallHilbertClassFieldNormSubgroup
      rw [ideleClassExtension_mk]
      exact
        ⟨IdeleGroup.extension K L a,
          IdeleGroup.extension_mem_ordinaryIdealClassSubgroup
            K L ha,
          rfl⟩)

omit [IsGalois K L] in
/-- Evaluation of the small-Hilbert idele-extension map on a quotient
representative. -/
@[simp]
theorem smallHilbertClassFieldIdeleExtensionMap_mk'
    (c : IdeleClassGroup K) :
    smallHilbertClassFieldIdeleExtensionMap K L
        (QuotientGroup.mk'
          (GlobalClassFields.smallHilbertClassFieldNormSubgroup (K := K)) c) =
      QuotientGroup.mk'
        (GlobalClassFields.smallHilbertClassFieldNormSubgroup (K := L))
        (ideleClassExtension K L c) := by
  rfl

omit [IsGalois K L] in
/-- The concrete idele extension and extension of ideal classes form
the naturality square on the small-Hilbert quotients. -/
theorem smallHilbertClassFieldIdeleExtensionMap_naturality
    (q : IdeleClassGroup K ⧸
      GlobalClassFields.smallHilbertClassFieldNormSubgroup) :
    GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
        (K := L)
        (smallHilbertClassFieldIdeleExtensionMap K L q) =
      ClassGroup.extendedHom (𝓞 K) (𝓞 L)
        (GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
          (K := K) q) := by
  induction q using QuotientGroup.induction_on with
  | _ c =>
      induction c using QuotientGroup.induction_on with
      | _ a =>
          change
            GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
                (K := L)
                (QuotientGroup.mk'
                  GlobalClassFields.smallHilbertClassFieldNormSubgroup
                  (QuotientGroup.mk'
                    (IdeleGroup.principalSubgroup L)
                    (IdeleGroup.extension K L a))) =
              ClassGroup.extendedHom (𝓞 K) (𝓞 L)
                (GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
                  (K := K)
                  (QuotientGroup.mk'
                    GlobalClassFields.smallHilbertClassFieldNormSubgroup
                    (QuotientGroup.mk'
                      (IdeleGroup.principalSubgroup K) a)))
          rw [
            GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup_mk,
            GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup_mk,
            IdeleGroup.idealClass_extension]

end SmallHilbertIdeleExtension

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.SmallHilbertPrincipalization
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Principalization in the selected small Hilbert class field

The selected second small Hilbert class field is Galois over the
canonical fixed-field copy of the original base, and its maximal
abelian intermediate field is the selected first small Hilbert class
field.  Witt transfer therefore places every idele class extended from
that fixed-field copy in the norm range from the second stage.
Functoriality of actual idele extension along the degree-one
identification of the original field with its fixed-field copy gives
the same range inclusion for idele classes extended from the original
field itself.

The exact second-stage norm subgroup is the intrinsic small-Hilbert
subgroup, so the genuine map from the original field on small-Hilbert
quotients is trivial.  Its naturality with extension of ideal classes
then gives the class-group, integral-ideal, and fractional-ideal forms
of principalization over the original number field.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open GlobalClassFields
open KummerTheory
open LocalClassFieldTheory
open Reciprocity

local instance
    smallHilbertPrincipalization_ideleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance
    smallHilbertPrincipalization_ideleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

local instance
    smallHilbertPrincipalization_smallHilbertQuotientGroup
    {F : Type} [Field F] [NumberField F] :
    Group
      (IdeleClassGroup F ⧸
        smallHilbertClassFieldNormSubgroup (K := F)) :=
  QuotientGroup.Quotient.group
    (smallHilbertClassFieldNormSubgroup (K := F))

local instance
    smallHilbertPrincipalization_smallHilbertQuotientOne
    {F : Type} [Field F] [NumberField F] :
    One
      (IdeleClassGroup F ⧸
        smallHilbertClassFieldNormSubgroup (K := F)) :=
  ⟨(smallHilbertPrincipalization_smallHilbertQuotientGroup
    (F := F)).one⟩

variable (K : Type) [Field K] [NumberField K]

private theorem smallHilbertClassFieldIdeleExtensionMap_apply_eq_one
    (q : IdeleClassGroup K ⧸
      smallHilbertClassFieldNormSubgroup (K := K)) :
    smallHilbertClassFieldIdeleExtensionMap
        K (smallHilbertClassField K) q =
      (1 : IdeleClassGroup (smallHilbertClassField K) ⧸
        smallHilbertClassFieldNormSubgroup
          (K := smallHilbertClassField K)) := by
  induction q using QuotientGroup.induction_on with
  | _ c =>
      change
        smallHilbertClassFieldIdeleExtensionMap
            K (smallHilbertClassField K)
            (QuotientGroup.mk'
              (smallHilbertClassFieldNormSubgroup (K := K)) c) =
          1
      have hcontainment :=
        smallHilbertClassField_ideleClassExtension_range_le_secondNormRange K
      unfold smallHilbertClassFieldSecondNormRangeContainment at hcontainment
      have hmembership :
          ideleClassExtension K (smallHilbertClassField K) c ∈
            smallHilbertClassFieldNormSubgroup
              (K := smallHilbertClassField K) :=
        hcontainment ⟨c, rfl⟩
      calc
        smallHilbertClassFieldIdeleExtensionMap
              K (smallHilbertClassField K)
              (QuotientGroup.mk'
                (smallHilbertClassFieldNormSubgroup (K := K)) c) =
            QuotientGroup.mk'
              (smallHilbertClassFieldNormSubgroup
                (K := smallHilbertClassField K))
              (ideleClassExtension K (smallHilbertClassField K) c) :=
          smallHilbertClassFieldIdeleExtensionMap_mk'
            K (smallHilbertClassField K) c
        _ = 1 :=
          (QuotientGroup.eq_one_iff
            (ideleClassExtension K (smallHilbertClassField K) c)).2
              hmembership

/-- The map induced by genuine idele extension from the original
number field on the two small-Hilbert reciprocity quotients is
trivial. -/
theorem smallHilbertClassFieldIdeleExtensionMap_eq_one :
    @Eq
      ((IdeleClassGroup K ⧸
          smallHilbertClassFieldNormSubgroup (K := K)) →*
        (IdeleClassGroup (smallHilbertClassField K) ⧸
          smallHilbertClassFieldNormSubgroup
            (K := smallHilbertClassField K)))
      (smallHilbertClassFieldIdeleExtensionMap
        K (smallHilbertClassField K))
      (1 :
        (IdeleClassGroup K ⧸
          smallHilbertClassFieldNormSubgroup (K := K)) →*
        (IdeleClassGroup (smallHilbertClassField K) ⧸
          smallHilbertClassFieldNormSubgroup
            (K := smallHilbertClassField K))) := by
  apply MonoidHom.ext
  intro q
  simpa only [MonoidHom.one_apply] using
    smallHilbertClassFieldIdeleExtensionMap_apply_eq_one K q

private theorem smallHilbertClassFieldClassGroupExtension_apply_eq_one
    (c : ClassGroup (𝓞 K)) :
    ClassGroup.extendedHom
        (𝓞 K) (𝓞 (smallHilbertClassField K)) c =
      (1 : ClassGroup (𝓞 (smallHilbertClassField K))) := by
  obtain ⟨q, rfl⟩ :=
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).surjective c
  have hidele :=
    smallHilbertClassFieldIdeleExtensionMap_apply_eq_one K q
  have hnaturality :=
    smallHilbertClassFieldIdeleExtensionMap_naturality
      K (smallHilbertClassField K) q
  calc
    ClassGroup.extendedHom
          (𝓞 K) (𝓞 (smallHilbertClassField K))
          (smallHilbertClassFieldQuotientEquivClassGroup (K := K) q) =
        smallHilbertClassFieldQuotientEquivClassGroup
          (K := smallHilbertClassField K)
          (smallHilbertClassFieldIdeleExtensionMap
            K (smallHilbertClassField K) q) :=
      hnaturality.symm
    _ = smallHilbertClassFieldQuotientEquivClassGroup
          (K := smallHilbertClassField K) 1 :=
      congrArg
        (smallHilbertClassFieldQuotientEquivClassGroup
          (K := smallHilbertClassField K)) hidele
    _ = 1 :=
      (smallHilbertClassFieldQuotientEquivClassGroup
        (K := smallHilbertClassField K)).map_one

/-- Extension of ideal classes from a number field to its selected
small Hilbert class field is the trivial homomorphism.  This follows
directly from the naturality equality identifying actual idele
extension with actual extension of ideal classes. -/
theorem smallHilbertClassFieldClassGroupExtension_eq_one :
    @Eq
      (ClassGroup (𝓞 K) →*
        ClassGroup (𝓞 (smallHilbertClassField K)))
      (ClassGroup.extendedHom
        (𝓞 K) (𝓞 (smallHilbertClassField K)))
      (1 : ClassGroup (𝓞 K) →*
        ClassGroup (𝓞 (smallHilbertClassField K))) := by
  apply MonoidHom.ext
  intro c
  simpa only [MonoidHom.one_apply] using
    smallHilbertClassFieldClassGroupExtension_apply_eq_one K c

/-- Every ideal of a number field becomes principal after extension
to the selected small Hilbert class field. -/
theorem allIdealsBecomePrincipalInSmallHilbertClassField :
    ∀ I : Ideal (𝓞 K),
      (I.map
        (algebraMap
          (𝓞 K)
          (𝓞 (smallHilbertClassField K)))).IsPrincipal :=
  (ClassGroup.extendedHom_eq_one_iff_forall_ideal_map_isPrincipal
    (𝓞 K) (𝓞 (smallHilbertClassField K))).1
    (smallHilbertClassFieldClassGroupExtension_eq_one K)

/-- Every nonzero fractional ideal of a number field becomes a
principal fractional ideal after extension to the selected small
Hilbert class field. -/
theorem allFractionalIdealsBecomePrincipalInSmallHilbertClassField :
    ∀ I : FractionalIdealGroup K,
      FractionalIdealGroup.extension
          K (smallHilbertClassField K) I ∈
        (toPrincipalIdeal
          (𝓞 (smallHilbertClassField K))
          (smallHilbertClassField K)).range := by
  intro I
  apply
    (IdeleGroup.classGroup_mk_eq_one_iff
      (FractionalIdealGroup.extension
        K (smallHilbertClassField K) I)).1
  rw [
    FractionalIdealGroup.classGroup_mk_extension,
    smallHilbertClassFieldClassGroupExtension_eq_one]
  rfl

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.FinitePlaceCharacterComparison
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
# Finite-place Kummer root-character comparison

The comparison is compiled through an S-valued map from the chosen global
Kummer extension to the Kummer extension chosen over the completion.  The
localized completion and its instance tower occur only in the provider body
which proves compatibility with the two Artin actions.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory

variable (K : Type) [Field K] [NumberField K]

private theorem nthRootsSubgroupMap_comp_eq_unitsMap
    {F C L S : Type} [Field F] [Field C] [Field L] [Field S]
    [Algebra F C] [Algebra F L] [Algebra C S]
    (m : ℕ) (x : nthRootsSubgroup F m) (f : L →+* S)
    (hmap : ∀ y : F,
      algebraMap C S (algebraMap F C y) = f (algebraMap F L y)) :
    (nthRootsSubgroupMap C S m
        (nthRootsSubgroupMap F C m x)).1 =
      Units.map f.toMonoidHom
        (Units.map (algebraMap F L).toMonoidHom x.1) := by
  apply Units.ext
  exact hmap (x.1 : F)

private theorem rootQuotient_map_ringHom_of_action
    {F G L S : Type} [Field F] [Field G] [Field L] [Field S]
    [Algebra F L] [Algebra G S]
    (f : L →+* S) (u : Lˣ) (sigmaL : Gal(L/F)) (sigmaS : Gal(S/G))
    (haction : sigmaS (f (u : L)) = f (sigmaL (u : L))) :
    Units.map f.toMonoidHom
        (rootQuotient (K := F) (L := L) u sigmaL) =
      rootQuotient (K := G) (L := S)
        (Units.map f.toMonoidHom u) sigmaS := by
  apply Units.ext
  simp only [rootQuotient, Units.val_div_eq_div_val, Units.coe_map]
  change f (sigmaL (u : L) / (u : L)) =
    sigmaS (f (u : L)) / f (u : L)
  rw [map_div₀, haction]

/-- The normalized finite-place Artin action commutes with algebraic
localization.  This generic boundary is compiled before the Kummer-specific
comparison, so the latter never re-elaborates the localization tower. -/
private theorem finitePlaceArtin_apply_localized
    {L : Type} [Field L] [Algebra K L]
    [hKLfinite : FiniteDimensional K L] [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : (v.adicCompletion K)ˣ) (z : L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    letI : Algebra vK.Completion E :=
      finitePlaceLocalArtinLocalizedAlgebra v w
    (@abelianLocalArtinMonoidHom vK.Completion E
      (inferInstance : Field vK.Completion) (inferInstance : Field E)
      (finitePlaceLocalArtinLocalizedAlgebra v w)
      (finitePlaceLocalArtinCompletionValuativeRel v)
      (inferInstance : TopologicalSpace vK.Completion)
      (finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v)
      (finitePlaceLocalArtinFiniteDimensional v w)
      (finitePlaceLocalArtinIsAbelianGalois v w hKLfinite)
      (finitePlaceLocalArtinInput v x))
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 z) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
        ((finitePlaceArtinMonoidHomOfExtension
          (K := K) (L := L) v w x) z) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : Algebra vK.Completion E :=
    finitePlaceLocalArtinLocalizedAlgebra v w
  let sigmaE := @abelianLocalArtinMonoidHom vK.Completion E
    (inferInstance : Field vK.Completion) (inferInstance : Field E)
    (finitePlaceLocalArtinLocalizedAlgebra v w)
    (finitePlaceLocalArtinCompletionValuativeRel v)
    (inferInstance : TopologicalSpace vK.Completion)
    (finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v)
    (finitePlaceLocalArtinFiniteDimensional v w)
    (finitePlaceLocalArtinIsAbelianGalois v w hKLfinite)
    (finitePlaceLocalArtinInput v x)
  let sigmaG := finitePlaceArtinMonoidHomOfExtension
    (K := K) (L := L) v w x
  have hfactor :=
    finitePlaceArtinMonoidHomOfExtension_apply_normalized
      (K := K) (L := L) v w x
  let hvK : vK.IsNontrivial := RayClass.adicAbv_isNontrivial v
  let eD : absoluteValueDecompositionGroup K w.1 ≃* Gal(E/vK.Completion) :=
    decompositionGroupEquivAlgebraicLocalizationAut vK hvK w
  let delta : absoluteValueDecompositionGroup K w.1 := eD.symm sigmaE
  have hdelta : eD delta = sigmaE := eD.apply_symm_apply sigmaE
  change sigmaE (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 z) =
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (sigmaG z)
  dsimp only [sigmaG]
  rw [hfactor]
  rw [← hdelta]
  exact localizationRamificationGroups_decompositionGroupEquiv_toLocalization
    vK hvK w delta z

 noncomputable def finitePlaceKummerGlobalArtinAutomorphism
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    Gal((chosenSimpleKummerExtension K n hnK b)/K) := by
  let L := chosenSimpleKummerExtension K n hnK b
  let x : (v.adicCompletion K)ˣ :=
    Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a
  letI : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  letI : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  exact finitePlaceArtinMonoidHomOfExtension
    (K := K) (L := L) v w x

 noncomputable def finitePlaceKummerLocalArtinAutomorphism
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    let C := finitePlaceKummerBaseCompletion K v
    let S := finitePlaceKummerLocalExtension K n hnK v b
    Gal(S/C) := by
  let C := finitePlaceKummerBaseCompletion K v
  let hnC := finitePlaceHilbert_natCast_ne_zero K n hnK v
  let hmuC := finitePlaceHilbert_primitiveRoots_nonempty K n hmu v
  let aC := finitePlaceHilbert_completionUnit K v a
  let bC := finitePlaceHilbert_completionUnit K v b
  letI : ValuativeRel C :=
    finitePlaceLocalArtinCompletionValuativeRel v
  letI : IsNonarchimedeanLocalField C :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  exact
    LocalClassFieldTheory.Kummer.chosenSimpleKummerNormResidueAutomorphism
      C n hnC hmuC bC aC

/-- The canonical map from the chosen global Kummer extension to the
intrinsic Kummer extension over the finite-place completion. -/
 noncomputable def finitePlaceKummerGlobalToLocalRingHom
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    chosenSimpleKummerExtension K n hnK b →+*
      finitePlaceKummerLocalExtension K n hnK v b := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let C := finitePlaceKummerBaseCompletion K v
  let L := chosenSimpleKummerExtension K n hnK b
  let S := finitePlaceKummerLocalExtension K n hnK v b
  let E := finitePlaceKummerLocalizedCompletion K n hnK v b w
  letI : Algebra C E :=
    finitePlaceKummerLocalizedAlgebra K n hnK v b w
  let e := finitePlaceKummerLocalGlobalAlgEquiv K n hnK hmu v b w
  let toE : L →+* E :=
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  exact e.symm.toRingHom.comp toE

/-- The global-to-local Kummer map extends the canonical scalar map from
the number field through its finite-place completion. -/
private theorem finitePlaceKummerGlobalToLocalRingHom_commutes
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b))
    (y : K) :
    let C := finitePlaceKummerBaseCompletion K v
    let L := chosenSimpleKummerExtension K n hnK b
    let S := finitePlaceKummerLocalExtension K n hnK v b
    algebraMap C S (algebraMap K C y) =
      finitePlaceKummerGlobalToLocalRingHom K n hnK hmu v b w
        (algebraMap K L y) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let C := finitePlaceKummerBaseCompletion K v
  let L := chosenSimpleKummerExtension K n hnK b
  let S := finitePlaceKummerLocalExtension K n hnK v b
  let E := finitePlaceKummerLocalizedCompletion K n hnK v b w
  let : Algebra C E :=
    finitePlaceKummerLocalizedAlgebra K n hnK v b w
  let e := finitePlaceKummerLocalGlobalAlgEquiv K n hnK hmu v b w
  let toE : L →+* E :=
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  change algebraMap C S (algebraMap K C y) =
    e.symm (toE (algebraMap K L y))
  apply e.injective
  calc
    e (algebraMap C S (algebraMap K C y)) =
        algebraMap C E (algebraMap K C y) := e.commutes _
    _ = toE (algebraMap K L y) :=
      (AbsoluteValue.toAlgebraicLocalization_algebraMap
        vK w.1 w.2 y).symm
    _ = e (e.symm (toE (algebraMap K L y))) :=
      (e.apply_symm_apply _).symm

 noncomputable def
    finitePlaceKummerTransportedLocalizedArtinAutomorphism
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    let C := finitePlaceKummerBaseCompletion K v
    let S := finitePlaceKummerLocalExtension K n hnK v b
    Gal(S/C) := by
  let C := finitePlaceKummerBaseCompletion K v
  let S := finitePlaceKummerLocalExtension K n hnK v b
  let E := finitePlaceKummerLocalizedCompletion K n hnK v b w
  let aC := finitePlaceHilbert_completionUnit K v a
  letI : FiniteDimensional K
      (chosenSimpleKummerExtension K n hnK b) :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  letI : IsAbelianGalois K
      (chosenSimpleKummerExtension K n hnK b) :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  letI : ValuativeRel C :=
    finitePlaceLocalArtinCompletionValuativeRel v
  letI : IsNonarchimedeanLocalField C :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  letI : Algebra C E :=
    finitePlaceKummerLocalizedAlgebra K n hnK v b w
  letI : FiniteDimensional C E :=
    finitePlaceKummerLocalizedFiniteDimensional K n hnK v b w
  letI : IsAbelianGalois C E :=
    finitePlaceLocalArtinIsAbelianGalois
      (K := K) (L := chosenSimpleKummerExtension K n hnK b) v w
        (chosenSimpleKummerExtension_finiteDimensional K n hnK b)
  let e := finitePlaceKummerLocalGlobalAlgEquiv K n hnK hmu v b w
  let sigmaE : Gal(E/C) := abelianLocalArtinMonoidHom C E aC
  exact (AlgEquiv.autCongr e).symm sigmaE

private theorem finitePlaceKummerLocalArtin_eq_transported
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    finitePlaceKummerLocalArtinAutomorphism
        K n hnK hmu v a b =
      finitePlaceKummerTransportedLocalizedArtinAutomorphism
        K n hnK hmu v a b w := by
  let C := finitePlaceKummerBaseCompletion K v
  let L := chosenSimpleKummerExtension K n hnK b
  let S := finitePlaceKummerLocalExtension K n hnK v b
  let E := finitePlaceKummerLocalizedCompletion K n hnK v b w
  let hnC := finitePlaceHilbert_natCast_ne_zero K n hnK v
  let hmuC := finitePlaceHilbert_primitiveRoots_nonempty K n hmu v
  let aC := finitePlaceHilbert_completionUnit K v a
  let bC := finitePlaceHilbert_completionUnit K v b
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let : ValuativeRel C :=
    finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField C :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let : FiniteDimensional C S :=
    finitePlaceKummerLocalFiniteDimensional K n hnK v b
  let : IsAbelianGalois C S :=
    chosenSimpleKummerExtension_isAbelianGalois C n hnC hmuC bC
  let : Algebra C E :=
    finitePlaceKummerLocalizedAlgebra K n hnK v b w
  let : FiniteDimensional C E :=
    finitePlaceKummerLocalizedFiniteDimensional K n hnK v b w
  let : IsAbelianGalois C E :=
    finitePlaceLocalArtinIsAbelianGalois
      (K := K) (L := L) v w
        (chosenSimpleKummerExtension_finiteDimensional K n hnK b)
  let e := finitePlaceKummerLocalGlobalAlgEquiv K n hnK hmu v b w
  let sigmaS : Gal(S/C) := abelianLocalArtinMonoidHom C S aC
  let sigmaE : Gal(E/C) := abelianLocalArtinMonoidHom C E aC
  let tauS : Gal(S/C) := (AlgEquiv.autCongr e).symm sigmaE
  have hArtinEquiv :
      (AlgEquiv.autCongr e).toMonoidHom sigmaS = sigmaE := by
    have h := DFunLike.congr_fun
      (LocalClassFieldTheory.abelianLocalArtinMonoidHom_autCongr
        C S E e) aC
    simpa only [sigmaS, sigmaE, MonoidHom.comp_apply] using h
  have hsigma : sigmaS = tauS := by
    apply (AlgEquiv.autCongr e).injective
    calc
      (AlgEquiv.autCongr e) sigmaS = sigmaE := hArtinEquiv
      _ = (AlgEquiv.autCongr e) tauS := by
        exact ((AlgEquiv.autCongr e).apply_symm_apply sigmaE).symm
  change sigmaS = tauS
  exact hsigma

 noncomputable def localizedDirectActionValue
    {L : Type} [Field L] [Algebra K L]
    [hfin : FiniteDimensional K L] [hab : IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (y : (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ)
    (t : AlgebraicNumberTheory.Valuations.LocalizedCompletion
      (NumberField.HeightOneSpectrum.adicAbv K v) w) :
    AlgebraicNumberTheory.Valuations.LocalizedCompletion
      (NumberField.HeightOneSpectrum.adicAbv K v) w := by
  let C := (NumberField.HeightOneSpectrum.adicAbv K v).Completion
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion
    (NumberField.HeightOneSpectrum.adicAbv K v) w
  let _ : ValuativeRel C := finitePlaceLocalArtinCompletionValuativeRel v
  let _ : IsNonarchimedeanLocalField C :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let _ : Algebra C E := finitePlaceLocalArtinLocalizedAlgebra v w
  let _ : FiniteDimensional C E := finitePlaceLocalArtinFiniteDimensional v w
  let _ : IsAbelianGalois C E :=
    finitePlaceLocalArtinIsAbelianGalois v w hfin
  exact abelianLocalArtinMonoidHom C E y t

 noncomputable def finitePlaceKummerCommonRootAction
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    finitePlaceKummerLocalExtension K n hnK v b := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let C := finitePlaceKummerBaseCompletion K v
  let L := chosenSimpleKummerExtension K n hnK b
  let S := finitePlaceKummerLocalExtension K n hnK v b
  let E := finitePlaceKummerLocalizedCompletion K n hnK v b w
  let aC := finitePlaceHilbert_completionUnit K v a
  letI : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  letI : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  letI : ValuativeRel C :=
    finitePlaceLocalArtinCompletionValuativeRel v
  letI : IsNonarchimedeanLocalField C :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  letI : Algebra C E :=
    finitePlaceKummerLocalizedAlgebra K n hnK v b w
  letI : FiniteDimensional C E :=
    finitePlaceKummerLocalizedFiniteDimensional K n hnK v b w
  letI : IsAbelianGalois C E :=
    finitePlaceLocalArtinIsAbelianGalois
      (K := K) (L := L) v w
        (chosenSimpleKummerExtension_finiteDimensional K n hnK b)
  let e := finitePlaceKummerLocalGlobalAlgEquiv K n hnK hmu v b w
  let toE : L →+* E :=
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let uL : Lˣ := chosenSimpleKummerRootUnit K n hnK b
  exact e.symm (localizedDirectActionValue K v w aC (toE (uL : L)))

private theorem finitePlaceKummerTransportedArtinRoot_eq_common
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    let f := finitePlaceKummerGlobalToLocalRingHom
      K n hnK hmu v b w
    let uL := chosenSimpleKummerRootUnit K n hnK b
    finitePlaceKummerTransportedLocalizedArtinAutomorphism
        K n hnK hmu v a b w (f uL) =
      finitePlaceKummerCommonRootAction
        K n hnK hmu v a b w := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let C := finitePlaceKummerBaseCompletion K v
  let L := chosenSimpleKummerExtension K n hnK b
  let S := finitePlaceKummerLocalExtension K n hnK v b
  let E := finitePlaceKummerLocalizedCompletion K n hnK v b w
  let aC := finitePlaceHilbert_completionUnit K v a
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let : ValuativeRel C :=
    finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField C :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let : Algebra C E :=
    finitePlaceKummerLocalizedAlgebra K n hnK v b w
  let : FiniteDimensional C E :=
    finitePlaceKummerLocalizedFiniteDimensional K n hnK v b w
  let : IsAbelianGalois C E :=
    finitePlaceLocalArtinIsAbelianGalois
      (K := K) (L := L) v w
        (chosenSimpleKummerExtension_finiteDimensional K n hnK b)
  let e := finitePlaceKummerLocalGlobalAlgEquiv K n hnK hmu v b w
  let toE : L →+* E :=
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let f : L →+* S := e.symm.toRingHom.comp toE
  let uL : Lˣ := chosenSimpleKummerRootUnit K n hnK b
  let sigmaE : Gal(E/C) := abelianLocalArtinMonoidHom C E aC
  let directE : E := localizedDirectActionValue K v w aC (toE (uL : L))
  let tauS : Gal(S/C) := (AlgEquiv.autCongr e).symm sigmaE
  have hArtinEquiv :
      (AlgEquiv.autCongr e).toMonoidHom tauS = sigmaE :=
    (AlgEquiv.autCongr e).apply_symm_apply sigmaE
  have hlocalNaturality (y : S) :
      e (tauS y) = sigmaE (e y) := by
    calc
      e (tauS y) =
          ((AlgEquiv.autCongr e).toMonoidHom tauS) (e y) := by
        change e (tauS y) = e (tauS (e.symm (e y)))
        exact
          (congrArg (fun t : S => e (tauS t))
            (e.symm_apply_apply y)).symm
      _ = sigmaE (e y) :=
        congrArg (fun tau : Gal(E/C) => tau (e y)) hArtinEquiv
  have hef : e (f (uL : L)) = toE (uL : L) := by
    change e (e.symm (toE (uL : L))) = toE (uL : L)
    exact e.apply_symm_apply _
  have hdirect : directE = sigmaE (toE (uL : L)) := rfl
  change tauS (f (uL : L)) = e.symm directE
  apply e.injective
  calc
    e (tauS (f (uL : L))) = sigmaE (e (f (uL : L))) :=
      hlocalNaturality (f (uL : L))
    _ = sigmaE (toE (uL : L)) :=
      congrArg (fun t : E => sigmaE t) hef
    _ = directE := hdirect.symm
    _ = e (e.symm directE) := (e.apply_symm_apply _).symm

 noncomputable def localizedInputActionValue
    {L : Type} [Field L] [Algebra K L]
    [hfin : FiniteDimensional K L] [hab : IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : (v.adicCompletion K)ˣ) (z : L) :
    AlgebraicNumberTheory.Valuations.LocalizedCompletion
      (NumberField.HeightOneSpectrum.adicAbv K v) w :=
  localizedDirectActionValue K v w (finitePlaceLocalArtinInput v x)
    (AbsoluteValue.toAlgebraicLocalization
      (NumberField.HeightOneSpectrum.adicAbv K v) w.1 w.2 z)

 noncomputable def localizedGlobalActionValue
    {L : Type} [Field L] [Algebra K L]
    [hfin : FiniteDimensional K L] [hab : IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : (v.adicCompletion K)ˣ) (z : L) :
    AlgebraicNumberTheory.Valuations.LocalizedCompletion
      (NumberField.HeightOneSpectrum.adicAbv K v) w :=
  AbsoluteValue.toAlgebraicLocalization
    (NumberField.HeightOneSpectrum.adicAbv K v) w.1 w.2
    (finitePlaceArtinMonoidHomOfExtension
      (K := K) (L := L) v w x z)

private theorem localizedActionValue_eq
    {L : Type} [Field L] [Algebra K L]
    [hfin : FiniteDimensional K L] [hab : IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : (v.adicCompletion K)ˣ) (z : L) :
    localizedInputActionValue K v w x z =
      localizedGlobalActionValue K v w x z := by
  exact finitePlaceArtin_apply_localized (K := K) (L := L) v w x z

 noncomputable def finitePlaceKummerLocalizedInputValue
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    finitePlaceKummerLocalizedCompletion K n hnK v b w :=
  localizedInputActionValue (K := K)
    (hfin := chosenSimpleKummerExtension_finiteDimensional K n hnK b)
    (hab := chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b)
    v w
    (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a)
    (chosenSimpleKummerRootUnit K n hnK b :
      chosenSimpleKummerExtension K n hnK b)

 noncomputable def finitePlaceKummerLocalizedGlobalValue
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    finitePlaceKummerLocalizedCompletion K n hnK v b w :=
  localizedGlobalActionValue (K := K)
    (hfin := chosenSimpleKummerExtension_finiteDimensional K n hnK b)
    (hab := chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b)
    v w
    (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a)
    (chosenSimpleKummerRootUnit K n hnK b :
      chosenSimpleKummerExtension K n hnK b)

private theorem finitePlaceKummerLocalizedValue_eq
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    finitePlaceKummerLocalizedInputValue K n hnK hmu v a b w =
      finitePlaceKummerLocalizedGlobalValue K n hnK hmu v a b w := by
  exact localizedActionValue_eq
    (K := K) (L := chosenSimpleKummerExtension K n hnK b)
    (hfin := chosenSimpleKummerExtension_finiteDimensional K n hnK b)
    (hab := chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b)
    v w
    (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a)
    (chosenSimpleKummerRootUnit K n hnK b :
      chosenSimpleKummerExtension K n hnK b)

private theorem finitePlaceKummerCommonImage_eq_localizedInputValue
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    finitePlaceKummerLocalGlobalAlgEquiv K n hnK hmu v b w
        (finitePlaceKummerCommonRootAction K n hnK hmu v a b w) =
      finitePlaceKummerLocalizedInputValue K n hnK hmu v a b w := by
  let L := chosenSimpleKummerExtension K n hnK b
  let C := finitePlaceKummerBaseCompletion K v
  let E := finitePlaceKummerLocalizedCompletion K n hnK v b w
  let _ : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let _ : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let _ : ValuativeRel C := finitePlaceLocalArtinCompletionValuativeRel v
  let _ : IsNonarchimedeanLocalField C :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let _ : Algebra C E := finitePlaceKummerLocalizedAlgebra K n hnK v b w
  let _ : FiniteDimensional C E :=
    finitePlaceKummerLocalizedFiniteDimensional K n hnK v b w
  let _ : IsAbelianGalois C E :=
    finitePlaceLocalArtinIsAbelianGalois
      (K := K) (L := L) v w
        (chosenSimpleKummerExtension_finiteDimensional K n hnK b)
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let x : (v.adicCompletion K)ˣ :=
    Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a
  let aC : Cˣ := finitePlaceHilbert_completionUnit K v a
  let z : L := chosenSimpleKummerRootUnit K n hnK b
  let toE : L →+* E := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let e := finitePlaceKummerLocalGlobalAlgEquiv K n hnK hmu v b w
  let directFor (y : Cˣ) : E :=
    localizedDirectActionValue K v w y (toE z)
  have hinput : finitePlaceLocalArtinInput v x = aC :=
    finitePlaceLocalArtinInput_globalUnit K v a
  calc
    e (finitePlaceKummerCommonRootAction K n hnK hmu v a b w) =
        directFor aC := by
      change e (e.symm (directFor aC)) = directFor aC
      exact e.apply_symm_apply _
    _ = directFor (finitePlaceLocalArtinInput v x) :=
      congrArg directFor hinput.symm
    _ = finitePlaceKummerLocalizedInputValue K n hnK hmu v a b w := by
      unfold finitePlaceKummerLocalizedInputValue localizedInputActionValue
      rfl

private theorem finitePlaceKummerGlobalArtin_localized_action
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    finitePlaceKummerLocalGlobalAlgEquiv K n hnK hmu v b w
        (finitePlaceKummerCommonRootAction K n hnK hmu v a b w) =
      AbsoluteValue.toAlgebraicLocalization
        (NumberField.HeightOneSpectrum.adicAbv K v) w.1 w.2
        (finitePlaceKummerGlobalArtinAutomorphism
          K n hnK hmu v a b w
          (chosenSimpleKummerRootUnit K n hnK b)) := by
  calc
    finitePlaceKummerLocalGlobalAlgEquiv K n hnK hmu v b w
        (finitePlaceKummerCommonRootAction K n hnK hmu v a b w) =
        finitePlaceKummerLocalizedInputValue K n hnK hmu v a b w :=
      finitePlaceKummerCommonImage_eq_localizedInputValue
        K n hnK hmu v a b w
    _ = finitePlaceKummerLocalizedGlobalValue K n hnK hmu v a b w :=
      finitePlaceKummerLocalizedValue_eq K n hnK hmu v a b w
    _ = AbsoluteValue.toAlgebraicLocalization
        (NumberField.HeightOneSpectrum.adicAbv K v) w.1 w.2
        (finitePlaceKummerGlobalArtinAutomorphism
          K n hnK hmu v a b w
          (chosenSimpleKummerRootUnit K n hnK b)) := rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 2000 in
private theorem finitePlaceKummerCommonRootAction_eq_global
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    let f := finitePlaceKummerGlobalToLocalRingHom
      K n hnK hmu v b w
    let uL := chosenSimpleKummerRootUnit K n hnK b
    finitePlaceKummerCommonRootAction
        K n hnK hmu v a b w =
      f (finitePlaceKummerGlobalArtinAutomorphism
        K n hnK hmu v a b w uL) := by
  letI : Algebra (finitePlaceKummerBaseCompletion K v)
      (finitePlaceKummerLocalizedCompletion K n hnK v b w) :=
    finitePlaceKummerLocalizedAlgebra K n hnK v b w
  let e := finitePlaceKummerLocalGlobalAlgEquiv K n hnK hmu v b w
  let z :=
    finitePlaceKummerGlobalArtinAutomorphism K n hnK hmu v a b w
      (chosenSimpleKummerRootUnit K n hnK b)
  let y := AbsoluteValue.toAlgebraicLocalization
    (NumberField.HeightOneSpectrum.adicAbv K v) w.1 w.2 z
  change finitePlaceKummerCommonRootAction K n hnK hmu v a b w = e.symm y
  have himage : e (finitePlaceKummerCommonRootAction K n hnK hmu v a b w) = y :=
    finitePlaceKummerGlobalArtin_localized_action K n hnK hmu v a b w
  exact (e.symm_apply_apply _).symm.trans (congrArg e.symm himage)

private theorem finitePlaceKummerTransportedArtin_root_action
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    let f := finitePlaceKummerGlobalToLocalRingHom
      K n hnK hmu v b w
    let uL := chosenSimpleKummerRootUnit K n hnK b
    finitePlaceKummerTransportedLocalizedArtinAutomorphism
        K n hnK hmu v a b w (f uL) =
      f (finitePlaceKummerGlobalArtinAutomorphism
        K n hnK hmu v a b w uL) :=
  (finitePlaceKummerTransportedArtinRoot_eq_common
    K n hnK hmu v a b w).trans
      (finitePlaceKummerCommonRootAction_eq_global
        K n hnK hmu v a b w)

/-- The global-to-local Kummer map intertwines the two Artin actions on the
chosen Kummer root. -/
private theorem finitePlaceKummerGlobalToLocalRingHom_artin_action
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    let f := finitePlaceKummerGlobalToLocalRingHom
      K n hnK hmu v b w
    let uL := chosenSimpleKummerRootUnit K n hnK b
    finitePlaceKummerLocalArtinAutomorphism
        K n hnK hmu v a b (f uL) =
      f (finitePlaceKummerGlobalArtinAutomorphism
        K n hnK hmu v a b w uL) := by
  let C := finitePlaceKummerBaseCompletion K v
  let L := chosenSimpleKummerExtension K n hnK b
  let S := finitePlaceKummerLocalExtension K n hnK v b
  let f : L →+* S :=
    finitePlaceKummerGlobalToLocalRingHom K n hnK hmu v b w
  let uL : Lˣ := chosenSimpleKummerRootUnit K n hnK b
  let sigmaS : Gal(S/C) :=
    finitePlaceKummerLocalArtinAutomorphism
      K n hnK hmu v a b
  let tauS : Gal(S/C) :=
    finitePlaceKummerTransportedLocalizedArtinAutomorphism
      K n hnK hmu v a b w
  let sigmaG : Gal(L/K) :=
    finitePlaceKummerGlobalArtinAutomorphism
      K n hnK hmu v a b w
  calc
    sigmaS (f (uL : L)) = tauS (f (uL : L)) :=
      congrArg (fun tau : Gal(S/C) => tau (f (uL : L)))
        (finitePlaceKummerLocalArtin_eq_transported
          K n hnK hmu v a b w)
    _ = f (sigmaG (uL : L)) :=
      finitePlaceKummerTransportedArtin_root_action
        K n hnK hmu v a b w

/-- The image of the chosen global Kummer root has the same prescribed
power as the root chosen intrinsically over the completion. -/
private theorem finitePlaceKummerGlobalToLocalRingHom_root_pow
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    let C := finitePlaceKummerBaseCompletion K v
    let S := finitePlaceKummerLocalExtension K n hnK v b
    let f := finitePlaceKummerGlobalToLocalRingHom
      K n hnK hmu v b w
    let uL := chosenSimpleKummerRootUnit K n hnK b
    let bC := finitePlaceHilbert_completionUnit K v b
    Units.map f.toMonoidHom uL ^ (n : ℕ) =
      Units.map (algebraMap C S).toMonoidHom bC := by
  let C := finitePlaceKummerBaseCompletion K v
  let L := chosenSimpleKummerExtension K n hnK b
  let S := finitePlaceKummerLocalExtension K n hnK v b
  let f := finitePlaceKummerGlobalToLocalRingHom
    K n hnK hmu v b w
  let uL : Lˣ := chosenSimpleKummerRootUnit K n hnK b
  let bC := finitePlaceHilbert_completionUnit K v b
  have huLpow :
      uL ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom b :=
    chosenSimpleKummerRootUnit_pow K n hnK b
  calc
    Units.map f.toMonoidHom uL ^ (n : ℕ) =
        Units.map f.toMonoidHom (uL ^ (n : ℕ)) :=
      (map_pow (Units.map f.toMonoidHom) uL (n : ℕ)).symm
    _ = Units.map f.toMonoidHom
        (Units.map (algebraMap K L).toMonoidHom b) := by rw [huLpow]
    _ = Units.map (algebraMap C S).toMonoidHom bC := by
      apply Units.ext
      change f (algebraMap K L (b : K)) =
        algebraMap C S (algebraMap K C (b : K))
      exact
        (finitePlaceKummerGlobalToLocalRingHom_commutes
          K n hnK hmu v b w (b : K)).symm

set_option maxHeartbeats 12000000 in
private theorem finitePlaceKummerMappedGlobalCharacter_units
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    let L := chosenSimpleKummerExtension K n hnK b
    let f := finitePlaceKummerGlobalToLocalRingHom
      K n hnK hmu v b w
    let uL := chosenSimpleKummerRootUnit K n hnK b
    let sigmaG := finitePlaceKummerGlobalArtinAutomorphism
      K n hnK hmu v a b w
    let globalValue :=
      finitePlaceKummerRootCharacterOfExtension
        K n hnK hmu v a b w
    Units.map f.toMonoidHom
        (Units.map (algebraMap K L).toMonoidHom globalValue.1) =
      Units.map f.toMonoidHom
        (rootQuotient (K := K) (L := L) uL sigmaG) := by
  let L := chosenSimpleKummerExtension K n hnK b
  let f := finitePlaceKummerGlobalToLocalRingHom
    K n hnK hmu v b w
  let uL : Lˣ := chosenSimpleKummerRootUnit K n hnK b
  let sigmaG : Gal(L/K) :=
    finitePlaceKummerGlobalArtinAutomorphism
      K n hnK hmu v a b w
  let globalValue :=
    finitePlaceKummerRootCharacterOfExtension
      K n hnK hmu v a b w
  have hglobalMap :
      nthRootsSubgroupMap K L (n : ℕ) globalValue =
        chosenSimpleKummerRootCharacter K n hnK hmu b sigmaG := by
    unfold globalValue sigmaG
    unfold finitePlaceKummerRootCharacterOfExtension
      finitePlaceKummerGlobalArtinAutomorphism
    exact
      (nthRootsSubgroupEquivOfPrimitiveRoots K L n hmu).apply_symm_apply _
  have hglobalRoot :
      Units.map (algebraMap K L).toMonoidHom globalValue.1 =
        rootQuotient (K := K) (L := L) uL sigmaG := by
    have h := congrArg Subtype.val hglobalMap
    rw [chosenSimpleKummerRootCharacter_apply] at h
    exact h
  exact congrArg (Units.map f.toMonoidHom) hglobalRoot

private theorem finitePlaceKummerRootQuotient_eq_local
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    let C := finitePlaceKummerBaseCompletion K v
    let L := chosenSimpleKummerExtension K n hnK b
    let S := finitePlaceKummerLocalExtension K n hnK v b
    let f := finitePlaceKummerGlobalToLocalRingHom
      K n hnK hmu v b w
    let uL := chosenSimpleKummerRootUnit K n hnK b
    let uS := chosenSimpleKummerRootUnit C
      n (finitePlaceHilbert_natCast_ne_zero K n hnK v)
        (finitePlaceHilbert_completionUnit K v b)
    let sigmaG := finitePlaceKummerGlobalArtinAutomorphism
      K n hnK hmu v a b w
    let sigmaS := finitePlaceKummerLocalArtinAutomorphism
      K n hnK hmu v a b
    Units.map f.toMonoidHom
        (rootQuotient (K := K) (L := L) uL sigmaG) =
      rootQuotient (K := C) (L := S) uS sigmaS := by
  let C := finitePlaceKummerBaseCompletion K v
  let L := chosenSimpleKummerExtension K n hnK b
  let S := finitePlaceKummerLocalExtension K n hnK v b
  let hnC := finitePlaceHilbert_natCast_ne_zero K n hnK v
  let hmuC := finitePlaceHilbert_primitiveRoots_nonempty K n hmu v
  let bC := finitePlaceHilbert_completionUnit K v b
  let f : L →+* S :=
    finitePlaceKummerGlobalToLocalRingHom K n hnK hmu v b w
  let uL : Lˣ := chosenSimpleKummerRootUnit K n hnK b
  let uS : Sˣ := chosenSimpleKummerRootUnit C n hnC bC
  let sigmaG : Gal(L/K) :=
    finitePlaceKummerGlobalArtinAutomorphism
      K n hnK hmu v a b w
  let sigmaS : Gal(S/C) :=
    finitePlaceKummerLocalArtinAutomorphism
      K n hnK hmu v a b
  have haction :
      sigmaS (f (uL : L)) = f (sigmaG (uL : L)) :=
    finitePlaceKummerGlobalToLocalRingHom_artin_action
      K n hnK hmu v a b w
  have hrootMap :
      Units.map f.toMonoidHom
          (rootQuotient (K := K) (L := L) uL sigmaG) =
        rootQuotient (K := C) (L := S)
          (Units.map f.toMonoidHom uL) sigmaS :=
    rootQuotient_map_ringHom_of_action
      f uL sigmaG sigmaS haction
  have huTpow :
      Units.map f.toMonoidHom uL ^ (n : ℕ) =
        Units.map (algebraMap C S).toMonoidHom bC :=
    finitePlaceKummerGlobalToLocalRingHom_root_pow
      K n hnK hmu v b w
  have huSpow :
      uS ^ (n : ℕ) = Units.map (algebraMap C S).toMonoidHom bC :=
    chosenSimpleKummerRootUnit_pow C n hnC bC
  have hchoice :
      rootQuotient (K := C) (L := S)
          (Units.map f.toMonoidHom uL) sigmaS =
        rootQuotient (K := C) (L := S) uS sigmaS :=
    rootQuotient_eq_of_same_pow_of_primitiveRoots
      C n hmuC bC (Units.map f.toMonoidHom uL) uS
        huTpow huSpow sigmaS
  exact hrootMap.trans hchoice

private theorem finitePlaceKummerLocalHilbert_units
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    let C := finitePlaceKummerBaseCompletion K v
    let S := finitePlaceKummerLocalExtension K n hnK v b
    let uS := chosenSimpleKummerRootUnit C
      n (finitePlaceHilbert_natCast_ne_zero K n hnK v)
        (finitePlaceHilbert_completionUnit K v b)
    let sigmaS := finitePlaceKummerLocalArtinAutomorphism
      K n hnK hmu v a b
    Units.map (algebraMap C S).toMonoidHom
        (finitePlaceLocalHilbertSymbol K n hnK hmu v a b).1 =
      rootQuotient (K := C) (L := S) uS sigmaS := by
  let C := finitePlaceKummerBaseCompletion K v
  let S := finitePlaceKummerLocalExtension K n hnK v b
  let hnC := finitePlaceHilbert_natCast_ne_zero K n hnK v
  let hmuC := finitePlaceHilbert_primitiveRoots_nonempty K n hmu v
  let aC := finitePlaceHilbert_completionUnit K v a
  let bC := finitePlaceHilbert_completionUnit K v b
  let : ValuativeRel C :=
    finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField C :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let : FiniteDimensional C S :=
    finitePlaceKummerLocalFiniteDimensional K n hnK v b
  let : IsAbelianGalois C S :=
    chosenSimpleKummerExtension_isAbelianGalois C n hnC hmuC bC
  let uS : Sˣ := chosenSimpleKummerRootUnit C n hnC bC
  let sigmaS : Gal(S/C) :=
    finitePlaceKummerLocalArtinAutomorphism
      K n hnK hmu v a b
  let localValue :=
    LocalClassFieldTheory.Kummer.localHilbertSymbol
      C n hnC hmuC aC bC
  have hmap :=
    LocalClassFieldTheory.Kummer.localHilbertSymbol_map_eq_rootQuotient
      C n hnC hmuC aC bC
  have hroot :
      Units.map (algebraMap C S).toMonoidHom localValue.1 =
        rootQuotient (K := C) (L := S) uS sigmaS := by
    have h := congrArg Subtype.val hmap
    change
      Units.map (algebraMap C S).toMonoidHom localValue.1 =
        rootQuotient (K := C) (L := S) uS sigmaS at h
    exact h
  have hvalue :
      finitePlaceLocalHilbertSymbol K n hnK hmu v a b = localValue := by
    unfold finitePlaceLocalHilbertSymbol localValue
    rfl
  rw [hvalue]
  exact hroot

/-- For every extension of a finite place, the global Kummer root character
equals the finite-place Hilbert symbol. -/
theorem finitePlaceKummerRootCharacterOfExtension_localGlobal
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    finitePlaceKummerRootCharacterOfExtension
        K n hnK hmu v a b w =
      finitePlaceHilbertSymbol K n hnK hmu v a b := by
  let C := finitePlaceKummerBaseCompletion K v
  let L := chosenSimpleKummerExtension K n hnK b
  let S := finitePlaceKummerLocalExtension K n hnK v b
  let f : L →+* S :=
    finitePlaceKummerGlobalToLocalRingHom K n hnK hmu v b w
  let uL : Lˣ := chosenSimpleKummerRootUnit K n hnK b
  let sigmaG : Gal(L/K) :=
    finitePlaceKummerGlobalArtinAutomorphism
      K n hnK hmu v a b w
  let globalValue :=
    finitePlaceKummerRootCharacterOfExtension K n hnK hmu v a b w
  let localValue :=
    finitePlaceLocalHilbertSymbol K n hnK hmu v a b
  let uS : Sˣ := chosenSimpleKummerRootUnit C
    n (finitePlaceHilbert_natCast_ne_zero K n hnK v)
      (finitePlaceHilbert_completionUnit K v b)
  let sigmaS : Gal(S/C) :=
    finitePlaceKummerLocalArtinAutomorphism
      K n hnK hmu v a b
  apply nthRootsSubgroupMap_injective K C (n : ℕ)
  rw [finitePlaceHilbertSymbol_map_eq_localHilbertSymbol]
  apply nthRootsSubgroupMap_injective C S (n : ℕ)
  apply Subtype.ext
  change
    (nthRootsSubgroupMap C S (n : ℕ)
      (nthRootsSubgroupMap K C (n : ℕ) globalValue)).1 =
        (nthRootsSubgroupMap C S (n : ℕ) localValue).1
  calc
    (nthRootsSubgroupMap C S (n : ℕ)
        (nthRootsSubgroupMap K C (n : ℕ) globalValue)).1 =
      Units.map f.toMonoidHom
        (Units.map (algebraMap K L).toMonoidHom globalValue.1) :=
      nthRootsSubgroupMap_comp_eq_unitsMap
        (n : ℕ) globalValue f
          (finitePlaceKummerGlobalToLocalRingHom_commutes
            K n hnK hmu v b w)
    _ = Units.map f.toMonoidHom
        (rootQuotient (K := K) (L := L) uL sigmaG) :=
      finitePlaceKummerMappedGlobalCharacter_units
        K n hnK hmu v a b w
    _ = rootQuotient (K := C) (L := S) uS sigmaS :=
      finitePlaceKummerRootQuotient_eq_local
        K n hnK hmu v a b w
    _ = Units.map (algebraMap C S).toMonoidHom localValue.1 :=
      (finitePlaceKummerLocalHilbert_units
        K n hnK hmu v a b).symm
    _ = (nthRootsSubgroupMap C S (n : ℕ) localValue).1 := rfl

/-- The canonical finite-place Kummer root character is the finite-place
Hilbert symbol. -/
theorem finitePlaceKummerRootCharacter_localGlobal
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    finitePlaceKummerRootCharacter K n hnK hmu v a b =
      finitePlaceHilbertSymbol K n hnK hmu v a b := by
  let L := chosenSimpleKummerExtension K n hnK b
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let w := chosenFinitePlaceExtension (L := L) v
  calc
    finitePlaceKummerRootCharacter K n hnK hmu v a b =
        finitePlaceKummerRootCharacterOfExtension
          K n hnK hmu v a b w :=
      (finitePlaceKummerRootCharacterOfExtension_eq
        K n hnK hmu v a b w).symm
    _ = finitePlaceHilbertSymbol K n hnK hmu v a b :=
      finitePlaceKummerRootCharacterOfExtension_localGlobal
        K n hnK hmu v a b w

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.FinitePlaceFiniteSupport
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
# Finite support of finite-place Hilbert symbols

The finite-place Hilbert-symbol family is obtained by applying the Kummer
root character to the finite-place Artin factors of a principal idele.  Its
finite support therefore follows directly from the existing finite-support
theorem for those Artin factors; no second ramification-support construction
is needed here.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory
open Function

variable (K : Type) [Field K] [NumberField K]

set_option maxHeartbeats 12000000 in
/-- For fixed global units `a` and `b`, the finite-place Hilbert symbols are
nontrivial at only finitely many finite places. -/
theorem finitePlaceHilbertSymbol_hasFiniteMulSupport
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a b : Kˣ) :
    HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 K) =>
        finitePlaceHilbertSymbol K n hnK hmu v a b) := by
  let L := chosenSimpleKummerExtension K n hnK b
  let _ : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let _ : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let _ : NumberField L := NumberField.of_module_finite K L
  let chi : Gal(L/K) →* nthRootsSubgroup K (n : ℕ) :=
    (nthRootsSubgroupEquivOfPrimitiveRoots K L n hmu).symm.toMonoidHom.comp
      (chosenSimpleKummerRootCharacter K n hnK hmu b)
  have hArtin :
      HasFiniteMulSupport
        (fun v : HeightOneSpectrum (𝓞 K) =>
          chosenFinitePlaceArtinMonoidHom (K := K) (L := L) v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele K a))) :=
    finitePlaceArtinFactors_hasFiniteMulSupport
      (K := K) (L := L) (IdeleGroup.principalIdele K a)
  have hRoot :
      HasFiniteMulSupport
        (fun v : HeightOneSpectrum (𝓞 K) =>
          chi
            (chosenFinitePlaceArtinMonoidHom (K := K) (L := L) v
              (IdeleGroup.finiteComponent v
                (IdeleGroup.principalIdele K a)))) :=
    Function.HasFiniteMulSupport.fun_comp hArtin chi.map_one
  convert hRoot using 1
  funext v
  have hcomponent :
      (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K a) :
          (v.adicCompletion K)ˣ) =
        Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a := by
    apply Units.ext
    calc
      ((IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K a) :
          (v.adicCompletion K)ˣ) : v.adicCompletion K) =
          ((a : K) : v.adicCompletion K) :=
        IdeleGroup.finiteComponent_principalIdele a v
      _ = algebraMap K (v.adicCompletion K) (a : K) := by
        symm
        have hmap := congrFun
          (IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion
            (R := 𝓞 K) (S := K) (K := K) (v := v)) (a : K)
        simpa using hmap
  rw [hcomponent]
  calc
    finitePlaceHilbertSymbol K n hnK hmu v a b =
        finitePlaceKummerRootCharacter K n hnK hmu v a b :=
      (finitePlaceKummerRootCharacter_localGlobal
        K n hnK hmu v a b).symm
    _ = chi
        (chosenFinitePlaceArtinMonoidHom (K := K) (L := L) v
          (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a)) := by
      change finitePlaceKummerRootCharacter K n hnK hmu v a b =
        finitePlaceKummerRootCharacterOfExtension K n hnK hmu v a b
          (chosenFinitePlaceExtension (L := L) v)
      exact
        (finitePlaceKummerRootCharacterOfExtension_eq K n hnK hmu v a b
          (chosenFinitePlaceExtension (L := L) v)).symm

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.All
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
# Global-place Hilbert symbols

Public aggregate for the finite-place Kummer character comparison, finite
support of the Hilbert factors, and the infinite-place comparison.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.HilbertProductFormula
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
# The global Hilbert product formula

The finite- and infinite-place Hilbert factors constructed in the preceding
files all take values in the same group of `n`-th roots of unity in the base
field.  Their product is the image, under the global Kummer root character,
of the product of the corresponding local Artin factors.  Global reciprocity
on a principal idele therefore makes this product equal to one.
-/

open scoped BigOperators Classical IsMulCommutative NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory

variable (K : Type) [Field K] [NumberField K]

private theorem map_product_mul_finprod
    {I J M N : Type} [Fintype I] [CommMonoid M] [CommMonoid N]
    (chi : M →* N) (f : I → M) (g : J → M)
    (hg : Function.HasFiniteMulSupport g) :
    (∏ i, chi (f i)) * ∏ᶠ j, chi (g j) =
      chi ((∏ i, f i) * ∏ᶠ j, g j) := by
  rw [chi.map_mul, map_prod, MonoidHom.map_finprod chi hg]

/-- The product of the Hilbert symbols of two global units over all places.
The finite-place part is a genuine finite-support product. -/
noncomputable def globalHilbertProduct
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a b : Kˣ) :
    nthRootsSubgroup K (n : ℕ) :=
  (∏ v : InfinitePlace K,
      infinitePlaceHilbertSymbol K n v a b) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      finitePlaceHilbertSymbol K n hnK hmu v a b

set_option maxHeartbeats 12000000 in
/-- The global Hilbert product of a principal pair is trivial.  The proof
maps the chosen local Artin product through the global Kummer root character
and then uses the finite- and infinite-place comparison theorems. -/
theorem globalHilbertProduct_principal
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a b : Kˣ) :
    globalHilbertProduct K n hnK hmu a b = 1 := by
  let L := chosenSimpleKummerExtension K n hnK b
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let : NumberField L := NumberField.of_module_finite K L
  let chi : Gal(L/K) →* nthRootsSubgroup K (n : ℕ) :=
    (nthRootsSubgroupEquivOfPrimitiveRoots K L n hmu).symm.toMonoidHom.comp
      (chosenSimpleKummerRootCharacter K n hnK hmu b)
  have hArtin :=
    chosenLocalArtin_product_principalIdele
      (K := K) (L := L) a
  have hFiniteSupport := finitePlaceArtinFactors_hasFiniteMulSupport
    (K := K) (L := L) (IdeleGroup.principalIdele K a)
  have hMapped :
      (∏ v : InfinitePlace K,
          chi
            (chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v
              (IdeleGroup.infiniteComponent v
                (IdeleGroup.principalIdele K a)))) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          chi
            (chosenFinitePlaceArtinMonoidHom (K := K) (L := L) v
              (IdeleGroup.finiteComponent v
                (IdeleGroup.principalIdele K a))) = 1 := by
    calc
      _ = chi
          ((∏ v : InfinitePlace K,
            chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v
              (IdeleGroup.infiniteComponent v
                (IdeleGroup.principalIdele K a))) *
          ∏ᶠ v : HeightOneSpectrum (𝓞 K),
            chosenFinitePlaceArtinMonoidHom (K := K) (L := L) v
              (IdeleGroup.finiteComponent v
                (IdeleGroup.principalIdele K a))) :=
        map_product_mul_finprod chi _ _ hFiniteSupport
      _ = chi 1 := congrArg chi hArtin
      _ = 1 := chi.map_one
  have hInfinite :
      (∏ v : InfinitePlace K,
        chi
          (chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v
            (IdeleGroup.infiniteComponent v
              (IdeleGroup.principalIdele K a)))) =
        ∏ v : InfinitePlace K,
          infinitePlaceHilbertSymbol K n v a b := by
    apply Finset.prod_congr rfl
    intro v _
    have hcomponent :
        (IdeleGroup.infiniteComponent v (IdeleGroup.principalIdele K a) :
            v.Completionˣ) =
          Units.map (algebraMap K v.Completion).toMonoidHom a := by
      apply Units.ext
      calc
        ((IdeleGroup.infiniteComponent v (IdeleGroup.principalIdele K a) :
            v.Completionˣ) : v.Completion) =
            ((a : K) : v.Completion) :=
          IdeleGroup.infiniteComponent_principalIdele a v
        _ = algebraMap K v.Completion (a : K) :=
          (NumberField.InfinitePlace.Completion.algebraMap_apply
            v (a : K)).symm
    rw [hcomponent]
    calc
      chi
          (chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v
            (Units.map (algebraMap K v.Completion).toMonoidHom a)) =
          infinitePlaceKummerRootCharacter K n hnK hmu v a b := by
        rfl
      _ = infinitePlaceHilbertSymbol K n v a b :=
        infinitePlaceKummerRootCharacter_localGlobal
          K n hnK hmu v a b
  have hFinite :
      (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        chi
          (chosenFinitePlaceArtinMonoidHom (K := K) (L := L) v
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele K a)))) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          finitePlaceHilbertSymbol K n hnK hmu v a b := by
    apply finprod_congr
    intro v
    have hcomponent :
        (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K a) :
            (v.adicCompletion K)ˣ) =
          Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a := by
      apply Units.ext
      calc
        ((IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K a) :
            (v.adicCompletion K)ˣ) : v.adicCompletion K) =
            ((a : K) : v.adicCompletion K) :=
          IdeleGroup.finiteComponent_principalIdele a v
        _ = algebraMap K (v.adicCompletion K) (a : K) := by
          symm
          have hmap := congrFun
            (IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion
              (𝓞 K) K (S := K) v) (a : K)
          simpa using hmap
    rw [hcomponent]
    calc
      chi
          (chosenFinitePlaceArtinMonoidHom (K := K) (L := L) v
            (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a)) =
          finitePlaceKummerRootCharacter K n hnK hmu v a b := by
        change finitePlaceKummerRootCharacterOfExtension K n hnK hmu v a b
          (chosenFinitePlaceExtension (L := L) v) =
            finitePlaceKummerRootCharacter K n hnK hmu v a b
        exact finitePlaceKummerRootCharacterOfExtension_eq K n hnK hmu v a b
          (chosenFinitePlaceExtension (L := L) v)
      _ = finitePlaceHilbertSymbol K n hnK hmu v a b :=
        finitePlaceKummerRootCharacter_localGlobal
          K n hnK hmu v a b
  unfold globalHilbertProduct
  rw [← hInfinite, ← hFinite]
  exact hMapped

/-- The Hilbert symbols of two global units have product one over all finite
and infinite places. -/
theorem hilbertSymbol_allPlaces_product_eq_one
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a b : Kˣ) :
    (∏ v : InfinitePlace K,
        infinitePlaceHilbertSymbol K n v a b) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        finitePlaceHilbertSymbol K n hnK hmu v a b = 1 := by
  exact globalHilbertProduct_principal K n hnK hmu a b

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.MathlibHilbertProductFormula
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
# Mathlib-facing Hilbert product formula

The established product formula is transported from the internal subgroup of
roots of unity to Mathlib's `rootsOfUnity`.
-/

noncomputable section

namespace ClassFieldTheory

open scoped BigOperators Classical NumberField
open NumberField IsDedekindDomain

/-- The finite-place Hilbert factor, transported from the internal
unit-root subgroup to Mathlib's `rootsOfUnity`. -/
noncomputable def globalFinitePlaceHilbertSymbol
    (F : Type) [Field F] [NumberField F]
    (n : ℕ+) (hnF : ((n : ℕ) : F) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (v : HeightOneSpectrum (𝓞 F)) (a b : Fˣ) :
    rootsOfUnity (n : ℕ) F :=
  (KummerTheory.nthRootsSubgroupEquivRootsOfUnity F (n : ℕ))
    (GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol
      F n hnF hmu v a b)

/-- **Hilbert product formula.**  The product of the local symbols of two
global units over every finite and infinite place is one. -/
theorem hilbertProductFormula
    (F : Type) [Field F] [NumberField F]
    (n : ℕ+) (hnF : ((n : ℕ) : F) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (a b : Fˣ) :
    (∏ v : InfinitePlace F,
        globalInfinitePlaceHilbertSymbol F n v a b) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 F),
        globalFinitePlaceHilbertSymbol F n hnF hmu v a b = 1 := by
  let e := KummerTheory.nthRootsSubgroupEquivRootsOfUnity F (n : ℕ)
  have hfinite :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol_hasFiniteMulSupport
      F n hnF hmu a b
  change
    (∏ v : InfinitePlace F,
        e (GlobalClassFieldTheory.Reciprocity.infinitePlaceHilbertSymbol
          F n v a b)) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 F),
        e (GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol
          F n hnF hmu v a b) = 1
  calc
    _ = e
        ((∏ v : InfinitePlace F,
            GlobalClassFieldTheory.Reciprocity.infinitePlaceHilbertSymbol
              F n v a b) *
          ∏ᶠ v : HeightOneSpectrum (𝓞 F),
            GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol
              F n hnF hmu v a b) := by
      rw [map_mul, map_prod, map_finprod e hfinite]
    _ = e 1 := congrArg e
      (GlobalClassFieldTheory.Reciprocity.hilbertSymbol_allPlaces_product_eq_one
        F n hnF hmu a b)
    _ = 1 := map_one e

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceAdicHilbertComparison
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
# Comparison of finite-place Hilbert factors

The finite-place factor of the transported adic pairing agrees with the
established finite-place Hilbert symbol.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- The established finite-place symbol becomes the local Mathlib-facing
Hilbert symbol after mapping to the absolute-value completion. -/
private theorem globalFinitePlaceHilbertSymbol_map_eq_local
    (F : Type) [Field F] [NumberField F]
    (n : ℕ+) (hnF : ((n : ℕ) : F) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (v : HeightOneSpectrum (𝓞 F)) (a b : Fˣ) :
    let C := (HeightOneSpectrum.adicAbv F v).Completion
    letI : ValuativeRel C :=
      GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
    let eFC : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) C :=
      letI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
      rootsOfUnityEquivOfPrimitiveRoots (algebraMap F C).injective hmu
    eFC (globalFinitePlaceHilbertSymbol F n hnF hmu v a b) =
      localHilbertSymbol C n
        (GlobalClassFieldTheory.Reciprocity.finitePlaceHilbert_natCast_ne_zero
          F n hnF v)
        (GlobalClassFieldTheory.Reciprocity.finitePlaceHilbert_primitiveRoots_nonempty
          F n hmu v)
        (GlobalClassFieldTheory.Reciprocity.finitePlaceHilbert_completionUnit F v a)
        (GlobalClassFieldTheory.Reciprocity.finitePlaceHilbert_completionUnit F v b) := by
  let C := (HeightOneSpectrum.adicAbv F v).Completion
  let : ValuativeRel C :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let eFC : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) C :=
    rootsOfUnityEquivOfPrimitiveRoots (algebraMap F C).injective hmu
  change eFC
    (KummerTheory.nthRootsSubgroupEquivRootsOfUnity F (n : ℕ)
      (GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol
        F n hnF hmu v a b)) =
    KummerTheory.nthRootsSubgroupEquivRootsOfUnity C (n : ℕ)
      (GlobalClassFieldTheory.Reciprocity.finitePlaceLocalHilbertSymbol
        F n hnF hmu v a b)
  apply Subtype.ext
  have h := congrArg Subtype.val
    (GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol_map_eq_localHilbertSymbol
      F n hnF hmu v a b)
  change Units.map (algebraMap F C).toMonoidHom
      (GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol
        F n hnF hmu v a b) =
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalHilbertSymbol
      F n hnF hmu v a b
  exact h

/-- Mapping roots of unity from the number field to the adic completion
agrees with mapping first to the absolute-value completion. -/
private theorem rootsOfUnity_finiteCompletion_comp
    (F : Type) [Field F] [NumberField F]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (v : HeightOneSpectrum (𝓞 F))
    (hmuC : (primitiveRoots (n : ℕ)
      (HeightOneSpectrum.adicAbv F v).Completion).Nonempty)
    (z : rootsOfUnity (n : ℕ) F) :
    let C := (HeightOneSpectrum.adicAbv F v).Completion
    let D := v.adicCompletion F
    letI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    let eFC : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) C :=
      rootsOfUnityEquivOfPrimitiveRoots (algebraMap F C).injective hmu
    let eFD : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) D :=
      rootsOfUnityEquivOfPrimitiveRoots (algebraMap F D).injective hmu
    let eCD : rootsOfUnity (n : ℕ) C ≃* rootsOfUnity (n : ℕ) D :=
      rootsOfUnityEquivOfRingEquiv
        (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv n hmuC
    eFD z = eCD (eFC z) := by
  let C := (HeightOneSpectrum.adicAbv F v).Completion
  let D := v.adicCompletion F
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let eFC : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) C :=
    rootsOfUnityEquivOfPrimitiveRoots (algebraMap F C).injective hmu
  let eFD : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) D :=
    rootsOfUnityEquivOfPrimitiveRoots (algebraMap F D).injective hmu
  let eCD : rootsOfUnity (n : ℕ) C ≃* rootsOfUnity (n : ℕ) D :=
    rootsOfUnityEquivOfRingEquiv
      (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv n hmuC
  apply Subtype.ext
  apply Units.ext
  change algebraMap F D ((z : Fˣ) : F) =
    (relativeFinitePlaceCompletionAlgEquiv v)
      (algebraMap F C ((z : Fˣ) : F))
  exact (relativeFinitePlaceCompletionAlgEquiv v).commutes ((z : Fˣ) : F) |>.symm

/-- The finite factor of the adic local Hilbert family is the established
global finite-place Hilbert symbol. -/
theorem finitePlaceAdicHilbertPairingFamily_finiteFactor
    (F : Type) [Field F] [NumberField F]
    (n : ℕ+) (hnF : ((n : ℕ) : F) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (v : HeightOneSpectrum (𝓞 F)) (a b : Fˣ) :
    GlobalHilbertPairingFamily.finiteFactor F
      (finitePlaceAdicHilbertPairingFamily F n hmu) hmu v a b =
        globalFinitePlaceHilbertSymbol F n hnF hmu v a b := by
  let C := (HeightOneSpectrum.adicAbv F v).Completion
  let D := v.adicCompletion F
  let e : C ≃+* D := (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv
  let : ValuativeRel C :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField C :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let hnC : ((n : ℕ) : C) ≠ 0 :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceHilbert_natCast_ne_zero F n hnF v
  let hmuC : (primitiveRoots (n : ℕ) C).Nonempty :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceHilbert_primitiveRoots_nonempty
      F n hmu v
  let eFC : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) C :=
    rootsOfUnityEquivOfPrimitiveRoots (algebraMap F C).injective hmu
  let eFD : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) D :=
    rootsOfUnityEquivOfPrimitiveRoots (algebraMap F D).injective hmu
  let eCD : rootsOfUnity (n : ℕ) C ≃* rootsOfUnity (n : ℕ) D :=
    rootsOfUnityEquivOfRingEquiv e n hmuC
  let aC : Cˣ :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceHilbert_completionUnit F v a
  let bC : Cˣ :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceHilbert_completionUnit F v b
  let aD : Dˣ := Units.map (algebraMap F D).toMonoidHom a
  let bD : Dˣ := Units.map (algebraMap F D).toMonoidHom b
  have hunit (x : Fˣ) :
      (Units.mapEquiv e.toMulEquiv).symm
        (Units.map (algebraMap F D).toMonoidHom x) =
      GlobalClassFieldTheory.Reciprocity.finitePlaceHilbert_completionUnit F v x := by
    apply Units.ext
    apply e.injective
    change e (e.symm (algebraMap F D (x : F))) =
      e (algebraMap F C (x : F))
    rw [e.apply_symm_apply]
    exact (relativeFinitePlaceCompletionAlgEquiv v).commutes (x : F) |>.symm
  have hfactorD :
      eFD (GlobalHilbertPairingFamily.finiteFactor F
        (finitePlaceAdicHilbertPairingFamily F n hmu) hmu v a b) =
        eCD (localHilbertSymbol C n hnC hmuC aC bC) := by
    change eFD (eFD.symm
      ((hilbertPairingOfRingEquiv e n hmuC
        (localHilbertPairing C n hnC hmuC))
        (powerClass D n aD) (powerClass D n bD))) = _
    rw [eFD.apply_symm_apply, hilbertPairingOfRingEquiv_apply,
      powerClassGroupEquivOfRingEquiv_symm_powerClass,
      powerClassGroupEquivOfRingEquiv_symm_powerClass,
      hunit a, hunit b, localHilbertPairing_powerClass]
  have hglobal :
      eFC (globalFinitePlaceHilbertSymbol F n hnF hmu v a b) =
        localHilbertSymbol C n hnC hmuC aC bC :=
    globalFinitePlaceHilbertSymbol_map_eq_local F n hnF hmu v a b
  apply eFD.injective
  calc
    eFD (GlobalHilbertPairingFamily.finiteFactor F
        (finitePlaceAdicHilbertPairingFamily F n hmu) hmu v a b) =
        eCD (localHilbertSymbol C n hnC hmuC aC bC) := hfactorD
    _ = eCD (eFC (globalFinitePlaceHilbertSymbol F n hnF hmu v a b)) := by
          rw [hglobal]
    _ = eFD (globalFinitePlaceHilbertSymbol F n hnF hmu v a b) :=
      (rootsOfUnity_finiteCompletion_comp F n hmu v hmuC _).symm

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceAdicHilbertProductFormula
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
# A coherent Hilbert pairing family in a small number field

The finite-place family already constructed from the local norm-residue
pairing satisfies the local laws. Its finite factors agree with the factors
of the global Hilbert product formula.
-/

open scoped BigOperators NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- The adic local pairings form a coherent global family, with their actual
finite-place factors satisfying the Hilbert product formula. -/
theorem finitePlaceAdicHilbertPairingFamily_productFormula
    (F : Type) [Field F] [NumberField F]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty) :
    let B := finitePlaceAdicHilbertPairingFamily F n hmu
    GlobalHilbertPairingFamily.IsLocallyHilbert F B ∧
      GlobalHilbertPairingFamily.HasFiniteSupport F B hmu ∧
      ∀ a b : Fˣ,
        (∏ v : InfinitePlace F,
            globalInfinitePlaceHilbertSymbol F n v a b) *
          ∏ᶠ v : HeightOneSpectrum (𝓞 F),
            GlobalHilbertPairingFamily.finiteFactor F B hmu v a b = 1 := by
  let B := finitePlaceAdicHilbertPairingFamily F n hmu
  have hnF : ((n : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  refine ⟨finitePlaceAdicHilbertPairingFamily_isLocallyHilbert F n hmu, ?_, ?_⟩
  · intro a b
    have hsource :=
      GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol_hasFiniteMulSupport
        F n hnF hmu a b
    have htarget : Function.HasFiniteMulSupport
        (fun v : HeightOneSpectrum (𝓞 F) =>
          globalFinitePlaceHilbertSymbol F n hnF hmu v a b) :=
      hsource.fun_comp
        (KummerTheory.nthRootsSubgroupEquivRootsOfUnity F (n : ℕ)).map_one
    convert htarget using 1
    funext v
    exact finitePlaceAdicHilbertPairingFamily_finiteFactor F n hnF hmu v a b
  · intro a b
    calc
      _ = (∏ v : InfinitePlace F,
              globalInfinitePlaceHilbertSymbol F n v a b) *
            ∏ᶠ v : HeightOneSpectrum (𝓞 F),
              globalFinitePlaceHilbertSymbol F n hnF hmu v a b := by
          congr 1
          apply finprod_congr
          intro v
          exact finitePlaceAdicHilbertPairingFamily_finiteFactor
            F n hnF hmu v a b
      _ = 1 := hilbertProductFormula F n hnF hmu a b

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ArithmeticHilbertClassFieldReciprocity
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Arithmetic reciprocity for the actual Hilbert class fields

The canonical ideal-theoretic Artin map uses arithmetic Frobenius.
Accordingly, these equivalences use arithmetic global reciprocity
before identifying the intrinsic Hilbert norm quotient with the narrow
or ordinary ideal class group.  The class groups in the current API
carry no native topological structure, so the mathematically correct
public bundle here is `MulEquiv`; the preceding Galois/norm-quotient
factor remains a `ContinuousMulEquiv`.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField
open Reciprocity

variable {K : Type} [Field K] [NumberField K]

/-- Fix the commutative idèle-class instance path shared by the norm quotient
and its transported literal quotient throughout this module. -/
local instance
    arithmeticHilbertClassFieldIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- Arithmetic reciprocity followed by transport between equal norm
quotients sends a norm-residue symbol to its represented quotient class. -/
private theorem
    arithmeticReciprocity_quotientTransport_globalNormResidue
    {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (H : Subgroup (IdeleClassGroup F))
    (h : (_root_.ideleClassNorm F E).range = H)
    (c : IdeleClassGroup F) :
    QuotientGroup.quotientMulEquivOfEq h
        (arithmeticGlobalReciprocityContinuousMulEquiv F E
          (arithmeticGlobalNormResidueMonoidHom F E c)) =
      QuotientGroup.mk' H c := by
  let e := arithmeticGlobalReciprocityContinuousMulEquiv F E
  let q :=
    QuotientGroup.mk'
      (_root_.ideleClassNorm F E).range c
  have hsymm :
      e.symm q = arithmeticGlobalNormResidueMonoidHom F E c :=
    arithmeticGlobalReciprocityContinuousMulEquiv_symm_mk F E c
  have he :
      e (arithmeticGlobalNormResidueMonoidHom F E c) = q := by
    calc
      e (arithmeticGlobalNormResidueMonoidHom F E c) =
          e (e.symm q) :=
        congrArg (fun σ => e σ) hsymm.symm
      _ = q := e.apply_symm_apply q
  calc
    QuotientGroup.quotientMulEquivOfEq h
        (arithmeticGlobalReciprocityContinuousMulEquiv F E
          (arithmeticGlobalNormResidueMonoidHom F E c)) =
        QuotientGroup.quotientMulEquivOfEq h q :=
      congrArg
        (fun x => QuotientGroup.quotientMulEquivOfEq h x) he
    _ = QuotientGroup.mk' H c :=
      QuotientGroup.quotientMulEquivOfEq_mk h c

/-- Postcomposing transported arithmetic reciprocity with any quotient
equivalence preserves the represented quotient class formula. -/
 theorem
    arithmeticReciprocity_quotientTransport_trans_globalNormResidue
    {F E A : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    [Group A]
    (H : Subgroup (IdeleClassGroup F))
    (h : (_root_.ideleClassNorm F E).range = H)
    (f : (IdeleClassGroup F ⧸ H) ≃* A)
    (c : IdeleClassGroup F) :
    ((arithmeticGlobalReciprocityContinuousMulEquiv F E).toMulEquiv.trans
        ((QuotientGroup.quotientMulEquivOfEq h).trans f))
        (arithmeticGlobalNormResidueMonoidHom F E c) =
      f (QuotientGroup.mk' H c) := by
  calc
    ((arithmeticGlobalReciprocityContinuousMulEquiv F E).toMulEquiv.trans
        ((QuotientGroup.quotientMulEquivOfEq h).trans f))
        (arithmeticGlobalNormResidueMonoidHom F E c) =
      f
        (QuotientGroup.quotientMulEquivOfEq h
          (arithmeticGlobalReciprocityContinuousMulEquiv F E
            (arithmeticGlobalNormResidueMonoidHom F E c))) := rfl
    _ = f (QuotientGroup.mk' H c) :=
      congrArg f
        (arithmeticReciprocity_quotientTransport_globalNormResidue
          H h c)

 noncomputable def arithmeticBigHilbertClassFieldReciprocityData
    (K : Type) [Field K] [NumberField K] :
    { e : Gal((bigHilbertClassField K) / K) ≃*
        RayClass.NarrowClassGroup K //
      ∀ c : IdeleClassGroup K,
        e (arithmeticGlobalNormResidueMonoidHom
            K (bigHilbertClassField K) c) =
          bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := K)
            (QuotientGroup.mk'
              (bigHilbertClassFieldNormSubgroup (K := K)) c) } :=
  ⟨(arithmeticGlobalReciprocityContinuousMulEquiv
      K (bigHilbertClassField K)).toMulEquiv.trans
      ((QuotientGroup.quotientMulEquivOfEq
        (bigHilbertClassField_ideleClassNorm_range_over_original
          (K := K))).trans
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K))),
    arithmeticReciprocity_quotientTransport_trans_globalNormResidue
      (bigHilbertClassFieldNormSubgroup (K := K))
      (bigHilbertClassField_ideleClassNorm_range_over_original
        (K := K))
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K))⟩

 noncomputable def arithmeticSmallHilbertClassFieldReciprocityData
    (K : Type) [Field K] [NumberField K] :
    { e : Gal((smallHilbertClassField K) / K) ≃*
        ClassGroup (𝓞 K) //
      ∀ c : IdeleClassGroup K,
        e (arithmeticGlobalNormResidueMonoidHom
            K (smallHilbertClassField K) c) =
          smallHilbertClassFieldQuotientEquivClassGroup
            (K := K)
            (QuotientGroup.mk'
              (smallHilbertClassFieldNormSubgroup (K := K)) c) } :=
  ⟨(arithmeticGlobalReciprocityContinuousMulEquiv
      K (smallHilbertClassField K)).toMulEquiv.trans
      ((QuotientGroup.quotientMulEquivOfEq
        (smallHilbertClassField_ideleClassNorm_range_over_original
          (K := K))).trans
        (smallHilbertClassFieldQuotientEquivClassGroup
          (K := K))),
    arithmeticReciprocity_quotientTransport_trans_globalNormResidue
      (smallHilbertClassFieldNormSubgroup (K := K))
      (smallHilbertClassField_ideleClassNorm_range_over_original
        (K := K))
      (smallHilbertClassFieldQuotientEquivClassGroup
        (K := K))⟩

/-- Arithmetic global reciprocity for the selected big Hilbert class
field over the original number field. -/
noncomputable def
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal :
    Gal((bigHilbertClassField K) / K) ≃*
      RayClass.NarrowClassGroup K :=
  (arithmeticBigHilbertClassFieldReciprocityData K).1

/-- The arithmetic global norm-residue symbol maps to its genuine
narrow ideal class. -/
@[simp]
theorem
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal_globalNormResidue
    (c : IdeleClassGroup K) :
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal
        (K := K)
        (arithmeticGlobalNormResidueMonoidHom
          K (bigHilbertClassField K) c) =
      bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K)) c) := by
  exact (arithmeticBigHilbertClassFieldReciprocityData K).2 c

/-- On an actual idèle, arithmetic big-Hilbert reciprocity is its
narrow ideal class. -/
@[simp]
theorem
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal_idele
    (a : IdeleGroup K) :
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal
        (K := K)
        (arithmeticGlobalNormResidueMonoidHom
          K (bigHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      QuotientGroup.mk'
        (RayClass.narrowDenominator (K := K)) a := by
  rw [
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal_globalNormResidue,
    bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk]

/-- Arithmetic global reciprocity for the selected small Hilbert class
field over the original number field. -/
noncomputable def
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal :
    Gal((smallHilbertClassField K) / K) ≃*
      ClassGroup (𝓞 K) :=
  (arithmeticSmallHilbertClassFieldReciprocityData K).1

/-- The arithmetic global norm-residue symbol maps to its genuine
ordinary ideal class. -/
@[simp]
theorem
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal_globalNormResidue
    (c : IdeleClassGroup K) :
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal
        (K := K)
        (arithmeticGlobalNormResidueMonoidHom
          K (smallHilbertClassField K) c) =
      smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)
        (QuotientGroup.mk'
          (smallHilbertClassFieldNormSubgroup (K := K)) c) := by
  exact (arithmeticSmallHilbertClassFieldReciprocityData K).2 c

/-- On an actual idèle, arithmetic small-Hilbert reciprocity is its
ordinary ideal class. -/
@[simp]
theorem
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal_idele
    (a : IdeleGroup K) :
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal
        (K := K)
        (arithmeticGlobalNormResidueMonoidHom
          K (smallHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      IdeleGroup.idealClass a := by
  rw [
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal_globalNormResidue,
    smallHilbertClassFieldQuotientEquivClassGroup_mk]

end GlobalClassFields
end GlobalClassFieldTheory

end

end
