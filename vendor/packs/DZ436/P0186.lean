-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0144
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import DZ436.P0181
public import DZ436.P0168
public import DZ436.P0177
public import DZ436.P0151
public import DZ436.P0146
public import DZ436.P0157
public import DZ436.P0173
public import DZ436.P0150
public import DZ436.P0162
public import Mathlib.Data.Rat.Cast.Defs

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.EverywhereUnramifiedTower
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Everywhere-unramified towers of number fields

This file combines finite-prime and infinite-place unramifiedness and
records its tower and intermediate-field properties.
-/

open scoped NumberField

universe u v w

/-- A number-field extension is everywhere unramified when it is
unramified at every finite prime and at every infinite place. -/
structure IsEverywhereUnramified
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] : Prop where
  /-- The extension is unramified at every finite prime. -/
  finitePlaces : IsUnramifiedAtFinitePlaces K L
  /-- The extension is unramified at every infinite place. -/
  infinitePlaces : IsUnramifiedAtInfinitePlaces K L

namespace IsEverywhereUnramified

/-- The identity extension is everywhere unramified. -/
theorem refl
    (K : Type u) [Field K] [NumberField K] :
    IsEverywhereUnramified K K where
  finitePlaces :=
    IsUnramifiedAtFinitePlaces.refl K
  infinitePlaces :=
    inferInstance

variable
    {k : Type u} {K : Type v} {F : Type w}
    [Field k] [NumberField k]
    [Field K] [NumberField K]
    [Field F] [NumberField F]
    [Algebra k K] [Algebra k F] [Algebra K F]
    [IsScalarTower k K F]

/-- Everywhere-unramified extensions are transitive in towers. -/
theorem trans
    (hkK : IsEverywhereUnramified k K)
    (hKF : IsEverywhereUnramified K F) :
    IsEverywhereUnramified k F where
  finitePlaces :=
    IsUnramifiedAtFinitePlaces.trans
      hkK.finitePlaces hKF.finitePlaces
  infinitePlaces := by
    let : IsUnramifiedAtInfinitePlaces k K :=
      hkK.infinitePlaces
    let : IsUnramifiedAtInfinitePlaces K F :=
      hKF.infinitePlaces
    exact
      IsUnramifiedAtInfinitePlaces.trans k K F

/-- If the top of a number-field tower is everywhere unramified over
the bottom, then it is everywhere unramified over the intermediate
field. -/
theorem top
    (hkF : IsEverywhereUnramified k F) :
    IsEverywhereUnramified K F where
  finitePlaces :=
    IsUnramifiedAtFinitePlaces.top hkF.finitePlaces
  infinitePlaces := by
    let : IsUnramifiedAtInfinitePlaces k F :=
      hkF.infinitePlaces
    exact
      IsUnramifiedAtInfinitePlaces.top k K F

/-- If the top of a number-field tower is everywhere unramified over
the bottom, then the intermediate field is everywhere unramified over
the bottom. -/
theorem bot
    (hkF : IsEverywhereUnramified k F) :
    IsEverywhereUnramified k K where
  finitePlaces :=
    IsUnramifiedAtFinitePlaces.bot hkF.finitePlaces
  infinitePlaces := by
    let : IsUnramifiedAtInfinitePlaces k F :=
      hkF.infinitePlaces
    exact
      IsUnramifiedAtInfinitePlaces.bot k K F

end IsEverywhereUnramified

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldUnramifiedMaximality
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Unramifiedness and maximality of Hilbert class fields

The selected big and small Hilbert class fields have the prescribed
idele-class norm ranges.  Exact local--global narrow finite conductor
compatibility therefore turns the vanishing of their intrinsic finite conductors into actual
unramifiedness at every finite prime.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- Any actual finite abelian realization of the intrinsic big-Hilbert
norm subgroup is unramified at every finite prime. -/
theorem isUnramifiedAtFinitePlaces_of_normRange_eq_bigHilbertNormSubgroup
    (hnorm :
      (_root_.ideleClassNorm K L).range =
        bigHilbertClassFieldNormSubgroup (K := K)) :
    IsUnramifiedAtFinitePlaces K L := by
  apply
    (ideleClassNorm_narrowFiniteConductor_eq_zero_iff_all_finitePlaces_unramified
      (K := K) (L := L)).1
  show
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).narrowFiniteConductor = 0
  have hsub :
      ideleClassNormConductorialSubgroup (K := K) (L := L) =
        bigHilbertClassFieldConductorialSubgroup (K := K) :=
    Subtype.ext hnorm
  rw [hsub]
  exact bigHilbertClassField_narrowFiniteConductor (K := K)

/-- Any actual finite abelian realization of the intrinsic
small-Hilbert norm subgroup is unramified at every finite prime. -/
theorem isUnramifiedAtFinitePlaces_of_normRange_eq_smallHilbertNormSubgroup
    (hnorm :
      (_root_.ideleClassNorm K L).range =
        smallHilbertClassFieldNormSubgroup (K := K)) :
    IsUnramifiedAtFinitePlaces K L := by
  apply
    (ideleClassNorm_narrowFiniteConductor_eq_zero_iff_all_finitePlaces_unramified
      (K := K) (L := L)).1
  show
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).narrowFiniteConductor = 0
  have hsub :
      ideleClassNormConductorialSubgroup (K := K) (L := L) =
        smallHilbertClassFieldConductorialSubgroup (K := K) :=
    Subtype.ext hnorm
  rw [hsub]
  exact smallHilbertClassField_narrowFiniteConductor (K := K)

/-- Any actual finite abelian realization of the intrinsic
small-Hilbert norm subgroup splits every infinite place completely. -/
theorem isUnramifiedAtInfinitePlaces_of_normRange_eq_smallHilbertNormSubgroup
    (hnorm :
      (_root_.ideleClassNorm K L).range =
        smallHilbertClassFieldNormSubgroup (K := K)) :
    IsUnramifiedAtInfinitePlaces K L := by
  apply
    (infiniteTensorNormSubgroups_eq_top_iff_isUnramifiedAtInfinitePlaces
      (K := K) (L := L)).1
  intro v
  apply top_unique
  intro x _hx
  apply
    (Reciprocity.infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff
        (K := K) (L := L) v x).1
  have hxSmall :
      IdeleGroup.infinitePlaceIdeleClass v x ∈
        smallHilbertClassFieldNormSubgroup (K := K) := by
    refine
      ⟨IdeleGroup.infinitePlaceIdele v x, ?_, rfl⟩
    apply Subgroup.mem_sup_left
    refine
      (FiniteIdeleGroup.mem_integralSubgroup_iff
        (IdeleGroup.infinitePlaceIdele v x).2).2 ?_
    intro w
    exact
      (IdeleGroup.infinitePlaceIdele_finiteComponent v w x).symm ▸
        (w.adicCompletionIntegers K).units.one_mem
  rw [hnorm]
  exact hxSmall

/-- Any actual finite abelian realization of the intrinsic
small-Hilbert norm subgroup is everywhere unramified. -/
theorem isEverywhereUnramified_of_normRange_eq_smallHilbertNormSubgroup
    (hnorm :
      (_root_.ideleClassNorm K L).range =
        smallHilbertClassFieldNormSubgroup (K := K)) :
    IsEverywhereUnramified K L where
  finitePlaces :=
    isUnramifiedAtFinitePlaces_of_normRange_eq_smallHilbertNormSubgroup
      hnorm
  infinitePlaces :=
    isUnramifiedAtInfinitePlaces_of_normRange_eq_smallHilbertNormSubgroup
      hnorm

omit [FiniteDimensional K L] [IsAbelianGalois K L] in
private theorem ramifiedBaseFinitePlaces_eq_empty_of_isUnramifiedAtFinitePlaces
    (hunramified : IsUnramifiedAtFinitePlaces K L) :
    _root_.ramifiedBaseFinitePlaces (K := K) (L := L) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨P, _hP, hP⟩ :=
    (_root_.mem_ramifiedBaseFinitePlaces_iff
      (K := K) (L := L) v).1 hv
  exact hP (hunramified P)

variable (K : Type) [Field K] [NumberField K]

/-- The selected big Hilbert class field is unramified at every finite
prime of the original number field. -/
theorem bigHilbertClassField_isUnramifiedAtFinitePlaces :
    IsUnramifiedAtFinitePlaces K (bigHilbertClassField K) := by
  apply
    isUnramifiedAtFinitePlaces_of_normRange_eq_bigHilbertNormSubgroup
      (K := K) (L := bigHilbertClassField K)
  exact bigHilbertClassField_ideleClassNorm_range_over_original

/-- The selected small Hilbert class field is unramified at every
finite prime of the original number field. -/
theorem smallHilbertClassField_isUnramifiedAtFinitePlaces :
    IsUnramifiedAtFinitePlaces K (smallHilbertClassField K) := by
  apply
    isUnramifiedAtFinitePlaces_of_normRange_eq_smallHilbertNormSubgroup
      (K := K) (L := smallHilbertClassField K)
  exact smallHilbertClassField_ideleClassNorm_range_over_original

/-- Every infinite place splits completely in the selected small
Hilbert class field.  Indeed, an idele supported at an infinite place
is integral at every finite place, hence belongs to the intrinsic
small-Hilbert norm subgroup; infinite-place local--global compatibility
then identifies its component with an actual local norm. -/
theorem smallHilbertClassField_isUnramifiedAtInfinitePlaces :
    IsUnramifiedAtInfinitePlaces K (smallHilbertClassField K) := by
  apply
    isUnramifiedAtInfinitePlaces_of_normRange_eq_smallHilbertNormSubgroup
      (K := K) (L := smallHilbertClassField K)
  exact smallHilbertClassField_ideleClassNorm_range_over_original

/-- The selected small Hilbert class field is everywhere unramified
over the original number field. -/
theorem smallHilbertClassField_isEverywhereUnramified :
    IsEverywhereUnramified K (smallHilbertClassField K) :=
  isEverywhereUnramified_of_normRange_eq_smallHilbertNormSubgroup
    (smallHilbertClassField_ideleClassNorm_range_over_original
      (K := K))

/-- Equivalently, the actual finite ramification set of the selected
big Hilbert class field is empty. -/
theorem bigHilbertClassField_ramifiedBaseFinitePlaces_eq_empty :
    _root_.ramifiedBaseFinitePlaces
        (K := K) (L := bigHilbertClassField K) = ∅ := by
  exact
    ramifiedBaseFinitePlaces_eq_empty_of_isUnramifiedAtFinitePlaces
      (K := K) (L := bigHilbertClassField K)
      (bigHilbertClassField_isUnramifiedAtFinitePlaces K)

/-- Equivalently, the actual finite ramification set of the selected
small Hilbert class field is empty. -/
theorem smallHilbertClassField_ramifiedBaseFinitePlaces_eq_empty :
    _root_.ramifiedBaseFinitePlaces
        (K := K) (L := smallHilbertClassField K) = ∅ := by
  exact
    ramifiedBaseFinitePlaces_eq_empty_of_isUnramifiedAtFinitePlaces
      (K := K) (L := smallHilbertClassField K)
      (smallHilbertClassField_isUnramifiedAtFinitePlaces K)

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.SmallHilbertTowerConjugation
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Conjugation of the small Hilbert class-field tower

For a finite abelian tower, conjugation by the lower base carries the
relative norm subgroup of the upper extension to the relative norm subgroup
of the conjugate extension.  In the rational absolute idele-class formation,
the subgroup defining the small Hilbert class field is intrinsic under the
corresponding automorphism of its actual fixed field.  Finite abelian
classification therefore identifies every conjugate of the second small
Hilbert class field with the original field.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation KummerTheory
open GlobalClassFields LocalClassFieldTheory Reciprocity

private theorem addSubgroup_map_map_eq_of_comp_eq
    {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    (S : AddSubgroup A) (f : A →+ B) (g : B →+ C) (h : A →+ C)
    (hcomp : g.comp f = h) :
    (S.map f).map g = S.map h := by
  rw [AddSubgroup.map_map, hcomp]

private theorem addSubgroup_map_addEquiv_then_symm
    {A B : Type*} [AddGroup A] [AddGroup B]
    (S : AddSubgroup A) (e : A ≃+ B) :
    (S.map e.toAddMonoidHom).map e.symm.toAddMonoidHom = S := by
  have hcomp :
      e.symm.toAddMonoidHom.comp e.toAddMonoidHom =
        AddMonoidHom.id A := by
    apply AddMonoidHom.ext
    intro a
    exact e.symm_apply_apply a
  calc
    (S.map e.toAddMonoidHom).map e.symm.toAddMonoidHom =
        S.map (AddMonoidHom.id A) :=
      addSubgroup_map_map_eq_of_comp_eq
        S e.toAddMonoidHom e.symm.toAddMonoidHom
          (AddMonoidHom.id A) hcomp
    _ = S := AddSubgroup.map_id S

private theorem addSubgroup_map_le_of_le_map_symm
    {A B : Type*} [AddGroup A] [AddGroup B]
    (H : AddSubgroup A) (N : AddSubgroup B) (e : A ≃+ B)
    (h : H ≤ N.map e.symm.toAddMonoidHom) :
    H.map e.toAddMonoidHom ≤ N := by
  rintro _ ⟨a, ha, rfl⟩
  have haBack :
      e.symm (e a) ∈ N.map e.symm.toAddMonoidHom := by
    simpa only [e.symm_apply_apply] using h ha
  obtain ⟨b, hb, hba⟩ := haBack
  have hb_eq : b = e a := e.symm.injective hba
  rw [hb_eq] at hb
  change e a ∈ N
  exact hb

private theorem addSubgroup_map_eq_of_comp_eq_of_map_eq
    {A B : Type*} [AddGroup A] [AddGroup B]
    (S : AddSubgroup A) (e : A →+ B) (g : A →+ A) (t : B →+ B)
    (hcomp : t.comp e = e.comp g) (hg : S.map g = S) :
    (S.map e).map t = S.map e := by
  calc
    (S.map e).map t = S.map (e.comp g) :=
      addSubgroup_map_map_eq_of_comp_eq S e t (e.comp g) hcomp
    _ = (S.map g).map e :=
      (addSubgroup_map_map_eq_of_comp_eq S g e (e.comp g) rfl).symm
    _ = S.map e := congrArg (fun H => H.map e) hg

private theorem subgroup_toAddSubgroup_map_toAdditive_eq_self
    {G : Type*} [Group G]
    (S : Subgroup G) (f : G →* G) (hf : S.map f = S) :
    S.toAddSubgroup.map (MonoidHom.toAdditive f) =
      S.toAddSubgroup := by
  simpa only [MonoidHom.coe_toAdditive_map] using
    congrArg Subgroup.toAddSubgroup hf

section AbstractConjugation

variable
    {G : IntegralRepGroupType}
    [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- A finite Galois field in an abelian tower is stable under conjugation
by every element of its base subgroup. -/
theorem conjugateFiniteAbelianSubextensionField_eq_self
    {K : ClosedSubgroup G}
    (L : FiniteAbelianSubextension K)
    (s : K.toSubgroup) :
    conjugateClosedSubgroup L.field s.1 = L.field := by
  ext x
  constructor
  · intro hx
    have hx' : s.1 * x * s.1⁻¹ ∈ L.field :=
      (conjugateClosedSubgroup_mem L.field s.1 x).1 hx
    let y : L.field.toSubgroup :=
      ⟨s.1 * x * s.1⁻¹, hx'⟩
    let yK : K.toSubgroup :=
      Subgroup.inclusion L.below y
    have hy :
        s⁻¹ * yK * s ∈
          CyclicCohomology.extensionSubgroup K L.field L.below := by
      simpa only [inv_inv] using
        L.normal.conj_mem yK
          ((mem_extensionSubgroup_iff
            K L.field L.below yK).2 y.2) s⁻¹
    have hyL :
        ((s⁻¹ * yK * s : K.toSubgroup) : G) ∈
          L.field.toSubgroup :=
      (mem_extensionSubgroup_iff K L.field L.below
        (s⁻¹ * yK * s)).1 hy
    change x ∈ L.field.toSubgroup
    simpa [y, yK, mul_assoc] using hyL
  · intro hx
    let xK : K.toSubgroup :=
      ⟨x, L.below hx⟩
    have hxConj :
        s * xK * s⁻¹ ∈
          CyclicCohomology.extensionSubgroup K L.field L.below := by
      exact
        L.normal.conj_mem xK
          ((mem_extensionSubgroup_iff
            K L.field L.below xK).2 hx) s
    apply (conjugateClosedSubgroup_mem L.field s.1 x).2
    simpa [xK] using
      (mem_extensionSubgroup_iff K L.field L.below
        (s * xK * s⁻¹)).1 hxConj

/-- Conjugation gives an additive equivalence between the two actual fixed
parts of a coefficient representation. -/
 noncomputable def conjugateFixedAddEquiv
    (A : Rep ℤ G) (K : ClosedSubgroup G) (s : G) :
    ambientFixedAddSubgroup A K ≃+
      ambientFixedAddSubgroup A (conjugateClosedSubgroup K s) where
  toFun := conjugateFixedElement A K s
  invFun := fun b => by
    refine ⟨A.ρ s b.1, ?_⟩
    intro k
    let kConj :
        (conjugateClosedSubgroup K s).toSubgroup :=
      ⟨s⁻¹ * k.1 * s,
        (conjugateClosedSubgroup_mem K s _).2 (by
          simp [mul_assoc])⟩
    calc
      A.ρ k.1 (A.ρ s b.1) =
          A.ρ (k.1 * s) b.1 := by
            exact congrArg (fun φ => φ b.1)
              (map_mul A.ρ k.1 s).symm
      _ = A.ρ (s * kConj.1) b.1 := by
            congr 2
            simp [kConj, mul_assoc]
      _ = A.ρ s (A.ρ kConj.1 b.1) := by
            exact congrArg (fun φ => φ b.1)
              (map_mul A.ρ s kConj.1)
      _ = A.ρ s b.1 := by rw [b.2 kConj]
  left_inv := by
    intro a
    apply Subtype.ext
    change A.ρ s (A.ρ s⁻¹ a.1) = a.1
    calc
      A.ρ s (A.ρ s⁻¹ a.1) =
          A.ρ (s * s⁻¹) a.1 := by
            exact congrArg (fun φ => φ a.1)
              (map_mul A.ρ s s⁻¹).symm
      _ = a.1 := by simp
  right_inv := by
    intro b
    apply Subtype.ext
    change A.ρ s⁻¹ (A.ρ s b.1) = b.1
    calc
      A.ρ s⁻¹ (A.ρ s b.1) =
          A.ρ (s⁻¹ * s) b.1 := by
            exact congrArg (fun φ => φ b.1)
              (map_mul A.ρ s⁻¹ s).symm
      _ = b.1 := by simp
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add (A.ρ s⁻¹) a.1 b.1

/-- Relative norm images are carried exactly to the norm images of the
conjugate extension. -/
theorem finiteNormSubgroup_map_conjugateFixed
    (A : Rep ℤ G)
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (s : G)
    [Finite
      (K.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup K L hLK)] :
    letI : Finite
        ((conjugateClosedSubgroup K s).toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            (conjugateClosedSubgroup K s)
            (conjugateClosedSubgroup L s)
            (conjugateClosedSubgroup_mono hLK s)) :=
      finite_conjugateExtension K L hLK s
    (finiteNormSubgroup A K L hLK).map
        (conjugateFixedElementHom A K s) =
      finiteNormSubgroup A
        (conjugateClosedSubgroup K s)
        (conjugateClosedSubgroup L s)
        (conjugateClosedSubgroup_mono hLK s) := by
  let : Finite
      ((conjugateClosedSubgroup K s).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (conjugateClosedSubgroup K s)
          (conjugateClosedSubgroup L s)
          (conjugateClosedSubgroup_mono hLK s)) :=
    finite_conjugateExtension K L hLK s
  ext y
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨conjugateFixedElement A L s a, ?_⟩
    exact relativeNorm_conjugate_apply A K L hLK s a
  · rintro ⟨b, rfl⟩
    let a :=
      (conjugateFixedAddEquiv A L s).symm b
    refine
      ⟨relativeNorm A K L hLK a, ⟨a, rfl⟩, ?_⟩
    change
      conjugateFixedElement A K s
          (relativeNorm A K L hLK a) =
        relativeNorm A
          (conjugateClosedSubgroup K s)
          (conjugateClosedSubgroup L s)
          (conjugateClosedSubgroup_mono hLK s) b
    calc
      conjugateFixedElement A K s
          (relativeNorm A K L hLK a) =
          relativeNorm A
            (conjugateClosedSubgroup K s)
            (conjugateClosedSubgroup L s)
            (conjugateClosedSubgroup_mono hLK s)
            (conjugateFixedElement A L s a) :=
        (relativeNorm_conjugate_apply
          A K L hLK s a).symm
      _ =
          relativeNorm A
            (conjugateClosedSubgroup K s)
            (conjugateClosedSubgroup L s)
            (conjugateClosedSubgroup_mono hLK s) b := by
        rw [show conjugateFixedElement A L s a = b by
          exact
            (conjugateFixedAddEquiv A L s).apply_symm_apply b]

 noncomputable def rebaseFiniteAbelianSubextension
    {K K' : ClosedSubgroup G} (h : K = K')
    (L : FiniteAbelianSubextension K) :
    FiniteAbelianSubextension K' :=
  h ▸ L

omit [ContinuousMul G] in
@[simp]
private theorem rebaseFiniteAbelianSubextension_field
    {K K' : ClosedSubgroup G} (h : K = K')
    (L : FiniteAbelianSubextension K) :
    (rebaseFiniteAbelianSubextension h L).field = L.field := by
  cases h
  rfl

 noncomputable def rebaseFixedCodomainHom
    (A : Rep ℤ G)
    {X : Type*} [AddGroup X]
    {K K' : ClosedSubgroup G} (h : K = K')
    (f : X →+ ambientFixedAddSubgroup A K) :
    X →+
      ambientFixedAddSubgroup A K' := by
  cases h
  exact f

omit [ContinuousMul G] in
@[simp]
private theorem rebaseFixedCodomainHom_coe
    (A : Rep ℤ G)
    {X : Type*} [AddGroup X]
    {K K' : ClosedSubgroup G} (h : K = K')
    (f : X →+ ambientFixedAddSubgroup A K)
    (a : X) :
    ((rebaseFixedCodomainHom A h f a :
      ambientFixedAddSubgroup A K') : A.V) =
      (f a : A.V) := by
  cases h
  rfl

 noncomputable def rebaseFixedAddSubgroup
    (A : Rep ℤ G) {K K' : ClosedSubgroup G}
    (h : K = K')
    (H : AddSubgroup (ambientFixedAddSubgroup A K)) :
    AddSubgroup (ambientFixedAddSubgroup A K') := by
  cases h
  exact H

omit [ContinuousMul G] in
private theorem rebaseFixedAddSubgroup_map
    (A : Rep ℤ G) {K K' : ClosedSubgroup G}
    (h : K = K')
    {X : Type*} [AddGroup X] (H : AddSubgroup X)
    (f : X →+ ambientFixedAddSubgroup A K) :
    rebaseFixedAddSubgroup A h (H.map f) =
      H.map (rebaseFixedCodomainHom A h f) := by
  cases h
  rfl

omit [ContinuousMul G] in
private theorem rebaseFiniteAbelianSubextension_normSubgroup
    (A : Rep ℤ G) {K K' : ClosedSubgroup G}
    (h : K = K') (L : FiniteAbelianSubextension K) :
    (rebaseFiniteAbelianSubextension h L).normSubgroup A =
      rebaseFixedAddSubgroup A h (L.normSubgroup A) := by
  cases h
  rfl

/-- Conjugation of the upper extension, transported back across the
conjugation-stability equality of its abelian base. -/
noncomputable def conjugateFiniteAbelianSubextensionOverBase
    {K : ClosedSubgroup G}
    (L : FiniteAbelianSubextension K)
    (M : FiniteAbelianSubextension L.field)
    (s : K.toSubgroup) :
    FiniteAbelianSubextension L.field :=
  rebaseFiniteAbelianSubextension
    (conjugateFiniteAbelianSubextensionField_eq_self L s)
    (conjugateFiniteAbelianSubextension M s.1)

@[simp]
theorem conjugateFiniteAbelianSubextensionOverBase_field
    {K : ClosedSubgroup G}
    (L : FiniteAbelianSubextension K)
    (M : FiniteAbelianSubextension L.field)
    (s : K.toSubgroup) :
    (conjugateFiniteAbelianSubextensionOverBase L M s).field =
      conjugateClosedSubgroup M.field s.1 :=
  by
    simp only [
      conjugateFiniteAbelianSubextensionOverBase,
      rebaseFiniteAbelianSubextension_field,
      conjugateFiniteAbelianSubextension_field]

/-- The canonical conjugation map on the fixed part, transported along
the conjugation-stability equality of the abelian base. -/
noncomputable def stableBaseConjugationHom
    (A : Rep ℤ G)
    {K : ClosedSubgroup G}
    (L : FiniteAbelianSubextension K)
    (s : K.toSubgroup) :
    ambientFixedAddSubgroup A L.field →+
      ambientFixedAddSubgroup A L.field :=
  rebaseFixedCodomainHom A
    (conjugateFiniteAbelianSubextensionField_eq_self L s)
    (conjugateFixedElementHom A L.field s.1)

@[simp]
theorem stableBaseConjugationHom_coe
    (A : Rep ℤ G)
    {K : ClosedSubgroup G}
    (L : FiniteAbelianSubextension K)
    (s : K.toSubgroup)
    (a : ambientFixedAddSubgroup A L.field) :
    ((stableBaseConjugationHom A L s a :
      ambientFixedAddSubgroup A L.field) : A.V) =
      A.ρ s.1⁻¹ a.1 := by
  calc
    ((stableBaseConjugationHom A L s a :
      ambientFixedAddSubgroup A L.field) : A.V) =
        ((conjugateFixedElementHom A L.field s.1 a :
          ambientFixedAddSubgroup A
            (conjugateClosedSubgroup L.field s.1)) : A.V) := by
      exact rebaseFixedCodomainHom_coe A
        (conjugateFiniteAbelianSubextensionField_eq_self L s)
        (conjugateFixedElementHom A L.field s.1) a
    _ = A.ρ s.1⁻¹ a.1 :=
      conjugateFixedElement_coe A L.field s.1 a

/-- The norm subgroup of the conjugate upper extension is the image of
the original norm subgroup under the actual action on the fixed part of
the stable base. -/
theorem conjugateFiniteAbelianSubextensionOverBase_normSubgroup
    (A : Rep ℤ G)
    {K : ClosedSubgroup G}
    (L : FiniteAbelianSubextension K)
    (M : FiniteAbelianSubextension L.field)
    (s : K.toSubgroup) :
    (conjugateFiniteAbelianSubextensionOverBase L M s).normSubgroup A =
      (M.normSubgroup A).map
        (stableBaseConjugationHom A L s) := by
  let : Finite
      (L.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          L.field M.field M.below) :=
    M.finite
  let h :=
    conjugateFiniteAbelianSubextensionField_eq_self L s
  let C := conjugateFiniteAbelianSubextension M s.1
  have hnorm :=
    finiteNormSubgroup_map_conjugateFixed
      A L.field M.field M.below s.1
  have hC :
      C.normSubgroup A =
        (M.normSubgroup A).map
          (conjugateFixedElementHom A L.field s.1) := by
    simpa only [
      C, FiniteAbelianSubextension.normSubgroup,
      conjugateFiniteAbelianSubextension_field] using hnorm.symm
  calc
    (conjugateFiniteAbelianSubextensionOverBase L M s).normSubgroup A =
        rebaseFixedAddSubgroup A h (C.normSubgroup A) := by
      exact rebaseFiniteAbelianSubextension_normSubgroup A h C
    _ = rebaseFixedAddSubgroup A h
        ((M.normSubgroup A).map
          (conjugateFixedElementHom A L.field s.1)) :=
      congrArg (rebaseFixedAddSubgroup A h) hC
    _ = (M.normSubgroup A).map
        (stableBaseConjugationHom A L s) := by
      exact rebaseFixedAddSubgroup_map A h
        (M.normSubgroup A)
        (conjugateFixedElementHom A L.field s.1)

end AbstractConjugation

section RationalSmallHilbert

local instance smallHilbertTowerBaseQuotientFinite
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K.field (le_baseField K.field)) :=
  K.finite

local instance smallHilbertTowerRelativeQuotientFinite
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    Finite
      (K.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          K.field L.field L.below) :=
  L.finite

noncomputable local instance smallHilbertTowerBaseFiniteDimensional
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) K.field K.finite

noncomputable local instance smallHilbertTowerRelativeFiniteDimensional
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    K.field L.field L.below K.finite L.finite

local instance smallHilbertTowerScalarTower
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

noncomputable local instance smallHilbertTowerAbsoluteFiniteDimensional
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    FiniteDimensional ℚ
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  FiniteDimensional.trans ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below)

noncomputable local instance smallHilbertTowerBaseNumberField
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field) :=
  NumberField.of_module_finite ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) K.field)

noncomputable local instance smallHilbertTowerRelativeNumberField
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    NumberField
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  NumberField.of_module_finite ℚ
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below)

noncomputable local instance smallHilbertTowerRelativeIsGalois
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    IsGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ)
    K.field L.field L.below L.normal

/-- The ordinary small-Hilbert norm subgroup of an actual fixed field,
transported into the fixed part of the rational absolute idele-class
representation. -/
noncomputable def smallHilbertNormSubgroupInRationalClassFormation
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    AddSubgroup
      (ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K.field) :=
  (smallHilbertClassFieldNormSubgroup
    (K := abstractFixedField
      ℚ (SeparableClosure ℚ) K.field)).toAddSubgroup.map
      (rationalAbstractFixedFieldIdeleClassEquivFixed
        K.field).toAddMonoidHom

private theorem finiteAbelianNormSubgroup_map_fixedIdeleClassEquiv_symm
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    (L.normSubgroup rationalIdeleClassRepresentation).map
        (rationalAbstractFixedFieldIdeleClassEquivFixed
          K.field).symm.toAddMonoidHom =
      (_root_.ideleClassNorm
        (abstractFixedField
          ℚ (SeparableClosure ℚ) K.field)
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) L.below)).range.toAddSubgroup := by
  simpa only [ordinaryIdeleClassNormSubgroup] using
    (ordinaryIdeleClassNormSubgroup_eq_actualNormRange K L)

private theorem
    smallHilbertNormSubgroupInRationalClassFormation_le_normSubgroup_of_fixedFieldNormRange
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)
    (hordinary :
      smallHilbertClassFieldNormSubgroup
          (K := abstractFixedField
            ℚ (SeparableClosure ℚ) K.field) ≤
        (_root_.ideleClassNorm
          (abstractFixedField
            ℚ (SeparableClosure ℚ) K.field)
          (abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) L.below)).range) :
    smallHilbertNormSubgroupInRationalClassFormation K ≤
      L.normSubgroup rationalIdeleClassRepresentation := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) K.field
  let e :=
    rationalAbstractFixedFieldIdeleClassEquivFixed K.field
  let H :=
    (smallHilbertClassFieldNormSubgroup
      (K := F)).toAddSubgroup
  change H.map e.toAddMonoidHom ≤
      L.normSubgroup rationalIdeleClassRepresentation
  apply
    addSubgroup_map_le_of_le_map_symm
      H (L.normSubgroup rationalIdeleClassRepresentation) e
  rw [finiteAbelianNormSubgroup_map_fixedIdeleClassEquiv_symm K L]
  exact fun c hc => hordinary hc

/-- Maximality of the intrinsic small-Hilbert norm subgroup, transported
from the actual fixed-field extension back into the rational absolute
class formation.  For an extension unramified at every finite and
infinite place, the canonical small-Hilbert subgroup is contained in
its genuine abstract norm subgroup. -/
theorem
    smallHilbertNormSubgroupInRationalClassFormation_le_normSubgroup_of_everywhereUnramified
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    IsUnramifiedAtInfinitePlaces
        (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) L.below) →
      _root_.ramifiedBaseFinitePlaces
          (K := abstractFixedField
            ℚ (SeparableClosure ℚ) K.field)
          (L := abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) L.below) = ∅ →
        smallHilbertNormSubgroupInRationalClassFormation K ≤
          L.normSubgroup rationalIdeleClassRepresentation := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) K.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  intro hunramifiedInfinite hunramifiedFinite
  let : IsUnramifiedAtInfinitePlaces F E :=
    hunramifiedInfinite
  have hordinary :
      smallHilbertClassFieldNormSubgroup (K := F) ≤
        (_root_.ideleClassNorm F E).range :=
    smallHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_everywhereUnramified
      (K := F) (L := E) hunramifiedFinite
  exact
    smallHilbertNormSubgroupInRationalClassFormation_le_normSubgroup_of_fixedFieldNormRange
      K L hordinary

/-- Every finite abelian extension of the same actual base which is
unramified at all finite and infinite places lies in any realization of
the small Hilbert class field.  The conclusion is a field-order statement:
it follows from the genuine fixed-field norm comparison and the
order-reversing finite abelian classification. -/
theorem everywhereUnramifiedFiniteAbelianSubextension_le_smallHilbertClassField
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L P : FiniteAbelianSubextension K.field)
    (hL :
      L.normSubgroup rationalIdeleClassRepresentation =
        smallHilbertNormSubgroupInRationalClassFormation K) :
    IsEverywhereUnramified
        (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) P.below) →
      P ≤ L := by
  classical
  have hclassification :=
    FiniteAbelianSubextension.le_iff_normSubgroup_le
      rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      K P L
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) K.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  intro hunramified
  apply hclassification.2
  have hsmall :=
    smallHilbertNormSubgroupInRationalClassFormation_le_normSubgroup_of_everywhereUnramified
      K P hunramified.infinitePlaces (by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        rw [_root_.mem_ramifiedBaseFinitePlaces_iff] at hv
        obtain ⟨Q, _hQ, hQramified⟩ := hv
        exact hQramified (hunramified.finitePlaces Q))
  intro c hc
  exact hsmall (hL ▸ hc)

/-- The automorphism of the actual upper fixed field induced by the inverse
of an element of the lower base subgroup.  The inverse is the one appearing
in right conjugation and in `conjugateFixedElement`. -/
noncomputable def smallHilbertBaseConjugationAutomorphism
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)
    (s : K.field.toSubgroup) :
    let E :=
      abstractFixedField ℚ (SeparableClosure ℚ) L.field
    E ≃ₐ[ℚ] E :=
  letI :
      (CyclicCohomology.extensionSubgroup
        K.field L.field L.below).Normal :=
    L.normal
  (abstractExtensionQuotientEquivGaloisGroup
    ℚ (SeparableClosure ℚ)
    K.field L.field L.below L.normal
    (QuotientGroup.mk'
      (CyclicCohomology.extensionSubgroup
        K.field L.field L.below)
      s⁻¹)).restrictScalars ℚ

/-- The fixed-field automorphism used for stable conjugation is induced by
the inverse ambient automorphism on underlying separable-closure elements. -/
private theorem smallHilbertBaseConjugationAutomorphism_apply_val
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)
    (s : K.field.toSubgroup)
    (x : abstractFixedField ℚ (SeparableClosure ℚ) L.field) :
    ((smallHilbertBaseConjugationAutomorphism K L s x :
        abstractFixedField ℚ (SeparableClosure ℚ) L.field) :
      SeparableClosure ℚ) =
      s.1⁻¹ (x : SeparableClosure ℚ) := by
  let :
      (CyclicCohomology.extensionSubgroup
        K.field L.field L.below).Normal :=
    L.normal
  change
    (((abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ)
        K.field L.field L.below L.normal
        (QuotientGroup.mk'
          (CyclicCohomology.extensionSubgroup
            K.field L.field L.below)
          s⁻¹)) x :
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :
      SeparableClosure ℚ) =
        s.1⁻¹ (x : SeparableClosure ℚ)
  exact
    (abstractExtensionQuotientEquivGaloisGroup_mk_apply_val
      ℚ (SeparableClosure ℚ)
      K.field L.field L.below L.normal s⁻¹ x).symm

/-- On the actual fixed part of the rational idele-class formation,
conjugation by an element of the lower base is ordinary idele-class
transport along the induced automorphism of the upper fixed field. -/
theorem rationalSmallHilbertFixedPart_conjugation
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)
    (s : K.field.toSubgroup) :
    let E :=
      abstractFixedField ℚ (SeparableClosure ℚ) L.field
    letI hLfinite : Finite
        ((baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            (baseField
              (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
            L.field (le_baseField L.field)) :=
      (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field.finite
    letI : FiniteDimensional ℚ E :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) L.field hLfinite
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    ∀ c : Additive (IdeleClassGroup E),
    stableBaseConjugationHom
        rationalIdeleClassRepresentation L s
        (rationalAbstractFixedFieldIdeleClassEquivFixed
          L.field c) =
      rationalAbstractFixedFieldIdeleClassEquivFixed
        L.field
        (Additive.ofMul
          (ideleClassCongr
            (smallHilbertBaseConjugationAutomorphism K L s)
            (Additive.toMul c))) := by
  dsimp only
  let E :=
    abstractFixedField ℚ (SeparableClosure ℚ) L.field
  let hLfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          L.field (le_baseField L.field)) :=
    (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field.finite
  let : FiniteDimensional ℚ E :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) L.field hLfinite
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  intro c
  let τ : E ≃ₐ[ℚ] E :=
    smallHilbertBaseConjugationAutomorphism K L s
  have hστ : ∀ x : E,
      ((τ x : E) : SeparableClosure ℚ) =
        s.1⁻¹ (x : SeparableClosure ℚ) := by
    intro x
    exact smallHilbertBaseConjugationAutomorphism_apply_val K L s x
  let cτ : Additive (IdeleClassGroup E) :=
    Additive.ofMul
      (ideleClassCongr τ (Additive.toMul c))
  have haction :
      rationalIdeleClassRepresentation.ρ s.1⁻¹
          (rationalIdeleClassEquivFixed E c).1 =
        (rationalIdeleClassEquivFixed E cτ).1 := by
    simpa only [cτ, ofMul_toMul] using
      (rationalIdeleClassEquivFixed_ambientAlgEquiv
        s.1⁻¹ τ hστ (Additive.toMul c))
  have hstable
      (a : ambientFixedAddSubgroup
        rationalIdeleClassRepresentation L.field) :
      ((stableBaseConjugationHom
          rationalIdeleClassRepresentation L s a :
        ambientFixedAddSubgroup
          rationalIdeleClassRepresentation L.field) :
      rationalIdeleClassRepresentation.V) =
      rationalIdeleClassRepresentation.ρ s.1⁻¹ a.1 := by
    exact stableBaseConjugationHom_coe
      rationalIdeleClassRepresentation L s a
  have hcoe (z : Additive (IdeleClassGroup E)) :
      (rationalAbstractFixedFieldIdeleClassEquivFixed L.field
          (hfinite := hLfinite) z).1 =
        (rationalIdeleClassEquivFixed E z).1 :=
    rationalAbstractFixedFieldIdeleClassEquivFixed_coe
      L.field (hfinite := hLfinite) z
  apply Subtype.ext
  exact
    (hstable
      (rationalAbstractFixedFieldIdeleClassEquivFixed
        L.field (hfinite := hLfinite) c)).trans
      ((congrArg (rationalIdeleClassRepresentation.ρ s.1⁻¹)
        (hcoe c)).trans
        (haction.trans (hcoe cτ).symm))

private theorem
    smallHilbertClassFieldNormSubgroup_toAddSubgroup_map_ideleClassCongr
    (E : Type*) [Field E] [NumberField E]
    (τ : E ≃ₐ[ℚ] E) :
    (smallHilbertClassFieldNormSubgroup
        (K := E)).toAddSubgroup.map
          (MonoidHom.toAdditive
            (ideleClassCongr τ).toMonoidHom) =
      (smallHilbertClassFieldNormSubgroup
        (K := E)).toAddSubgroup := by
  exact
    subgroup_toAddSubgroup_map_toAdditive_eq_self
      (smallHilbertClassFieldNormSubgroup (K := E))
      (ideleClassCongr τ).toMonoidHom
      (smallHilbertClassFieldNormSubgroup_map_ideleClassCongr τ)

private theorem rationalSmallHilbertFixedPart_conjugation_comp
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)
    (s : K.field.toSubgroup) :
    let E :=
      abstractFixedField ℚ (SeparableClosure ℚ) L.field
    letI hLfinite : Finite
        ((baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            (baseField
              (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
            L.field (le_baseField L.field)) :=
      (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field.finite
    letI : FiniteDimensional ℚ E :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) L.field hLfinite
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    (stableBaseConjugationHom
        rationalIdeleClassRepresentation L s).comp
        (rationalAbstractFixedFieldIdeleClassEquivFixed
          L.field).toAddMonoidHom =
      (rationalAbstractFixedFieldIdeleClassEquivFixed
        L.field).toAddMonoidHom.comp
        (MonoidHom.toAdditive
          (ideleClassCongr
            (smallHilbertBaseConjugationAutomorphism K L s)).toMonoidHom) := by
  dsimp only
  let E :=
    abstractFixedField ℚ (SeparableClosure ℚ) L.field
  let hLfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          L.field (le_baseField L.field)) :=
    (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field.finite
  let : FiniteDimensional ℚ E :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) L.field hLfinite
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  apply AddMonoidHom.ext
  intro c
  change
    stableBaseConjugationHom
        rationalIdeleClassRepresentation L s
        (rationalAbstractFixedFieldIdeleClassEquivFixed L.field c) =
      rationalAbstractFixedFieldIdeleClassEquivFixed L.field
        (Additive.ofMul
          (ideleClassCongr
            (smallHilbertBaseConjugationAutomorphism K L s)
            (Additive.toMul c)))
  exact rationalSmallHilbertFixedPart_conjugation K L s c

private theorem
    smallHilbertNormSubgroupInRationalClassFormation_map_conjugation_canonical
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)
    (s : K.field.toSubgroup) :
    let E :=
      abstractFixedField ℚ (SeparableClosure ℚ) L.field
    letI hLfinite : Finite
        ((baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            (baseField
              (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
            L.field (le_baseField L.field)) :=
      (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field.finite
    letI : FiniteDimensional ℚ E :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) L.field hLfinite
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    ((smallHilbertClassFieldNormSubgroup
        (K := E)).toAddSubgroup.map
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            L.field).toAddMonoidHom).map
        (stableBaseConjugationHom
          rationalIdeleClassRepresentation L s) =
      (smallHilbertClassFieldNormSubgroup
        (K := E)).toAddSubgroup.map
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            L.field).toAddMonoidHom := by
  dsimp only
  let E :=
    abstractFixedField ℚ (SeparableClosure ℚ) L.field
  let hLfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          L.field (le_baseField L.field)) :=
    (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field.finite
  let : FiniteDimensional ℚ E :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) L.field hLfinite
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  exact
    addSubgroup_map_eq_of_comp_eq_of_map_eq
      (smallHilbertClassFieldNormSubgroup (K := E)).toAddSubgroup
      (rationalAbstractFixedFieldIdeleClassEquivFixed
        L.field).toAddMonoidHom
      (MonoidHom.toAdditive
        (ideleClassCongr
          (smallHilbertBaseConjugationAutomorphism K L s)).toMonoidHom)
      (stableBaseConjugationHom
        rationalIdeleClassRepresentation L s)
      (rationalSmallHilbertFixedPart_conjugation_comp K L s)
      (smallHilbertClassFieldNormSubgroup_toAddSubgroup_map_ideleClassCongr
        E (smallHilbertBaseConjugationAutomorphism K L s))

/-- The canonical small-Hilbert norm subgroup in the rational absolute
class formation is fixed by every lower-base conjugation. -/
theorem smallHilbertNormSubgroupInRationalClassFormation_map_conjugation
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)
    (s : K.field.toSubgroup) :
    (smallHilbertNormSubgroupInRationalClassFormation
        (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field).map
        (stableBaseConjugationHom
          rationalIdeleClassRepresentation L s) =
      smallHilbertNormSubgroupInRationalClassFormation
        (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field := by
  exact
    smallHilbertNormSubgroupInRationalClassFormation_map_conjugation_canonical
      K L s

/-- If the upper extension realizes the canonical small-Hilbert norm
subgroup of the middle field, finite abelian classification identifies
its conjugate by every element of the lower base with the original
finite abelian subextension. -/
theorem smallHilbertClassField_conjugateSubextension_eq_self
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)
    (M : FiniteAbelianSubextension L.field)
    (hM :
      M.normSubgroup rationalIdeleClassRepresentation =
        smallHilbertNormSubgroupInRationalClassFormation
          (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field)
    (s : K.field.toSubgroup) :
    conjugateFiniteAbelianSubextensionOverBase L M s = M := by
  let Ms :=
    conjugateFiniteAbelianSubextensionOverBase L M s
  have hnorm :
      Ms.normSubgroup rationalIdeleClassRepresentation =
        M.normSubgroup rationalIdeleClassRepresentation := by
    calc
      Ms.normSubgroup rationalIdeleClassRepresentation =
          (M.normSubgroup
            rationalIdeleClassRepresentation).map
              (stableBaseConjugationHom
                rationalIdeleClassRepresentation L s) := by
        exact
          conjugateFiniteAbelianSubextensionOverBase_normSubgroup
            rationalIdeleClassRepresentation L M s
      _ = M.normSubgroup rationalIdeleClassRepresentation := by
        rw [hM]
        exact
          smallHilbertNormSubgroupInRationalClassFormation_map_conjugation
            K L s
  change Ms = M
  apply
    FiniteAbelianSubextension.normSubgroupMap_injective
      rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field
  apply Subtype.ext
  change
    Ms.normSubgroup rationalIdeleClassRepresentation =
      M.normSubgroup rationalIdeleClassRepresentation
  exact hnorm

/-- Field-level conjugation stability of the upper small Hilbert class
field in the two-stage tower. -/
theorem smallHilbertClassField_conjugate_eq_self
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)
    (M : FiniteAbelianSubextension L.field)
    (hM :
      M.normSubgroup rationalIdeleClassRepresentation =
        smallHilbertNormSubgroupInRationalClassFormation
          (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field)
    (s : K.field.toSubgroup) :
    conjugateClosedSubgroup M.field s.1 = M.field := by
  have hMs :
      conjugateFiniteAbelianSubextensionOverBase L M s = M :=
    smallHilbertClassField_conjugateSubextension_eq_self
      K L M hM s
  have hfield :=
    congrArg
      (fun N : FiniteAbelianSubextension L.field => N.field)
      hMs
  simpa only [
    conjugateFiniteAbelianSubextensionOverBase_field] using hfield

/-- The second small Hilbert class field in a finite abelian tower is
an actual finite Galois extension of the original base. -/
noncomputable def smallHilbertClassFieldGaloisSubextension
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)
    (M : FiniteAbelianSubextension L.field)
    (hM :
      M.normSubgroup rationalIdeleClassRepresentation =
        smallHilbertNormSubgroupInRationalClassFormation
          (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field) :
    FiniteGaloisSubextension K.field :=
  galoisSubextensionOfConjugateStableAbelianTower
    L M (smallHilbertClassField_conjugate_eq_self K L M hM)

/-- The abelian middle field of the two-stage small-Hilbert tower is
contained in the maximal abelian intermediate field of the resulting
Galois extension over the original base. -/
theorem smallHilbertTowerBase_le_maximalAbelianSubextension
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)
    (M : FiniteAbelianSubextension L.field)
    (hM :
      M.normSubgroup rationalIdeleClassRepresentation =
        smallHilbertNormSubgroupInRationalClassFormation
          (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field) :
    L ≤
      maximalAbelianSubextension
        (smallHilbertClassFieldGaloisSubextension
          K L M hM) := by
  apply
    finiteAbelianIntermediate_le_maximalAbelianSubextension
      (smallHilbertClassFieldGaloisSubextension
        K L M hM) L
  simpa only [
    smallHilbertClassFieldGaloisSubextension,
    galoisSubextensionOfConjugateStableAbelianTower_field] using
    M.below

/-- If an actual finite Galois extension is everywhere unramified over
its base fixed field, then its maximal abelian intermediate field lies
in every realization of the small Hilbert class field.  Unramifiedness
is first descended to the genuine commutator-fixed intermediate field;
finite abelian classification then gives the field inclusion. -/
theorem
    maximalAbelianSubextension_le_smallHilbertClassField_of_everywhereUnramified
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)
    (P : FiniteGaloisSubextension K.field)
    (hL :
      L.normSubgroup rationalIdeleClassRepresentation =
        smallHilbertNormSubgroupInRationalClassFormation K) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) K.field
    let T :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below
    letI hKfinite : Finite
        ((baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            (baseField
              (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
            K.field (le_baseField K.field)) :=
      K.finite
    letI hPfinite : Finite
        (K.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            K.field P.field P.below) :=
      P.finite
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K.field hKfinite
    letI : FiniteDimensional F T :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ)
        K.field P.field P.below hKfinite hPfinite
    letI : IsScalarTower ℚ F T :=
      IsScalarTower.of_algebraMap_eq' rfl
    letI : FiniteDimensional ℚ T :=
      FiniteDimensional.trans ℚ F T
    letI : NumberField F :=
      NumberField.of_module_finite ℚ F
    letI : NumberField T :=
      NumberField.of_module_finite ℚ T
    IsEverywhereUnramified F T →
      maximalAbelianSubextension P ≤ L := by
  classical
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) K.field
  let T :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let A :=
    maximalAbelianSubextension P
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) A.below
  let hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K.field (le_baseField K.field)) :=
    K.finite
  let hPfinite : Finite
      (K.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          K.field P.field P.below) :=
    P.finite
  let hAfinite : Finite
      (K.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          K.field A.field A.below) :=
    A.finite
  let : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K.field hKfinite
  let : FiniteDimensional F T :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ)
      K.field P.field P.below hKfinite hPfinite
  let : IsScalarTower ℚ F T :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional ℚ T :=
    FiniteDimensional.trans ℚ F T
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ)
      K.field A.field A.below hKfinite hAfinite
  let : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let : NumberField F :=
    NumberField.of_module_finite ℚ F
  let : NumberField T :=
    NumberField.of_module_finite ℚ T
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  intro hunramifiedTop
  have hPA :
      P.field.toSubgroup ≤ A.field.toSubgroup := by
    change
      P.field.toSubgroup ≤
        P.abelianIntermediateField.toSubgroup
    exact
      P.field_le_intermediateField
        (commutator P.extensionQuotient)
  have hET : E ≤ T := by
    intro x hx
    change
      x ∈ abstractFixedField
        ℚ (SeparableClosure ℚ) A.field at hx
    change
      x ∈ abstractFixedField
        ℚ (SeparableClosure ℚ) P.field
    exact
      (abstractFixedField_le
        ℚ (SeparableClosure ℚ) hPA) hx
  let : Algebra E T :=
    (IntermediateField.inclusion hET).toRingHom.toAlgebra
  let : IsScalarTower F E T :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hunramifiedAbelian :
      IsEverywhereUnramified F E :=
    IsEverywhereUnramified.bot hunramifiedTop
  exact
    everywhereUnramifiedFiniteAbelianSubextension_le_smallHilbertClassField
      K L A hL hunramifiedAbelian

end RationalSmallHilbert

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassFieldMaximalSubextension
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The maximal everywhere-unramified abelian subextension

The selected small Hilbert class field is characterized in actual field
order.  Its rational absolute class-formation norm subgroup is exactly
the intrinsic small-Hilbert subgroup of its fixed-field base.  The
order-reversing finite abelian classification then places every actual
finite abelian extension unramified at all finite and infinite places
inside the selected field.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation KummerTheory
open IdealClassFieldTheory LocalClassFieldTheory NumberField Reciprocity

/-- Fix the canonical quotient structure at the boundary between ordinary
idele classes and additive fixed subgroups. -/
@[instance_reducible]
 noncomputable def smallHilbertMaximalSubextensionIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

attribute [local instance] smallHilbertMaximalSubextensionIdeleClassCommGroup

 structure SmallHilbertTransportedAddSubgroupData
    {A B : Type} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) (H : AddSubgroup A) where
  subgroup : AddSubgroup B
  map_symm : subgroup.map e.symm.toAddMonoidHom = H

 def smallHilbertTransportedAddSubgroupData
    {A B : Type} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) (H : AddSubgroup A) :
    SmallHilbertTransportedAddSubgroupData e H where
  subgroup := H.map e.toAddMonoidHom
  map_symm :=
    (AddSubgroup.map_symm_eq_iff_map_eq
      (K := H) (H := H.map e.toAddMonoidHom) (e := e)).2 rfl

private theorem smallHilbertAddSubgroup_eq_of_map_symm_eq
    {A B : Type} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) (H J : AddSubgroup B)
    (h : H.map e.symm.toAddMonoidHom =
      J.map e.symm.toAddMonoidHom) :
    H = J := by
  exact AddSubgroup.map_injective e.symm.injective h

/-- The fixed-field idèle-class equivalence at the selected small-Hilbert
base, named once so later subgroup comparisons do not reconstruct it. -/
 noncomputable def smallHilbertClassFieldMaximalIdeleClassEquiv
    (K : Type) [Field K] [NumberField K] :
    Additive (IdeleClassGroup (smallHilbertClassFieldBase K)) ≃+
      ambientFixedAddSubgroup rationalIdeleClassRepresentation
        (smallHilbertClassFieldBaseSubgroup K) :=
  rationalAbstractFixedFieldIdeleClassEquivFixed
    (smallHilbertClassFieldBaseSubgroup K)

/-- The intrinsic ordinary norm subgroup at the selected base, with its
additive carrier fixed in the declaration type. -/
 noncomputable def smallHilbertClassFieldMaximalIntrinsicNormSubgroup
    (K : Type) [Field K] [NumberField K] :
    AddSubgroup (Additive (IdeleClassGroup (smallHilbertClassFieldBase K))) :=
  (smallHilbertClassFieldNormSubgroup
    (K := smallHilbertClassFieldBase K)).toAddSubgroup

 noncomputable def smallHilbertClassFieldMaximalTransportData
    (K : Type) [Field K] [NumberField K] :
    SmallHilbertTransportedAddSubgroupData
      (smallHilbertClassFieldMaximalIdeleClassEquiv K)
      (smallHilbertClassFieldMaximalIntrinsicNormSubgroup K) :=
  smallHilbertTransportedAddSubgroupData
    (smallHilbertClassFieldMaximalIdeleClassEquiv K)
    (smallHilbertClassFieldMaximalIntrinsicNormSubgroup K)

/-- A short typed name for the transported intrinsic subgroup used below.
Keeping this endpoint opaque prevents the fixed-field aliases from being
re-elaborated when the inverse transport is applied. -/
 noncomputable def smallHilbertClassFieldMaximalNormEndpoint
    (K : Type) [Field K] [NumberField K] :
    AddSubgroup
      (ambientFixedAddSubgroup rationalIdeleClassRepresentation
        (smallHilbertClassFieldBaseSubgroup K)) :=
  (smallHilbertClassFieldMaximalTransportData K).subgroup

private theorem smallHilbertClassFieldMaximalNormEndpoint_map_symm
    (K : Type) [Field K] [NumberField K] :
    (smallHilbertClassFieldMaximalNormEndpoint K).map
        (smallHilbertClassFieldMaximalIdeleClassEquiv K).symm.toAddMonoidHom =
      smallHilbertClassFieldMaximalIntrinsicNormSubgroup K :=
  (smallHilbertClassFieldMaximalTransportData K).map_symm

private theorem smallHilbertClassFieldMaximalNormEndpoint_eq_public
    (K : Type) [Field K] [NumberField K] :
    smallHilbertClassFieldMaximalNormEndpoint K =
      smallHilbertNormSubgroupInRationalClassFormation
        (numberFieldTowerFiniteAbstractField K
          (smallHilbertClassFieldNormAmbient K)) := by
  rfl

/-- Mapping the selected abstract norm subgroup back to the ordinary
idèle-class group gives the named intrinsic subgroup. -/
private theorem smallHilbertClassFieldMaximalNormSubgroup_map_symm
    (K : Type) [Field K] [NumberField K] :
    ((smallHilbertClassFieldSubextension K).normSubgroup
        rationalIdeleClassRepresentation).map
      (smallHilbertClassFieldMaximalIdeleClassEquiv K).symm.toAddMonoidHom =
        smallHilbertClassFieldMaximalIntrinsicNormSubgroup K := by
  let L :=
    smallHilbertClassFieldSubextension K
  let F :=
    smallHilbertClassFieldBase K
  let e :=
    rationalAbstractFixedFieldIdeleClassEquivFixed
      (smallHilbertClassFieldBaseSubgroup K)
  let hLfinite : Finite
      ((smallHilbertClassFieldBaseSubgroup K).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (smallHilbertClassFieldBaseSubgroup K)
          L.field L.below) :=
    L.finite
  calc
    (L.normSubgroup rationalIdeleClassRepresentation).map
        e.symm.toAddMonoidHom =
      (_root_.ideleClassNorm
        F (smallHilbertClassField K)).range.toAddSubgroup := by
      change
        (finiteNormSubgroup rationalIdeleClassRepresentation
            (smallHilbertClassFieldBaseSubgroup K)
            L.field L.below).map
            e.symm.toAddMonoidHom =
          (_root_.ideleClassNorm
            F (smallHilbertClassField K)).range.toAddSubgroup
      simpa only [L, F, e, smallHilbertClassField,
        smallHilbertClassFieldBase,
        smallHilbertClassFieldMaximalIdeleClassEquiv] using
        (map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
          (smallHilbertClassFieldBaseSubgroup K)
          (smallHilbertClassFieldSubextension K).field
          (smallHilbertClassFieldSubextension K).below
          (smallHilbertClassFieldSubextension K).normal)
    _ = smallHilbertClassFieldMaximalIntrinsicNormSubgroup K := by
      exact
        congrArg Subgroup.toAddSubgroup
          (smallHilbertClassField_ideleClassNorm_range_eq_intrinsic
            (K := K))

/-- Both subgroups have the same inverse image under the fixed-field
idèle-class equivalence. -/
private theorem smallHilbertClassFieldMaximalNormSubgroup_map_eq_endpoint_map
    (K : Type) [Field K] [NumberField K] :
    ((smallHilbertClassFieldSubextension K).normSubgroup
        rationalIdeleClassRepresentation).map
      (smallHilbertClassFieldMaximalIdeleClassEquiv K).symm.toAddMonoidHom =
      (smallHilbertClassFieldMaximalNormEndpoint K).map
        (smallHilbertClassFieldMaximalIdeleClassEquiv K).symm.toAddMonoidHom := by
  calc
    ((smallHilbertClassFieldSubextension K).normSubgroup
        rationalIdeleClassRepresentation).map
        (smallHilbertClassFieldMaximalIdeleClassEquiv K).symm.toAddMonoidHom =
      smallHilbertClassFieldMaximalIntrinsicNormSubgroup K :=
        smallHilbertClassFieldMaximalNormSubgroup_map_symm K
    _ = (smallHilbertClassFieldMaximalNormEndpoint K).map
        (smallHilbertClassFieldMaximalIdeleClassEquiv K).symm.toAddMonoidHom :=
      (smallHilbertClassFieldMaximalNormEndpoint_map_symm K).symm

private theorem smallHilbertClassFieldMaximalNormSubgroup_eq_endpoint
    (K : Type) [Field K] [NumberField K] :
    (smallHilbertClassFieldSubextension K).normSubgroup
        rationalIdeleClassRepresentation =
      smallHilbertClassFieldMaximalNormEndpoint K := by
  exact
    smallHilbertAddSubgroup_eq_of_map_symm_eq
      (A := Additive (IdeleClassGroup (smallHilbertClassFieldBase K)))
      (B := ambientFixedAddSubgroup rationalIdeleClassRepresentation
        (smallHilbertClassFieldBaseSubgroup K))
      (e := smallHilbertClassFieldMaximalIdeleClassEquiv K)
      (H := (smallHilbertClassFieldSubextension K).normSubgroup
        rationalIdeleClassRepresentation)
      (J := smallHilbertClassFieldMaximalNormEndpoint K)
      (h := smallHilbertClassFieldMaximalNormSubgroup_map_eq_endpoint_map K)

/-- The selected small Hilbert class-field subextension realizes exactly
the intrinsic small-Hilbert norm subgroup in the rational absolute class
formation. -/
@[simp]
theorem smallHilbertClassFieldSubextension_normSubgroup
    (K : Type) [Field K] [NumberField K] :
    (smallHilbertClassFieldSubextension K).normSubgroup
        rationalIdeleClassRepresentation =
      smallHilbertNormSubgroupInRationalClassFormation
        (numberFieldTowerFiniteAbstractField K
          (smallHilbertClassFieldNormAmbient K)) := by
  calc
    (smallHilbertClassFieldSubextension K).normSubgroup
        rationalIdeleClassRepresentation =
      smallHilbertClassFieldMaximalNormEndpoint K :=
        smallHilbertClassFieldMaximalNormSubgroup_eq_endpoint K
    _ = smallHilbertNormSubgroupInRationalClassFormation
        (numberFieldTowerFiniteAbstractField K
          (smallHilbertClassFieldNormAmbient K)) :=
      smallHilbertClassFieldMaximalNormEndpoint_eq_public K

/-- The actual fixed-field extension represented by a finite abelian
subextension of the selected rational base is everywhere unramified.

Naming this predicate keeps the fixed-field instance tower out of the
signatures of every theorem which uses it. -/
def finiteAbelianSubextensionIsEverywhereUnramified
    (K : Type) [Field K] [NumberField K]
    (P : FiniteAbelianSubextension
      (smallHilbertClassFieldBaseSubgroup K)) : Prop :=
  let F :=
    smallHilbertClassFieldBase K
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  letI hPfinite : Finite
      ((smallHilbertClassFieldBaseSubgroup K).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (smallHilbertClassFieldBaseSubgroup K)
          P.field P.below) :=
    P.finite
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ)
      (smallHilbertClassFieldBaseSubgroup K)
      P.field P.below inferInstance hPfinite
  letI : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  letI : NumberField E :=
    NumberField.of_module_finite ℚ E
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ)
      (smallHilbertClassFieldBaseSubgroup K)
      P.field P.below P.normal
  IsEverywhereUnramified F E

/-- Every finite abelian subextension of the selected rational
fixed-field base which is unramified at every finite and infinite place
is contained in the selected small Hilbert class-field subextension. -/
theorem
    everywhereUnramifiedAbelianSubextension_le_smallHilbertClassFieldSubextension
    (K : Type) [Field K] [NumberField K]
    (P : FiniteAbelianSubextension
      (smallHilbertClassFieldBaseSubgroup K)) :
    finiteAbelianSubextensionIsEverywhereUnramified K P →
      P ≤ smallHilbertClassFieldSubextension K := by
  let F :=
    smallHilbertClassFieldBase K
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let hPfinite : Finite
      ((smallHilbertClassFieldBaseSubgroup K).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (smallHilbertClassFieldBaseSubgroup K)
          P.field P.below) :=
    P.finite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ)
      (smallHilbertClassFieldBaseSubgroup K)
      P.field P.below inferInstance hPfinite
  let : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ)
      (smallHilbertClassFieldBaseSubgroup K)
      P.field P.below P.normal
  intro hunramified
  change IsEverywhereUnramified F E at hunramified
  let KF :=
    numberFieldTowerFiniteAbstractField K
      (smallHilbertClassFieldNormAmbient K)
  exact
    everywhereUnramifiedFiniteAbelianSubextension_le_smallHilbertClassField
      KF (smallHilbertClassFieldSubextension K) P
      (smallHilbertClassFieldSubextension_normSubgroup K)
      hunramified

/-- The selected small Hilbert class field is genuinely everywhere
unramified, and its finite abelian subextension is maximal among all
actual everywhere-unramified abelian subextensions of the same rational
fixed-field base. -/
theorem
    smallHilbertClassFieldSubextension_isEverywhereUnramifiedAndMaximalAbelian
    (K : Type) [Field K] [NumberField K] :
    IsEverywhereUnramified K (smallHilbertClassField K) ∧
      ∀ P : FiniteAbelianSubextension
          (smallHilbertClassFieldBaseSubgroup K),
        finiteAbelianSubextensionIsEverywhereUnramified K P →
          P ≤ smallHilbertClassFieldSubextension K := by
  constructor
  · exact smallHilbertClassField_isEverywhereUnramified K
  · intro P
    exact
      everywhereUnramifiedAbelianSubextension_le_smallHilbertClassFieldSubextension
        K P

/-- Every finite abelian extension of `K` which is unramified at all
finite and infinite places has a genuine `K`-embedding into the selected
small Hilbert class field of `K`. -/
theorem
    finiteAbelianExtension_nonempty_algHom_to_smallHilbertClassField_of_everywhereUnramified
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Nonempty (L →ₐ[K] smallHilbertClassField K) := by
  apply
    finiteAbelianExtension_nonempty_algHom_of_normRange_le
      (K := K) L (smallHilbertClassField K)
  rw [smallHilbertClassField_ideleClassNorm_range_over_original]
  exact
    smallHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_everywhereUnramified
      (K := K) (L := L) hunramifiedFinite

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.SmallHilbertTowerRealization
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Actual realization of the two-stage small Hilbert tower

The first small Hilbert class field is the actual finite abelian
subextension selected in `HilbertClassFieldRealization`.  Over its actual
fixed field, the closed finite-index small-Hilbert norm subgroup has a
finite Galois norm neighbourhood.  We embed that neighbourhood in the
rational separable closure compatibly with the already chosen first
stage.  Finite abelian classification then selects the second small
Hilbert class field over the literal first-stage subgroup.

The compatibility of the embedding is essential: an unrelated chosen
copy of the middle number field would produce a class field over a
conjugate closed subgroup rather than over the first-stage subgroup
itself.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open AlgebraicNumberTheory
open ClassFormation
open CyclicCohomology
open GlobalClassFields
open KummerTheory
open LocalClassFieldTheory
open RamificationTheory
open Reciprocity

/-- The ordinary idèle-class operations used by the two-stage transport,
fixed at the canonical principal-subgroup quotient. -/
@[instance_reducible]
 noncomputable def smallHilbertTowerIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

attribute [local instance] smallHilbertTowerIdeleClassCommGroup

private theorem addSubgroup_comap_symm_eq_map
    {A B : Type*} [AddGroup A] [AddGroup B]
    (H : AddSubgroup A) (e : A ≃+ B) :
    H.comap e.symm.toAddMonoidHom =
      H.map e.toAddMonoidHom := by
  exact (AddSubgroup.map_equiv_eq_comap_symm e H).symm

 noncomputable abbrev
    closedFiniteIndexNormAmbientCanonicalBaseAlgebra
    (F : Type) [Field F] [NumberField F]
    (H : Subgroup (IdeleClassGroup F))
    (hclosed : IsClosed (H : Set (IdeleClassGroup F)))
    [H.FiniteIndex] :
    Algebra F
      (closedFiniteIndexClassFieldNormAmbient
        (K := F) H hclosed) :=
  inferInstance

section RationalFixedField

variable
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)

 noncomputable abbrev smallHilbertTowerMiddleFiniteAbstractField :
    FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  { field := L.field
    finite := by
      let : Finite
          ((baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
            extensionSubgroup
              (baseField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
              K.field (le_baseField K.field)) :=
        K.finite
      let : Finite
          (K.field.toSubgroup ⧸
            extensionSubgroup K.field L.field L.below) :=
        L.finite
      exact
        FiniteGaloisSubextension.finite_extension_trans
          L.below (le_baseField K.field) }

local notation "E" =>
  abstractFixedField ℚ (SeparableClosure ℚ) L.field

local notation "N" =>
  smallHilbertClassFieldNormAmbient E

 noncomputable instance
    smallHilbertTowerMiddleAbstractQuotientFinite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          L.field (le_baseField L.field)) :=
  (smallHilbertTowerMiddleFiniteAbstractField K L).finite

 noncomputable instance
    smallHilbertTowerMiddleFiniteDimensional :
    FiniteDimensional ℚ E :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) L.field inferInstance

 noncomputable instance
    smallHilbertTowerMiddleNumberField :
    NumberField E :=
  NumberField.of_module_finite ℚ E

/-- The canonical small-Hilbert subgroup over the literal middle field.
This typed endpoint avoids repeatedly reducing the finite-abstract-field
package merely to recover its `field = L.field` projection. -/
noncomputable def smallHilbertTowerMiddleNormSubgroup :
    AddSubgroup
      (ambientFixedAddSubgroup
        rationalIdeleClassRepresentation L.field) :=
  (smallHilbertClassFieldNormSubgroup (K := E)).toAddSubgroup.comap
    (rationalAbstractFixedFieldIdeleClassEquivFixed
      L.field
      (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)).symm.toAddMonoidHom

/-- The typed `comap` endpoint is the canonical transported `map` endpoint.
This uses only the generic additive equivalence law. -/
theorem smallHilbertTowerMiddleNormSubgroup_eq_map :
    smallHilbertTowerMiddleNormSubgroup K L =
      (smallHilbertClassFieldNormSubgroup (K := E)).toAddSubgroup.map
        (rationalAbstractFixedFieldIdeleClassEquivFixed
          L.field
          (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)).toAddMonoidHom := by
  exact addSubgroup_comap_symm_eq_map
    (smallHilbertClassFieldNormSubgroup (K := E)).toAddSubgroup
    (rationalAbstractFixedFieldIdeleClassEquivFixed L.field
      (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L))

@[reducible]
 noncomputable def
    smallHilbertTowerNormAmbientAlgebra :
    Algebra E N :=
  closedFiniteIndexNormAmbientCanonicalBaseAlgebra E
    (smallHilbertClassFieldNormSubgroup (K := E))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := E))

attribute [local instance] smallHilbertTowerNormAmbientAlgebra

@[reducible]
 noncomputable def
    smallHilbertTowerNormAmbientSMul :
    SMul E N :=
  Algebra.toSMul
    (self := smallHilbertTowerNormAmbientAlgebra K L)

@[reducible]
 noncomputable def
    smallHilbertTowerNormAmbientModule :
    Module E N :=
  @Algebra.toModule E N _ _
    (smallHilbertTowerNormAmbientAlgebra K L)

 theorem
    smallHilbertTowerNormAmbientScalarTower :
    @IsScalarTower ℚ E N
      (Algebra.toSMul (R := ℚ) (A := E))
      (smallHilbertTowerNormAmbientSMul K L)
      (Algebra.toSMul (R := ℚ) (A := N)) := by
  exact IsScalarTower.of_algebraMap_eq'
    (R := ℚ) (S := E) (A := N)
    (RingHom.ext_rat (algebraMap ℚ N)
      ((algebraMap E N).comp (algebraMap ℚ E)))

 noncomputable def
    smallHilbertTowerNormAmbientAlgHom :
    E →ₐ[ℚ] N :=
  { toRingHom := algebraMap E N
    commutes' := fun r =>
      (RingHom.congr_fun
        (RingHom.ext_rat
          ((algebraMap E N).comp (algebraMap ℚ E))
          (algebraMap ℚ N)) r) }

 theorem smallHilbertTowerNormAmbientAlgHom_apply
    (x : E) :
    smallHilbertTowerNormAmbientAlgHom K L x =
      algebraMap E N x := by
  rfl

theorem
    smallHilbertTowerNormAmbientIsGalois :
    IsGalois E N := by
  unfold smallHilbertClassFieldNormAmbient
    closedFiniteIndexClassFieldNormAmbient
  exact
    closedFiniteIndexNormAmbientIsGalois
      (smallHilbertClassFieldNormSubgroup (K := E))
      (smallHilbertClassFieldNormSubgroup_isClosed (K := E))

attribute [local instance] smallHilbertTowerNormAmbientIsGalois

 noncomputable def
    smallHilbertNormNeighborhoodForwardAlignment :
    SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ := by
  let j₀ : N →ₐ[ℚ] SeparableClosure ℚ :=
    numberFieldSeparableClosureEmbedding N
  let i₀ : E →ₐ[ℚ] SeparableClosure ℚ :=
    j₀.comp (smallHilbertTowerNormAmbientAlgHom K L)
  exact
    AlgEquiv.ofBijective
      (i₀.liftNormal (SeparableClosure ℚ))
      (AlgHom.normal_bijective
        ℚ (SeparableClosure ℚ) (SeparableClosure ℚ) _)

/-- The separable-closure automorphism which aligns an arbitrary chosen
embedding of the norm-neighbourhood field with the already embedded
middle field. -/
 noncomputable def
    smallHilbertNormNeighborhoodAlignment :
    SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ :=
  (smallHilbertNormNeighborhoodForwardAlignment K L).symm

@[simp]
private theorem smallHilbertNormNeighborhoodForwardAlignment_apply
    (x : E) :
    smallHilbertNormNeighborhoodForwardAlignment K L
        (x : SeparableClosure ℚ) =
      (numberFieldSeparableClosureEmbedding N)
        (algebraMap E N x) := by
  let j₀ : N →ₐ[ℚ] SeparableClosure ℚ :=
    numberFieldSeparableClosureEmbedding N
  let i₀ : E →ₐ[ℚ] SeparableClosure ℚ :=
    j₀.comp (smallHilbertTowerNormAmbientAlgHom K L)
  dsimp only [smallHilbertNormNeighborhoodForwardAlignment,
    AlgEquiv.ofBijective_apply]
  calc
    _ = i₀ x := by
      simpa only [IntermediateField.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply] using
        i₀.liftNormal_commutes (SeparableClosure ℚ) x
    _ = j₀ (algebraMap E N x) := by
      change
        j₀ (smallHilbertTowerNormAmbientAlgHom K L x) =
          j₀ (algebraMap E N x)
      exact congrArg j₀
        (smallHilbertTowerNormAmbientAlgHom_apply K L x)

/-- A controlled embedding of the concrete finite Galois norm
neighbourhood.  Its restriction to the middle field is the literal
inclusion of that fixed field in `SeparableClosure ℚ`. -/
 noncomputable def
    smallHilbertNormNeighborhoodEmbedding :
    N →ₐ[ℚ] SeparableClosure ℚ :=
  (smallHilbertNormNeighborhoodAlignment K L).toAlgHom.comp
    (numberFieldSeparableClosureEmbedding N)

@[simp]
private theorem smallHilbertNormNeighborhoodEmbedding_algebraMap
    (x : E) :
    smallHilbertNormNeighborhoodEmbedding K L
        (algebraMap E N x) =
      (x : SeparableClosure ℚ) := by
  change
    (smallHilbertNormNeighborhoodForwardAlignment K L).symm
        ((numberFieldSeparableClosureEmbedding N)
          (algebraMap E N x)) =
      (x : SeparableClosure ℚ)
  rw [← smallHilbertNormNeighborhoodForwardAlignment_apply K L x]
  exact
    (smallHilbertNormNeighborhoodForwardAlignment K L).symm_apply_apply _

 abbrev smallHilbertNormNeighborhoodEmbeddedBase :
    ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  closedFixingSubgroup ℚ (SeparableClosure ℚ)
    (AlgHom.fieldRange
      ((smallHilbertNormNeighborhoodEmbedding K L).comp
        (smallHilbertTowerNormAmbientAlgHom K L)))

 abbrev smallHilbertNormNeighborhoodEmbeddedField :
    ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  closedFixingSubgroup ℚ (SeparableClosure ℚ)
    (AlgHom.fieldRange
      (smallHilbertNormNeighborhoodEmbedding K L))

private theorem smallHilbertNormNeighborhoodEmbeddedField_le_base :
    (smallHilbertNormNeighborhoodEmbeddedField K L).toSubgroup ≤
      (smallHilbertNormNeighborhoodEmbeddedBase K L).toSubgroup := by
  change
    (AlgHom.fieldRange
        (smallHilbertNormNeighborhoodEmbedding K L)).fixingSubgroup ≤
      (AlgHom.fieldRange
        ((smallHilbertNormNeighborhoodEmbedding K L).comp
          (smallHilbertTowerNormAmbientAlgHom K L))).fixingSubgroup
  apply
    (AlgHom.fieldRange
      ((smallHilbertNormNeighborhoodEmbedding K L).comp
        (smallHilbertTowerNormAmbientAlgHom K L))).fixingSubgroup_le
  exact
    AlgHom.range_comp_le_range
      (smallHilbertTowerNormAmbientAlgHom K L)
      (smallHilbertNormNeighborhoodEmbedding K L)

 theorem smallHilbertNormNeighborhoodEmbeddedBase_eq :
    smallHilbertNormNeighborhoodEmbeddedBase K L = L.field := by
  have hi :
      (smallHilbertNormNeighborhoodEmbedding K L).comp
          (smallHilbertTowerNormAmbientAlgHom K L) =
        (abstractFixedField ℚ (SeparableClosure ℚ) L.field).val := by
    apply AlgHom.ext
    intro x
    change smallHilbertNormNeighborhoodEmbedding K L
      (smallHilbertTowerNormAmbientAlgHom K L x) = (x : SeparableClosure ℚ)
    rw [smallHilbertTowerNormAmbientAlgHom_apply K L x]
    exact smallHilbertNormNeighborhoodEmbedding_algebraMap K L x
  change
    closedFixingSubgroup ℚ (SeparableClosure ℚ)
        (AlgHom.fieldRange
          ((smallHilbertNormNeighborhoodEmbedding K L).comp
            (smallHilbertTowerNormAmbientAlgHom K L))) =
      L.field
  rw [hi, IntermediateField.fieldRange_val]
  exact
    closedFixingSubgroup_abstractFixedField_eq
      ℚ (SeparableClosure ℚ) L.field

 noncomputable def
    smallHilbertNormNeighborhoodSeparableClosureEquiv :
    let j := smallHilbertNormNeighborhoodEmbedding K L
    let i := j.comp (smallHilbertTowerNormAmbientAlgHom K L)
    let : Algebra E (SeparableClosure ℚ) :=
      i.toRingHom.toAlgebra
    SeparableClosure E ≃ₐ[E] SeparableClosure ℚ := by
  intro j i alg
  let : @IsScalarTower ℚ E (SeparableClosure ℚ)
      (Algebra.toSMul (R := ℚ) (A := E))
      alg.toSMul
      (Algebra.toSMul (R := ℚ) (A := SeparableClosure ℚ)) :=
    IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  let : IsSepClosure E (SeparableClosure ℚ) :=
    ⟨IsSepClosure.sep_closed ℚ,
      Algebra.isSeparable_tower_top_of_isSeparable
        ℚ E (SeparableClosure ℚ)⟩
  exact
    IsSepClosure.equiv E
      (SeparableClosure E) (SeparableClosure ℚ)

 noncomputable def
    smallHilbertFiniteGaloisNormNeighborhoodRaw :
    FiniteGaloisSubextension
      (smallHilbertNormNeighborhoodEmbeddedBase K L) := by
  let : @IsScalarTower ℚ E N
      (Algebra.toSMul (R := ℚ) (A := E))
      (smallHilbertTowerNormAmbientSMul K L)
      (Algebra.toSMul (R := ℚ) (A := N)) :=
    smallHilbertTowerNormAmbientScalarTower K L
  let j : N →ₐ[ℚ] SeparableClosure ℚ :=
    smallHilbertNormNeighborhoodEmbedding K L
  let i : E →ₐ[ℚ] SeparableClosure ℚ :=
    j.comp (IsScalarTower.toAlgHom ℚ E N)
  let B : ClosedSubgroup (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
    closedFixingSubgroup ℚ (SeparableClosure ℚ) i.fieldRange
  let T : ClosedSubgroup (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
    smallHilbertNormNeighborhoodEmbeddedField K L
  have hTB : T.toSubgroup ≤ B.toSubgroup := by
    change j.fieldRange.fixingSubgroup ≤ i.fieldRange.fixingSubgroup
    apply i.fieldRange.fixingSubgroup_le
    exact AlgHom.range_comp_le_range (IsScalarTower.toAlgHom ℚ E N) j
  let raw : FiniteGaloisSubextension B := {
    field := T
    below := hTB
    normal := ambientEmbeddedExtensionSubgroup_normal ℚ E N j
      (smallHilbertNormNeighborhoodSeparableClosureEquiv K L)
    finite := ambientEmbeddedExtensionQuotient_finite ℚ E N j
      (smallHilbertNormNeighborhoodSeparableClosureEquiv K L) }
  have hi : IsScalarTower.toAlgHom ℚ E N =
      smallHilbertTowerNormAmbientAlgHom K L := by
    apply AlgHom.ext
    intro x
    exact (IsScalarTower.toAlgHom_apply ℚ E N x).trans
      (smallHilbertTowerNormAmbientAlgHom_apply K L x).symm
  have hB : B = smallHilbertNormNeighborhoodEmbeddedBase K L :=
    congrArg
      (fun f : E →ₐ[ℚ] N =>
        closedFixingSubgroup ℚ (SeparableClosure ℚ) (j.comp f).fieldRange) hi
  exact hB ▸ raw

 noncomputable def rebaseFiniteGaloisSubextension
    {G : Type} [Group G] [TopologicalSpace G]
    {B B' : ClosedSubgroup G} (h : B = B')
    (P : FiniteGaloisSubextension B) :
    FiniteGaloisSubextension B' :=
  h ▸ P

@[simp]
private theorem rebaseFiniteGaloisSubextension_field
    {G : Type} [Group G] [TopologicalSpace G]
    {B B' : ClosedSubgroup G} (h : B = B')
    (P : FiniteGaloisSubextension B) :
    (rebaseFiniteGaloisSubextension h P).field = P.field := by
  cases h
  rfl

private theorem
    rebaseRationalFiniteGaloisSubextension_fixedField_eq
    {B B' : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)}
    (h : B = B') (P : FiniteGaloisSubextension B) :
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (rebaseFiniteGaloisSubextension h P).below).restrictScalars ℚ =
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
          P.below).restrictScalars ℚ := by
  cases h
  rfl

/-- An actual finite Galois norm neighbourhood over the literal
first-stage subgroup.  It is produced by the finite-index Kummer
construction and the controlled embedding above. -/
noncomputable def smallHilbertFiniteGaloisNormNeighborhood :
    FiniteGaloisSubextension L.field :=
  rebaseFiniteGaloisSubextension
    (smallHilbertNormNeighborhoodEmbeddedBase_eq K L)
    (smallHilbertFiniteGaloisNormNeighborhoodRaw K L)

/-- The abstract norm subgroup of the chosen neighbourhood, pinned to the
literal middle-field carrier. -/
noncomputable def smallHilbertFiniteGaloisNormNeighborhoodNormSubgroup :
    AddSubgroup
      (ambientFixedAddSubgroup
        rationalIdeleClassRepresentation L.field) :=
  (smallHilbertFiniteGaloisNormNeighborhood K L).normSubgroup
    rationalIdeleClassRepresentation

 noncomputable abbrev
    smallHilbertFiniteGaloisNormNeighborhoodTopField : Type :=
  abstractRelativeFixedField ℚ (SeparableClosure ℚ)
    (smallHilbertFiniteGaloisNormNeighborhood K L).below

local notation "E₂" =>
  smallHilbertFiniteGaloisNormNeighborhoodTopField K L

 noncomputable instance
    smallHilbertFiniteGaloisNormNeighborhoodQuotientFinite :
    Finite
      (L.field.toSubgroup ⧸
        extensionSubgroup L.field
          (smallHilbertFiniteGaloisNormNeighborhood K L).field
          (smallHilbertFiniteGaloisNormNeighborhood K L).below) :=
  (smallHilbertFiniteGaloisNormNeighborhood K L).finite

 noncomputable instance
    smallHilbertFiniteGaloisNormNeighborhoodFiniteDimensional :
    FiniteDimensional E E₂ :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) L.field
    (smallHilbertFiniteGaloisNormNeighborhood K L).field
    (smallHilbertFiniteGaloisNormNeighborhood K L).below
    inferInstance inferInstance

 noncomputable instance
    smallHilbertFiniteGaloisNormNeighborhoodScalarTower :
    IsScalarTower ℚ E E₂ :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

 noncomputable instance
    smallHilbertFiniteGaloisNormNeighborhoodAbsoluteFiniteDimensional :
    FiniteDimensional ℚ E₂ :=
  FiniteDimensional.trans ℚ E E₂

 noncomputable instance
    smallHilbertFiniteGaloisNormNeighborhoodNumberField :
    NumberField E₂ :=
  NumberField.of_module_finite ℚ E₂

 noncomputable instance
    smallHilbertFiniteGaloisNormNeighborhoodIsGalois :
    IsGalois E E₂ :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ) L.field
    (smallHilbertFiniteGaloisNormNeighborhood K L).field
    (smallHilbertFiniteGaloisNormNeighborhood K L).below
    (smallHilbertFiniteGaloisNormNeighborhood K L).normal

 theorem
    smallHilbertFiniteGaloisNormNeighborhood_fixedField_eq_range :
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (smallHilbertFiniteGaloisNormNeighborhood K L).below).restrictScalars ℚ =
        AlgHom.fieldRange
          (smallHilbertNormNeighborhoodEmbedding K L) := by
  rw [show
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (smallHilbertFiniteGaloisNormNeighborhood K L).below).restrictScalars ℚ =
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
          (smallHilbertFiniteGaloisNormNeighborhoodRaw K L).below).restrictScalars ℚ
    from
      rebaseRationalFiniteGaloisSubextension_fixedField_eq
        (smallHilbertNormNeighborhoodEmbeddedBase_eq K L)
        (smallHilbertFiniteGaloisNormNeighborhoodRaw K L)]
  exact
    InfiniteGalois.fixedField_fixingSubgroup
      (AlgHom.fieldRange
        (smallHilbertNormNeighborhoodEmbedding K L))

 noncomputable def
    smallHilbertFiniteGaloisNormNeighborhoodTopEquiv :
    N ≃ₐ[ℚ]
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (smallHilbertFiniteGaloisNormNeighborhood K L).below).restrictScalars ℚ :=
  (smallHilbertNormNeighborhoodEmbedding K L).equivFieldRange.trans
    (IntermediateField.equivOfEq
      (smallHilbertFiniteGaloisNormNeighborhood_fixedField_eq_range
        K L).symm)

@[simp]
 theorem
    smallHilbertFiniteGaloisNormNeighborhoodTopEquiv_algebraMap
    (x : E) :
    smallHilbertFiniteGaloisNormNeighborhoodTopEquiv K L
        (algebraMap E N x) =
      algebraMap E
        E₂ x := by
  apply Subtype.ext
  change
    smallHilbertNormNeighborhoodEmbedding K L
        (algebraMap E N x) =
      (x : SeparableClosure ℚ)
  exact smallHilbertNormNeighborhoodEmbedding_algebraMap K L x

 noncomputable def
    smallHilbertFiniteGaloisNormNeighborhoodRelativeTopEquiv :
    N ≃ₐ[E] E₂ := {
  smallHilbertFiniteGaloisNormNeighborhoodTopEquiv K L with
  commutes' := fun x =>
    smallHilbertFiniteGaloisNormNeighborhoodTopEquiv_algebraMap
      K L x }

private theorem
    smallHilbertFiniteGaloisNormNeighborhood_ordinaryNorm_le :
    (_root_.ideleClassNorm E N).range ≤
      smallHilbertClassFieldNormSubgroup (K := E) := by
  simpa only [smallHilbertClassFieldNormAmbient] using
    (closedFiniteIndexClassFieldNormAmbient_normRange_le
      (K := E) (smallHilbertClassFieldNormSubgroup (K := E))
      (smallHilbertClassFieldNormSubgroup_isClosed (K := E)))

private theorem
    smallHilbertFiniteGaloisNormNeighborhood_ordinaryNormRange_eq :
    (_root_.ideleClassNorm E N).range =
      (_root_.ideleClassNorm E E₂).range := by
  simpa only [ordinaryIdeleClassNorm_range_eq_relative] using
    (ideleClassNorm_range_algEquiv
      (K := E)
      (smallHilbertFiniteGaloisNormNeighborhoodRelativeTopEquiv
        K L)).symm

private theorem
    smallHilbertFiniteGaloisNormNeighborhood_abstractNormMap_eq :
    ((smallHilbertFiniteGaloisNormNeighborhood K L).normSubgroup
        rationalIdeleClassRepresentation).map
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            L.field
            (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)).symm.toAddMonoidHom =
      (_root_.ideleClassNorm E E₂).range.toAddSubgroup := by
  change
    (finiteNormSubgroup rationalIdeleClassRepresentation
      L.field
      (smallHilbertFiniteGaloisNormNeighborhood K L).field
      (smallHilbertFiniteGaloisNormNeighborhood K L).below).map
        (rationalAbstractFixedFieldIdeleClassEquivFixed
          L.field
          (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)).symm.toAddMonoidHom =
      (_root_.ideleClassNorm E E₂).range.toAddSubgroup
  exact
    (map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
      L.field
      (smallHilbertFiniteGaloisNormNeighborhood K L).field
      (smallHilbertFiniteGaloisNormNeighborhood K L).below
      (smallHilbertFiniteGaloisNormNeighborhood K L).normal)

/-- The abstract norm map lands directly in the ordinary norm range of the
chosen neighbourhood.  Composing the two named subgroup equalities here
keeps downstream membership proofs pointwise. -/
private theorem
    smallHilbertFiniteGaloisNormNeighborhood_abstractNormMap_eq_ordinaryNormRange :
    ((smallHilbertFiniteGaloisNormNeighborhood K L).normSubgroup
        rationalIdeleClassRepresentation).map
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            L.field
            (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)).symm.toAddMonoidHom =
      (_root_.ideleClassNorm E N).range.toAddSubgroup :=
  (smallHilbertFiniteGaloisNormNeighborhood_abstractNormMap_eq K L).trans
    (congrArg Subgroup.toAddSubgroup
      (smallHilbertFiniteGaloisNormNeighborhood_ordinaryNormRange_eq K L).symm)

/-- Pointwise form of the combined norm-range equality. -/
private theorem
    smallHilbertFiniteGaloisNormNeighborhood_abstractNormMap_mem_ordinaryNormRange
    (a : Additive (IdeleClassGroup E))
    (ha :
      a ∈ ((smallHilbertFiniteGaloisNormNeighborhood K L).normSubgroup
        rationalIdeleClassRepresentation).map
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            L.field
            (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)).symm.toAddMonoidHom) :
    a ∈ (_root_.ideleClassNorm E N).range.toAddSubgroup :=
  (le_of_eq
    (smallHilbertFiniteGaloisNormNeighborhood_abstractNormMap_eq_ordinaryNormRange
      K L)) ha

/-- The actual finite Galois norm neighbourhood has abstract norm
subgroup contained in the canonical small-Hilbert subgroup of the
middle fixed field.  This is the source-producing norm-topology input;
no norm-openness premise is assumed. -/
theorem smallHilbertFiniteGaloisNormNeighborhood_normSubgroup_le :
    ∀ a : ambientFixedAddSubgroup
        rationalIdeleClassRepresentation L.field,
      a ∈ smallHilbertFiniteGaloisNormNeighborhoodNormSubgroup K L →
        a ∈ smallHilbertTowerMiddleNormSubgroup K L := by
  intro a ha
  change
    a ∈ (smallHilbertFiniteGaloisNormNeighborhood K L).normSubgroup
      rationalIdeleClassRepresentation at ha
  have haMap :
      (rationalAbstractFixedFieldIdeleClassEquivFixed
          L.field
          (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)).symm a ∈
        ((smallHilbertFiniteGaloisNormNeighborhood K L).normSubgroup
          rationalIdeleClassRepresentation).map
            (rationalAbstractFixedFieldIdeleClassEquivFixed
              L.field
              (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)).symm.toAddMonoidHom :=
    ⟨a, ha, rfl⟩
  have haOrdinary :
      (rationalAbstractFixedFieldIdeleClassEquivFixed L.field
        (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)).symm a ∈
        (_root_.ideleClassNorm E N).range.toAddSubgroup :=
    smallHilbertFiniteGaloisNormNeighborhood_abstractNormMap_mem_ordinaryNormRange
      K L _ haMap
  exact smallHilbertFiniteGaloisNormNeighborhood_ordinaryNorm_le K L haOrdinary

/-- The canonical small-Hilbert subgroup of the actual middle fixed
field is open in the genuine norm topology. -/
theorem smallHilbertNormSubgroupInRationalClassFormation_isNormOpen :
    IsNormOpen rationalIdeleClassRepresentation L.field
      (smallHilbertTowerMiddleNormSubgroup K L :
        Set
          (ambientFixedAddSubgroup
            rationalIdeleClassRepresentation L.field)) := by
  rw [normTopology_addSubgroup_isOpen_iff]
  refine
    ⟨smallHilbertFiniteGaloisNormNeighborhood K L, ?_⟩
  change
    smallHilbertFiniteGaloisNormNeighborhoodNormSubgroup K L ≤
      smallHilbertTowerMiddleNormSubgroup K L
  exact smallHilbertFiniteGaloisNormNeighborhood_normSubgroup_le K L

/-- The second small Hilbert class field as an actual finite abelian
subextension of the literal first-stage field. -/
noncomputable def secondSmallHilbertClassFieldSubextension :
    FiniteAbelianSubextension L.field := by
  let H : FiniteAbelianSubextension.NormOpenAddSubgroup
      rationalIdeleClassRepresentation L.field :=
    ⟨smallHilbertTowerMiddleNormSubgroup K L,
      smallHilbertNormSubgroupInRationalClassFormation_isNormOpen K L⟩
  exact
    Classical.choose
      (FiniteAbelianSubextension.normSubgroupMap_surjective
        rationalCyclotomicIdeleClassValuationData
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
        (smallHilbertTowerMiddleFiniteAbstractField K L) H)

/-- The second-stage extension realizes exactly the canonical
small-Hilbert norm subgroup of the actual middle field. -/
@[simp]
theorem secondSmallHilbertClassFieldSubextension_normSubgroup :
    (secondSmallHilbertClassFieldSubextension K L).normSubgroup
        rationalIdeleClassRepresentation =
      smallHilbertTowerMiddleNormSubgroup K L := by
  let H : FiniteAbelianSubextension.NormOpenAddSubgroup
      rationalIdeleClassRepresentation L.field :=
    ⟨smallHilbertTowerMiddleNormSubgroup K L,
      smallHilbertNormSubgroupInRationalClassFormation_isNormOpen K L⟩
  have h :=
    Classical.choose_spec
      (FiniteAbelianSubextension.normSubgroupMap_surjective
        rationalCyclotomicIdeleClassValuationData
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
        (smallHilbertTowerMiddleFiniteAbstractField K L) H)
  exact congrArg Subtype.val h

 noncomputable abbrev secondSmallHilbertClassFieldTopField : Type :=
  abstractRelativeFixedField ℚ (SeparableClosure ℚ)
    (secondSmallHilbertClassFieldSubextension K L).below

local notation "T₂" => secondSmallHilbertClassFieldTopField K L

 noncomputable instance
    secondSmallHilbertClassFieldSubextensionQuotientFinite :
    Finite
      (L.field.toSubgroup ⧸
        extensionSubgroup L.field
          (secondSmallHilbertClassFieldSubextension K L).field
          (secondSmallHilbertClassFieldSubextension K L).below) :=
  (secondSmallHilbertClassFieldSubextension K L).finite

 noncomputable instance
    secondSmallHilbertClassFieldTopFiniteDimensional :
    FiniteDimensional E T₂ :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) L.field
    (secondSmallHilbertClassFieldSubextension K L).field
    (secondSmallHilbertClassFieldSubextension K L).below
    inferInstance inferInstance

 noncomputable instance
    secondSmallHilbertClassFieldTopScalarTower :
    IsScalarTower ℚ E T₂ :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

 noncomputable instance
    secondSmallHilbertClassFieldTopAbsoluteFiniteDimensional :
    FiniteDimensional ℚ T₂ :=
  FiniteDimensional.trans ℚ E T₂

 noncomputable instance
    secondSmallHilbertClassFieldTopNumberField :
    NumberField T₂ :=
  NumberField.of_module_finite ℚ T₂

 noncomputable instance
    secondSmallHilbertClassFieldTopIsGalois :
    IsGalois E T₂ :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ) L.field
    (secondSmallHilbertClassFieldSubextension K L).field
    (secondSmallHilbertClassFieldSubextension K L).below
    (secondSmallHilbertClassFieldSubextension K L).normal

private theorem
    secondSmallHilbertClassFieldSubextension_abstractNormMap_eq_actualNormRange :
    ((secondSmallHilbertClassFieldSubextension K L).normSubgroup
        rationalIdeleClassRepresentation).map
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            L.field
            (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)).symm.toAddMonoidHom =
      (_root_.ideleClassNorm E T₂).range.toAddSubgroup := by
  change
    (finiteNormSubgroup rationalIdeleClassRepresentation
        L.field
        (secondSmallHilbertClassFieldSubextension K L).field
        (secondSmallHilbertClassFieldSubextension K L).below).map
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            L.field
            (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)).symm.toAddMonoidHom =
      (_root_.ideleClassNorm E T₂).range.toAddSubgroup
  exact
    map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
      L.field
      (secondSmallHilbertClassFieldSubextension K L).field
      (secondSmallHilbertClassFieldSubextension K L).below
      (secondSmallHilbertClassFieldSubextension K L).normal

private theorem
    secondSmallHilbertClassFieldSubextension_abstractNormMap_eq_smallHilbertNormSubgroup :
    ((secondSmallHilbertClassFieldSubextension K L).normSubgroup
        rationalIdeleClassRepresentation).map
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            L.field
            (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)).symm.toAddMonoidHom =
      (smallHilbertClassFieldNormSubgroup (K := E)).toAddSubgroup := by
  let e : Additive (IdeleClassGroup E) ≃+
      ambientFixedAddSubgroup rationalIdeleClassRepresentation L.field :=
    rationalAbstractFixedFieldIdeleClassEquivFixed L.field
      (hfinite := smallHilbertTowerMiddleAbstractQuotientFinite K L)
  let H : AddSubgroup (Additive (IdeleClassGroup E)) :=
    (smallHilbertClassFieldNormSubgroup (K := E)).toAddSubgroup
  let back : AddSubgroup
      (ambientFixedAddSubgroup rationalIdeleClassRepresentation L.field) →
      AddSubgroup (Additive (IdeleClassGroup E)) :=
    fun n => n.map e.symm.toAddMonoidHom
  have hNorm :
      back ((secondSmallHilbertClassFieldSubextension K L).normSubgroup
        rationalIdeleClassRepresentation) =
      back (smallHilbertTowerMiddleNormSubgroup K L) :=
    congrArg back (secondSmallHilbertClassFieldSubextension_normSubgroup K L)
  have hCancel : back (smallHilbertTowerMiddleNormSubgroup K L) = H :=
    AddSubgroup.map_comap_eq_self_of_surjective e.symm.surjective H
  exact hNorm.trans hCancel

/-- The actual second small Hilbert class field has exactly the intrinsic
small-Hilbert norm range over the literal middle fixed field. -/
@[simp]
theorem secondSmallHilbertClassFieldSubextension_ideleClassNorm_range :
    (_root_.ideleClassNorm E T₂).range =
      smallHilbertClassFieldNormSubgroup (K := E) := by
  apply Subgroup.toAddSubgroup.injective
  exact
    (secondSmallHilbertClassFieldSubextension_abstractNormMap_eq_actualNormRange
      K L).symm.trans
      (secondSmallHilbertClassFieldSubextension_abstractNormMap_eq_smallHilbertNormSubgroup
        K L)

/-- Compatibility of the typed middle endpoint with the canonical endpoint
used by the conjugation API. -/
theorem smallHilbertTowerMiddleNormSubgroup_eq_conjugationEndpoint :
    smallHilbertTowerMiddleNormSubgroup K L =
      smallHilbertNormSubgroupInRationalClassFormation
        (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field := by
  have hField :
      (L.toFiniteGaloisExtension.toFiniteAbstractFieldExtension).field.field =
        L.field := by
    rfl
  unfold smallHilbertNormSubgroupInRationalClassFormation
  cases hField
  exact smallHilbertTowerMiddleNormSubgroup_eq_map K L

end RationalFixedField

section ActualTower

variable (K : Type) [Field K] [NumberField K]

/-- The actual second small Hilbert class field over the selected first
small Hilbert class field of `K`. -/
noncomputable def smallHilbertTowerSecondSubextension :
    FiniteAbelianSubextension
      (smallHilbertClassFieldSubextension K).field :=
  secondSmallHilbertClassFieldSubextension
    (numberFieldTowerFiniteAbstractField K
      (smallHilbertClassFieldNormAmbient K))
    (smallHilbertClassFieldSubextension K)

/-- Exact norm-subgroup equation for the actual second stage. -/
@[simp]
theorem smallHilbertTowerSecondSubextension_normSubgroup :
    (smallHilbertTowerSecondSubextension K).normSubgroup
        rationalIdeleClassRepresentation =
      smallHilbertTowerMiddleNormSubgroup
        (numberFieldTowerFiniteAbstractField K
          (smallHilbertClassFieldNormAmbient K))
        (smallHilbertClassFieldSubextension K) :=
  secondSmallHilbertClassFieldSubextension_normSubgroup
    (numberFieldTowerFiniteAbstractField K
      (smallHilbertClassFieldNormAmbient K))
    (smallHilbertClassFieldSubextension K)

/-- The actual two-stage small Hilbert tower, packaged as a finite
Galois subextension of the original selected base subgroup. -/
noncomputable def smallHilbertTowerGaloisRealization :
    FiniteGaloisSubextension
      (smallHilbertClassFieldBaseSubgroup K) :=
  smallHilbertClassFieldGaloisSubextension
    (numberFieldTowerFiniteAbstractField K
      (smallHilbertClassFieldNormAmbient K))
    (smallHilbertClassFieldSubextension K)
    (smallHilbertTowerSecondSubextension K)
    ((smallHilbertTowerSecondSubextension_normSubgroup K).trans
      (smallHilbertTowerMiddleNormSubgroup_eq_conjugationEndpoint
        (numberFieldTowerFiniteAbstractField K
          (smallHilbertClassFieldNormAmbient K))
        (smallHilbertClassFieldSubextension K)))

end ActualTower

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end
