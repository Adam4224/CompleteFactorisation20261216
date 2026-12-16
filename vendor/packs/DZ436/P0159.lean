-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0142
public import DZ436.P0138
public import DZ436.P0145
public import DZ436.P0122
public import DZ436.P0157
public import DZ436.P0119
public import DZ436.P0116
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import DZ436.P0073
public import DZ436.P0058
public import DZ436.P0153
public import DZ436.P0155
public import DZ436.P0096
public import DZ436.P0135
public import DZ436.P0106
public import DZ436.P0151
public import DZ436.P0146
public import DZ436.P0150

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.KummerNormDescent
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Descent of power-local-unit idèle subgroups

For a finite extension `L / K`, the norm of a local `n`-th power is again
an `n`-th power.  At a finite place outside a prescribed support, the norm
of an integral unit is an integral unit.  Combining these statements over
all places above a place of `K` shows that the ordinary idèle norm carries
the power-local-unit subgroup for the full inverse-image support on `L`
into the corresponding subgroup on `K`.

Passing to principal-idèle quotients gives the idèle-class norm descent
needed when a Kummer extension is first constructed after a finite base
extension and then viewed over the original number field.
-/

open scoped BigOperators NumberField NumberField.LiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open AlgebraicNumberTheory.Valuations
open GlobalClassFieldTheory.ClassFieldAxiom

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

/-- If `S'` is exactly the set of finite places of `L` above `S`, the
ordinary idèle norm carries the power-local-unit subgroup over `L` into
the corresponding subgroup over `K`. -/
theorem ideleNorm_mem_powerLocalUnitSubgroup_of_supports_above
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (S' : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ W : HeightOneSpectrum (𝓞 L),
      W ∈ S' ↔ _root_.finitePlaceBelow (K := K) W ∈ S)
    {a : IdeleGroup L}
    (ha :
      a ∈ idelePowerLocalUnitSubgroup (K := L) n S' ∅) :
    IdeleGroup.norm K L a ∈
      idelePowerLocalUnitSubgroup (K := K) n S ∅ := by
  classical
  rw [mem_idelePowerLocalUnitSubgroup_iff] at ha ⊢
  obtain ⟨haInfinite, haSupported, haAway⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · intro w
    let : ∀ W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = w},
        W.1.1.LiesOver w.1 :=
      fun W =>
        ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
    rw [IdeleGroup.infiniteComponent_norm_eq_prod]
    apply Subgroup.prod_mem
    intro W _
    obtain ⟨x, hx⟩ :=
      (MonoidHom.mem_range
        (G := W.1.Completionˣ)).mp
        (haInfinite W.1)
    apply
      (MonoidHom.mem_range
        (G := w.Completionˣ)).mpr
    refine
      ⟨LocalFieldTheory.normUnits
          w.Completion W.1.Completion x, ?_⟩
    rw [powMonoidHom_apply] at hx ⊢
    rw [← hx, map_pow]
  · intro v₀ hv₀
    let vK := HeightOneSpectrum.adicAbv K v₀
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v₀
    let eAbove :=
      finitePlaceExtensionEquivAbove
        (K := K) (L := L) v₀
    let :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    let : Fintype {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v₀} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
    let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v₀},
        Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
      fun W =>
        (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
    rw [IdeleGroup.finiteComponent_norm_eq_prod]
    apply Subgroup.prod_mem
    intro W _
    have hWS : W.1 ∈ S' :=
      (hS W.1).2 (by simpa only [W.2] using hv₀)
    obtain ⟨x, hx⟩ :=
      (MonoidHom.mem_range
        (G := (W.1.adicCompletion L)ˣ)).mp
        (haSupported W.1 hWS)
    apply
      (MonoidHom.mem_range
        (G := (v₀.adicCompletion K)ˣ)).mpr
    refine
      ⟨LocalFieldTheory.normUnits
          (v₀.adicCompletion K) (W.1.adicCompletion L) x, ?_⟩
    rw [powMonoidHom_apply] at hx ⊢
    rw [← hx, map_pow]
  · intro v₀ hv₀
    simp only [Finset.union_empty] at hv₀
    let vK := HeightOneSpectrum.adicAbv K v₀
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v₀
    let eAbove :=
      finitePlaceExtensionEquivAbove
        (K := K) (L := L) v₀
    let :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    let : Fintype {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v₀} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
    let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v₀},
        Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
      fun W =>
        (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
    rw [IdeleGroup.finiteComponent_norm_eq_prod]
    apply Subgroup.prod_mem
    intro W _
    have hWaway : W.1 ∉ S' := by
      intro hWS
      have hbelow := (hS W.1).1 hWS
      exact hv₀ (by simpa only [W.2] using hbelow)
    have hWunit :
        IdeleGroup.finiteComponent W.1 a ∈
          (W.1.adicCompletionIntegers L).units :=
      haAway W.1 (by
        simpa only [Finset.union_empty] using hWaway)
    let z : (W.1.adicCompletionIntegers L).units :=
      ⟨IdeleGroup.finiteComponent W.1 a, hWunit⟩
    simpa only [z, Subgroup.coe_subtype] using
      IdeleGroup.finitePlace_normUnits_mem_integerUnits
        (K := K) (L := L) v₀ W z

/-- Under exact compatibility of the finite supports, the ordinary
idèle-class norm maps the power-local-unit idèle-class subgroup over `L`
into the corresponding subgroup over `K`. -/
theorem ideleClassNorm_map_powerLocalUnitSubgroup_le_of_supports_above
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (S' : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ W : HeightOneSpectrum (𝓞 L),
      W ∈ S' ↔ _root_.finitePlaceBelow (K := K) W ∈ S) :
    (ideleClassPowerLocalUnitSubgroup (K := L) n S' ∅).map
        (_root_.ideleClassNorm K L) ≤
      ideleClassPowerLocalUnitSubgroup (K := K) n S ∅ := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨a, ha, rfl⟩ :=
    (mem_ideleClassPowerLocalUnitSubgroup_iff
      (K := L) n S' ∅ c).mp hc
  rw [_root_.ideleClassNorm_mk]
  exact
    (mem_ideleClassPowerLocalUnitSubgroup_iff
      (K := K) n S ∅ _).2
      ⟨IdeleGroup.norm K L a,
        ideleNorm_mem_powerLocalUnitSubgroup_of_supports_above
          (K := K) (L := L) n S S' hS ha,
        rfl⟩

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.CyclotomicKummerNormDescent
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Cyclotomic descent for full S-unit Kummer norms

This file implements the roots-of-unity descent in the existence proof of
global class field theory.  Starting from a finite seed of finite places of
`K`, it enlarges the seed just enough that its full inverse image in
`CyclotomicField n K` is a chosen Kummer norm support.  Thus the full
S-unit Kummer extension over the cyclotomic field has its concrete norm
subgroup described by Kummer theory, while the support is still exactly a
full inverse image and hence descends through the cyclotomic norm.

The final normal-closure step turns the resulting finite extension of `K`
into a genuine finite Galois extension without enlarging its norm subgroup.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

local instance cyclotomicKummerNormDescent_neZero
    (n : ℕ+) : NeZero (n : ℕ) :=
  ⟨n.ne_zero⟩

noncomputable local instance
    cyclotomicKummerNormDescent_cyclotomicFiniteDimensional
    (n : ℕ+) :
    FiniteDimensional K (CyclotomicField (n : ℕ) K) :=
  IsCyclotomicExtension.finiteDimensional
    {(n : ℕ)} K (CyclotomicField (n : ℕ) K)

noncomputable local instance
    cyclotomicKummerNormDescent_cyclotomicIsGalois
    (n : ℕ+) :
    IsGalois K (CyclotomicField (n : ℕ) K) :=
  IsCyclotomicExtension.isGalois
    {(n : ℕ)} K (CyclotomicField (n : ℕ) K)

private theorem cyclotomicKummerNormDescent_primitiveRoots_nonempty
    (n : ℕ+) :
    (primitiveRoots (n : ℕ)
      (CyclotomicField (n : ℕ) K)).Nonempty := by
  obtain ⟨ζ, hζ⟩ :=
    (CyclotomicField.isCyclotomicExtension (n : ℕ) K).exists_isPrimitiveRoot
      (Set.mem_singleton (n : ℕ)) n.ne_zero
  exact ⟨ζ, (mem_primitiveRoots n.pos).2 hζ⟩

private theorem cyclotomicKummerNormDescent_natCast_ne_zero
    (n : ℕ+) :
    ((n : ℕ) : CyclotomicField (n : ℕ) K) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr n.ne_zero

/-- A finite support on `K` whose full inverse image in
`CyclotomicField n K` contains the chosen Kummer norm support upstairs.

The construction first forms the chosen support above the prescribed
seed and then adds the places below it.  Taking all places above this enlarged
base support saturates every fibre without losing the largeness and exponent
support required by the full S-unit Kummer calculation. -/
noncomputable def cyclotomicKummerNormSupport
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  let C := CyclotomicField (n : ℕ) K
  let seedAbove :=
    finitePlacesAbove (K := K) (L := C) seed
  let canonicalAbove :=
    sUnitKummerNormSupport (K := C) n seedAbove
  exact seed ∪ canonicalAbove.image
    (fun W => finitePlaceBelow (K := K) W)

/-- The prescribed finite seed is contained in its cyclotomic Kummer norm
support. -/
theorem subset_cyclotomicKummerNormSupport
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    seed ⊆ cyclotomicKummerNormSupport (K := K) n seed := by
  classical
  intro v hv
  simp only [cyclotomicKummerNormSupport]
  exact Finset.mem_union_left _ hv

/-- All finite places of the cyclotomic field above the enlarged base
support.  This is the fibre-saturated support used by norm descent. -/
noncomputable def cyclotomicKummerNormSupportAbove
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset
      (HeightOneSpectrum
        (𝓞 (CyclotomicField (n : ℕ) K))) := by
  let C := CyclotomicField (n : ℕ) K
  exact finitePlacesAbove (K := K) (L := C)
    (cyclotomicKummerNormSupport (K := K) n seed)

/-- Membership in the upstairs support is exactly membership of the place
below in the enlarged base support. -/
@[simp]
theorem mem_cyclotomicKummerNormSupportAbove_iff
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K)))
    (W :
      HeightOneSpectrum
        (𝓞 (CyclotomicField (n : ℕ) K))) :
    W ∈ cyclotomicKummerNormSupportAbove (K := K) n seed ↔
      finitePlaceBelow (K := K) W ∈
        cyclotomicKummerNormSupport (K := K) n seed := by
  let C := CyclotomicField (n : ℕ) K
  simpa only [cyclotomicKummerNormSupportAbove] using
    (mem_finitePlacesAbove_iff
      (K := K) (L := C)
      (cyclotomicKummerNormSupport (K := K) n seed) W)

/-- The fibre-saturated support upstairs is already fixed by the chosen
Kummer-support enlargement. -/
theorem sUnitKummerNormSupport_cyclotomicKummerNormSupportAbove
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    sUnitKummerNormSupport
        (K := CyclotomicField (n : ℕ) K) n
        (cyclotomicKummerNormSupportAbove (K := K) n seed) =
      cyclotomicKummerNormSupportAbove (K := K) n seed := by
  classical
  let C := CyclotomicField (n : ℕ) K
  let seedAbove :=
    finitePlacesAbove (K := K) (L := C) seed
  let canonicalAbove :=
    sUnitKummerNormSupport (K := C) n seedAbove
  let baseSupport :=
    cyclotomicKummerNormSupport (K := K) n seed
  let saturatedAbove :=
    cyclotomicKummerNormSupportAbove (K := K) n seed
  have hcanonical :
      canonicalAbove ⊆ saturatedAbove := by
    intro W hW
    rw [show saturatedAbove =
      finitePlacesAbove (K := K) (L := C) baseSupport by
        rfl]
    rw [mem_finitePlacesAbove_iff]
    change finitePlaceBelow (K := K) W ∈
      seed ∪ canonicalAbove.image
        (fun V => finitePlaceBelow (K := K) V)
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨W, hW, rfl⟩)
  apply Finset.Subset.antisymm
  · intro W hW
    have hW' :
        (W ∈ saturatedAbove ∨
          W ∈ IdeleGroup.sufficientlyLargeFiniteSet (K := C)) ∨
          W ∈ chosenUnitFiniteSupport
            (K := C)
            (Units.mk0 ((n : ℕ) : C)
              (cyclotomicKummerNormDescent_natCast_ne_zero
                (K := K) n)) := by
      simpa only [sUnitKummerNormSupport, Finset.mem_union] using hW
    rcases hW' with (hWsat | hWlarge) | hWexp
    · exact hWsat
    · apply hcanonical
      simp only [canonicalAbove, sUnitKummerNormSupport,
        Finset.mem_union]
      exact Or.inl (Or.inr hWlarge)
    · apply hcanonical
      simp only [canonicalAbove, sUnitKummerNormSupport,
        Finset.mem_union]
      exact Or.inr hWexp
  · exact subset_sUnitKummerNormSupport
      (K := C) n saturatedAbove

/-- Enlarging a support by the cyclotomic Kummer requirements is
idempotent.  In particular, downstream neighbourhood arguments may choose a
support containing these requirements from the outset without a second
change of support. -/
@[simp]
theorem cyclotomicKummerNormSupport_idem
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    cyclotomicKummerNormSupport (K := K) n
        (cyclotomicKummerNormSupport (K := K) n seed) =
      cyclotomicKummerNormSupport (K := K) n seed := by
  classical
  let C := CyclotomicField (n : ℕ) K
  let S := cyclotomicKummerNormSupport (K := K) n seed
  let SAbove :=
    cyclotomicKummerNormSupportAbove (K := K) n seed
  have hstable :
      sUnitKummerNormSupport (K := C) n SAbove = SAbove := by
    simpa only [C, SAbove] using
      sUnitKummerNormSupport_cyclotomicKummerNormSupportAbove
        (K := K) n seed
  apply Finset.Subset.antisymm
  · intro v hv
    change v ∈
      S ∪
        (sUnitKummerNormSupport (K := C) n SAbove).image
          (fun W => finitePlaceBelow (K := K) W) at hv
    rcases Finset.mem_union.mp hv with hvS | hvAbove
    · exact hvS
    · rw [hstable] at hvAbove
      obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hvAbove
      exact
        (mem_cyclotomicKummerNormSupportAbove_iff
          (K := K) n seed W).mp hW
  · exact subset_cyclotomicKummerNormSupport (K := K) n S

/-- The actual full S-unit Kummer extension over the cyclotomic base,
formed inside its fixed separable closure and using the chosen enlargement
of the fibre-saturated support above `K`.  The preceding stability theorem
shows that this enlargement is equal to the fibre-saturated support; retaining
it in the definition keeps the extension definitionally aligned with the
exact Kummer norm-realization theorem. -/
noncomputable abbrev cyclotomicFullSUnitKummerExtension
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    IntermediateField
      (CyclotomicField (n : ℕ) K)
      (SeparableClosure (CyclotomicField (n : ℕ) K)) :=
  KummerTheory.fullSUnitKummerExtension
    (K := CyclotomicField (n : ℕ) K)
    (Omega := SeparableClosure (CyclotomicField (n : ℕ) K))
    n (sUnitKummerNormSupport
      (K := CyclotomicField (n : ℕ) K) n
      (cyclotomicKummerNormSupportAbove (K := K) n seed))

/-- The cyclotomic full S-unit Kummer extension is Galois over the
cyclotomic base. -/
theorem cyclotomicFullSUnitKummerExtension_isGalois
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    IsGalois
      (CyclotomicField (n : ℕ) K)
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) := by
  simpa only [cyclotomicFullSUnitKummerExtension] using
    (KummerTheory.fullSUnitKummerExtension_isGalois
      (K := CyclotomicField (n : ℕ) K)
      (Omega := SeparableClosure (CyclotomicField (n : ℕ) K))
      n (sUnitKummerNormSupport
        (K := CyclotomicField (n : ℕ) K) n
        (cyclotomicKummerNormSupportAbove (K := K) n seed)))

/-- The cyclotomic full S-unit Kummer extension is finite over the
cyclotomic base. -/
theorem cyclotomicFullSUnitKummerExtension_finiteDimensional
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    FiniteDimensional
      (CyclotomicField (n : ℕ) K)
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) := by
  let C := CyclotomicField (n : ℕ) K
  have hmu : (primitiveRoots (n : ℕ) C).Nonempty :=
    cyclotomicKummerNormDescent_primitiveRoots_nonempty
      (K := K) n
  have hnC : ((n : ℕ) : C) ≠ 0 :=
    cyclotomicKummerNormDescent_natCast_ne_zero
      (K := K) n
  simpa only [C, cyclotomicFullSUnitKummerExtension] using
    (KummerTheory.fullSUnitKummerExtension_finiteDimensional
      (K := C) (Omega := SeparableClosure C)
      n hnC hmu
      (sUnitKummerNormSupport (K := C) n
        (cyclotomicKummerNormSupportAbove (K := K) n seed)))

noncomputable local instance
    cyclotomicKummerNormDescent_kummerFiniteDimensional
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    FiniteDimensional
      (CyclotomicField (n : ℕ) K)
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  cyclotomicFullSUnitKummerExtension_finiteDimensional
    (K := K) n seed

/-- The Kummer layer is a number field via its finite extension of the
cyclotomic number field.  This is deliberately a named, non-instance boundary:
downstream base-tower instances must not make every `NumberField` search unfold
the full S-unit Kummer construction. -/
theorem cyclotomicKummerNormDescent_kummerNumberField
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    NumberField
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  NumberField.of_module_finite
    (CyclotomicField (n : ℕ) K)
    (cyclotomicFullSUnitKummerExtension (K := K) n seed)

/-- The expensive Kummer norm computation over the cyclotomic base, isolated
before the `K`-to-Kummer-field instance tower is introduced. -/
private theorem
    cyclotomicFullSUnitKummerExtension_cyclotomicNormRange
    (n : ℕ+)
    (hn : 1 < (n : ℕ))
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    let C := CyclotomicField (n : ℕ) K
    let S' := cyclotomicKummerNormSupportAbove (K := K) n seed
    let E := cyclotomicFullSUnitKummerExtension (K := K) n seed
    letI : NumberField E :=
      cyclotomicKummerNormDescent_kummerNumberField (K := K) n seed
    (_root_.ideleClassNorm C E).range =
      ideleClassPowerLocalUnitSubgroup (K := C) n S' ∅ := by
  classical
  dsimp only
  let C := CyclotomicField (n : ℕ) K
  let S' := cyclotomicKummerNormSupportAbove (K := K) n seed
  let E := cyclotomicFullSUnitKummerExtension (K := K) n seed
  let : NumberField E :=
    cyclotomicKummerNormDescent_kummerNumberField (K := K) n seed
  have hmu : (primitiveRoots (n : ℕ) C).Nonempty :=
    cyclotomicKummerNormDescent_primitiveRoots_nonempty
      (K := K) n
  have hstable :
      sUnitKummerNormSupport (K := C) n S' = S' := by
    simpa only [C, S'] using
      sUnitKummerNormSupport_cyclotomicKummerNormSupportAbove
        (K := K) n seed
  have hNormCanonical :
      (_root_.ideleClassNorm C E).range =
        ideleClassPowerLocalUnitSubgroup (K := C) n
          (sUnitKummerNormSupport (K := C) n S') ∅ := by
    simpa only [C, S', E, cyclotomicFullSUnitKummerExtension] using
      (fullSUnitKummerExtension_ideleClassNormRange_eq_powerLocalUnit
        (K := C) (Omega := SeparableClosure C)
        n hn hmu S')
  exact hNormCanonical.trans
    (congrArg
      (fun T => ideleClassPowerLocalUnitSubgroup (K := C) n T ∅)
      hstable)

@[reducible]
noncomputable local instance
    cyclotomicKummerNormDescent_kummerAlgebraOverBase
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    Algebra K
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  ((algebraMap
      (CyclotomicField (n : ℕ) K)
      (cyclotomicFullSUnitKummerExtension (K := K) n seed)).comp
    (algebraMap K (CyclotomicField (n : ℕ) K))).toAlgebra

@[reducible]
 noncomputable def
    cyclotomicKummerNormDescent_kummerSMulOverBase
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    SMul K
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  Algebra.toSMul
    (self := cyclotomicKummerNormDescent_kummerAlgebraOverBase
      (K := K) n seed)

@[reducible]
 noncomputable def
    cyclotomicKummerNormDescent_kummerModuleOverBase
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    Module K
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  Algebra.toModule

 theorem
    cyclotomicKummerNormDescent_kummerScalarTower
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    IsScalarTower K
      (CyclotomicField (n : ℕ) K)
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable local instance
    cyclotomicKummerNormDescent_kummerFiniteDimensionalOverBase
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    FiniteDimensional K
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  by
    let : IsScalarTower K
        (CyclotomicField (n : ℕ) K)
        (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
      cyclotomicKummerNormDescent_kummerScalarTower (K := K) n seed
    exact FiniteDimensional.trans K
      (CyclotomicField (n : ℕ) K)
      (cyclotomicFullSUnitKummerExtension (K := K) n seed)

/-- The norm range of the actual cyclotomic full S-unit Kummer extension,
viewed as a finite extension of `K`, lies in the power-local-unit subgroup
on the enlarged base support.  This is the pointwise tower-norm step in the
roots-of-unity descent. -/
theorem
    cyclotomicFullSUnitKummerExtension_ideleClassNormRange_le_powerLocalUnit
    (n : ℕ+)
    (hn : 1 < (n : ℕ))
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    let E := cyclotomicFullSUnitKummerExtension (K := K) n seed
    letI : NumberField E :=
      cyclotomicKummerNormDescent_kummerNumberField (K := K) n seed
    (_root_.ideleClassNorm K E).range ≤
      ideleClassPowerLocalUnitSubgroup
        (K := K) n
        (cyclotomicKummerNormSupport (K := K) n seed) ∅ := by
  classical
  dsimp only
  let C := CyclotomicField (n : ℕ) K
  let S := cyclotomicKummerNormSupport (K := K) n seed
  let S' := cyclotomicKummerNormSupportAbove (K := K) n seed
  let E := cyclotomicFullSUnitKummerExtension (K := K) n seed
  let : IsScalarTower K C E :=
    cyclotomicKummerNormDescent_kummerScalarTower (K := K) n seed
  let : NumberField E :=
    cyclotomicKummerNormDescent_kummerNumberField (K := K) n seed
  have hNormC :
      (_root_.ideleClassNorm C E).range =
        ideleClassPowerLocalUnitSubgroup (K := C) n S' ∅ :=
    cyclotomicFullSUnitKummerExtension_cyclotomicNormRange
      (K := K) n hn seed
  have hSupport :
      ∀ W : HeightOneSpectrum (𝓞 C),
        W ∈ S' ↔ finitePlaceBelow (K := K) W ∈ S := by
    intro W
    simpa only [C, S, S'] using
      (mem_cyclotomicKummerNormSupportAbove_iff
        (K := K) n seed W)
  rintro _ ⟨c, rfl⟩
  rw [← ordinaryIdeleClassNorm_tower
    (K := K) (M := C) (L := E) c]
  apply
    (ideleClassNorm_map_powerLocalUnitSubgroup_le_of_supports_above
      (K := K) (L := C) n S S' hSupport)
  refine ⟨_root_.ideleClassNorm C E c, ?_, rfl⟩
  rw [← hNormC]
  exact ⟨c, rfl⟩

/-- Passing to the finite normal closure produces an actual finite Galois
extension of `K` whose norm range is still contained in the prescribed
power-local-unit subgroup.  This is the finite Galois norm neighbourhood
constructed in the roots-of-unity-free case. -/
theorem
    cyclotomicFullSUnitKummerFiniteNormalClosure_ideleClassNormRange_le_powerLocalUnit
    (n : ℕ+)
    (hn : 1 < (n : ℕ))
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    let E := cyclotomicFullSUnitKummerExtension (K := K) n seed
    letI : NumberField E :=
      cyclotomicKummerNormDescent_kummerNumberField (K := K) n seed
    let F := finiteNormalClosure K E
    (_root_.ideleClassNorm K F).range ≤
      ideleClassPowerLocalUnitSubgroup
        (K := K) n
        (cyclotomicKummerNormSupport (K := K) n seed) ∅ := by
  classical
  dsimp only
  let E := cyclotomicFullSUnitKummerExtension (K := K) n seed
  let : NumberField E :=
    cyclotomicKummerNormDescent_kummerNumberField (K := K) n seed
  let F := finiteNormalClosure K E
  calc
    (_root_.ideleClassNorm K F).range ≤
        (_root_.ideleClassNorm K E).range := by
      simpa only [F] using
        (finiteNormalClosure_ideleClassNorm_range_le_source
          (K := K) (L := E))
    _ ≤ ideleClassPowerLocalUnitSubgroup
          (K := K) n
          (cyclotomicKummerNormSupport (K := K) n seed) ∅ := by
      simpa only [E] using
        (cyclotomicFullSUnitKummerExtension_ideleClassNormRange_le_powerLocalUnit
          (K := K) n hn seed)

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.PowerCongruenceCore
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Power congruence subgroups inside finite-index idele-class subgroups

Let `H` be a closed finite-index subgroup of the idele class group and let
`n = [C_K : H]`.  Every `n`-th power belongs to `H`.  If a finite set of
finite places contains the support of a congruence subgroup lying in `H`,
the ideles which are local `n`-th powers on that set and integral units
away from it therefore also map into `H`.

This is the concrete power-congruence core used in the existence proof for
global class fields.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain
open GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

/-- Let `n = [C_K : H]`.  If `S` contains the support of the canonical
congruence subgroup lying in a closed finite-index subgroup `H`, then the
idele-class power-congruence subgroup `C_K(n, S, ∅)` is contained in `H`.

The proof assembles the finitely many prescribed local `n`-th roots into
one idele.  Dividing by its `n`-th power leaves an idele in the canonical
ray congruence subgroup. -/
theorem ideleClassPowerLocalUnitSubgroup_le_closedFiniteIndexSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      (RayClass.modulusInsideClosedFiniteIndex H hclosed).finitePart.support ⊆ S) :
    ideleClassPowerLocalUnitSubgroup
        (K := K)
        ⟨H.index,
          Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
        S ∅ ≤
      H := by
  let n : ℕ+ :=
    ⟨H.index,
      Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  let m : RayClass.Modulus K :=
    RayClass.modulusInsideClosedFiniteIndex H hclosed
  let q : IdeleGroup K →* IdeleClassGroup K :=
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
  rintro _ ⟨a, ha, rfl⟩
  have ha' :=
    (mem_idelePowerLocalUnitSubgroup_iff
      (K := K) n S ∅ a).1 ha
  choose bInf hbInf using ha'.1
  choose bS hbS using
    fun v : ↥S => ha'.2.1 v.1 v.2
  let b : IdeleGroup K :=
    (ContinuousMulEquiv.piUnits.symm bInf,
      IdeleGroup.finiteIdeleOfFinset S bS)
  let u : IdeleGroup K :=
    a * (b ^ (n : ℕ))⁻¹
  have hbInfComponent (w : InfinitePlace K) :
      IdeleGroup.infiniteComponent w b = bInf w := by
    change
      ContinuousMulEquiv.piUnits
          (ContinuousMulEquiv.piUnits.symm bInf) w =
        bInf w
    exact congrFun
      (ContinuousMulEquiv.piUnits.apply_symm_apply bInf) w
  have hbInfPow (w : InfinitePlace K) :
      (bInf w) ^ (n : ℕ) =
        IdeleGroup.infiniteComponent w a := by
    exact hbInf w
  have hbFiniteComponent
      (v : ↥S) :
      IdeleGroup.finiteComponent v.1 b = bS v := by
    exact IdeleGroup.finiteIdeleOfFinset_apply_mem S bS v
  have hbFinitePow
      (v : ↥S) :
      (bS v) ^ (n : ℕ) =
        IdeleGroup.finiteComponent v.1 a := by
    exact hbS v
  have huInfinite :
      u.1 ∈ m.infiniteCongruenceSubgroup := by
    rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff_local]
    intro w
    have huComponent :
        IdeleGroup.infiniteComponent w u = 1 := by
      calc
        IdeleGroup.infiniteComponent w u =
            IdeleGroup.infiniteComponent w a *
              (IdeleGroup.infiniteComponent w b ^
                (n : ℕ))⁻¹ := by
          simp only [u, map_mul, map_inv, map_pow]
        _ = 1 := by
           rw [hbInfComponent, hbInfPow]
           simp
    change IdeleGroup.infiniteComponent w u ∈
      m.localInfiniteCongruenceSubgroup w
    rw [huComponent]
    exact Subgroup.one_mem _
  have huFinite :
      u.2 ∈ RayClass.finiteCongruenceSubgroup m.finitePart := by
    rw [RayClass.mem_finiteCongruenceSubgroup_iff]
    intro v
    by_cases hv : v ∈ S
    · let vS : ↥S := ⟨v, hv⟩
      have huComponent :
          IdeleGroup.finiteComponent v u = 1 := by
        calc
          IdeleGroup.finiteComponent v u =
              IdeleGroup.finiteComponent v a *
                (IdeleGroup.finiteComponent v b ^
                  (n : ℕ))⁻¹ := by
            simp only [u, map_mul, map_inv, map_pow]
          _ = 1 := by
            change
              IdeleGroup.finiteComponent vS.1 a *
                (IdeleGroup.finiteComponent vS.1 b ^
                  (n : ℕ))⁻¹ = 1
            rw [hbFiniteComponent vS, hbFinitePow vS]
            simp
      change IdeleGroup.finiteComponent v u ∈
        RayClass.localHigherUnitGroup v (m.finitePart v)
      rw [huComponent]
      exact Subgroup.one_mem _
    · have hmv : m.finitePart v = 0 := by
        by_contra hmv
        exact hv (hS (Finsupp.mem_support_iff.mpr hmv))
      have hbComponent :
          IdeleGroup.finiteComponent v b = 1 := by
        exact
          IdeleGroup.finiteIdeleOfFinset_apply_notMem
            S bS v hv
      have huComponent :
          IdeleGroup.finiteComponent v u =
            IdeleGroup.finiteComponent v a := by
        simp only [u, map_mul, map_inv, map_pow,
          hbComponent, one_pow, inv_one, mul_one]
      change IdeleGroup.finiteComponent v u ∈
        RayClass.localHigherUnitGroup v (m.finitePart v)
      rw [hmv, RayClass.localHigherUnitGroup_zero,
        huComponent]
      exact ha'.2.2 v (by simpa only [Finset.union_empty] using hv)
  have huCongruence :
      u ∈ RayClass.Modulus.ideleCongruenceSubgroup m :=
    ⟨huInfinite, huFinite⟩
  have hquCongruence :
      q u ∈ RayClass.Modulus.congruenceSubgroup m := by
    exact
      ⟨u, Subgroup.mem_sup_left huCongruence, rfl⟩
  have hquH : q u ∈ H := by
    apply
      RayClass.modulusInsideClosedFiniteIndex_spec
        H hclosed
    simpa only [m] using hquCongruence
  have hbPowH : q (b ^ (n : ℕ)) ∈ H := by
    change q (b ^ H.index) ∈ H
    rw [map_pow]
    let : IsMulCommutative (IdeleClassGroup K) :=
      ⟨⟨fun x y => mul_comm x y⟩⟩
    let : H.Normal := H.normal_of_isMulCommutative
    exact H.pow_index_mem (q b)
  have haDecomposition :
      a = b ^ (n : ℕ) * u := by
    dsimp only [u]
    calc
      a = a *
          ((b ^ (n : ℕ)) * (b ^ (n : ℕ))⁻¹) := by
        simp
      _ = b ^ (n : ℕ) *
          (a * (b ^ (n : ℕ))⁻¹) := by
        ac_rfl
  rw [haDecomposition, map_mul]
  exact H.mul_mem hbPowH hquH

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FiniteIndexNormClassField
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Class fields of closed finite-index idele-class subgroups

For a closed finite-index subgroup `H` of the idele class group, the
canonical ray modulus inside `H` supplies the finite seed for the full
S-unit Kummer construction.  When `H` is proper, the Kummer exponent is
the index of `H`; when `H` is the whole group, exponent two gives a
uniform finite Galois norm neighbourhood and the required containment is
automatic.

The finite normal closure of the cyclotomic full S-unit Kummer extension
therefore has ordinary idele-class norm range contained in `H`.
Finite-abelian classification applied to that actual norm neighbourhood
then realizes `H`, transported to the canonical embedded copy of the base
field, as an exact determinant-norm subgroup.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain
open GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

/-- The Kummer exponent attached to a closed finite-index idele-class
subgroup.  A proper subgroup uses its exact index.  The top subgroup uses
exponent two, so the same concrete finite Galois construction also covers
the trivial class field case. -/
noncomputable def closedFiniteIndexNormExponent
    (H : Subgroup (IdeleClassGroup K))
    [H.FiniteIndex] :
    ℕ+ :=
  if H = ⊤ then 2
  else
    ⟨H.index,
      Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩

/-- For a proper finite-index subgroup, its norm exponent is its index. -/
theorem closedFiniteIndexNormExponent_eq_index
    (H : Subgroup (IdeleClassGroup K))
    [H.FiniteIndex]
    (hH : H ≠ ⊤) :
    closedFiniteIndexNormExponent (K := K) H =
      ⟨H.index,
        Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩ := by
  change
    (if H = ⊤ then (2 : ℕ+) else
      H.index.toPNat (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)) =
      H.index.toPNat (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  exact ite_eq_right hH

/-- The Kummer exponent attached to a finite-index subgroup is always
strictly larger than one. -/
theorem one_lt_closedFiniteIndexNormExponent
    (H : Subgroup (IdeleClassGroup K))
    [H.FiniteIndex] :
    1 < (closedFiniteIndexNormExponent (K := K) H : ℕ) := by
  by_cases hH : H = ⊤
  · have hexponent : closedFiniteIndexNormExponent (K := K) H = (2 : ℕ+) := by
      change
        (if H = ⊤ then (2 : ℕ+) else
          H.index.toPNat (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)) =
          (2 : ℕ+)
      exact ite_eq_left hH
    have hvalue : (closedFiniteIndexNormExponent (K := K) H : ℕ) = 2 :=
      congrArg PNat.val hexponent
    rw [hvalue]
    decide
  · have hindex : (closedFiniteIndexNormExponent (K := K) H : ℕ) = H.index :=
      congrArg PNat.val (closedFiniteIndexNormExponent_eq_index (K := K) H hH)
    rw [hindex]
    exact Subgroup.one_lt_index_of_ne_top hH

/-- The finite seed used in the norm-neighbourhood construction is the
support of the canonical ray modulus whose congruence subgroup lies in
`H`. -/
noncomputable def closedFiniteIndexNormSeed
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (RayClass.modulusInsideClosedFiniteIndex H hclosed).finitePart.support

/-- The cyclotomic layer used by the finite-index norm construction. -/
noncomputable abbrev closedFiniteIndexNormCyclotomicField
    (H : Subgroup (IdeleClassGroup K))
    [H.FiniteIndex] : Type :=
  CyclotomicField
    (closedFiniteIndexNormExponent (K := K) H : ℕ) K

instance closedFiniteIndexNormExponentNeZero
    (H : Subgroup (IdeleClassGroup K))
    [H.FiniteIndex] :
    NeZero (closedFiniteIndexNormExponent (K := K) H : ℕ) :=
  ⟨(closedFiniteIndexNormExponent (K := K) H).ne_zero⟩

noncomputable instance
    closedFiniteIndexNormCyclotomicFieldIsCyclotomicExtension
    (H : Subgroup (IdeleClassGroup K)) [H.FiniteIndex] :
    IsCyclotomicExtension
      {(closedFiniteIndexNormExponent (K := K) H : ℕ)} K
      (closedFiniteIndexNormCyclotomicField (K := K) H) := by
  unfold closedFiniteIndexNormCyclotomicField
  exact
    CyclotomicField.isCyclotomicExtension
      (closedFiniteIndexNormExponent (K := K) H : ℕ) K

noncomputable instance
    closedFiniteIndexNormCyclotomicFieldFiniteDimensional
    (H : Subgroup (IdeleClassGroup K)) [H.FiniteIndex] :
    FiniteDimensional K
      (closedFiniteIndexNormCyclotomicField (K := K) H) :=
  IsCyclotomicExtension.finiteDimensional
    {(closedFiniteIndexNormExponent (K := K) H : ℕ)} K
    (closedFiniteIndexNormCyclotomicField (K := K) H)

noncomputable instance closedFiniteIndexNormCyclotomicFieldNumberField
    (H : Subgroup (IdeleClassGroup K)) [H.FiniteIndex] :
    NumberField
      (closedFiniteIndexNormCyclotomicField (K := K) H) :=
  NumberField.of_module_finite K
    (closedFiniteIndexNormCyclotomicField (K := K) H)

noncomputable instance closedFiniteIndexNormCyclotomicFieldIsGalois
    (H : Subgroup (IdeleClassGroup K)) [H.FiniteIndex] :
    IsGalois K
      (closedFiniteIndexNormCyclotomicField (K := K) H) :=
  IsCyclotomicExtension.isGalois
    {(closedFiniteIndexNormExponent (K := K) H : ℕ)} K
    (closedFiniteIndexNormCyclotomicField (K := K) H)

/-- The full S-unit Kummer layer used by the finite-index norm
construction. -/
noncomputable abbrev closedFiniteIndexNormKummerField
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] : Type :=
  cyclotomicFullSUnitKummerExtension
    (K := K) (closedFiniteIndexNormExponent (K := K) H)
    (closedFiniteIndexNormSeed (K := K) H hclosed)

noncomputable instance closedFiniteIndexNormKummerFieldFiniteDimensional
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    FiniteDimensional
      (closedFiniteIndexNormCyclotomicField (K := K) H)
      (closedFiniteIndexNormKummerField (K := K) H hclosed) := by
  unfold closedFiniteIndexNormCyclotomicField
    closedFiniteIndexNormKummerField
  exact
    cyclotomicFullSUnitKummerExtension_finiteDimensional
      (K := K) (closedFiniteIndexNormExponent (K := K) H)
      (closedFiniteIndexNormSeed (K := K) H hclosed)

noncomputable instance closedFiniteIndexNormKummerFieldIsGalois
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IsGalois (closedFiniteIndexNormCyclotomicField (K := K) H)
      (closedFiniteIndexNormKummerField (K := K) H hclosed) := by
  unfold closedFiniteIndexNormCyclotomicField
    closedFiniteIndexNormKummerField
  exact
    cyclotomicFullSUnitKummerExtension_isGalois
      (K := K) (closedFiniteIndexNormExponent (K := K) H)
      (closedFiniteIndexNormSeed (K := K) H hclosed)

noncomputable instance closedFiniteIndexNormKummerFieldNumberField
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    NumberField (closedFiniteIndexNormKummerField (K := K) H hclosed) :=
  NumberField.of_module_finite
    (closedFiniteIndexNormCyclotomicField (K := K) H)
    (closedFiniteIndexNormKummerField (K := K) H hclosed)

@[reducible]
noncomputable instance closedFiniteIndexNormKummerFieldAlgebraOverBase
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Algebra K (closedFiniteIndexNormKummerField (K := K) H hclosed) :=
  ((algebraMap
      (closedFiniteIndexNormCyclotomicField (K := K) H)
      (closedFiniteIndexNormKummerField (K := K) H hclosed)).comp
    (algebraMap K
      (closedFiniteIndexNormCyclotomicField (K := K) H))).toAlgebra

@[reducible]
noncomputable instance closedFiniteIndexNormKummerFieldSMulOverBase
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    SMul K (closedFiniteIndexNormKummerField (K := K) H hclosed) :=
  Algebra.toSMul
    (self := closedFiniteIndexNormKummerFieldAlgebraOverBase H hclosed)

@[reducible]
noncomputable instance closedFiniteIndexNormKummerFieldModuleOverBase
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Module K (closedFiniteIndexNormKummerField (K := K) H hclosed) :=
  Algebra.toModule

noncomputable instance closedFiniteIndexNormKummerFieldScalarTower
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IsScalarTower K
      (closedFiniteIndexNormCyclotomicField (K := K) H)
      (closedFiniteIndexNormKummerField (K := K) H hclosed) := by
  exact IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance
    closedFiniteIndexNormKummerFieldFiniteDimensionalOverBase
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    FiniteDimensional K
      (closedFiniteIndexNormKummerField (K := K) H hclosed) :=
  FiniteDimensional.trans K
    (closedFiniteIndexNormCyclotomicField (K := K) H)
    (closedFiniteIndexNormKummerField (K := K) H hclosed)

/-- The finite normal closure which is the actual Galois norm
neighbourhood attached to `H`. -/
noncomputable abbrev closedFiniteIndexNormAmbient
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] : Type :=
  finiteNormalClosure K
    (closedFiniteIndexNormKummerField (K := K) H hclosed)

noncomputable instance closedFiniteIndexNormAmbientFiniteDimensional
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    FiniteDimensional K
      (closedFiniteIndexNormAmbient (K := K) H hclosed) := by
  unfold closedFiniteIndexNormAmbient
  infer_instance

noncomputable instance closedFiniteIndexNormAmbientNumberField
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    NumberField (closedFiniteIndexNormAmbient (K := K) H hclosed) := by
  unfold closedFiniteIndexNormAmbient
  exact
    finiteNormalClosure_numberField K
      (closedFiniteIndexNormKummerField (K := K) H hclosed)

noncomputable instance closedFiniteIndexNormAmbientIsGalois
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IsGalois K (closedFiniteIndexNormAmbient (K := K) H hclosed) := by
  unfold closedFiniteIndexNormAmbient
  exact
    finiteNormalClosure_isGalois K
      (closedFiniteIndexNormKummerField (K := K) H hclosed)

/-- The finite normal closure of the cyclotomic full S-unit Kummer
extension attached to a closed finite-index subgroup is an actual finite
Galois norm neighbourhood contained in that subgroup. -/
theorem closedFiniteIndexSubgroup_has_finiteGaloisNormNeighborhood
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (_root_.ideleClassNorm K
      (closedFiniteIndexNormAmbient (K := K) H hclosed)).range ≤ H := by
  classical
  let n := closedFiniteIndexNormExponent (K := K) H
  let seed := closedFiniteIndexNormSeed (K := K) H hclosed
  have hNormPower :
      (_root_.ideleClassNorm K
        (closedFiniteIndexNormAmbient (K := K) H hclosed)).range ≤
        ideleClassPowerLocalUnitSubgroup
          (K := K) n
          (cyclotomicKummerNormSupport (K := K) n seed) ∅ := by
    simpa only [n, seed, closedFiniteIndexNormAmbient,
      closedFiniteIndexNormKummerField,
      closedFiniteIndexNormCyclotomicField] using
      (cyclotomicFullSUnitKummerFiniteNormalClosure_ideleClassNormRange_le_powerLocalUnit
        (K := K) n
        (one_lt_closedFiniteIndexNormExponent (K := K) H) seed)
  have hPower :
      ideleClassPowerLocalUnitSubgroup
          (K := K) n
          (cyclotomicKummerNormSupport (K := K) n seed) ∅ ≤
        H := by
    by_cases hH : H = ⊤
    · simpa only [hH] using
        (le_top :
          ideleClassPowerLocalUnitSubgroup
              (K := K) n
              (cyclotomicKummerNormSupport (K := K) n seed) ∅ ≤
            (⊤ : Subgroup (IdeleClassGroup K)))
    · have hSeed :
          (RayClass.modulusInsideClosedFiniteIndex H hclosed).finitePart.support ⊆
            cyclotomicKummerNormSupport (K := K) n seed := by
        simpa only [seed, closedFiniteIndexNormSeed] using
          (subset_cyclotomicKummerNormSupport
            (K := K) n seed)
      have hIndexPower :=
        ideleClassPowerLocalUnitSubgroup_le_closedFiniteIndexSubgroup
          (K := K) H hclosed
          (cyclotomicKummerNormSupport (K := K) n seed) hSeed
      simpa only [n,
        closedFiniteIndexNormExponent_eq_index (K := K) H hH
      ] using hIndexPower
  exact hNormPower.trans hPower

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FiniteAbelianClassFieldCorrespondenceTopology
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Ordinary topology in the finite abelian class-field correspondence

The ordinary norm subgroup attached to a finite abelian subextension is
the genuine determinant-norm range on its canonical actual fixed fields.
Consequently it is open and closed in the ordinary idele-class topology
and has finite index.

The actual fixed fields are exposed below through named carriers with
canonical instances.  This keeps the public topology statements free of
local-instance towers.  The selected class field of a closed finite-index
subgroup, together with its norm-range and degree-index theorems, is provided
by `ClosedFiniteIndexClassField`.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation
open LocalClassFieldTheory
open Reciprocity

/-- Use the same rational algebra structure as the ordinary correspondence
when constructing all named fixed-field carriers below. -/
noncomputable local instance
    finiteAbelianClassFieldCorrespondenceTopology_separableClosureAlgebra :
    Algebra ℚ (SeparableClosure ℚ) :=
  rationalSeparableClosureAlgebra

/-- The actual fixed-field base represented by a finite abstract field. -/
abbrev ordinaryIdeleClassNormBase
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) : Type :=
  abstractFixedField ℚ (SeparableClosure ℚ) K.field

/-- The actual relative fixed field represented by a finite abelian
subextension. -/
abbrev ordinaryIdeleClassNormExtension
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) : Type :=
  abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below

noncomputable instance ordinaryIdeleClassNormBaseFiniteDimensional
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    FiniteDimensional ℚ (ordinaryIdeleClassNormBase K) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) K.field K.finite

noncomputable instance ordinaryIdeleClassNormExtensionFiniteDimensional
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    FiniteDimensional
      (ordinaryIdeleClassNormBase K)
      (ordinaryIdeleClassNormExtension K L) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    K.field L.field L.below K.finite L.finite

noncomputable instance ordinaryIdeleClassNormScalarTower
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    IsScalarTower ℚ
      (ordinaryIdeleClassNormBase K)
      (ordinaryIdeleClassNormExtension K L) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance ordinaryIdeleClassNormExtensionAbsoluteFiniteDimensional
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    FiniteDimensional ℚ
      (ordinaryIdeleClassNormExtension K L) :=
  FiniteDimensional.trans ℚ
    (ordinaryIdeleClassNormBase K)
    (ordinaryIdeleClassNormExtension K L)

noncomputable instance ordinaryIdeleClassNormBaseNumberField
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    NumberField (ordinaryIdeleClassNormBase K) :=
  NumberField.of_module_finite ℚ (ordinaryIdeleClassNormBase K)

noncomputable instance ordinaryIdeleClassNormExtensionNumberField
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    NumberField (ordinaryIdeleClassNormExtension K L) :=
  NumberField.of_module_finite ℚ
    (ordinaryIdeleClassNormExtension K L)

noncomputable instance ordinaryIdeleClassNormExtensionIsAbelianGalois
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    IsAbelianGalois
      (ordinaryIdeleClassNormBase K)
      (ordinaryIdeleClassNormExtension K L) :=
  finiteAbelianSubextensionAbstractRelativeFixedFieldIsAbelianGalois L

/-- The represented ordinary norm subgroup is the determinant-norm range on
the named actual fixed fields. -/
theorem ordinaryIdeleClassNormSubgroup_eq_namedNormRange
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    ordinaryIdeleClassNormSubgroup K L =
      (_root_.ideleClassNorm
        (ordinaryIdeleClassNormBase K)
        (ordinaryIdeleClassNormExtension K L)).range.toAddSubgroup := by
  simpa only [ordinaryIdeleClassNormBase,
    ordinaryIdeleClassNormExtension] using
    (ordinaryIdeleClassNormSubgroup_eq_actualNormRange K L)

/-- The ordinary norm subgroup represented by a finite abelian
subextension is open in the natural topology of the idele class group of
the canonical actual fixed field. -/
theorem ordinaryIdeleClassNormSubgroup_isOpen
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    IsOpen
      (ordinaryIdeleClassNormSubgroup K L :
        Set
          (Additive
            (IdeleClassGroup
              (ordinaryIdeleClassNormBase K)))) := by
  rw [ordinaryIdeleClassNormSubgroup_eq_namedNormRange K L]
  exact ideleClassNorm_range_isOpen
    (K := ordinaryIdeleClassNormBase K)
    (L := ordinaryIdeleClassNormExtension K L)

/-- The ordinary norm subgroup represented by a finite abelian
subextension is closed in the natural idele-class topology. -/
theorem ordinaryIdeleClassNormSubgroup_isClosed
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    IsClosed
      (ordinaryIdeleClassNormSubgroup K L :
        Set
          (Additive
            (IdeleClassGroup
              (ordinaryIdeleClassNormBase K)))) := by
  rw [ordinaryIdeleClassNormSubgroup_eq_namedNormRange K L]
  exact ideleClassNorm_range_isClosed
    (K := ordinaryIdeleClassNormBase K)
    (L := ordinaryIdeleClassNormExtension K L)

/-- The ordinary norm subgroup represented by a finite abelian
subextension has finite index. -/
theorem ordinaryIdeleClassNormSubgroup_finiteIndex
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    (ordinaryIdeleClassNormSubgroup K L).FiniteIndex := by
  rw [ordinaryIdeleClassNormSubgroup_eq_namedNormRange K L]
  exact
    (Subgroup.finiteIndex_toAddSubgroup_iff
      (H := (_root_.ideleClassNorm
        (ordinaryIdeleClassNormBase K)
        (ordinaryIdeleClassNormExtension K L)).range)).2
      (ideleClassNorm_rangeFiniteIndex
        (K := ordinaryIdeleClassNormBase K)
        (L := ordinaryIdeleClassNormExtension K L))

/-- The index of the ordinary norm subgroup represented by a finite
abelian subextension is the degree of its actual relative fixed-field
extension. -/
theorem ordinaryIdeleClassNormSubgroup_index_eq_finrank
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field) :
    (ordinaryIdeleClassNormSubgroup K L).index =
      Module.finrank
        (ordinaryIdeleClassNormBase K)
        (ordinaryIdeleClassNormExtension K L) := by
  rw [ordinaryIdeleClassNormSubgroup_eq_namedNormRange K L]
  exact
    (Subgroup.index_toAddSubgroup
      (H := (_root_.ideleClassNorm
        (ordinaryIdeleClassNormBase K)
        (ordinaryIdeleClassNormExtension K L)).range)).trans
      (ideleClassNorm_index_eq_finrank_abelian
        (ordinaryIdeleClassNormBase K)
        (ordinaryIdeleClassNormExtension K L))

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianNormConductor
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Unramified finite places and abelian norm conductors

For a finite abelian extension of number fields, the selected local
higher-unit exponent of the actual idèle-class norm subgroup vanishes
exactly at the finite places where the chosen completed extension is
unramified.

The converse to the general unramifiedness implication uses finite local
reciprocity.  Integral units are transported from the adic completion
used by the idèle library to the absolute-value completion used by local
class field theory, and the local conductor-zero criterion then detects
unramifiedness.
-/

open scoped NumberField Classical NNReal ValuativeRel

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

omit [NumberField L] in
/-- For a finite abelian extension, the chosen finite-place norm
conductor has exponent zero exactly when the chosen completed extension
is unramified. -/
theorem
    ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v = 0 ↔
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v := by
  constructor
  · intro hzero
    have hadic :
        (v.adicCompletionIntegers K).units ≤
          _root_.chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v :=
      (ideleClassNormLocalHigherUnitExponent_eq_zero_iff
        (K := K) (L := L) v).1 hzero
    let vK := HeightOneSpectrum.adicAbv K v
    let w := _root_.chosenFinitePlaceExtension (L := L) v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      HeightOneSpectrum.isNonarchimedean_adicAbv K v
    let hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.1
    let : SMul K w.1.Completion := hK.toSMul
    let : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    let :=
      LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
    let :=
      LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    let : FiniteDimensional vK.Completion E :=
      AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
    let : IsAbelianGalois vK.Completion E :=
      LocalClassFieldTheory.localizedCompletion_isAbelianGalois
        vK hvK w
    let : NontriviallyNormedField vK.Completion :=
      absoluteValueExtension_completionNontriviallyNormedField
        vK hvK
    let : LocallyCompactSpace vK.Completion :=
      AbsoluteValue.Completion.locallyCompactSpace
        (_root_.finitePlaceCompletionBaseMap_isometry v)
    let : IsUltrametricDist vK.Completion :=
      completionIsUltrametricDist vK hvKna
    let : Valued vK.Completion ℝ≥0 :=
      _root_.finitePlaceCompletionValued vK hvKna
    let vBase : Valuation vK.Completion ℝ≥0 := Valued.v
    let : vBase.IsNontrivial :=
      (inferInstance :
        (NormedField.valuation
          (K := vK.Completion)).IsNontrivial)
    let : ValuativeRel vK.Completion :=
      _root_.finitePlaceCompletionValuativeRel vK hvKna
    let : vBase.Compatible :=
      Valuation.Compatible.ofValuation vBase
    let : ValuativeRel.IsNontrivial vK.Completion :=
      (ValuativeRel.isNontrivial_iff_isNontrivial vBase).2
        inferInstance
    let : IsValuativeTopology vK.Completion :=
      isValuativeTopology_of_valued_ofValuation
        vK.Completion ℝ≥0
    let : IsNonarchimedeanLocalField vK.Completion :=
      { toIsValuativeTopology := inferInstance
        toLocallyCompactSpace := inferInstance
        toIsNontrivial := inferInstance }
    let : FiniteDimensional vK.Completion w.1.Completion :=
      AlgebraicNumberTheory.Valuations.completionModuleFinite
        vK hvK w
    let : ContinuousSMul vK.Completion w.1.Completion :=
      continuousSMul_of_algebraMap _ _
        (AbsoluteValue.completionMap_isometry
          vK w.1 w.2).continuous
    let : LocallyCompactSpace w.1.Completion :=
      LocallyCompactSpace.of_finiteDimensional_of_complete
        vK.Completion w.1.Completion
    let eCompletion : E ≃ᵢ w.1.Completion :=
      { toEquiv :=
          (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
            vK hvK w).toEquiv
        isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
    let : LocallyCompactSpace E :=
      (eCompletion.toHomeomorph.locallyCompactSpace_iff).2
        inferInstance
    let : IsUltrametricDist E :=
      _root_.localizedCompletionIsUltrametricDist
        vK w hvKna
    let : Valued E ℝ≥0 :=
      _root_.localizedCompletionFinitePlaceValued
        vK w hvKna
    let : ValuativeRel E :=
      _root_.localizedCompletionFinitePlaceValuativeRel
        vK w hvKna
    let vExtension : Valuation E ℝ≥0 := Valued.v
    let : vExtension.Compatible :=
      Valuation.Compatible.ofValuation vExtension
    let vExtensionRel := ValuativeRel.valuation E
    let : Valuation.HasExtension
        (ValuativeRel.valuation vK.Completion)
        vExtensionRel :=
      _root_.localizedCompletionValuationHasExtension
        vK w hvKna
    let : vExtensionRel.IsNontrivial :=
      Valuation.IsNontrivial.of_hasExtension
        (ValuativeRel.valuation vK.Completion)
        vExtensionRel
    let : ValuativeRel.IsNontrivial E :=
      (ValuativeRel.isNontrivial_iff_isNontrivial
        vExtensionRel).2 inferInstance
    let : IsValuativeTopology E :=
      isValuativeTopology_of_valued_ofValuation E ℝ≥0
    let : IsNonarchimedeanLocalField E :=
      { toIsValuativeTopology := inferInstance
        toLocallyCompactSpace := inferInstance
        toIsNontrivial := inferInstance }
    let : Algebra 𝒪[vK.Completion] E :=
      Algebra.ofSubsemiring 𝒪[vK.Completion]
    let :
        IsIntegralClosure 𝒪[E] 𝒪[vK.Completion] E :=
      _root_.localizedCompletionIsIntegralClosureWithExtension
        vK w hvK hvKna
    let : Module.Finite 𝒪[vK.Completion] 𝒪[E] :=
      integerRing_moduleFinite_of_isIntegralClosure
        vK.Completion E
    let eField :
        vK.Completion ≃+* v.adicCompletion K :=
      _root_.finitePlaceCompletionRingEquiv v
    have hmem (x : vK.Completion) :
        eField x ∈ v.adicCompletionIntegers K ↔
          x ∈ 𝒪[vK.Completion] := by
      simpa [vK, eField] using
        (_root_.finitePlaceCompletionRingEquiv_mem_integers_iff
          v x)
    let e :
        vK.Completionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
      _root_.finitePlaceCompletionUnitsContinuousMulEquiv v
    have hfield :
        LocalFieldTheory.fieldPrincipalUnits
            vK.Completion 0 ≤
          LocalFieldTheory.localNormSubgroup
            vK.Completion E := by
      intro x hx
      change
        x ∈
          (LocalFieldTheory.principalUnits
            vK.Completion 0).map
              (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
                vK.Completion) at hx
      rcases hx with ⟨u, _hu, rfl⟩
      have hxIntegral :
          LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.Completion u ∈
            (𝒪[vK.Completion]).units := by
        rw [Submonoid.mem_units_iff]
        exact ⟨u.1.2, u.2.2⟩
      have heIntegral :
          e (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
                vK.Completion u) ∈
            (v.adicCompletionIntegers K).units := by
        change
          Units.mapEquiv eField.toMulEquiv
                (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
                  vK.Completion u) ∈
            (v.adicCompletionIntegers K).units
        exact
          (_root_.unitsMapEquiv_mem_units_iff
            eField.toMulEquiv
            (𝒪[vK.Completion]).toSubmonoid
            (v.adicCompletionIntegers K).toSubmonoid
            hmem
            (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.Completion u)).2 hxIntegral
      have heNorm := hadic heIntegral
      change
        e (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.Completion u) ∈
          (LocalFieldTheory.localNormSubgroup
            vK.Completion E).map e.toMonoidHom at heNorm
      rcases heNorm with ⟨z, hz, hze⟩
      have hzEq :
          z =
            LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.Completion u :=
        e.injective hze
      exact hzEq ▸ hz
    have hlocalConductor :
        LocalClassFieldTheory.localConductorExponent
            vK.Completion E = 0 :=
      (LocalClassFieldTheory.localConductorExponent_eq_zero_iff
        vK.Completion E).2 hfield
    have hunramified :
        IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
          vK.Completion E :=
      (LocalClassFieldTheory.isUnramifiedValuedExtension_iff_localConductorExponent_eq_zero
        vK.Completion E).2 hlocalConductor
    simpa [_root_.ChosenFinitePlaceIsUnramified] using
      hunramified
  · intro hunramified
    exact
      ideleClassNormLocalHigherUnitExponent_eq_zero_of_chosenUnramified
        (K := K) (L := L) v hunramified

/-- For a finite abelian extension, the constructed norm modulus is
supported at exactly the finite places where the chosen completed
extension is ramified. -/
theorem
    mem_ideleClassNormDefiningModulus_support_iff_not_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈
        (ideleClassNormDefiningModulus
          (K := K) (L := L)).support ↔
      ¬ _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v := by
  rw [mem_ideleClassNormDefiningModulus_support_iff]
  exact
    not_congr
      ((ideleClassNormLocalHigherUnitExponent_eq_zero_iff
          (K := K) (L := L) v).symm.trans
        (ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified
          (K := K) (L := L) v))

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianConductorRamification
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Ramification support of abelian narrow finite norm conductors

For a finite abelian extension, the modulus constructed from the actual
local norm groups is zero exactly when every chosen finite completion is
unramified.  Its support therefore gives the exact chosen-completion
ramification locus, while the minimal narrow finite conductor has support
contained in that locus.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- The locally constructed norm modulus vanishes exactly when every
chosen completed extension is unramified. -/
theorem
    ideleClassNormDefiningModulus_eq_zero_iff_all_chosenFinitePlaces_unramified :
    ideleClassNormDefiningModulus (K := K) (L := L) = 0 ↔
      ∀ v : HeightOneSpectrum (𝓞 K),
        _root_.ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v := by
  constructor
  · intro hzero v
    apply
      (ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified
        (K := K) (L := L) v).1
    rw [← ideleClassNormDefiningModulus_apply
      (K := K) (L := L) v, hzero]
    rfl
  · intro hunramified
    ext v
    rw [ideleClassNormDefiningModulus_apply,
      (ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified
        (K := K) (L := L) v).2
          (hunramified v)]
    rfl

/-- The locally constructed norm modulus is nonzero exactly when some
chosen completed extension is ramified. -/
theorem
    ideleClassNormDefiningModulus_ne_zero_iff_exists_chosenFinitePlace_ramified :
    ideleClassNormDefiningModulus (K := K) (L := L) ≠ 0 ↔
      ∃ v : HeightOneSpectrum (𝓞 K),
        ¬ _root_.ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v := by
  rw [ne_eq,
    ideleClassNormDefiningModulus_eq_zero_iff_all_chosenFinitePlaces_unramified]
  push Not
  rfl

/-- Every prime in the minimal narrow finite norm conductor is ramified
in the chosen completed extension above that prime. -/
theorem
    mem_ideleClassNorm_narrowFiniteConductor_support_imp_chosenFinitePlace_ramified
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∈ (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)).support) :
    ¬ _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v := by
  have hvLocal :
      v ∈ (ideleClassNormDefiningModulus
        (K := K) (L := L)).support :=
    ideleClassNorm_narrowFiniteConductor_support_subset_normDefiningModulus_support
      (K := K) (L := L) hv
  exact
    (mem_ideleClassNormDefiningModulus_support_iff_not_chosenFinitePlaceIsUnramified
      (K := K) (L := L) v).1 hvLocal

/-- If every chosen finite completion is unramified, then the minimal
narrow finite conductor of the actual idèle-class norm subgroup is zero. -/
theorem
    ideleClassNorm_narrowFiniteConductor_eq_zero_of_all_chosenFinitePlaces_unramified
    (hunramified :
      ∀ v : HeightOneSpectrum (𝓞 K),
        _root_.ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v) :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) = 0 := by
  have hmodulus :
      ideleClassNormDefiningModulus
          (K := K) (L := L) = 0 :=
    (ideleClassNormDefiningModulus_eq_zero_iff_all_chosenFinitePlaces_unramified
      (K := K) (L := L)).2 hunramified
  apply le_antisymm
  · simpa only [hmodulus] using
      (ideleClassNorm_narrowFiniteConductor_le_normDefiningModulus
        (K := K) (L := L))
  · exact bot_le

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianLocalConductorComparison
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Comparison of global and local conductor exponents

At a finite place, the absolute-value completion used by local class field
theory is canonically equivalent to the adic completion used by the idèle and
ray-class libraries.  This file proves that the equivalence identifies their
principal-unit filtrations.  For a finite abelian extension, it then identifies
the local exponent occurring in the idèle-class norm conductor with the
conductor exponent of the chosen localized extension.
-/

open scoped NumberField Classical NNReal ValuativeRel

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K]

/-- The canonical comparison between the two finite-place completion models
identifies the field principal-unit filtration with the ray-class higher-unit
filtration. -/
theorem finitePlaceFieldPrincipalUnits_map_eq_localHigherUnitGroup
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    let vK := HeightOneSpectrum.adicAbv K v
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      HeightOneSpectrum.isNonarchimedean_adicAbv K v
    letI : Valued vK.Completion ℝ≥0 :=
      _root_.GlobalClassFieldTheory.Reciprocity.finitePlaceArtinCompletionValued
        vK hvKna
    letI : ValuativeRel vK.Completion :=
      _root_.GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
    (LocalFieldTheory.fieldPrincipalUnits vK.Completion n).map
        (_root_.finitePlaceCompletionUnitsContinuousMulEquiv v).toMonoidHom =
      RayClass.localHigherUnitGroup v n := by
  let vK := HeightOneSpectrum.adicAbv K v
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v
  let : Valued vK.Completion ℝ≥0 :=
    _root_.GlobalClassFieldTheory.Reciprocity.finitePlaceArtinCompletionValued
      vK hvKna
  let : ValuativeRel vK.Completion :=
    _root_.GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
  let eField : vK.Completion ≃+* v.adicCompletion K :=
    _root_.finitePlaceCompletionRingEquiv v
  let eIntegers :
      𝒪[vK.Completion] ≃+* v.adicCompletionIntegers K :=
    _root_.finitePlaceCompletionIntegerRingEquiv v
  let eIntegralUnits :
      𝒪[vK.Completion]ˣ ≃*
        (v.adicCompletionIntegers K).units :=
    (Units.mapEquiv eIntegers.toMulEquiv).trans
      (v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType.symm
  let e :
      vK.Completionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
    _root_.finitePlaceCompletionUnitsContinuousMulEquiv v
  have heField (u : 𝒪[vK.Completion]ˣ) :
      (eIntegralUnits u : (v.adicCompletion K)ˣ) =
        e (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
          vK.Completion u) := by
    apply Units.ext
    change
      eField ((u : 𝒪[vK.Completion]) : vK.Completion) =
        eField ((u : 𝒪[vK.Completion]) : vK.Completion)
    rfl
  have hePrincipal (u : 𝒪[vK.Completion]ˣ) :
      RayClass.localHigherUnitMap v n (eIntegralUnits u) = 1 ↔
        u ∈ LocalFieldTheory.principalUnits vK.Completion n := by
    rw [RayClass.localHigherUnitMap_eq_one_iff,
      LocalFieldTheory.mem_principalUnits_iff]
    have hvalue :
        RayClass.localIntegralValue v (eIntegralUnits u) =
          eIntegers (u : 𝒪[vK.Completion]) := by
      change
        ((v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType
            (eIntegralUnits u) :
          (v.adicCompletionIntegers K)ˣ).1 =
            eIntegers (u : 𝒪[vK.Completion])
      simp [eIntegralUnits]
    rw [hvalue, ← eIntegers.map_one, ← eIntegers.map_sub]
    exact
      ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
        eIntegers n ((u : 𝒪[vK.Completion]) - 1)
  ext x
  constructor
  · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
    apply (RayClass.mem_localHigherUnitGroup_iff v n _).2
    exact ⟨eIntegralUnits u, heField u, (hePrincipal u).2 hu⟩
  · intro hx
    obtain ⟨y, hyx, hy⟩ :=
      (RayClass.mem_localHigherUnitGroup_iff v n x).1 hx
    let u : 𝒪[vK.Completion]ˣ := eIntegralUnits.symm y
    have huy : eIntegralUnits u = y :=
      eIntegralUnits.apply_symm_apply y
    refine
      ⟨LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
          vK.Completion u,
        ⟨u, ?_, rfl⟩, ?_⟩
    · apply (hePrincipal u).1
      simpa only [huy] using hy
    · calc
        e (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.Completion u) =
            (eIntegralUnits u : (v.adicCompletion K)ˣ) :=
          (heField u).symm
        _ = y := congrArg Subtype.val huy
        _ = x := hyx

/-- A ray-class higher unit has valuation zero after transport to the
absolute-value completion used by the finite-place Artin map.  This is the
pointwise endpoint of
`finitePlaceFieldPrincipalUnits_map_eq_localHigherUnitGroup`; consumers need
not reopen the transported principal-unit subgroup. -/
theorem finitePlaceCompletion_valuationMap_eq_zero_of_mem_localHigherUnitGroup
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (x : (v.adicCompletion K)ˣ)
    (hx : x ∈ RayClass.localHigherUnitGroup v n) :
    let vK := HeightOneSpectrum.adicAbv K v
    letI : ValuativeRel vK.Completion :=
      _root_.GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
    letI : IsNonarchimedeanLocalField vK.Completion :=
      _root_.GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
    IsNonarchimedeanLocalField.valuationMap vK.Completion
        (Additive.ofMul
          ((_root_.finitePlaceCompletionUnitsContinuousMulEquiv v).symm x)) =
      0 := by
  let vK := HeightOneSpectrum.adicAbv K v
  let : ValuativeRel vK.Completion :=
    _root_.GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField vK.Completion :=
    _root_.GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  have hxMap :
      x ∈
        (LocalFieldTheory.fieldPrincipalUnits vK.Completion n).map
          (_root_.finitePlaceCompletionUnitsContinuousMulEquiv v).toMonoidHom := by
    dsimp only [vK]
    rw [finitePlaceFieldPrincipalUnits_map_eq_localHigherUnitGroup v n]
    exact hx
  have hxPrincipal :
      (_root_.finitePlaceCompletionUnitsContinuousMulEquiv v).symm x ∈
        LocalFieldTheory.fieldPrincipalUnits vK.Completion n :=
    (Subgroup.mem_map_equiv
      (f := (_root_.finitePlaceCompletionUnitsContinuousMulEquiv v).toMulEquiv)).mp
        hxMap
  change
    (_root_.finitePlaceCompletionUnitsContinuousMulEquiv v).symm x ∈
      (LocalFieldTheory.principalUnits vK.Completion n).map
        (IsNonarchimedeanLocalField.integerUnitsToFieldUnits
          vK.Completion) at hxPrincipal
  rcases hxPrincipal with ⟨u, _hu, hu⟩
  rw [← hu]
  dsimp only
  rw [IsNonarchimedeanLocalField.valuationMap_apply]
  exact
    IsNonarchimedeanLocalField.v_integerUnitsToFieldUnits
      vK.Completion u

variable
    {L : Type}
    [Field L] [NumberField L] [Algebra K L]

section Galois

variable [IsGalois K L]

/-- At a chosen finite place, containment of the ray-class higher-unit group
in the transported local norm subgroup is equivalent to containment of the
corresponding field principal-unit group in the local norm subgroup. -/
theorem
    localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup_iff_fieldPrincipalUnits_le_localNormSubgroup
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    let vK := HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      HeightOneSpectrum.isNonarchimedean_adicAbv K v
    let w := _root_.chosenFinitePlaceExtension (L := L) v
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    letI :=
      LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
    letI :=
      LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    letI : FiniteDimensional vK.Completion E :=
      AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
    letI : Valued vK.Completion ℝ≥0 :=
      _root_.finitePlaceCompletionValued vK hvKna
    letI : ValuativeRel vK.Completion :=
      _root_.finitePlaceCompletionValuativeRel vK hvKna
    RayClass.localHigherUnitGroup v n ≤
        _root_.chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v ↔
      LocalFieldTheory.fieldPrincipalUnits vK.Completion n ≤
        LocalFieldTheory.localNormSubgroup vK.Completion E := by
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v
  let w := _root_.chosenFinitePlaceExtension (L := L) v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let :=
    LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
  let :=
    LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
  let : Valued vK.Completion ℝ≥0 :=
    _root_.finitePlaceCompletionValued vK hvKna
  let : ValuativeRel vK.Completion :=
    _root_.finitePlaceCompletionValuativeRel vK hvKna
  let e :
      vK.Completionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
    _root_.finitePlaceCompletionUnitsContinuousMulEquiv v
  have hprincipal :
      (LocalFieldTheory.fieldPrincipalUnits vK.Completion n).map
          e.toMonoidHom =
        RayClass.localHigherUnitGroup v n := by
    simpa [vK, hvKna, e] using
      (finitePlaceFieldPrincipalUnits_map_eq_localHigherUnitGroup
        (K := K) v n)
  rw [← hprincipal]
  change
    (LocalFieldTheory.fieldPrincipalUnits vK.Completion n).map
          e.toMonoidHom ≤
        (LocalFieldTheory.localNormSubgroup
          vK.Completion E).map e.toMonoidHom ↔
      LocalFieldTheory.fieldPrincipalUnits vK.Completion n ≤
        LocalFieldTheory.localNormSubgroup vK.Completion E
  constructor
  · intro h x hx
    have hex :
        e x ∈
          (LocalFieldTheory.localNormSubgroup
            vK.Completion E).map e.toMonoidHom :=
      h ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hex
    exact (e.injective hyx) ▸ hy
  · rintro h _ ⟨x, hx, rfl⟩
    exact ⟨x, h hx, rfl⟩

end Galois

section Abelian

variable [IsAbelianGalois K L]

/-- The conductor exponent of the chosen localized extension at `v`, with the
completion and valuation instance tower confined to this definition body. -/
noncomputable def ideleClassNormChosenFinitePlaceLocalConductorExponent
    (v : HeightOneSpectrum (𝓞 K)) : ℕ := by
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v
  let w := _root_.chosenFinitePlaceExtension (L := L) v
  letI hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  letI :=
    LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
  letI :=
    LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  letI : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
  letI : IsAbelianGalois vK.Completion E :=
    LocalClassFieldTheory.localizedCompletion_isAbelianGalois
      vK hvK w
  letI : NontriviallyNormedField vK.Completion :=
    _root_.AlgebraicNumberTheory.Valuations.absoluteValueExtension_completionNontriviallyNormedField
      vK hvK
  letI : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (_root_.finitePlaceCompletionBaseMap_isometry v)
  letI : IsUltrametricDist vK.Completion :=
    completionIsUltrametricDist vK hvKna
  letI : Valued vK.Completion ℝ≥0 :=
    _root_.finitePlaceCompletionValued vK hvKna
  let vBase : Valuation vK.Completion ℝ≥0 := Valued.v
  letI : vBase.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation
        (K := vK.Completion)).IsNontrivial)
  letI : ValuativeRel vK.Completion :=
    _root_.finitePlaceCompletionValuativeRel vK hvKna
  letI : vBase.Compatible :=
    Valuation.Compatible.ofValuation vBase
  letI : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vBase).2
      inferInstance
  letI : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  letI : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  exact LocalClassFieldTheory.localConductorExponent
    vK.Completion E

/-- For a finite abelian extension, the local exponent selected by the
idèle-class norm conductor equals the local conductor exponent of the chosen
localized extension. -/
theorem ideleClassNormLocalHigherUnitExponent_eq_localConductorExponent
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v =
      ideleClassNormChosenFinitePlaceLocalConductorExponent
        (K := K) (L := L) v := by
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v
  let w := _root_.chosenFinitePlaceExtension (L := L) v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let :=
    LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
  let :=
    LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
  let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
  let : IsAbelianGalois vK.Completion E :=
    LocalClassFieldTheory.localizedCompletion_isAbelianGalois
      vK hvK w
  let : NontriviallyNormedField vK.Completion :=
    _root_.AlgebraicNumberTheory.Valuations.absoluteValueExtension_completionNontriviallyNormedField
      vK hvK
  let : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (_root_.finitePlaceCompletionBaseMap_isometry v)
  let : IsUltrametricDist vK.Completion :=
    completionIsUltrametricDist vK hvKna
  let : Valued vK.Completion ℝ≥0 :=
    _root_.finitePlaceCompletionValued vK hvKna
  let vBase : Valuation vK.Completion ℝ≥0 := Valued.v
  let : vBase.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation
        (K := vK.Completion)).IsNontrivial)
  let : ValuativeRel vK.Completion :=
    _root_.finitePlaceCompletionValuativeRel vK hvKna
  let : vBase.Compatible :=
    Valuation.Compatible.ofValuation vBase
  let : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vBase).2
      inferInstance
  let : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  let : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  change
    ideleClassNormLocalHigherUnitExponent (K := K) (L := L) v =
      LocalClassFieldTheory.localConductorExponent vK.Completion E
  have hbridge (n : ℕ) :
      RayClass.localHigherUnitGroup v n ≤
          _root_.chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v ↔
        LocalFieldTheory.fieldPrincipalUnits vK.Completion n ≤
          LocalFieldTheory.localNormSubgroup
            vK.Completion E := by
    simpa [vK, hvK, hvKna, w, E] using
      (localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup_iff_fieldPrincipalUnits_le_localNormSubgroup
        (K := K) (L := L) v n)
  apply le_antisymm
  · apply
      ideleClassNormLocalHigherUnitExponent_min
        (K := K) (L := L) v
    exact
      (hbridge
        (LocalClassFieldTheory.localConductorExponent
          vK.Completion E)).2
        (LocalClassFieldTheory.localConductorExponent_spec
          vK.Completion E)
  · apply
      LocalClassFieldTheory.localConductorExponent_min
        vK.Completion E
    exact
      (hbridge
        (ideleClassNormLocalHigherUnitExponent
          (K := K) (L := L) v)).1
        (ideleClassNormLocalHigherUnitExponent_spec
          (K := K) (L := L) v)

end Abelian

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.OrdinaryNormClassField
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Class fields from ordinary idele-class norm neighbourhoods

An actual finite Galois norm subgroup contained in an ordinary
idele-class subgroup makes the transported subgroup norm-open in the
rational absolute class formation.  Finite abelian classification then
constructs its class field.  The final theorem below transports the
result back to the ordinary idele class group of the actual fixed field,
so its conclusion is an equality of genuine determinant-norm ranges.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation
open LocalClassFieldTheory
open Reciprocity

/-- Fix the canonical quotient group before converting fixed-field
equivalences to additive homomorphisms. -/
@[instance_reducible]
 noncomputable def ordinaryNormClassFieldIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

attribute [local instance] ordinaryNormClassFieldIdeleClassCommGroup

private theorem addSubgroup_map_map_eq_of_comp_eq
    {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    (S : AddSubgroup A) (f : A →+ B) (g : B →+ C) (h : A →+ C)
    (hcomp : g.comp f = h) :
    (S.map f).map g = S.map h := by
  rw [AddSubgroup.map_map, hcomp]

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/- The fixed-field typeclass data used by the topology comparison are kept
behind named constants.  This prevents every consumer from rebuilding the
same finite-dimensional and number-field proof terms while reducing the
dependent fixed-field type. -/
omit [FiniteDimensional K L] [IsGalois K L] in
 theorem numberFieldTowerFixedBaseFiniteDimensionalPackage :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)

omit [FiniteDimensional K L] [IsGalois K L] in
 theorem numberFieldTowerFixedBaseNumberFieldPackage :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) := by
  let hFiniteDimensional : FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
    numberFieldTowerFixedBaseFiniteDimensionalPackage K L
  exact
    NumberField.of_module_finite ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L))

omit [FiniteDimensional K L] [IsGalois K L] in
noncomputable local instance
    numberFieldTowerFixedBaseFiniteDimensional :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
  numberFieldTowerFixedBaseFiniteDimensionalPackage K L

omit [FiniteDimensional K L] [IsGalois K L] in
noncomputable local instance numberFieldTowerFixedBaseNumberField :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
  numberFieldTowerFixedBaseNumberFieldPackage K L

/- The norm-open subgroup and its openness proof form one opaque value.  Both
the classification theorem and the topology comparison consume projections
of this same package. -/
 noncomputable def ordinaryNormOpenSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    ClassFormation.FiniteAbelianSubextension.NormOpenAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L) := by
  let f : Additive (IdeleClassGroup K) →+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation (numberFieldTowerBaseSubgroup K L) :=
    (numberFieldTowerIdeleClassEquivAmbientFixed K L).toAddMonoidHom
  refine ⟨H.toAddSubgroup.map f, ?_⟩
  exact numberFieldTowerTransport_isNormOpen_of_normRange_le K L H hLH

private theorem ordinaryNormOpenSubgroup_val
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    (ordinaryNormOpenSubgroup K L H hLH).1 =
      H.toAddSubgroup.map
        (numberFieldTowerIdeleClassEquivAmbientFixed K L).toAddMonoidHom :=
  rfl

section FixedBaseTransport

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem numberFieldTowerIdeleClassEquivAmbientFixed_symm_apply
    (c : Additive (IdeleClassGroup K)) :
    (rationalAbstractFixedFieldIdeleClassEquivFixed
        (numberFieldTowerBaseSubgroup K L)).symm
      (numberFieldTowerIdeleClassEquivAmbientFixed K L c) =
        MulEquiv.toAdditive
          (ideleClassCongr
            (numberFieldTowerAbstractBaseFieldEquiv K L)) c := by
  let eFixed :=
    rationalAbstractFixedFieldIdeleClassEquivFixed
      (numberFieldTowerBaseSubgroup K L)
  let eBase :=
    MulEquiv.toAdditive
      (ideleClassCongr
        (numberFieldTowerAbstractBaseFieldEquiv K L))
  simpa only [numberFieldTowerIdeleClassEquivAmbientFixed,
    AddEquiv.trans_apply] using
      eFixed.symm_apply_apply (eBase c)

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem numberFieldTowerIdeleClassEquivAmbientFixed_comp :
    (rationalAbstractFixedFieldIdeleClassEquivFixed
        (numberFieldTowerBaseSubgroup K L)).symm.toAddMonoidHom.comp
      (numberFieldTowerIdeleClassEquivAmbientFixed K L).toAddMonoidHom =
        (MulEquiv.toAdditive
          (ideleClassCongr
            (numberFieldTowerAbstractBaseFieldEquiv K L))) := by
  apply AddMonoidHom.ext
  intro c
  exact
    numberFieldTowerIdeleClassEquivAmbientFixed_symm_apply
      K L (c : Additive (IdeleClassGroup K))

private theorem numberFieldTowerBaseTransport_isOpen_of_normRange_le_core
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    IsOpen
      (((H.toAddSubgroup).map
        (MulEquiv.toAdditive
          (ideleClassCongr
            (numberFieldTowerAbstractBaseFieldEquiv
              K L))).toAddMonoidHom :
        AddSubgroup
          (Additive
            (IdeleClassGroup
              (abstractFixedField ℚ (SeparableClosure ℚ)
                (numberFieldTowerBaseSubgroup K L))))) :
        Set
          (Additive
            (IdeleClassGroup
              (abstractFixedField ℚ (SeparableClosure ℚ)
                (numberFieldTowerBaseSubgroup K L))))) := by
  let B := numberFieldTowerBaseSubgroup K L
  let F := abstractFixedField ℚ (SeparableClosure ℚ) B
  let eFixed :
      Additive (IdeleClassGroup F) ≃+
        KummerTheory.ambientFixedAddSubgroup rationalIdeleClassRepresentation B :=
    rationalAbstractFixedFieldIdeleClassEquivFixed B
  let eBase : Additive (IdeleClassGroup K) ≃+ Additive (IdeleClassGroup F) :=
    MulEquiv.toAdditive
      (ideleClassCongr
        (numberFieldTowerAbstractBaseFieldEquiv K L))
  let eTower :
      Additive (IdeleClassGroup K) ≃+
        KummerTheory.ambientFixedAddSubgroup rationalIdeleClassRepresentation B :=
    numberFieldTowerIdeleClassEquivAmbientFixed K L
  let N : AddSubgroup
      (KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation B) :=
    (ordinaryNormOpenSubgroup K L H hLH).1
  have hN :
      IsNormOpen rationalIdeleClassRepresentation B N :=
    (ordinaryNormOpenSubgroup K L H hLH).2
  have hopen :=
    rationalNormOpenSubgroup_isOpen B N hN
  have hcomp :
      eFixed.symm.toAddMonoidHom.comp
          eTower.toAddMonoidHom =
        eBase.toAddMonoidHom :=
    numberFieldTowerIdeleClassEquivAmbientFixed_comp K L
  have hmap :
      rationalTransportedNormSubgroup B N =
        H.toAddSubgroup.map eBase.toAddMonoidHom := by
    simpa only [rationalTransportedNormSubgroup, N,
      ordinaryNormOpenSubgroup_val, AddSubgroup.map_map] using
      congrArg
        (fun f : Additive (IdeleClassGroup K) →+
            Additive (IdeleClassGroup F) =>
          AddSubgroup.map (N := Additive (IdeleClassGroup F)) f H.toAddSubgroup)
        hcomp
  exact
    (congrArg
      (fun S : AddSubgroup (Additive (IdeleClassGroup F)) =>
        IsOpen (S : Set (Additive (IdeleClassGroup F))))
      hmap).mp hopen

end FixedBaseTransport

/-- A finite Galois norm neighbourhood inside an ordinary idele-class
subgroup produces a finite abelian subextension whose abstract norm
subgroup is exactly the transported ordinary subgroup. -/
theorem exists_finiteAbelianSubextension_normSubgroup_eq_of_normRange_le
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    ∃ M : FiniteAbelianSubextension
        (numberFieldTowerBaseSubgroup K L),
      M.normSubgroup rationalIdeleClassRepresentation =
        (H.toAddSubgroup).map
          (numberFieldTowerIdeleClassEquivAmbientFixed
            K L).toAddMonoidHom := by
  let :=
    numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L
  let B : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
    { field := numberFieldTowerBaseSubgroup K L
      finite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L }
  let N := ordinaryNormOpenSubgroup K L H hLH
  obtain ⟨M, hM⟩ :
      ∃ M : FiniteAbelianSubextension
          (numberFieldTowerBaseSubgroup K L),
        FiniteAbelianSubextension.normSubgroupMap
            rationalIdeleClassRepresentation M = N :=
    FiniteAbelianSubextension.normSubgroupMap_surjective
      Reciprocity.rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom B N
  refine ⟨M, ?_⟩
  rw [← FiniteAbelianSubextension.normSubgroupMap_val]
  rw [congrArg Subtype.val hM]
  exact ordinaryNormOpenSubgroup_val K L H hLH

/-- The ordinary subgroup transported from `K` to its compatible
embedded fixed-field copy is open whenever it contains an actual finite
Galois norm subgroup.  This is the concrete comparison between the norm
topology and the usual idele-class topology at the chosen realization. -/
theorem numberFieldTowerBaseTransport_isOpen_of_normRange_le
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    let B := numberFieldTowerBaseSubgroup K L
    let F := abstractFixedField ℚ (SeparableClosure ℚ) B
    IsOpen
      (((H.toAddSubgroup).map
        (MulEquiv.toAdditive
          (ideleClassCongr
            (numberFieldTowerAbstractBaseFieldEquiv
              K L))).toAddMonoidHom :
        AddSubgroup (Additive (IdeleClassGroup F))) :
        Set (Additive (IdeleClassGroup F))) := by
  exact
    numberFieldTowerBaseTransport_isOpen_of_normRange_le_core
      K L H hLH

/-- The finite abelian subextension selected from an ordinary norm
neighbourhood.  This is the unique choice point for the realization API
below. -/
noncomputable def ordinaryNormClassFieldSubextension
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    FiniteAbelianSubextension (numberFieldTowerBaseSubgroup K L) :=
  Classical.choose
    (exists_finiteAbelianSubextension_normSubgroup_eq_of_normRange_le
      K L H hLH)

/-- The selected subextension has the prescribed abstract norm subgroup. -/
theorem ordinaryNormClassFieldSubextension_normSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    (ordinaryNormClassFieldSubextension K L H hLH).normSubgroup
        rationalIdeleClassRepresentation =
      H.toAddSubgroup.map
        (numberFieldTowerIdeleClassEquivAmbientFixed
          K L).toAddMonoidHom :=
  Classical.choose_spec
    (exists_finiteAbelianSubextension_normSubgroup_eq_of_normRange_le
      K L H hLH)

/-- The canonical fixed-field copy of the base used by every ordinary
norm-neighbourhood realization in the ambient extension `L / K`. -/
noncomputable abbrev ordinaryNormClassFieldBase : Type :=
  abstractFixedField ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)

omit [FiniteDimensional K L] [IsGalois K L] in
noncomputable instance ordinaryNormClassFieldBaseFiniteDimensional :
    FiniteDimensional ℚ (ordinaryNormClassFieldBase K L) :=
  numberFieldTowerFixedBaseFiniteDimensionalPackage K L

omit [FiniteDimensional K L] [IsGalois K L] in
noncomputable instance ordinaryNormClassFieldBaseNumberField :
    NumberField (ordinaryNormClassFieldBase K L) :=
  numberFieldTowerFixedBaseNumberFieldPackage K L

/-- The actual relative fixed field of the selected ordinary class-field
subextension. -/
noncomputable abbrev ordinaryNormClassFieldExtension
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) : Type :=
  abstractRelativeFixedField ℚ (SeparableClosure ℚ)
    (ordinaryNormClassFieldSubextension K L H hLH).below

noncomputable instance ordinaryNormClassFieldExtensionFiniteDimensional
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    FiniteDimensional (ordinaryNormClassFieldBase K L)
      (ordinaryNormClassFieldExtension K L H hLH) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (ordinaryNormClassFieldSubextension K L H hLH).field
    (ordinaryNormClassFieldSubextension K L H hLH).below
    (numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
    (ordinaryNormClassFieldSubextension K L H hLH).finite

noncomputable instance ordinaryNormClassFieldScalarTower
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    IsScalarTower ℚ (ordinaryNormClassFieldBase K L)
      (ordinaryNormClassFieldExtension K L H hLH) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

noncomputable instance ordinaryNormClassFieldAbsoluteFiniteDimensional
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    FiniteDimensional ℚ
      (ordinaryNormClassFieldExtension K L H hLH) :=
  FiniteDimensional.trans ℚ (ordinaryNormClassFieldBase K L)
    (ordinaryNormClassFieldExtension K L H hLH)

noncomputable instance ordinaryNormClassFieldExtensionNumberField
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    NumberField (ordinaryNormClassFieldExtension K L H hLH) :=
  NumberField.of_module_finite ℚ
    (ordinaryNormClassFieldExtension K L H hLH)

noncomputable instance ordinaryNormClassFieldExtensionIsGalois
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    IsGalois (ordinaryNormClassFieldBase K L)
      (ordinaryNormClassFieldExtension K L H hLH) :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (ordinaryNormClassFieldSubextension K L H hLH).field
    (ordinaryNormClassFieldSubextension K L H hLH).below
    (ordinaryNormClassFieldSubextension K L H hLH).normal

noncomputable instance ordinaryNormClassFieldExtensionIsAbelianGalois
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    IsAbelianGalois (ordinaryNormClassFieldBase K L)
      (ordinaryNormClassFieldExtension K L H hLH) :=
  finiteAbelianSubextensionAbstractRelativeFixedFieldIsAbelianGalois
    (ordinaryNormClassFieldSubextension K L H hLH)

/-- The canonical equivalence from the original base to the selected
fixed-field base. -/
noncomputable abbrev ordinaryNormClassFieldBaseEquiv :
    K ≃ₐ[ℚ] ordinaryNormClassFieldBase K L :=
  numberFieldTowerAbstractBaseFieldEquiv K L

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem ordinaryNormClassFieldBaseIdeleClassTransport_comp :
    let B := numberFieldTowerBaseSubgroup K L
    let eFixed := rationalAbstractFixedFieldIdeleClassEquivFixed B
    let eBase :=
      MulEquiv.toAdditive
        (ideleClassCongr (ordinaryNormClassFieldBaseEquiv K L))
    let eTower := numberFieldTowerIdeleClassEquivAmbientFixed K L
    eFixed.symm.toAddMonoidHom.comp eTower.toAddMonoidHom =
      eBase.toAddMonoidHom := by
  exact numberFieldTowerIdeleClassEquivAmbientFixed_comp K L

/-- The determinant-norm range of the selected ordinary class field is
the original subgroup transported to the canonical fixed-field base. -/
theorem ordinaryNormClassField_ideleClassNorm_range
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    (_root_.ideleClassNorm
      (ordinaryNormClassFieldBase K L)
      (ordinaryNormClassFieldExtension K L H hLH)).range.toAddSubgroup =
        H.toAddSubgroup.map
          (MulEquiv.toAdditive
            (ideleClassCongr
              (ordinaryNormClassFieldBaseEquiv K L))).toAddMonoidHom := by
  let M := ordinaryNormClassFieldSubextension K L H hLH
  let B := numberFieldTowerBaseSubgroup K L
  let hRelativeQuotientFinite : Finite
      (B.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup B M.field M.below) :=
    M.finite
  let eFixed := rationalAbstractFixedFieldIdeleClassEquivFixed B
  let eTower := numberFieldTowerIdeleClassEquivAmbientFixed K L
  let f : Additive (IdeleClassGroup K) →+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation B :=
    eTower.toAddMonoidHom
  let g : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation B →+
        Additive (IdeleClassGroup (ordinaryNormClassFieldBase K L)) :=
    eFixed.symm.toAddMonoidHom
  let h : Additive (IdeleClassGroup K) →+
      Additive (IdeleClassGroup (ordinaryNormClassFieldBase K L)) :=
    (MulEquiv.toAdditive
      (ideleClassCongr
        (ordinaryNormClassFieldBaseEquiv K L))).toAddMonoidHom
  have hnorm :
      (M.normSubgroup rationalIdeleClassRepresentation).map
          g =
        (_root_.ideleClassNorm
          (ordinaryNormClassFieldBase K L)
          (ordinaryNormClassFieldExtension K L H hLH)).range.toAddSubgroup := by
    simpa only [FiniteAbelianSubextension.normSubgroup,
      M, B, ordinaryNormClassFieldBase,
      ordinaryNormClassFieldExtension] using
      (map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
        B M.field M.below M.normal)
  have hcomp :
      g.comp f = h := by
    simpa only [f, g, h, eFixed, eTower] using
      (ordinaryNormClassFieldBaseIdeleClassTransport_comp K L)
  calc
    (_root_.ideleClassNorm
          (ordinaryNormClassFieldBase K L)
          (ordinaryNormClassFieldExtension K L H hLH)).range.toAddSubgroup =
        (M.normSubgroup rationalIdeleClassRepresentation).map
          g := hnorm.symm
    _ =
        (H.toAddSubgroup.map f).map g := by
      exact
        congrArg
          (fun S : AddSubgroup
              (KummerTheory.ambientFixedAddSubgroup
                rationalIdeleClassRepresentation B) =>
            AddSubgroup.map
              (N := Additive (IdeleClassGroup (ordinaryNormClassFieldBase K L))) g S)
          (ordinaryNormClassFieldSubextension_normSubgroup
            K L H hLH)
    _ = H.toAddSubgroup.map h := by
      exact
        addSubgroup_map_map_eq_of_comp_eq
          (A := Additive (IdeleClassGroup K))
          (B := KummerTheory.ambientFixedAddSubgroup
            rationalIdeleClassRepresentation B)
          (C := Additive
            (IdeleClassGroup (ordinaryNormClassFieldBase K L)))
          (S := H.toAddSubgroup)
          (f := f) (g := g) (h := h)
          (hcomp := hcomp)

end GlobalClassFields
end GlobalClassFieldTheory

end

end
