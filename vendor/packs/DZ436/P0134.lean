-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0083
public import DZ436.P0112
public import DZ436.P0116
public import DZ436.P0130
public import DZ436.P0073
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.Group.Hom.Instances
public import DZ436.P0131
public import DZ436.P0111
public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.InfinitePlaceArtin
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
# Archimedean Artin homomorphisms

At a ramified infinite place, the local extension is complex over
real.  Its Artin homomorphism sends the sign of a real unit to the
corresponding complex-conjugation element of the decomposition group.
At an unramified infinite place the decomposition group, and hence the
local homomorphism, is trivial.
-/

open scoped BigOperators Classical IsMulCommutative NumberField
  NumberField.LiesOver
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open HilbertRamification
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

section Galois

variable [IsGalois K L]

 noncomputable def ramifiedInfinitePlaceConjugation
    (w : InfinitePlace L) (hRamified : w.IsRamified K) :
    L ≃ₐ[K] L :=
  Classical.choose
    (InfinitePlace.exists_isConj_of_isRamified
      (k := K) (K := L)
      ((InfinitePlace.mk_embedding w).symm ▸ hRamified))

omit [NumberField K] [NumberField L] in
private theorem ramifiedInfinitePlaceConjugation_isConj
    (w : InfinitePlace L) (hRamified : w.IsRamified K) :
    NumberField.ComplexEmbedding.IsConj
      (InfinitePlace.embedding w)
      (ramifiedInfinitePlaceConjugation
        (K := K) w hRamified) :=
  Classical.choose_spec
    (InfinitePlace.exists_isConj_of_isRamified
      (k := K) (K := L)
      ((InfinitePlace.mk_embedding w).symm ▸ hRamified))

omit [NumberField K] [NumberField L] in
 theorem ramifiedInfinitePlaceConjugation_sq
    (w : InfinitePlace L) (hRamified : w.IsRamified K) :
    ramifiedInfinitePlaceConjugation
          (K := K) w hRamified *
        ramifiedInfinitePlaceConjugation
          (K := K) w hRamified =
      1 := by
  ext x
  simpa using
    NumberField.ComplexEmbedding.isConj_apply_apply
      (ramifiedInfinitePlaceConjugation_isConj
        (K := K) w hRamified) x

/-- The archimedean Artin homomorphism associated with a specified
infinite place above the base place. -/
noncomputable def infinitePlaceArtinMonoidHomOfPlace
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    v.Completionˣ →* (L ≃ₐ[K] L) := by
  by_cases hUnramified : w.IsUnramified K
  · exact 1
  · have hRamified : w.IsRamified K :=
      hUnramified
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hRamified.isReal
    let signToGalois : ℤˣ →* (L ≃ₐ[K] L) :=
      { toFun := fun u =>
          if u = 1 then 1
          else
            ramifiedInfinitePlaceConjugation
              (K := K) w hRamified
        map_one' := ite_eq_left rfl
        map_mul' := by
          intro x y
          rcases Int.units_eq_one_or x with rfl | rfl
          · simp
          rcases Int.units_eq_one_or y with rfl | rfl
          · simp
          · simp [
              ramifiedInfinitePlaceConjugation_sq
                (K := K) w hRamified] }
    let completionUnitsEquivRealUnits :
        v.Completionˣ ≃* ℝˣ :=
      Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal).toMulEquiv
    exact
      signToGalois.comp
        (LocalClassFieldTheory.realUnitsSign.comp
          completionUnitsEquivRealUnits.toMonoidHom)

/-- The actual local Artin homomorphism at an infinite place, using
the infinite place of `L` already chosen by the local-block API. -/
noncomputable def chosenInfinitePlaceArtinMonoidHom
    (v : InfinitePlace K) :
    v.Completionˣ →* (L ≃ₐ[K] L) :=
  infinitePlaceArtinMonoidHomOfPlace
    (K := K) (L := L) v
    (chosenInfinitePlaceAbove
      (L := L) v)
    (chosenInfinitePlaceAbove_comap
      (L := L) v)

omit [NumberField K] [NumberField L] in
/-- At a ramified real place, the actual chosen local Artin symbol of
negative one is complex conjugation along the chosen infinite place
upstairs.  The statement exposes the intrinsic property of the Artin
value, without exposing the auxiliary conjugation chosen in its
construction. -/
theorem chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    NumberField.ComplexEmbedding.IsConj
      (InfinitePlace.embedding
        (chosenInfinitePlaceAbove (L := L) v))
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v (-1 : v.Completionˣ)) := by
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw :
      w.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap (L := L) v
  have hvReal : v.IsReal := by
    rw [← hw]
    exact hRamified.isReal
  have hsign :
      LocalClassFieldTheory.realUnitsSign
          (Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hvReal).toMulEquiv
            (-1 : v.Completionˣ)) =
        (-1 : ℤˣ) := by
    apply Units.ext
    simp [LocalClassFieldTheory.realUnitsSign]
  have hConj :=
    ramifiedInfinitePlaceConjugation_isConj
      (K := K) w hRamified
  change
    NumberField.ComplexEmbedding.IsConj
      (InfinitePlace.embedding w)
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v (-1 : v.Completionˣ))
  have hUnramified : ¬ w.IsUnramified K := hRamified
  have hUnramified' :
      ¬ (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
    simpa only [w] using hUnramified
  have hsignNe :
      LocalClassFieldTheory.realUnitsSign
          (Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hvReal).toMulEquiv
            (-1 : v.Completionˣ)) ≠ 1 := by
    rw [hsign]
    decide
  unfold chosenInfinitePlaceArtinMonoidHom
  unfold infinitePlaceArtinMonoidHomOfPlace
  simp only [dite_eq_right hUnramified', MonoidHom.comp_apply]
  change
    NumberField.ComplexEmbedding.IsConj
      (InfinitePlace.embedding w)
      (if
          LocalClassFieldTheory.realUnitsSign
              (Units.mapEquiv
                (InfinitePlace.Completion.ringEquivRealOfIsReal
                  hvReal).toMulEquiv
                (-1 : v.Completionˣ)) =
            1 then
        1
      else
        ramifiedInfinitePlaceConjugation
          (K := K)
          (chosenInfinitePlaceAbove (L := L) v)
          hUnramified')
  rw [ite_eq_right hsignNe]
  simpa only [w] using hConj

end Galois

section AbelianTower

variable [IsAbelianGalois K L]

omit [NumberField K] [NumberField L] in
/-- In an abelian extension, the archimedean Artin homomorphism is
independent of the chosen infinite place above the base place. -/
theorem infinitePlaceArtinMonoidHomOfPlace_eq
    (v : InfinitePlace K)
    (w w' : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hw' : w'.comap (algebraMap K L) = v) :
    infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := L) v w hw =
      infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := L) v w' hw' := by
  obtain ⟨g, hg⟩ :=
    InfinitePlace.exists_smul_eq_of_comap_eq
      (hw.trans hw'.symm)
  have hUnramified :
      w.IsUnramified K ↔ w'.IsUnramified K := by
    rw [InfinitePlace.isUnramified_iff,
      InfinitePlace.isUnramified_iff, hw, hw']
    rw [← hg, InfinitePlace.isReal_smul_iff]
  by_cases hwUnramified : w.IsUnramified K
  · have hw'Unramified : w'.IsUnramified K :=
      hUnramified.mp hwUnramified
    simp [infinitePlaceArtinMonoidHomOfPlace,
      hwUnramified, hw'Unramified]
  · have hw'Unramified : ¬ w'.IsUnramified K :=
      fun h => hwUnramified (hUnramified.mpr h)
    have hwRamified : w.IsRamified K := hwUnramified
    have hw'Ramified : w'.IsRamified K := hw'Unramified
    let sigma :=
      ramifiedInfinitePlaceConjugation
        (K := K) w hwRamified
    let sigma' :=
      ramifiedInfinitePlaceConjugation
        (K := K) w' hw'Ramified
    have hsigma :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K) w hwRamified
    have hsigma' :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K) w' hw'Ramified
    have hsigmaMem :
        sigma ∈
          MulAction.stabilizer (L ≃ₐ[K] L) w := by
      rw [← InfinitePlace.mk_embedding w,
        InfinitePlace.mem_stabilizer_mk_iff]
      exact Or.inr hsigma
    have hsigmaMem' :
        sigma ∈
          MulAction.stabilizer (L ≃ₐ[K] L) w' := by
      rw [← hg]
      rw [MulAction.mem_stabilizer_iff] at hsigmaMem
      rw [MulAction.mem_stabilizer_iff]
      calc
        sigma • (g • w) =
            (sigma * g) • w :=
          (mul_smul sigma g w).symm
        _ = (g * sigma) • w := by
          rw [mul_comm]
        _ = g • (sigma • w) :=
          mul_smul g sigma w
        _ = g • w := by
          rw [hsigmaMem]
    have hsigmaNe : sigma ≠ 1 :=
      (NumberField.ComplexEmbedding.isConj_ne_one_iff
        hsigma).2
        (InfinitePlace.isComplex_iff.mp
          hwRamified.isComplex)
    have hsigmaAtW' :
        NumberField.ComplexEmbedding.IsConj
          (InfinitePlace.embedding w') sigma := by
      rw [← InfinitePlace.mk_embedding w',
        InfinitePlace.mem_stabilizer_mk_iff] at hsigmaMem'
      exact hsigmaMem'.resolve_left hsigmaNe
    have hsigmaEq : sigma = sigma' :=
      hsigmaAtW'.ext hsigma'
    apply MonoidHom.ext
    intro x
    simp [infinitePlaceArtinMonoidHomOfPlace,
      hwUnramified, hw'Unramified,
      sigma, sigma', hsigmaEq]

omit [NumberField K] [NumberField L] in
/-- Archimedean Artin homomorphisms attached to specified places commute
with restriction through an abelian tower. -/
theorem infinitePlaceArtinMonoidHomOfPlace_restrict_tower
    {E : Type}
    [Field E] [NumberField E]
    [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [IsGalois K E]
    (v : InfinitePlace K)
    (wL : InfinitePlace L)
    (hwL : wL.comap (algebraMap K L) = v)
    (hwE :
      (wL.comap (algebraMap E L)).comap
          (algebraMap K E) = v) :
    (AlgEquiv.restrictNormalHom E).comp
        (infinitePlaceArtinMonoidHomOfPlace
          (K := K) (L := L) v wL hwL) =
      infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := E) v
        (wL.comap (algebraMap E L)) hwE := by
  let wE := wL.comap (algebraMap E L)
  by_cases hLUnramified : wL.IsUnramified K
  · have hEUnramified : wE.IsUnramified K :=
      hLUnramified.comap E
    simp [infinitePlaceArtinMonoidHomOfPlace,
      hLUnramified, hEUnramified, wE]
  · have hLRamified : wL.IsRamified K :=
      hLUnramified
    have hvReal : v.IsReal := by
      rw [← hwL]
      exact hLRamified.isReal
    let sigmaL :=
      ramifiedInfinitePlaceConjugation
        (K := K) wL hLRamified
    let sigmaR : E ≃ₐ[K] E :=
      AlgEquiv.restrictNormalHom E sigmaL
    have hsigmaL :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K) wL hLRamified
    let phi : E →+* ℂ :=
      (InfinitePlace.embedding wL).comp
        (algebraMap E L)
    have hphi :
        NumberField.ComplexEmbedding.IsConj
          phi sigmaR := by
      apply RingHom.ext
      intro x
      change
        star
            (InfinitePlace.embedding wL
              (algebraMap E L x)) =
          InfinitePlace.embedding wL
            (algebraMap E L (sigmaR x))
      rw [show
        algebraMap E L (sigmaR x) =
          sigmaL (algebraMap E L x) by
          dsimp [sigmaR]
          exact AlgEquiv.restrictNormal_commutes sigmaL E x]
      exact (hsigmaL.eq (algebraMap E L x)).symm
    have hmk : InfinitePlace.mk phi = wE := by
      change
        InfinitePlace.mk
            ((InfinitePlace.embedding wL).comp
              (algebraMap E L)) =
          wL.comap (algebraMap E L)
      conv_rhs => rw [← InfinitePlace.mk_embedding wL]
      rw [InfinitePlace.comap_mk]
    by_cases hEUnramified : wE.IsUnramified K
    · have hEUnramified' :
          (wL.comap (algebraMap E L)).IsUnramified K := by
        simpa only [wE] using hEUnramified
      have hsigmaR : sigmaR = 1 :=
        hphi.isUnramified_mk_iff.mp
          (hmk.symm ▸ hEUnramified)
      apply MonoidHom.ext
      intro x
      unfold infinitePlaceArtinMonoidHomOfPlace
      rw [dite_eq_right hLUnramified, dite_eq_left hEUnramified']
      simp only [MonoidHom.comp_apply]
      dsimp
      split_ifs with hsign
      · simp
      · simpa [sigmaR, sigmaL] using hsigmaR
    · have hEUnramified' :
          ¬ (wL.comap (algebraMap E L)).IsUnramified K := by
        simpa only [wE] using hEUnramified
      have hERamified : wE.IsRamified K :=
        hEUnramified
      let sigmaE :=
        ramifiedInfinitePlaceConjugation
          (K := K) wE hERamified
      have hsigmaE :=
        ramifiedInfinitePlaceConjugation_isConj
          (K := K) wE hERamified
      have hsigmaRNe : sigmaR ≠ 1 := by
        intro hsigmaR
        have :
            (InfinitePlace.mk phi).IsUnramified K :=
          hphi.isUnramified_mk_iff.mpr hsigmaR
        exact hEUnramified (hmk ▸ this)
      have hsigmaRMem :
          sigmaR ∈
            MulAction.stabilizer (E ≃ₐ[K] E) wE := by
        rw [← hmk,
          InfinitePlace.mem_stabilizer_mk_iff]
        exact Or.inr hphi
      have hsigmaRAtWE :
          NumberField.ComplexEmbedding.IsConj
            (InfinitePlace.embedding wE) sigmaR := by
        rw [← InfinitePlace.mk_embedding wE,
          InfinitePlace.mem_stabilizer_mk_iff] at hsigmaRMem
        exact hsigmaRMem.resolve_left hsigmaRNe
      have hsigmaREq : sigmaR = sigmaE :=
        hsigmaRAtWE.ext hsigmaE
      apply MonoidHom.ext
      intro x
      unfold infinitePlaceArtinMonoidHomOfPlace
      rw [dite_eq_right hLUnramified, dite_eq_right hEUnramified']
      simp only [MonoidHom.comp_apply]
      dsimp
      split_ifs with hsign
      · simp
      · simpa [sigmaR, sigmaL, sigmaE] using hsigmaREq

/-- The norm from a complex archimedean completion to a real completion
is positive under the canonical real coordinate. -/
theorem infinitePlace_normUnits_real_complex_pos
    {K' : Type}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : InfinitePlace K) (W : InfinitePlace K')
    (hW : W.comap (algebraMap K K') = v)
    (hvReal : v.IsReal) (hWComplex : W.IsComplex)
    (x : W.Completionˣ) :
    letI : W.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) hW⟩
    0 <
      InfinitePlace.Completion.ringEquivRealOfIsReal
        hvReal
        (LocalFieldTheory.normUnits
          v.Completion W.Completion x :
            v.Completion) := by
  let : W.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hW⟩
  let eReal :
      v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hvReal
  let eComplex :
      W.Completion ≃+* ℂ :=
    InfinitePlace.Completion.ringEquivComplexOfIsComplex
      hWComplex
  let :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding W)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      W hvReal
  have hCompatible :
      RingHom.comp (algebraMap ℝ ℂ) eReal =
        RingHom.comp eComplex
          (algebraMap v.Completion W.Completion) := by
    ext z
    simp [eReal, eComplex]
  have hNorm :=
    LocalClassFieldTheory.normUnits_map_ringEquiv
      eReal eComplex hCompatible x
  have hNormVal := congrArg Units.val hNorm
  change
    0 <
      ((Units.mapEquiv eReal.toMulEquiv
        (LocalFieldTheory.normUnits
          v.Completion W.Completion x) : ℝˣ) : ℝ)
  rw [hNormVal]
  change
    0 <
      Algebra.norm ℝ
        (eComplex (x : W.Completion))
  rw [Algebra.norm_complex_apply, Complex.normSq_pos]
  exact (map_ne_zero eComplex).2 (Units.ne_zero x)

/-- The norm between real archimedean completions agrees with the
transported local unit under their canonical real coordinates. -/
theorem infinitePlace_normUnits_real_real
    {K' : Type}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : InfinitePlace K) (W : InfinitePlace K')
    (hW : W.comap (algebraMap K K') = v)
    (hvReal : v.IsReal) (hWReal : W.IsReal)
    (x : W.Completionˣ) :
    letI : W.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) hW⟩
    Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal).toMulEquiv
        (LocalFieldTheory.normUnits
          v.Completion W.Completion x) =
      Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          hWReal).toMulEquiv x := by
  let : W.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hW⟩
  let eBase :
      v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hvReal
  let eExtension :
      W.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hWReal
  let :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding W)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      W hvReal
  have hCompatible :
      RingHom.comp (algebraMap ℝ ℝ) eBase =
        RingHom.comp eExtension
          (algebraMap v.Completion W.Completion) := by
    ext z
    change
      InfinitePlace.Completion.extensionEmbeddingOfIsReal
          hvReal z =
        InfinitePlace.Completion.extensionEmbeddingOfIsReal
          hWReal ((algebraMap v.Completion W.Completion) z)
    apply Complex.ofReal_injective
    simpa only [
      InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply] using
      (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
        W (v := v)).symm
  simpa only [
    LocalFieldTheory.normUnits,
    Algebra.norm_self,
    Units.map_id,
    MonoidHom.id_apply
  ] using
    LocalClassFieldTheory.normUnits_map_ringEquiv
      eBase eExtension hCompatible x

omit [NumberField L] in
/-- The archimedean Artin map attached to specified places carries a
local norm to the restriction of the upper Artin element. -/
theorem infinitePlaceArtinMonoidHomOfPlace_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : InfinitePlace K) (W : InfinitePlace K')
    (w' : InfinitePlace L')
    (hW : W.comap (algebraMap K K') = v)
    (hw' : w'.comap (algebraMap K' L') = W) :
    let w := w'.comap (algebraMap L L')
    let hw : w.comap (algebraMap K L) = v := by
      dsimp only [w]
      rw [← InfinitePlace.comap_comp,
        ← IsScalarTower.algebraMap_eq K L L',
        IsScalarTower.algebraMap_eq K K' L',
        InfinitePlace.comap_comp, hw', hW]
    letI : W.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) hW⟩
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (infinitePlaceArtinMonoidHomOfPlace
          (K := K') (L := L') W w' hw') =
      (infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := L) v w hw).comp
        (LocalFieldTheory.normUnits
          v.Completion W.Completion) := by
  let w := w'.comap (algebraMap L L')
  have hw :
      w.comap (algebraMap K L) = v := by
    dsimp only [w]
    rw [← InfinitePlace.comap_comp,
      ← IsScalarTower.algebraMap_eq K L L',
      IsScalarTower.algebraMap_eq K K' L',
      InfinitePlace.comap_comp, hw', hW]
  let : W.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hW⟩
  dsimp only
  by_cases hUpperUnramified : w'.IsUnramified K'
  · by_cases hLowerUnramified : w.IsUnramified K
    · have hLowerUnramified' :
          (w'.comap (algebraMap L L')).IsUnramified K := by
        simpa only [w] using hLowerUnramified
      unfold infinitePlaceArtinMonoidHomOfPlace
      rw [dite_eq_left hUpperUnramified, dite_eq_left hLowerUnramified']
      simp
    · have hLowerUnramified' :
          ¬ (w'.comap (algebraMap L L')).IsUnramified K := by
        simpa only [w] using hLowerUnramified
      have hLowerRamified : w.IsRamified K :=
        hLowerUnramified
      have hvReal : v.IsReal := by
        rw [← hw]
        exact hLowerRamified.isReal
      have hw'Complex : w'.IsComplex := by
        rw [← InfinitePlace.not_isReal_iff_isComplex]
        intro hw'Real
        have hwReal : w.IsReal := by
          exact hw'Real.comap (algebraMap L L')
        exact
          (InfinitePlace.not_isComplex_iff_isReal.mpr
            hwReal) hLowerRamified.isComplex
      have hWComplex : W.IsComplex := by
        rcases
            InfinitePlace.isUnramified_iff.mp
              hUpperUnramified with
          hw'Real | hWComplex
        · exact
            (InfinitePlace.not_isReal_iff_isComplex.mpr
              hw'Complex hw'Real).elim
        · simpa only [hw'] using hWComplex
      apply MonoidHom.ext
      intro x
      have hPositive :=
        infinitePlace_normUnits_real_complex_pos
          (K := K) v W hW hvReal hWComplex x
      have hSign :
          LocalClassFieldTheory.realUnitsSign
              (Units.mapEquiv
                (InfinitePlace.Completion.ringEquivRealOfIsReal
                  hvReal).toMulEquiv
                (LocalFieldTheory.normUnits
                  v.Completion W.Completion x)) =
            1 :=
        MonoidHom.mem_ker.mp
          ((LocalClassFieldTheory.mem_realUnitsSign_ker_iff _).2
            hPositive)
      unfold infinitePlaceArtinMonoidHomOfPlace
      rw [dite_eq_left hUpperUnramified, dite_eq_right hLowerUnramified']
      simp only [MonoidHom.comp_apply]
      dsimp
      split_ifs with hsign
      · exact map_one _
      · exact (hsign hSign).elim
  · have hUpperRamified : w'.IsRamified K' :=
      hUpperUnramified
    have hWReal : W.IsReal := by
      rw [← hw']
      exact hUpperRamified.isReal
    have hvReal : v.IsReal := by
      rw [← hW]
      exact hWReal.comap (algebraMap K K')
    let sigmaUpper :=
      ramifiedInfinitePlaceConjugation
        (K := K') w' hUpperRamified
    let sigmaRestricted : L ≃ₐ[K] L :=
      ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)) sigmaUpper
    have hSigmaUpper :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K') w' hUpperRamified
    let phi : L →+* ℂ :=
      (InfinitePlace.embedding w').comp
        (algebraMap L L')
    have hphi :
        NumberField.ComplexEmbedding.IsConj
          phi sigmaRestricted := by
      apply RingHom.ext
      intro x
      change
        star
            (InfinitePlace.embedding w'
              (algebraMap L L' x)) =
          InfinitePlace.embedding w'
            (algebraMap L L' (sigmaRestricted x))
      rw [show
        algebraMap L L' (sigmaRestricted x) =
          sigmaUpper (algebraMap L L' x) by
          dsimp [sigmaRestricted]
          change
            algebraMap L L'
                ((AlgEquiv.restrictNormal
                  (AlgEquiv.restrictScalars K sigmaUpper) L) x) =
              sigmaUpper (algebraMap L L' x)
          rw [AlgEquiv.restrictNormal_commutes]
          rfl]
      exact (hSigmaUpper.eq (algebraMap L L' x)).symm
    have hmk : InfinitePlace.mk phi = w := by
      change
        InfinitePlace.mk
            ((InfinitePlace.embedding w').comp
              (algebraMap L L')) =
          w'.comap (algebraMap L L')
      conv_rhs => rw [← InfinitePlace.mk_embedding w']
      rw [InfinitePlace.comap_mk]
    have hSign (x : W.Completionˣ) :
        LocalClassFieldTheory.realUnitsSign
            (Units.mapEquiv
              (InfinitePlace.Completion.ringEquivRealOfIsReal
                hWReal).toMulEquiv x) =
          LocalClassFieldTheory.realUnitsSign
            (Units.mapEquiv
              (InfinitePlace.Completion.ringEquivRealOfIsReal
                hvReal).toMulEquiv
              (LocalFieldTheory.normUnits
                v.Completion W.Completion x)) := by
      rw [infinitePlace_normUnits_real_real
        (K := K) v W hW hvReal hWReal x]
    by_cases hLowerUnramified : w.IsUnramified K
    · have hLowerUnramified' :
          (w'.comap (algebraMap L L')).IsUnramified K := by
        simpa only [w] using hLowerUnramified
      have hSigmaRestricted : sigmaRestricted = 1 :=
        hphi.isUnramified_mk_iff.mp
          (hmk.symm ▸ hLowerUnramified)
      apply MonoidHom.ext
      intro x
      unfold infinitePlaceArtinMonoidHomOfPlace
      rw [dite_eq_right hUpperUnramified, dite_eq_left hLowerUnramified']
      simp only [MonoidHom.comp_apply]
      dsimp
      split_ifs with hsign
      · change
          ((AlgEquiv.restrictNormalHom L).comp
            (AlgEquiv.restrictScalarsHom K)) 1 =
            1
        exact map_one _
      · simpa [sigmaRestricted, sigmaUpper] using hSigmaRestricted
    · have hLowerUnramified' :
          ¬ (w'.comap (algebraMap L L')).IsUnramified K := by
        simpa only [w] using hLowerUnramified
      have hLowerRamified : w.IsRamified K :=
        hLowerUnramified
      let sigmaLower :=
        ramifiedInfinitePlaceConjugation
          (K := K) w hLowerRamified
      have hSigmaLower :=
        ramifiedInfinitePlaceConjugation_isConj
          (K := K) w hLowerRamified
      have hSigmaRestrictedNe :
          sigmaRestricted ≠ 1 := by
        intro hSigmaRestricted
        have :
            (InfinitePlace.mk phi).IsUnramified K :=
          hphi.isUnramified_mk_iff.mpr
            hSigmaRestricted
        exact hLowerUnramified (hmk ▸ this)
      have hSigmaRestrictedMem :
          sigmaRestricted ∈
            MulAction.stabilizer
              (L ≃ₐ[K] L) w := by
        rw [← hmk,
          InfinitePlace.mem_stabilizer_mk_iff]
        exact Or.inr hphi
      have hSigmaRestrictedAtW :
          NumberField.ComplexEmbedding.IsConj
            (InfinitePlace.embedding w)
            sigmaRestricted := by
        rw [← InfinitePlace.mk_embedding w,
          InfinitePlace.mem_stabilizer_mk_iff] at hSigmaRestrictedMem
        exact
          hSigmaRestrictedMem.resolve_left
            hSigmaRestrictedNe
      have hSigmaEq :
          sigmaRestricted = sigmaLower :=
        hSigmaRestrictedAtW.ext hSigmaLower
      apply MonoidHom.ext
      intro x
      unfold infinitePlaceArtinMonoidHomOfPlace
      rw [dite_eq_right hUpperUnramified, dite_eq_right hLowerUnramified']
      simp only [MonoidHom.comp_apply]
      dsimp
      split_ifs with hsignUpper hsignLower hsignLower
      · exact map_one _
      · exact (hsignLower ((hSign x).symm.trans hsignUpper)).elim
      · exact (hsignUpper ((hSign x).trans hsignLower)).elim
      · simpa [sigmaRestricted, sigmaUpper, sigmaLower] using hSigmaEq

omit [NumberField K] [NumberField L] in
/-- Archimedean local factors commute with restriction in an abelian
number-field tower. -/
theorem chosenInfinitePlaceArtinMonoidHom_restrict_tower
    {E : Type}
    [Field E] [NumberField E]
    [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [IsAbelianGalois K E]
    (v : InfinitePlace K) :
    (AlgEquiv.restrictNormalHom E).comp
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := E) v := by
  let wL :=
    chosenInfinitePlaceAbove
      (L := L) v
  let wE := wL.comap (algebraMap E L)
  have hwL :
      wL.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap
      (L := L) v
  have hwE :
      wE.comap (algebraMap K E) = v := by
    dsimp only [wE]
    rw [← InfinitePlace.comap_comp,
      ← IsScalarTower.algebraMap_eq K E L, hwL]
  calc
    (AlgEquiv.restrictNormalHom E).comp
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := E) v wE hwE :=
      infinitePlaceArtinMonoidHomOfPlace_restrict_tower
        (K := K) (L := L) (E := E)
        v wL hwL hwE
    _ = chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := E) v :=
      infinitePlaceArtinMonoidHomOfPlace_eq
        (K := K) (L := E) v wE
        (chosenInfinitePlaceAbove
          (L := E) v)
        hwE
        (chosenInfinitePlaceAbove_comap
          (L := E) v)

omit [NumberField L] in
/-- In an actual number-field diamond `K ⊂ K'`, `L ⊂ L'`, the
archimedean local Artin factor commutes with the ordinary completion
norm and with the standard restriction composite supplied by mathlib. -/
theorem chosenInfinitePlaceArtinMonoidHom_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (W : InfinitePlace K') :
    let v := infinitePlaceBelow (K := K) W
    letI : W.1.LiesOver v.1 := ⟨rfl⟩
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (chosenInfinitePlaceArtinMonoidHom
          (K := K') (L := L') W) =
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v).comp
        (LocalFieldTheory.normUnits
          v.Completion W.Completion) := by
  let v := infinitePlaceBelow (K := K) W
  let w' :=
    chosenInfinitePlaceAbove
      (L := L') W
  let w := w'.comap (algebraMap L L')
  have hW :
      W.comap (algebraMap K K') = v := rfl
  have hw' :
      w'.comap (algebraMap K' L') = W :=
    chosenInfinitePlaceAbove_comap
      (L := L') W
  have hw :
      w.comap (algebraMap K L) = v := by
    dsimp only [w]
    rw [← InfinitePlace.comap_comp,
      ← IsScalarTower.algebraMap_eq K L L',
      IsScalarTower.algebraMap_eq K K' L',
      InfinitePlace.comap_comp, hw', hW]
  let : W.1.LiesOver v.1 := ⟨rfl⟩
  calc
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (chosenInfinitePlaceArtinMonoidHom
          (K := K') (L := L') W) =
      (infinitePlaceArtinMonoidHomOfPlace
        (K := K) (L := L) v w hw).comp
          (LocalFieldTheory.normUnits
            v.Completion W.Completion) :=
      infinitePlaceArtinMonoidHomOfPlace_norm_restriction
        (K := K) (L := L) v W w' hW hw'
    _ =
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v).comp
          (LocalFieldTheory.normUnits
            v.Completion W.Completion) := by
      rw [chosenInfinitePlaceArtinMonoidHom]
      rw [infinitePlaceArtinMonoidHomOfPlace_eq
        (K := K) (L := L) v w
        (chosenInfinitePlaceAbove
          (L := L) v)
        hw
        (chosenInfinitePlaceAbove_comap
          (L := L) v)]

end AbelianTower

section Galois

variable [IsGalois K L]

omit [NumberField K] [NumberField L] in
/-- The chosen archimedean Artin homomorphism is continuous. -/
theorem chosenInfinitePlaceArtinMonoidHom_continuous
    (v : InfinitePlace K) :
    Continuous
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v) := by
  classical
  let w :=
    chosenInfinitePlaceAbove
      (L := L) v
  by_cases hUnramified : w.IsUnramified K
  · have hUnramified' :
        (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hUnramified']
    exact continuous_const
  · have hUnramified' :
        ¬ (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    have hRamified : w.IsRamified K := hUnramified
    have hvReal : v.IsReal := by
      rw [← chosenInfinitePlaceAbove_comap (L := L) v]
      exact hRamified.isReal
    let e : v.Completionˣ ≃ₜ* ℝˣ :=
      Units.mapContinuousMulEquiv
        (RayClass.realCompletionContinuousMulEquiv v hvReal)
    let signToGalois : ℤˣ → (L ≃ₐ[K] L) :=
      fun u =>
        if u = 1 then 1
        else
          ramifiedInfinitePlaceConjugation
            (K := K)
            (chosenInfinitePlaceAbove (L := L) v)
            hUnramified'
    have hSignToGalois : Continuous signToGalois :=
      continuous_of_discreteTopology
    have hMap :
        Continuous fun x : v.Completionˣ =>
          Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hvReal).toMulEquiv x := by
      change Continuous e
      exact e.continuous_toFun
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_right hUnramified']
    change
      Continuous fun x : v.Completionˣ =>
        signToGalois
          (LocalClassFieldTheory.realUnitsSign
            (Units.mapEquiv
              (InfinitePlace.Completion.ringEquivRealOfIsReal
                hvReal).toMulEquiv x))
    exact hSignToGalois.comp
      (LocalClassFieldTheory.realUnitsSign_continuous.comp hMap)

omit [NumberField K] [NumberField L] in
/-- A positive element at a real place has trivial archimedean Artin
symbol. -/
theorem chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
    (v : InfinitePlace K) (hvReal : v.IsReal)
    (x : v.Completionˣ)
    (hx :
      0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal (x : v.Completion)) :
    chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x = 1 := by
  let e : v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hvReal
  let eu : v.Completionˣ ≃* ℝˣ :=
    Units.mapEquiv e.toMulEquiv
  have hx' : 0 < (eu x : ℝ) := by
    simpa [eu, e] using hx
  have hsign :
      LocalClassFieldTheory.realUnitsSign (eu x) = 1 :=
    MonoidHom.mem_ker.mp
      ((LocalClassFieldTheory.mem_realUnitsSign_ker_iff
        (eu x)).2 hx')
  have hsign' :
      LocalClassFieldTheory.realUnitsSign
          (Units.mapEquiv
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hvReal).toMulEquiv x) = 1 := by
    simpa [eu, e] using hsign
  let w :=
    chosenInfinitePlaceAbove
      (L := L) v
  by_cases hUnramified : w.IsUnramified K
  · have hUnramified' :
        (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hUnramified']
    rfl
  · have hUnramified' :
        ¬ (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_right hUnramified']
    simp only [MonoidHom.comp_apply]
    change
      (if
          LocalClassFieldTheory.realUnitsSign
              (Units.mapEquiv
                (InfinitePlace.Completion.ringEquivRealOfIsReal
                  hvReal).toMulEquiv x) =
            1 then
        1
      else _) =
        1
    rw [hsign']
    simp

/-- The kernel of the actual Artin homomorphism at an infinite place
is exactly the determinant-norm image on the corresponding tensor
factor. -/
theorem chosenInfinitePlaceArtinMonoidHom_ker
    (v : InfinitePlace K) :
    MonoidHom.ker
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  let w :=
    chosenInfinitePlaceAbove
      (L := L) v
  have hw :
      w.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap
      (L := L) v
  let : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  rw [
    infiniteTensorNormSubgroup_eq_localNormSubgroup
      (K := K) (L := L) v w hw]
  by_cases hUnramified : w.IsUnramified K
  · have hDegree :
        Module.finrank v.Completion w.Completion = 1 :=
      InfinitePlace.IsUnramified.finrank_eq_one v hUnramified
    have hNormTop :
        localNormSubgroup
          v.Completion w.Completion = ⊤ := by
      apply top_unique
      intro x _
      refine
        ⟨Units.map
            (algebraMap
              v.Completion w.Completion).toMonoidHom x,
          ?_⟩
      apply Units.ext
      change
        Algebra.norm v.Completion
            (algebraMap v.Completion w.Completion
              (x : v.Completion)) =
          (x : v.Completion)
      rw [Algebra.norm_algebraMap, hDegree, pow_one]
    rw [hNormTop, MonoidHom.ker_eq_top_iff]
    have hUnramified' :
        (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
      simpa only [w] using hUnramified
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hUnramified']
  · have hRamified : w.IsRamified K :=
      hUnramified
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hRamified.isReal
    let σ :=
      ramifiedInfinitePlaceConjugation
        (K := K) w hRamified
    have hσ :=
      ramifiedInfinitePlaceConjugation_isConj
        (K := K) w hRamified
    have hσsq : σ * σ = 1 := by
      exact
        ramifiedInfinitePlaceConjugation_sq
          (K := K) w hRamified
    let signToGalois : ℤˣ →* (L ≃ₐ[K] L) :=
      { toFun := fun u =>
          if u = 1 then 1 else σ
        map_one' := ite_eq_left rfl
        map_mul' := by
          intro x y
          rcases Int.units_eq_one_or x with rfl | rfl
          · simp
          rcases Int.units_eq_one_or y with rfl | rfl
          · simp
          · simp [hσsq] }
    have hσne : σ ≠ 1 :=
      (NumberField.ComplexEmbedding.isConj_ne_one_iff
        hσ).2
        (InfinitePlace.isComplex_iff.mp
          hRamified.isComplex)
    have hSignInjective :
        Function.Injective signToGalois := by
      intro x y hxy
      rcases Int.units_eq_one_or x with rfl | rfl
      · rcases Int.units_eq_one_or y with rfl | rfl
        · rfl
        · exfalso
          apply hσne
          simpa [signToGalois] using
            hxy.symm
      · rcases Int.units_eq_one_or y with rfl | rfl
        · exfalso
          apply hσne
          simpa [signToGalois] using
            hxy
        · rfl
    let eRealField :
        v.Completion ≃+* ℝ :=
      InfinitePlace.Completion.ringEquivRealOfIsReal
        hvReal
    let completionUnitsEquivRealUnits :
        v.Completionˣ ≃* ℝˣ :=
      Units.mapEquiv eRealField.toMulEquiv
    have hwComplex : w.IsComplex :=
      hRamified.isComplex
    let eComplexField :
        w.Completion ≃+* ℂ :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex
        hwComplex
    let eComplexUnits :
        w.Completionˣ ≃* ℂˣ :=
      Units.mapEquiv eComplexField.toMulEquiv
    let :
        NumberField.ComplexEmbedding.LiesOver
          (InfinitePlace.Completion.extensionEmbedding w)
          (InfinitePlace.Completion.extensionEmbedding v) :=
      InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
        w hvReal
    have hCompletionCompatible :
        RingHom.comp (algebraMap ℝ ℂ) eRealField =
          RingHom.comp eComplexField
            (algebraMap v.Completion w.Completion) := by
      ext x
      simp [eRealField, eComplexField]
    have hCompletionCompatibleSymm :=
      LocalClassFieldTheory.ringEquiv_compat_symm
        eRealField eComplexField hCompletionCompatible
    have hRealComplexNormTransport :
        (localNormSubgroup ℝ ℂ).map
            completionUnitsEquivRealUnits.symm.toMonoidHom =
          localNormSubgroup
            v.Completion w.Completion := by
      ext x
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        refine ⟨eComplexUnits.symm z, ?_⟩
        simpa [completionUnitsEquivRealUnits,
          eComplexUnits] using
          (LocalClassFieldTheory.normUnits_map_ringEquiv
            eRealField.symm eComplexField.symm
            hCompletionCompatibleSymm z).symm
      · rintro ⟨z, rfl⟩
        refine
          ⟨normUnits ℝ ℂ (eComplexUnits z),
            ⟨eComplexUnits z, rfl⟩, ?_⟩
        have hInverse :
            Units.mapEquiv eComplexField.symm.toMulEquiv
                (eComplexUnits z) = z := by
          change
            (Units.mapEquiv eComplexField.toMulEquiv).symm
                (eComplexUnits z) = z
          change eComplexUnits.symm (eComplexUnits z) = z
          exact eComplexUnits.symm_apply_apply z
        calc
          completionUnitsEquivRealUnits.symm
              (normUnits ℝ ℂ (eComplexUnits z)) =
            normUnits v.Completion w.Completion
              (Units.mapEquiv eComplexField.symm.toMulEquiv
                (eComplexUnits z)) := by
              simpa [completionUnitsEquivRealUnits] using
                LocalClassFieldTheory.normUnits_map_ringEquiv
                  eRealField.symm eComplexField.symm
                  hCompletionCompatibleSymm
                  (eComplexUnits z)
          _ = normUnits v.Completion w.Completion z := by
            rw [hInverse]
    simp only [chosenInfinitePlaceArtinMonoidHom,
      infinitePlaceArtinMonoidHomOfPlace,
      w, hUnramified]
    change
      MonoidHom.ker
          (signToGalois.comp
            (LocalClassFieldTheory.realUnitsSign.comp
              completionUnitsEquivRealUnits.toMonoidHom)) =
        localNormSubgroup
          v.Completion w.Completion
    calc
      MonoidHom.ker
          (signToGalois.comp
            (LocalClassFieldTheory.realUnitsSign.comp
              completionUnitsEquivRealUnits.toMonoidHom)) =
          MonoidHom.ker
            (LocalClassFieldTheory.realUnitsSign.comp
              completionUnitsEquivRealUnits.toMonoidHom) :=
        MonoidHom.ker_comp_of_injective _ _ hSignInjective
      _ =
          Subgroup.map completionUnitsEquivRealUnits.symm.toMonoidHom
            (MonoidHom.ker LocalClassFieldTheory.realUnitsSign) :=
        MonoidHom.ker_comp_mulEquiv
          LocalClassFieldTheory.realUnitsSign
          completionUnitsEquivRealUnits
      _ =
          Subgroup.map completionUnitsEquivRealUnits.symm.toMonoidHom
            (localNormSubgroup ℝ ℂ) := by
        rw [LocalClassFieldTheory.realUnitsSign_ker_eq_complexNormSubgroup]
      _ = localNormSubgroup v.Completion w.Completion :=
        hRealComplexNormTransport

end Galois

variable [IsAbelianGalois K L]

/-- The product of the actual archimedean local Artin homomorphisms
over the finite set of infinite places of `K`. -/
noncomputable def infinitePlaceGlobalArtinMonoidHom :
    IdeleGroup K →* (L ≃ₐ[K] L) :=
  ∏ v : InfinitePlace K,
    (chosenInfinitePlaceArtinMonoidHom
      (K := K) (L := L) v).comp
      (IdeleGroup.infiniteComponent v)

omit [NumberField L] in
/-- The archimedean global Artin product is continuous. -/
theorem infinitePlaceGlobalArtinMonoidHom_continuous :
    Continuous
      (infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)) := by
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.coe_finsetProd]
  have hprod :
      (∏ v : InfinitePlace K,
        ⇑((chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v).comp
          (IdeleGroup.infiniteComponent v))) =
        fun a : IdeleGroup K =>
          ∏ v : InfinitePlace K,
            chosenInfinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              (IdeleGroup.infiniteComponent v a) := by
    funext a
    simp only [Finset.prod_apply, MonoidHom.comp_apply]
  rw [hprod]
  apply continuous_finsetProd Finset.univ
  intro v _
  exact
    (chosenInfinitePlaceArtinMonoidHom_continuous
      (K := K) (L := L) v).comp
        (IdeleGroup.infiniteComponentContinuous v).continuous

omit [NumberField L] in
/-- The archimedean Artin product after an idele norm is the product,
over all infinite places upstairs, of the base local Artin maps applied
to the corresponding local field norms. -/
theorem infinitePlaceGlobalArtinMonoidHom_norm_eq_prod
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M) :
    letI : ∀ W : InfinitePlace M,
        W.1.LiesOver
          (infinitePlaceBelow (K := K) W).1 :=
      fun _ => ⟨rfl⟩
    infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) =
      ∏ W : InfinitePlace M,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L)
          (infinitePlaceBelow (K := K) W)
          (LocalFieldTheory.normUnits
            (infinitePlaceBelow
              (K := K) W).Completion
            W.Completion
            (IdeleGroup.infiniteComponent W a)) := by
  classical
  let : ∀ W : InfinitePlace M,
      W.1.LiesOver
        (infinitePlaceBelow (K := K) W).1 :=
    fun _ => ⟨rfl⟩
  let factor : InfinitePlace M → (L ≃ₐ[K] L) :=
    fun W =>
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L)
        (infinitePlaceBelow (K := K) W)
        (LocalFieldTheory.normUnits
          (infinitePlaceBelow
            (K := K) W).Completion
          W.Completion
          (IdeleGroup.infiniteComponent W a))
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.finsetProd_apply]
  change
    (∏ v : InfinitePlace K,
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (IdeleGroup.infiniteComponent v
          (IdeleGroup.norm K M a))) =
      ∏ W : InfinitePlace M, factor W
  calc
    (∏ v : InfinitePlace K,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.infiniteComponent v
            (IdeleGroup.norm K M a))) =
        ∏ v : InfinitePlace K,
          ∏ W ∈ Finset.univ with
              infinitePlaceBelow (K := K) W = v,
            factor W := by
      apply Finset.prod_congr rfl
      intro v _
      let vK := v.1
      let hvK : vK.IsNontrivial := v.isNontrivial
      let eAbove :=
        infinitePlaceAboveEquivExtension
          (K := K) (L := M) v
      let :=
        AlgebraicNumberTheory.Valuations.completionTensorDecomposition_extensionFintype
          (K := K) (L := M) vK hvK
      let : Fintype {W : InfinitePlace M //
          infinitePlaceBelow (K := K) W = v} :=
        Fintype.ofEquiv
          (AlgebraicNumberTheory.Valuations.AbsoluteValueExtension vK M)
          eAbove.symm
      let : ∀ W : {W : InfinitePlace M //
          infinitePlaceBelow (K := K) W = v},
          W.1.1.LiesOver v.1 :=
        fun W =>
          ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
      rw [IdeleGroup.infiniteComponent_norm_eq_prod]
      rw [map_prod]
      symm
      rw [Finset.prod_subtype
        (p := fun W : InfinitePlace M =>
          infinitePlaceBelow (K := K) W = v)
        (s := Finset.univ.filter fun W : InfinitePlace M =>
          infinitePlaceBelow (K := K) W = v)
        (by intro W; simp)]
      apply Finset.prod_congr rfl
      intro W _
      rcases W with ⟨W, rfl⟩
      rfl
    _ = ∏ W : InfinitePlace M, factor W :=
      Finset.prod_fiberwise
        Finset.univ
        (infinitePlaceBelow (K := K))
        factor

omit [NumberField L] in
/-- The archimedean part of the Artin norm--restriction field diamond.
Restriction of the upper infinite Artin product is the lower infinite Artin
product after the ordinary idele norm. -/
theorem infinitePlaceGlobalArtinMonoidHom_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L'] :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (infinitePlaceGlobalArtinMonoidHom
          (K := K') (L := L')) =
      (infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)).comp
        (IdeleGroup.norm K K') := by
  apply MonoidHom.ext
  intro a
  let : ∀ W : InfinitePlace K',
      W.1.LiesOver
        (infinitePlaceBelow
          (K := K) W).1 :=
    fun _ => ⟨rfl⟩
  change
    ((AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K))
      (infinitePlaceGlobalArtinMonoidHom
        (K := K') (L := L') a) =
      infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K K' a)
  rw [infinitePlaceGlobalArtinMonoidHom_norm_eq_prod]
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.finsetProd_apply]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro W _
  exact
    DFunLike.congr_fun
      (chosenInfinitePlaceArtinMonoidHom_norm_restriction
        (K := K) (L := L) W)
      (IdeleGroup.infiniteComponent W a)

omit [NumberField L] in
/-- Every archimedean factor is trivial on a finite one-place idele. -/
@[simp]
theorem infinitePlaceGlobalArtinMonoidHom_finitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (finitePlaceIdele v x) =
  1 := by
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.finsetProd_apply]
  apply Finset.prod_eq_one
  intro w _
  change
    chosenInfinitePlaceArtinMonoidHom
      (K := K) (L := L) w
      (IdeleGroup.infiniteComponent w
        (finitePlaceIdele v x)) =
      1
  have hcomponent :
      IdeleGroup.infiniteComponent w
          (finitePlaceIdele v x) =
        (1 : w.Completionˣ) :=
    finitePlaceIdele_infiniteComponent v w x
  rw [hcomponent]
  exact map_one _

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtin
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
# The preliminary global Artin homomorphism

For a finite abelian extension `L / K`, the global norm-residue symbol
on ideles is the product of its archimedean and finite-place local
Artin factors.
-/

open scoped BigOperators Classical IsMulCommutative NumberField
  NumberField.LiesOver
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

/-- The preliminary global Artin homomorphism
`[·, L / K] : I_K → Gal(L / K)`, defined as the product of all local
Artin homomorphisms. -/
noncomputable def globalArtinMonoidHom :
    IdeleGroup K →* (L ≃ₐ[K] L) :=
  infinitePlaceGlobalArtinMonoidHom
      (K := K) (L := L) *
    finitePlaceGlobalArtinMonoidHom
      (K := K) (L := L)

/-- The preliminary global Artin homomorphism is continuous. -/
theorem globalArtinMonoidHom_continuous :
    Continuous
      (globalArtinMonoidHom
        (K := K) (L := L)) :=
  (infinitePlaceGlobalArtinMonoidHom_continuous
    (K := K) (L := L)).mul
      (finitePlaceGlobalArtinMonoidHom_continuous
        (K := K) (L := L))

/-- The preliminary global Artin symbol is the product of its actual
archimedean and finite local factors. -/
theorem globalArtinMonoidHom_apply
    (a : IdeleGroup K) :
    globalArtinMonoidHom (K := K) (L := L) a =
      (∏ v : InfinitePlace K,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.infiniteComponent v a)) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.finiteComponent v a) := by
  change
    infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) a *
        finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) a = _
  unfold infinitePlaceGlobalArtinMonoidHom
  rw [MonoidHom.finsetProd_apply]
  rfl

/-- The preliminary global Artin homomorphism of `L / K` kills every
actual relative-idele norm from `L`.  At each finite and infinite place
this is exactly the corresponding local reciprocity kernel theorem. -/
@[simp]
theorem globalArtinMonoidHom_relativeIdeleNorm_eq_one
    (z : RelativeIdeleGroup K L) :
    globalArtinMonoidHom
        (K := K) (L := L)
        (RelativeIdeleGroup.norm K L z) =
      1 := by
  rw [globalArtinMonoidHom_apply]
  have hnorm :
      RelativeIdeleGroup.norm K L z ∈
        (RelativeIdeleGroup.norm K L).range :=
    ⟨z, rfl⟩
  have hinfinite :
      (∏ v : InfinitePlace K,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.infiniteComponent v
            (RelativeIdeleGroup.norm K L z))) =
        1 := by
    apply Finset.prod_eq_one
    intro v _
    apply MonoidHom.mem_ker.mp
    rw [chosenInfinitePlaceArtinMonoidHom_ker
      (K := K) (L := L) v]
    exact
      _root_.infiniteComponent_mem_infiniteTensorNormSubgroup_of_mem_relativeNorm_range
          (K := K) (L := L)
          (RelativeIdeleGroup.norm K L z) hnorm v
  have hfinite :
      (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.finiteComponent v
            (RelativeIdeleGroup.norm K L z))) =
        1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    apply MonoidHom.mem_ker.mp
    rw [chosenFinitePlaceArtinMonoidHom_ker
      (K := K) (L := L) v]
    exact
      _root_.relativeIdeleNorm_finiteComponent_mem_chosenLocalNormSubgroup
          (K := K) (L := L) v z
  rw [hinfinite, hfinite, mul_one]

/-- The preliminary global Artin homomorphism kills the ordinary idele
norm `N_{L/K} : I_L → I_K`.  This is the relative-idele kernel theorem
above, transported by the canonical scalar-extension equivalence used in
the definition of `IdeleGroup.norm`. -/
@[simp]
theorem globalArtinMonoidHom_ideleNorm_eq_one
    (a : IdeleGroup L) :
    globalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K L a) =
      1 := by
  change
    globalArtinMonoidHom
        (K := K) (L := L)
        (RelativeIdeleGroup.norm K L
          ((relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L)).symm a)) =
      1
  exact
    globalArtinMonoidHom_relativeIdeleNorm_eq_one
      (K := K) (L := L)
      ((relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)).symm a)

/-- The actual global Artin symbol after an ordinary idele norm, expanded
simultaneously at all archimedean and finite places.  The factors are
indexed by the genuine places upstairs, and use the ordinary LCFT field
norm on the corresponding completions. -/
theorem globalArtinMonoidHom_norm_eq_place_products
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M) :
    letI : ∀ W : InfinitePlace M,
        W.1.LiesOver
      (infinitePlaceBelow (K := K) W).1 :=
      fun _ => ⟨rfl⟩
    letI : ∀ W : HeightOneSpectrum (𝓞 M),
        Algebra
          ((finitePlaceBelow
            (K := K) W).adicCompletion K)
          (W.adicCompletion M) :=
      fun W =>
        (finitePlaceAdicCompletionMap
          K M
          (finitePlaceBelow (K := K) W)
          ⟨W, rfl⟩).toAlgebra
    globalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) =
      (∏ W : InfinitePlace M,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L)
          (infinitePlaceBelow (K := K) W)
          (LocalFieldTheory.normUnits
            (infinitePlaceBelow
              (K := K) W).Completion
            W.Completion
            (IdeleGroup.infiniteComponent W a))) *
      ∏ᶠ W : HeightOneSpectrum (𝓞 M),
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L)
          (finitePlaceBelow (K := K) W)
          (LocalFieldTheory.normUnits
            ((finitePlaceBelow
              (K := K) W).adicCompletion K)
            (W.adicCompletion M)
            (IdeleGroup.finiteComponent W a)) := by
  classical
  let : ∀ W : InfinitePlace M,
      W.1.LiesOver
        (infinitePlaceBelow (K := K) W).1 :=
    fun _ => ⟨rfl⟩
  let : ∀ W : HeightOneSpectrum (𝓞 M),
      Algebra
        ((finitePlaceBelow
          (K := K) W).adicCompletion K)
        (W.adicCompletion M) :=
    fun W =>
      (finitePlaceAdicCompletionMap
        K M
        (finitePlaceBelow (K := K) W)
        ⟨W, rfl⟩).toAlgebra
  change
    infinitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) *
      finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) = _
  rw [infinitePlaceGlobalArtinMonoidHom_norm_eq_prod,
    finitePlaceGlobalArtinMonoidHom_norm_eq_finprod]

omit [NumberField K] [NumberField L] in
/-- In an actual field diamond `K ⊂ K'`, `L ⊂ L'`, the standard
restriction map distributes over every local factor of the upper global
Artin symbol.  The vertical Galois map is exactly the composite supplied
by mathlib: first restrict scalars from `K'` to `K`, then restrict the
automorphism of `L'` to the normal subextension `L`. -/
theorem restrict_globalArtinMonoidHom_apply
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (a : IdeleGroup K') :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K))
        (globalArtinMonoidHom
          (K := K') (L := L') a) =
      (∏ v : InfinitePlace K',
        ((AlgEquiv.restrictNormalHom L).comp
            (AlgEquiv.restrictScalarsHom K))
          (chosenInfinitePlaceArtinMonoidHom
            (K := K') (L := L') v
            (IdeleGroup.infiniteComponent v a))) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K'),
        ((AlgEquiv.restrictNormalHom L).comp
            (AlgEquiv.restrictScalarsHom K))
          (chosenFinitePlaceArtinMonoidHom
            (K := K') (L := L') v
            (IdeleGroup.finiteComponent v a)) := by
  rw [globalArtinMonoidHom_apply, map_mul, map_prod]
  rw [MonoidHom.map_finprod
    ((AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K))
    (finitePlaceArtinFactors_hasFiniteMulSupport
      (K := K') (L := L') a)]

/-- Norm--restriction for the actual global Artin homomorphism.  In a number-field
diamond `K ⊂ K'`, `L ⊂ L'`, the ordinary idele norm and mathlib's standard
restriction composite form a commuting square. -/
theorem globalArtinMonoidHom_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L'] :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (globalArtinMonoidHom
          (K := K') (L := L')) =
      (globalArtinMonoidHom
        (K := K) (L := L)).comp
        (IdeleGroup.norm K K') := by
  apply MonoidHom.ext
  intro a
  change
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K))
        (infinitePlaceGlobalArtinMonoidHom
            (K := K') (L := L') a *
          finitePlaceGlobalArtinMonoidHom
            (K := K') (L := L') a) =
      infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := L)
          (IdeleGroup.norm K K' a) *
        finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L)
          (IdeleGroup.norm K K' a)
  rw [map_mul]
  have hinfinite :
      ((AlgEquiv.restrictNormalHom L).comp
          (AlgEquiv.restrictScalarsHom K))
          (infinitePlaceGlobalArtinMonoidHom
            (K := K') (L := L') a) =
        infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := L)
          (IdeleGroup.norm K K' a) := by
    simpa only [MonoidHom.comp_apply] using
      DFunLike.congr_fun
        (infinitePlaceGlobalArtinMonoidHom_norm_restriction
          (K := K) (L := L))
        a
  have hfinite :
      ((AlgEquiv.restrictNormalHom L).comp
          (AlgEquiv.restrictScalarsHom K))
          (finitePlaceGlobalArtinMonoidHom
            (K := K') (L := L') a) =
        finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L)
          (IdeleGroup.norm K K' a) := by
    simpa only [MonoidHom.comp_apply] using
      DFunLike.congr_fun
        (finitePlaceGlobalArtinMonoidHom_norm_restriction
          (K := K) (L := L))
        a
  rw [hinfinite, hfinite]

/-- For an abelian tower with fixed base field, the global Artin map
commutes with the genuine restriction homomorphism. -/
theorem globalArtinMonoidHom_restrict_tower
    {E : Type}
    [Field E] [NumberField E]
    [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [IsAbelianGalois K E] :
    (AlgEquiv.restrictNormalHom E).comp
        (globalArtinMonoidHom
          (K := K) (L := L)) =
      globalArtinMonoidHom
        (K := K) (L := E) := by
  apply MonoidHom.ext
  intro a
  change
    AlgEquiv.restrictNormalHom E
        (infinitePlaceGlobalArtinMonoidHom
            (K := K) (L := L) a *
          finitePlaceGlobalArtinMonoidHom
            (K := K) (L := L) a) =
      infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := E) a *
        finitePlaceGlobalArtinMonoidHom
          (K := K) (L := E) a
  rw [map_mul]
  congr 1
  · simp only [infinitePlaceGlobalArtinMonoidHom,
      MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro v _
    exact DFunLike.congr_fun
      (chosenInfinitePlaceArtinMonoidHom_restrict_tower
        (K := K) (L := L) (E := E) v)
      (IdeleGroup.infiniteComponent v a)
  · change
      AlgEquiv.restrictNormalHom E
          (∏ᶠ v : HeightOneSpectrum (𝓞 K),
            chosenFinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              (IdeleGroup.finiteComponent v a)) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          chosenFinitePlaceArtinMonoidHom
            (K := K) (L := E) v
            (IdeleGroup.finiteComponent v a)
    rw [MonoidHom.map_finprod
      (AlgEquiv.restrictNormalHom E)
      (finitePlaceArtinFactors_hasFiniteMulSupport
        (K := K) (L := L) a)]
    apply finprod_congr
    intro v
    exact DFunLike.congr_fun
      (chosenFinitePlaceArtinMonoidHom_restrict_tower
        (K := K) (L := L) (E := E) v)
      (IdeleGroup.finiteComponent v a)

/-- The global Artin symbol of an archimedean one-place idele is its
local infinite-place Artin symbol. -/
@[simp]
theorem globalArtinMonoidHom_infinitePlaceIdele
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    globalArtinMonoidHom
        (K := K) (L := L)
        (infinitePlaceIdele v x) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x := by
  classical
  change
    infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) (infinitePlaceIdele v x) *
        finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) (infinitePlaceIdele v x) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x
  have hinfinite :
      infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) (infinitePlaceIdele v x) =
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v x := by
    unfold infinitePlaceGlobalArtinMonoidHom
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single v]
    · rw [MonoidHom.comp_apply,
        infinitePlaceIdele_infiniteComponent_same]
    · intro w _ hwv
      rw [MonoidHom.comp_apply,
        infinitePlaceIdele_infiniteComponent_of_ne v w x hwv,
        map_one]
    · intro hv
      exact (hv (Finset.mem_univ v)).elim
  have hfinite :
      finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) (infinitePlaceIdele v x) =
        1 := by
    change
      (∏ᶠ w : HeightOneSpectrum (𝓞 K),
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) w
          (IdeleGroup.finiteComponent w
            (infinitePlaceIdele v x))) = 1
    apply finprod_eq_one_of_forall_eq_one
    intro w
    rw [infinitePlaceIdele_finiteComponent, map_one]
  rw [hinfinite, hfinite, mul_one]

/-- The global Artin symbol of a finite one-place idele is its local
finite-place Artin symbol. -/
@[simp]
theorem globalArtinMonoidHom_finitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    globalArtinMonoidHom
        (K := K) (L := L)
        (finitePlaceIdele v x) =
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x := by
  change
    infinitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) (finitePlaceIdele v x) *
        finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L) (finitePlaceIdele v x) =
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x
  rw [infinitePlaceGlobalArtinMonoidHom_finitePlaceIdele,
    finitePlaceGlobalArtinMonoidHom_finitePlaceIdele, one_mul]

/-- Every chosen finite-place decomposition group is contained in the
image of the global Artin homomorphism. -/
theorem finitePlaceDecompositionGroup_le_globalArtinMonoidHom_range
    (v : HeightOneSpectrum (𝓞 K)) :
    finitePlaceDecompositionGroup
        (K := K) (L := L) v ≤
      (globalArtinMonoidHom
        (K := K) (L := L)).range := by
  rw [← chosenFinitePlaceArtinMonoidHom_range
    (K := K) (L := L) v]
  intro σ hσ
  rcases hσ with ⟨x, rfl⟩
  exact
    ⟨finitePlaceIdele v x,
      globalArtinMonoidHom_finitePlaceIdele
        (K := K) (L := L) v x⟩

/-- The actual global Artin homomorphism of a finite abelian extension
of number fields is surjective. -/
theorem globalArtinMonoidHom_surjective :
    Function.Surjective
      (globalArtinMonoidHom
        (K := K) (L := L)) := by
  let H : Subgroup (L ≃ₐ[K] L) :=
    (globalArtinMonoidHom
      (K := K) (L := L)).range
  let : H.Normal :=
    H.normal_of_isMulCommutative
  let E : IntermediateField K L :=
    IntermediateField.fixedField H
  let : IsGalois K E := by
    dsimp only [E]
    infer_instance
  have hsplit :
      ∀ v : HeightOneSpectrum (𝓞 K),
        FinitePlaceSplitsCompletely
          (K := K) (L := E) v := by
    intro v
    apply
      _root_.finitePlaceSplitsCompletely_of_decompositionGroup_le_restrictNormalHom_ker
          (K := K) (E := E) (N := L) v
    rw [IntermediateField.restrictNormalHom_ker]
    change
      finitePlaceDecompositionGroup
          (K := K) (L := L) v ≤
        (IntermediateField.fixedField H).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_fixedField]
    simpa only [H] using
      finitePlaceDecompositionGroup_le_globalArtinMonoidHom_range
        (K := K) (L := L) v
  have hfinite :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletelyInExtension
          (K := K) (E := E) v}.Finite := by
    apply Set.finite_empty.subset
    intro v hv
    exact
      (hv
        ((_root_.finitePlaceSplitsCompletely_iff_inExtension
          (K := K) (E := E) v).mp
            (hsplit v))).elim
  have hdegree :
      Module.finrank K E = 1 :=
    Cohomology.finrank_eq_one_of_finite_nonSplittingPlaces
      K E hfinite
  have hEbot :
      E = (⊥ : IntermediateField K L) :=
    IntermediateField.finrank_eq_one_iff.mp hdegree
  have hHtop :
      H = (⊤ : Subgroup (L ≃ₐ[K] L)) := by
    calc
      H =
          (IntermediateField.fixedField H).fixingSubgroup :=
        (IntermediateField.fixingSubgroup_fixedField H).symm
      _ = E.fixingSubgroup := rfl
      _ = (⊥ : IntermediateField K L).fixingSubgroup :=
        congrArg
          (fun F : IntermediateField K L =>
            F.fixingSubgroup)
          hEbot
      _ = ⊤ := by
        rw [IntermediateField.fixingSubgroup_bot]
  apply MonoidHom.range_eq_top.mp
  simpa only [H] using hHtop

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.InfiniteGlobalArtin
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
# The infinite global Artin homomorphism

This file assembles the finite global Artin homomorphisms in the
`FiniteGaloisIntermediateField` inverse limit supplied by mathlib.  The
first target is the actual `ZHat`-extension of `ℚ` constructed in
`CyclotomicZHatBaseChange`.

The positive archimedean section below is the cyclotomic normalization device:
multiplying an idele by the section of its absolute
norm produces a norm-one idele without changing its Artin symbol.
-/

open scoped Classical IsMulCommutative NNReal NumberField Topology
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open CategoryTheory Opposite
open FiniteGaloisIntermediateField ProfiniteGrp

/-- Every infinite place of `ℚ` is the canonical real place. -/
theorem rationalInfinitePlace_isReal
    (v : InfinitePlace ℚ) :
    v.IsReal := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace

 noncomputable def rationalPositiveArchimedeanLocalComponent
    (v : InfinitePlace ℚ) :
    ℝ≥0ˣ →* v.Completionˣ :=
  (Units.mapEquiv
      (InfinitePlace.Completion.ringEquivRealOfIsReal
        (rationalInfinitePlace_isReal v)).symm.toMulEquiv).toMonoidHom.comp
    (Units.map NNReal.toRealHom.toMonoidHom)

 noncomputable def rationalPositiveArchimedeanInfinitePart :
    ℝ≥0ˣ →* InfiniteIdeleGroup ℚ :=
  ContinuousMulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi rationalPositiveArchimedeanLocalComponent)

private theorem rationalPositiveArchimedeanInfinitePart_component
    (r : ℝ≥0ˣ) (v : InfinitePlace ℚ) :
    ContinuousMulEquiv.piUnits
        (rationalPositiveArchimedeanInfinitePart r) v =
      rationalPositiveArchimedeanLocalComponent v r := by
  change
    ContinuousMulEquiv.piUnits
        (ContinuousMulEquiv.piUnits.symm
          ((MonoidHom.pi rationalPositiveArchimedeanLocalComponent) r)) v =
      rationalPositiveArchimedeanLocalComponent v r
  exact congrFun
    (ContinuousMulEquiv.piUnits.apply_symm_apply
      ((MonoidHom.pi rationalPositiveArchimedeanLocalComponent) r)) v

/-- The positive archimedean section
`ℝ₊ˣ → I_ℚ`.  Its finite component is one, and at the unique infinite
place it is the positive real unit supplied by the input. -/
noncomputable def rationalPositiveArchimedeanIdele :
    ℝ≥0ˣ →* IdeleGroup ℚ := by
  exact
    { toFun := fun r =>
        (rationalPositiveArchimedeanInfinitePart r, 1)
      map_one' := by simp
      map_mul' := by simp }

/-- The positive archimedean section has trivial finite component at
every finite place of `ℚ`. -/
@[simp]
theorem rationalPositiveArchimedeanIdele_finiteComponent
    (r : ℝ≥0ˣ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    IdeleGroup.finiteComponent v
        (rationalPositiveArchimedeanIdele r) =
      1 :=
  rfl

/-- At the unique rational infinite place, the positive section becomes
the original positive real unit under mathlib's canonical completion
equivalence. -/
theorem rationalPositiveArchimedeanIdele_infiniteComponent
    (r : ℝ≥0ˣ) :
    Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace).toMulEquiv
        (IdeleGroup.infiniteComponent Rat.infinitePlace
          (rationalPositiveArchimedeanIdele r)) =
      Units.map NNReal.toRealHom.toMonoidHom r := by
  change
    Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace).toMulEquiv
        (ContinuousMulEquiv.piUnits
          (rationalPositiveArchimedeanInfinitePart r)
          Rat.infinitePlace) =
      Units.map NNReal.toRealHom.toMonoidHom r
  rw [rationalPositiveArchimedeanInfinitePart_component]
  let e :=
    (InfinitePlace.Completion.ringEquivRealOfIsReal
      Rat.isReal_infinitePlace).toMulEquiv
  change
    Units.mapEquiv e
        (Units.mapEquiv e.symm
          (Units.map NNReal.toRealHom.toMonoidHom r)) =
      Units.map NNReal.toRealHom.toMonoidHom r
  rw [← Units.mapEquiv_symm]
  exact
    (Units.mapEquiv e).apply_symm_apply
      (Units.map NNReal.toRealHom.toMonoidHom r)

/-- The positive archimedean section has absolute idele norm `r⁻¹`.
This is the normalization dictated by the convention in
`IdeleGroup.absoluteNorm`. -/
theorem rationalPositiveArchimedeanIdele_absoluteNorm
    (r : ℝ≥0ˣ) :
    IdeleGroup.absoluteNorm
        (rationalPositiveArchimedeanIdele r) =
      r⁻¹ := by
  have hcomponent :=
    congrArg Units.val
      (rationalPositiveArchimedeanIdele_infiniteComponent r)
  have hcomponent' :
      InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace
          ((IdeleGroup.infiniteComponent Rat.infinitePlace
            (rationalPositiveArchimedeanIdele r) :
              Rat.infinitePlace.Completionˣ) :
            Rat.infinitePlace.Completion) =
        ((r : ℝ≥0ˣ) : ℝ) := by
    simpa using hcomponent
  have hlocalNorm :
      ‖((IdeleGroup.infiniteComponent Rat.infinitePlace
          (rationalPositiveArchimedeanIdele r) :
            Rat.infinitePlace.Completionˣ) :
          Rat.infinitePlace.Completion)‖₊ =
        (r : ℝ≥0) := by
    apply NNReal.eq
    simp only [coe_nnnorm]
    calc
      ‖((IdeleGroup.infiniteComponent Rat.infinitePlace
          (rationalPositiveArchimedeanIdele r) :
            Rat.infinitePlace.Completionˣ) :
          Rat.infinitePlace.Completion)‖ =
          ‖InfinitePlace.Completion.ringEquivRealOfIsReal
            Rat.isReal_infinitePlace
            ((IdeleGroup.infiniteComponent Rat.infinitePlace
              (rationalPositiveArchimedeanIdele r) :
                Rat.infinitePlace.Completionˣ) :
              Rat.infinitePlace.Completion)‖ :=
        ((InfinitePlace.Completion.isometryEquivRealOfIsReal
          Rat.isReal_infinitePlace).isometry.norm_map_of_map_zero
          (map_zero
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              Rat.isReal_infinitePlace))
          _).symm
      _ = ‖((r : ℝ≥0ˣ) : ℝ)‖ := by
        rw [hcomponent']
      _ = ((r : ℝ≥0ˣ) : ℝ) :=
        Real.norm_of_nonneg (r : ℝ≥0).coe_nonneg
  have hinfinite :
      InfiniteIdeleGroup.archimedeanNorm
          (rationalPositiveArchimedeanIdele r).1 =
        r := by
    rw [InfiniteIdeleGroup.archimedeanNorm_apply,
      Fintype.prod_unique]
    rw [show
      (default : InfinitePlace ℚ) = Rat.infinitePlace by
        exact Subsingleton.elim _ _,
      InfinitePlace.mult_isReal
      ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩,
      pow_one]
    apply Units.ext
    exact hlocalNorm
  rw [IdeleGroup.absoluteNorm_apply]
  change
    FiniteIdeleGroup.absoluteNorm (1 : FiniteIdeleGroup ℚ) *
        (InfiniteIdeleGroup.archimedeanNorm
          (rationalPositiveArchimedeanIdele r).1)⁻¹ =
      r⁻¹
  rw [map_one, hinfinite, one_mul]

/-- Every finite abelian global Artin homomorphism kills the positive
archimedean section over `ℚ`. -/
theorem globalArtinMonoidHom_rationalPositiveArchimedeanIdele
    {L : Type}
    [Field L] [NumberField L] [Algebra ℚ L]
    [IsAbelianGalois ℚ L]
    (r : ℝ≥0ˣ) :
    globalArtinMonoidHom
        (K := ℚ) (L := L)
        (rationalPositiveArchimedeanIdele r) =
      1 := by
  have hcomponent :=
    congrArg Units.val
      (rationalPositiveArchimedeanIdele_infiniteComponent r)
  have hpos :
      0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace
          ((IdeleGroup.infiniteComponent Rat.infinitePlace
            (rationalPositiveArchimedeanIdele r) :
              Rat.infinitePlace.Completionˣ) :
            Rat.infinitePlace.Completion) := by
    have hvalue :
        InfinitePlace.Completion.ringEquivRealOfIsReal
            Rat.isReal_infinitePlace
            ((IdeleGroup.infiniteComponent Rat.infinitePlace
              (rationalPositiveArchimedeanIdele r) :
                Rat.infinitePlace.Completionˣ) :
              Rat.infinitePlace.Completion) =
          ((r : ℝ≥0ˣ) : ℝ) := by
      simpa using hcomponent
    rw [hvalue]
    exact
      NNReal.coe_pos.mpr
        (pos_iff_ne_zero.mpr (Units.ne_zero r))
  rw [globalArtinMonoidHom_apply]
  have hinfinite :
      (∏ v : InfinitePlace ℚ,
        chosenInfinitePlaceArtinMonoidHom
          (K := ℚ) (L := L) v
          (IdeleGroup.infiniteComponent v
            (rationalPositiveArchimedeanIdele r))) =
        1 := by
    rw [Fintype.prod_unique,
      show
        (default : InfinitePlace ℚ) = Rat.infinitePlace by
          exact Subsingleton.elim _ _]
    exact
      chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
        (K := ℚ) (L := L)
        Rat.infinitePlace Rat.isReal_infinitePlace _ hpos
  have hfinite :
      (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ) (L := L) v
          (IdeleGroup.finiteComponent v
            (rationalPositiveArchimedeanIdele r))) =
        1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    rw [rationalPositiveArchimedeanIdele_finiteComponent,
      map_one]
  rw [hinfinite, hfinite, mul_one]

/-!
## Assembly in the finite-Galois inverse limit

The following construction is the global analogue of LCFT's
`residueFrobeniusToLimit`: its coordinates are the actual finite global
Artin homomorphisms, and compatibility is restriction in a finite
abelian tower.
-/

/-- The compatible family of finite global Artin symbols attached to
an idele, regarded as a point of the finite-Galois inverse limit. -/
noncomputable def infiniteGlobalArtinLimitPoint
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) :
    limit
      (InfiniteGalois.asProfiniteGaloisGroupFunctor
        K Ω) := by
  letI (E :
      FiniteGaloisIntermediateField
        K Ω) :
      NumberField E :=
    NumberField.of_module_finite K E
  exact
    { val := fun E =>
        globalArtinMonoidHom
          (K := K) (L := E.unop) a
      property := by
        intro E F f
        algebraize [Subsemiring.inclusion <| leOfHom f.1]
        have : IsScalarTower K F.unop E.unop :=
          IsScalarTower.of_algebraMap_eq (congrFun rfl)
        change
          AlgEquiv.restrictNormalHom F.unop
              (globalArtinMonoidHom
                (K := K) (L := E.unop) a) =
            globalArtinMonoidHom
              (K := K) (L := F.unop) a
        exact
          DFunLike.congr_fun
            (globalArtinMonoidHom_restrict_tower
              (K := K) (E := F.unop) (L := E.unop)) a }

/-- The continuous global Artin homomorphism into the finite-Galois
inverse limit, before transport to the Krull-topological Galois group. -/
noncomputable def infiniteGlobalArtinToLimit
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω] :
    IdeleGroup K →ₜ*
      limit
        (InfiniteGalois.asProfiniteGaloisGroupFunctor
          K Ω) := by
  letI
      (E :
        FiniteGaloisIntermediateField
          K Ω) :
      NumberField E :=
    NumberField.of_module_finite K E
  exact
    { toFun := infiniteGlobalArtinLimitPoint K Ω
      map_one' := by
        apply Subtype.ext
        funext E
        exact
          (globalArtinMonoidHom
            (K := K) (L := E.unop)).map_one
      map_mul' := by
        intro x y
        apply Subtype.ext
        funext E
        exact
          (globalArtinMonoidHom
            (K := K) (L := E.unop)).map_mul x y
      continuous_toFun := by
        have hcontinuous
            (E :
              (FiniteGaloisIntermediateField
                K Ω)ᵒᵖ) :
            @Continuous
              (IdeleGroup K) (E.unop ≃ₐ[K] E.unop)
              inferInstance (krullTopology K E.unop)
              (globalArtinMonoidHom
                (K := K) (L := E.unop)) :=
          globalArtinMonoidHom_continuous
            (K := K) (L := E.unop)
        let
            (E :
              (FiniteGaloisIntermediateField
                K Ω)ᵒᵖ) :
            TopologicalSpace (E.unop ≃ₐ[K] E.unop) :=
          ((InfiniteGalois.asProfiniteGaloisGroupFunctor
            K Ω).obj E).toProfinite.toTop.str
        apply Continuous.subtype_mk
        exact continuous_pi fun E => by
          change
            @Continuous
              (IdeleGroup K) (E.unop ≃ₐ[K] E.unop)
              inferInstance inferInstance
              (globalArtinMonoidHom
                (K := K) (L := E.unop))
          rw [show
            (inferInstance :
              TopologicalSpace (E.unop ≃ₐ[K] E.unop)) =
                krullTopology K E.unop by
            change
              (⊥ : TopologicalSpace
                (E.unop ≃ₐ[K] E.unop)) =
                  krullTopology K E.unop
            exact
              (@DiscreteTopology.eq_bot _
                (krullTopology K E.unop)
                inferInstance).symm]
          exact hcontinuous E }

/-- The continuous global Artin homomorphism of an arbitrary abelian
Galois extension of a number field.  Its finite coordinates are the
finite global Artin homomorphisms. -/
noncomputable def infiniteGlobalArtinMonoidHom
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω] :
    IdeleGroup K →ₜ* (Ω ≃ₐ[K] Ω) :=
  (ContinuousMonoidHom.toContinuousMonoidHom
    (InfiniteGalois.continuousMulEquivToLimit
      K Ω).symm).comp
    (infiniteGlobalArtinToLimit K Ω)

set_option maxHeartbeats 2000000 in
/-- Projection of the infinite global Artin homomorphism to a finite
Galois intermediate field is exactly that field's finite global Artin
homomorphism, using a caller-supplied number-field witness. -/
@[simp]
theorem restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E) :
    letI : NumberField E := hE
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom
        (K := K) (L := E) a := by
  let : NumberField E := hE
  have hcomponent :=
    congrArg
      (InfiniteGalois.proj
        (k := K) (K := Ω) E)
      ((InfiniteGalois.continuousMulEquivToLimit
        K Ω).apply_symm_apply
          (infiniteGlobalArtinToLimit K Ω a))
  exact hcomponent

/-- Finite projection with both finite-layer structures supplied explicitly.
This is useful when a concrete tower already has named canonical witnesses
and must not resynthesize them while checking the projected Artin endpoint. -/
theorem restrictNormalHom_infiniteGlobalArtinMonoidHom_of_structures
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    (hAbelian : IsAbelianGalois K E) :
    letI : NumberField E := hE
    letI : IsAbelianGalois K E := hAbelian
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom
        (K := K) (L := E) a := by
  let : NumberField E := hE
  let : IsAbelianGalois K E := hAbelian
  exact
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E hE

set_option maxHeartbeats 2000000 in
/-- Finite projection stated for a plain intermediate field with its finite
Galois structures supplied separately.  This avoids packaging a concrete
dependent field into `FiniteGaloisIntermediateField` at every call site. -/
theorem restrictNormalHom_infiniteGlobalArtinMonoidHom_of_intermediateField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsGalois K E]
    (hE : NumberField E)
    (hAbelian : IsAbelianGalois K E) :
    letI : NumberField E := hE
    letI : IsAbelianGalois K E := hAbelian
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom (K := K) (L := E) a := by
  let G : FiniteGaloisIntermediateField K Ω :=
    { toIntermediateField := E
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  let : NumberField E := hE
  let : IsAbelianGalois K E := hAbelian
  exact
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_structures
      K Ω a G hE hAbelian

/-- Finite projection for a plain intermediate field when its structures are
already installed as ambient instances. -/
theorem restrictNormalHom_infiniteGlobalArtinMonoidHom_intermediateField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) (E : IntermediateField K Ω)
    [FiniteDimensional K E] [NumberField E] [IsAbelianGalois K E] :
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom (K := K) (L := E) a := by
  exact
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_intermediateField
      K Ω a E (inferInstance : NumberField E)
        (inferInstance : IsAbelianGalois K E)

/-- Pointwise form of finite projection of the infinite global Artin map.
This is the stable interface when a concrete finite layer carries algebra
instances propositionally, but not definitionally, equal to the canonical
intermediate-field instances. -/
theorem restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField_apply
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    (x : E) :
    letI : NumberField E := hE
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) x =
      globalArtinMonoidHom
        (K := K) (L := E) a x := by
  let : NumberField E := hE
  exact DFunLike.congr_fun
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E hE) x

/-- Postcomposition of a finite projection of the infinite global Artin map.
Keeping `congrArg` at this generic level prevents large concrete towers from
being normalized merely to infer the endpoints of the mapped equality. -/
theorem map_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    {M : Type} (f : (E ≃ₐ[K] E) → M) :
    letI : NumberField E := hE
    f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)) =
      f (globalArtinMonoidHom
        (K := K) (L := E) a) := by
  let : NumberField E := hE
  exact congrArg f
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E hE)

/-- Postcomposition of a finite projection with both finite-layer structures
supplied explicitly.  This avoids resynthesizing proposition-valued instances
when the finite field is a concrete dependent intermediate field. -/
theorem map_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_structures
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    (hAbelian : IsAbelianGalois K E)
    {M : Type} (f : (E ≃ₐ[K] E) → M) :
    letI : NumberField E := hE
    letI : IsAbelianGalois K E := hAbelian
    f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)) =
      f (globalArtinMonoidHom
        (K := K) (L := E) a) := by
  let : NumberField E := hE
  let : IsAbelianGalois K E := hAbelian
  exact congrArg f
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_of_structures
      K Ω a E hE hAbelian)

/-- Postcomposition of the finite projection for a plain intermediate field.
The explicit structures keep concrete cyclotomic levels out of instance
normalization at the consumer. -/
theorem
    map_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_intermediateField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsGalois K E]
    (hE : NumberField E)
    (hAbelian : IsAbelianGalois K E)
    {M : Type} (f : (E ≃ₐ[K] E) → M) :
    letI : NumberField E := hE
    letI : IsAbelianGalois K E := hAbelian
    f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)) =
      f (globalArtinMonoidHom (K := K) (L := E) a) := by
  let : NumberField E := hE
  let : IsAbelianGalois K E := hAbelian
  exact congrArg f
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_of_intermediateField
      K Ω a E hE hAbelian)

/-- The finite global Artin homomorphism with its number-field witness fixed
as an explicit argument.  Concrete intermediate-field towers can share this
opaque hom without repeatedly comparing independently synthesized witnesses. -/
noncomputable def globalArtinMonoidHomOfNumberField
    (K L : Type) [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsAbelianGalois K L]
    (hL : NumberField L) :
    IdeleGroup K →* (L ≃ₐ[K] L) := by
  letI : NumberField L := hL
  exact globalArtinMonoidHom (K := K) (L := L)

/-- Norm-restriction naturality with the upper finite global Artin homomorphism
expressed through an explicit number-field witness. -/
theorem globalArtinMonoidHomOfNumberField_norm_restriction
    (K L K' L' : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    [Field K'] [NumberField K']
    [Field L'] [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (hL' : NumberField L') :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (globalArtinMonoidHomOfNumberField K' L' hL') =
      (globalArtinMonoidHom (K := K) (L := L)).comp
        (IdeleGroup.norm K K') := by
  let : NumberField L' := hL'
  exact globalArtinMonoidHom_norm_restriction

/-- Monoid-hom postcomposition of a finite projection, stated at the hom
application level.  This keeps concrete consumers from unfolding
`MonoidHom.comp` merely to join the projection and finite Artin endpoints. -/
theorem comp_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    {M : Type} [Monoid M]
    (f : (E ≃ₐ[K] E) →* M) :
    letI : NumberField E := hE
    f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)) =
      (f.comp (globalArtinMonoidHomOfNumberField K E hE)) a := by
  let : NumberField E := hE
  exact
    (map_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E hE f).trans rfl

/-- The mapped finite projection and its finite Artin specification, with
both endpoints fixed while the ambient field instances are still generic.
Concrete towers can reuse the package without asking the elaborator to
normalize those instances while checking the equality again. -/
noncomputable def
    compRestrictNormalHomInfiniteGlobalArtinDataOfNumberField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    {M : Type} [Monoid M]
    (f : (E ≃ₐ[K] E) →* M) :
    letI : NumberField E := hE
    {x : M //
      x = (f.comp
        (globalArtinMonoidHomOfNumberField K E hE)) a} := by
  letI : NumberField E := hE
  exact
    ⟨f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)),
      comp_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
        K Ω a E hE f⟩

/-- The mapped infinite projection transported through a supplied naturality
square.  The intermediate finite Artin hom is the explicit-witness version,
so the equality is composed once in this generic provider rather than by a
concrete dependent field tower. -/
noncomputable def
    compRestrictNormalHomInfiniteGlobalArtinNaturalityDataOfNumberField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    (hE : NumberField E)
    {M : Type} [Monoid M]
    (f : (E ≃ₐ[K] E) →* M)
    (g : IdeleGroup K →* M)
    (hnat :
      f.comp (globalArtinMonoidHomOfNumberField K E hE) = g) :
    letI : NumberField E := hE
    {x : M // x = g a} := by
  letI : NumberField E := hE
  have hprojection :=
    comp_restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E hE f
  exact
    ⟨f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)),
      hprojection.trans (DFunLike.congr_fun hnat a)⟩

/-- Postcomposition of a finite projection when the finite layer's number
field structure is already installed as the ambient instance. -/
theorem map_restrictNormalHom_infiniteGlobalArtinMonoidHom
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω)
    [NumberField E]
    {M : Type} (f : (E ≃ₐ[K] E) → M) :
    f (AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a)) =
      f (globalArtinMonoidHom
        (K := K) (L := E) a) :=
  congrArg f
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E (inferInstance : NumberField E))

/-- Projection of the infinite global Artin homomorphism to a finite
Galois intermediate field, with its canonical module-finite number-field
structure. -/
@[simp]
theorem restrictNormalHom_infiniteGlobalArtinMonoidHom
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K Ω) :
    letI : NumberField E :=
      NumberField.of_module_finite K E
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom
        (K := K) (L := E) a := by
  exact
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_numberField
      K Ω a E (NumberField.of_module_finite K E)

/-- Restriction of the infinite global Artin map along an abstract finite
abelian scalar tower.  Unlike the intermediate-field projection theorem, this
form allows the finite extension to be supplied through any chosen embedding
into the ambient infinite extension. -/
theorem restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower
    (K E Ω : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    [IsAbelianGalois K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) :
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom (K := K) (L := E) a := by
  let j : E →ₐ[K] Ω := IsScalarTower.toAlgHom K E Ω
  let G : FiniteGaloisIntermediateField K Ω :=
    { toIntermediateField := j.fieldRange
      finiteDimensional :=
        j.equivFieldRange.toLinearEquiv.finiteDimensional
      isGalois := IsGalois.of_algEquiv j.equivFieldRange }
  let _ : FiniteDimensional K G := G.finiteDimensional
  let _ : NumberField G :=
    NumberField.of_module_finite K G
  let _ : IsAbelianGalois K G :=
    IsAbelianGalois.of_algHom G.toIntermediateField.val
  let _ : Algebra E G :=
    j.equivFieldRange.toRingHom.toAlgebra
  let _ : SMul E G := Algebra.toSMul
  let _ : IsScalarTower K E G :=
    IsScalarTower.of_algHom j.equivFieldRange.toAlgHom
  let _ : IsScalarTower K G Ω :=
    IntermediateField.isScalarTower_mid G.toIntermediateField
  let _ : IsScalarTower E G Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hProjection :
      AlgEquiv.restrictNormalHom G
          (infiniteGlobalArtinMonoidHom K Ω a) =
        globalArtinMonoidHom (K := K) (L := G) a :=
    restrictNormalHom_infiniteGlobalArtinMonoidHom K Ω a G
  calc
    AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom K Ω a) =
        AlgEquiv.restrictNormalHom E
          (AlgEquiv.restrictNormalHom G
            (infiniteGlobalArtinMonoidHom K Ω a)) :=
      IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E G
        (infiniteGlobalArtinMonoidHom K Ω a)
    _ = AlgEquiv.restrictNormalHom E
          (globalArtinMonoidHom (K := K) (L := G) a) :=
      congrArg (AlgEquiv.restrictNormalHom E) hProjection
    _ = globalArtinMonoidHom (K := K) (L := E) a :=
      DFunLike.congr_fun
        (globalArtinMonoidHom_restrict_tower
          (K := K) (L := G) (E := E)) a

/-- Finite global reciprocity at every coordinate makes the infinite
global Artin homomorphism dense in the Krull topology. -/
theorem infiniteGlobalArtinMonoidHom_denseRange
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω] :
    DenseRange (infiniteGlobalArtinMonoidHom K Ω) := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨σ, hσU⟩
  let V : Set (Ω ≃ₐ[K] Ω) :=
    (Homeomorph.mulLeft σ) ⁻¹' U
  have hVopen : IsOpen V :=
    hU.preimage (Homeomorph.mulLeft σ).continuous
  have hVone : (1 : Ω ≃ₐ[K] Ω) ∈ V := by
    change σ * 1 ∈ U
    simpa using hσU
  have hVnhds :
      V ∈ 𝓝 (1 : Ω ≃ₐ[K] Ω) :=
    hVopen.mem_nhds hVone
  obtain ⟨E, hEV⟩ :=
    (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois
        (k := K) (K := Ω) V).mp
      hVnhds
  let : NumberField E :=
    NumberField.of_module_finite K E
  obtain ⟨a, ha⟩ :=
    globalArtinMonoidHom_surjective
      (K := K) (L := E)
      (AlgEquiv.restrictNormalHom E σ)
  have hfix :
      σ⁻¹ * infiniteGlobalArtinMonoidHom K Ω a ∈
        E.fixingSubgroup := by
    rw [
      FiniteGaloisIntermediateField.mem_fixingSubgroup_iff,
      map_mul, map_inv,
      restrictNormalHom_infiniteGlobalArtinMonoidHom,
      ha, inv_mul_cancel]
  have hmemV :
      σ⁻¹ * infiniteGlobalArtinMonoidHom K Ω a ∈ V :=
    hEV hfix
  refine
    ⟨infiniteGlobalArtinMonoidHom K Ω a, ?_,
      ⟨a, rfl⟩⟩
  simpa [V, mul_assoc] using hmemV

/-- The actual continuous global Artin homomorphism from rational ideles
to the Galois group of the `ZHat`-extension of `ℚ`. -/
noncomputable def rationalCyclotomicZHatGlobalArtin :
    IdeleGroup ℚ →ₜ*
      (rationalCyclotomicZHatField ≃ₐ[ℚ]
        rationalCyclotomicZHatField) :=
  infiniteGlobalArtinMonoidHom ℚ rationalCyclotomicZHatField

private theorem
    continuousMulEquivToLimit_rationalCyclotomicZHatGlobalArtin_apply
    (a : IdeleGroup ℚ) :
    InfiniteGalois.continuousMulEquivToLimit
        ℚ rationalCyclotomicZHatField
        (rationalCyclotomicZHatGlobalArtin a) =
      infiniteGlobalArtinToLimit
        ℚ rationalCyclotomicZHatField a := by
  exact
    (InfiniteGalois.continuousMulEquivToLimit
      ℚ rationalCyclotomicZHatField).apply_symm_apply _

/-- Projection of the rational `ZHat` Artin homomorphism is the finite
global Artin homomorphism. -/
@[simp]
theorem restrictNormalHom_rationalCyclotomicZHatGlobalArtin
    (a : IdeleGroup ℚ)
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    letI : IsAbelianGalois ℚ E :=
      IsAbelianGalois.of_algHom E.toIntermediateField.val
    AlgEquiv.restrictNormalHom E
        (rationalCyclotomicZHatGlobalArtin a) =
      globalArtinMonoidHom
        (K := ℚ) (L := E) a :=
  restrictNormalHom_infiniteGlobalArtinMonoidHom
    ℚ rationalCyclotomicZHatField a E

/-- Rational cyclotomic projection with caller-supplied finite-layer
structures. -/
theorem restrictNormalHom_rationalCyclotomicZHatGlobalArtin_of_structures
    (a : IdeleGroup ℚ)
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (hE : NumberField E)
    (hAbelian : IsAbelianGalois ℚ E) :
    letI : NumberField E := hE
    letI : IsAbelianGalois ℚ E := hAbelian
    AlgEquiv.restrictNormalHom E
        (rationalCyclotomicZHatGlobalArtin a) =
      globalArtinMonoidHom
        (K := ℚ) (L := E) a := by
  let : NumberField E := hE
  let : IsAbelianGalois ℚ E := hAbelian
  exact
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_structures
      ℚ rationalCyclotomicZHatField a E hE hAbelian

/-- A mapped relative infinite Artin projection, the corresponding rational
finite Artin value, and the rational infinite projection, packaged with both
comparison steps.  The common finite value is generated only once in this
generic provider, so concrete dependent towers never compare separately
elaborated finite-field structures. -/
noncomputable def
    compRestrictNormalHomInfiniteGlobalArtinRationalCyclotomicDataOfNumberField
    (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K)
    (E' : FiniteGaloisIntermediateField K Ω)
    (hE' : NumberField E')
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField)
    (hE : NumberField E)
    (hAbelian : IsAbelianGalois ℚ E)
    (f : (E' ≃ₐ[K] E') →* Gal(E / ℚ))
    (hnat :
      letI : NumberField E' := hE'
      letI : NumberField E := hE
      letI : IsAbelianGalois ℚ E := hAbelian
      f.comp (globalArtinMonoidHomOfNumberField K E' hE') =
        (globalArtinMonoidHom (K := ℚ) (L := E)).comp
          (IdeleGroup.norm ℚ K)) :
    letI : NumberField E' := hE'
    letI : NumberField E := hE
    letI : IsAbelianGalois ℚ E := hAbelian
    {x : Gal(E / ℚ) × Gal(E / ℚ) × Gal(E / ℚ) //
      x.1 = x.2.1 ∧ x.2.1 = x.2.2} := by
  letI : NumberField E' := hE'
  letI : NumberField E := hE
  letI : IsAbelianGalois ℚ E := hAbelian
  let relativeData :=
    compRestrictNormalHomInfiniteGlobalArtinNaturalityDataOfNumberField
      K Ω a E' hE' f
      ((globalArtinMonoidHom (K := ℚ) (L := E)).comp
        (IdeleGroup.norm ℚ K))
      hnat
  have hcomp :
      ((globalArtinMonoidHom (K := ℚ) (L := E)).comp
        (IdeleGroup.norm ℚ K)) a =
        globalArtinMonoidHom (K := ℚ) (L := E)
          (IdeleGroup.norm ℚ K a) :=
    rfl
  exact
    ⟨(relativeData.1,
        ((globalArtinMonoidHom (K := ℚ) (L := E)).comp
          (IdeleGroup.norm ℚ K)) a,
        AlgEquiv.restrictNormalHom E
          (rationalCyclotomicZHatGlobalArtin
            (IdeleGroup.norm ℚ K a))),
      relativeData.2,
      hcomp.trans
        (restrictNormalHom_rationalCyclotomicZHatGlobalArtin_of_structures
          (IdeleGroup.norm ℚ K a) E hE hAbelian).symm⟩

/-- The rational `ZHat` specialization has dense Artin image. -/
theorem rationalCyclotomicZHatGlobalArtin_denseRange :
    DenseRange rationalCyclotomicZHatGlobalArtin :=
  infiniteGlobalArtinMonoidHom_denseRange
    ℚ rationalCyclotomicZHatField

/-- The infinite global Artin homomorphism, like each of its finite
coordinates, kills the positive archimedean section. -/
@[simp]
theorem
    rationalCyclotomicZHatGlobalArtin_rationalPositiveArchimedeanIdele
    (r : ℝ≥0ˣ) :
    rationalCyclotomicZHatGlobalArtin
        (rationalPositiveArchimedeanIdele r) =
      1 := by
  let
      (E :
        FiniteGaloisIntermediateField
          ℚ rationalCyclotomicZHatField) :
      NumberField E :=
    NumberField.of_module_finite ℚ E
  let
      (E :
        FiniteGaloisIntermediateField
          ℚ rationalCyclotomicZHatField) :
      IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom E.toIntermediateField.val
  apply
    (InfiniteGalois.continuousMulEquivToLimit
      ℚ rationalCyclotomicZHatField).injective
  rw [
    continuousMulEquivToLimit_rationalCyclotomicZHatGlobalArtin_apply,
    map_one]
  apply Subtype.ext
  funext E
  exact
    globalArtinMonoidHom_rationalPositiveArchimedeanIdele
      (L := E.unop) r

/-- Every rational idele has the same infinite Artin symbol as a
norm-one idele. -/
theorem
    exists_normOneIdele_same_rationalCyclotomicZHatGlobalArtin
    (a : IdeleGroup ℚ) :
    ∃ b : IdeleGroup.normOneSubgroup (K := ℚ),
      rationalCyclotomicZHatGlobalArtin b =
        rationalCyclotomicZHatGlobalArtin a := by
  let r := IdeleGroup.absoluteNorm a
  refine
    ⟨⟨a * rationalPositiveArchimedeanIdele r, ?_⟩,
      ?_⟩
  · change
      IdeleGroup.absoluteNorm
          (a * rationalPositiveArchimedeanIdele r) =
        1
    rw [map_mul,
      rationalPositiveArchimedeanIdele_absoluteNorm]
    simp [r]
  · change
      rationalCyclotomicZHatGlobalArtin
          (a * rationalPositiveArchimedeanIdele r) =
        rationalCyclotomicZHatGlobalArtin a
    rw [map_mul,
      rationalCyclotomicZHatGlobalArtin_rationalPositiveArchimedeanIdele,
      mul_one]

/-- The norm-one rational ideles already have dense Artin image. -/
theorem rationalCyclotomicZHatGlobalArtin_normOne_denseRange :
    DenseRange
      (fun b : IdeleGroup.normOneSubgroup (K := ℚ) =>
        rationalCyclotomicZHatGlobalArtin b) := by
  apply rationalCyclotomicZHatGlobalArtin_denseRange.mono
  rintro σ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ :=
    exists_normOneIdele_same_rationalCyclotomicZHatGlobalArtin a
  exact ⟨b, hb⟩

end Reciprocity
end GlobalClassFieldTheory

end

end
