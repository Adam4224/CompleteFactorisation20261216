-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import DZ436.P0273
public import Mathlib.Analysis.Matrix.Spectrum
public import DZ436.P0265
public import Mathlib.Algebra.CharP.Two
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RepresentationTheory.Semisimple
public import DZ436.P0253
public import Mathlib.RingTheory.SimpleModule.Rank
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import DZ436.P0239
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Algebra.Groups.NormalizerQuotient
section




/-
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/Algebra/Group/NormalizerQuotient/Basic.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
-/



namespace Subgroup

variable {G : Type*} [Group G]

abbrev normalizerQuotient (H : Subgroup G) : Type _ :=
  normalizer (H : Set G) ⧸
    H.subgroupOf (normalizer (H : Set G))

abbrev normalizerQuotientMk (H : Subgroup G) :
    normalizer (H : Set G) →* H.normalizerQuotient :=
  QuotientGroup.mk' (H.subgroupOf (normalizer (H : Set G)))

@[simp]
lemma normalizerQuotientMk_apply (H : Subgroup G) (g : normalizer (H : Set G)) :
    H.normalizerQuotientMk g = (g : H.normalizerQuotient) :=
  rfl

lemma normalizerQuotientMk_eq_one_iff (H : Subgroup G)
    (g : normalizer (H : Set G)) :
    H.normalizerQuotientMk g = 1 ↔ (g : G) ∈ H := by
  simp [normalizerQuotientMk, normalizerQuotient, mem_subgroupOf,
    QuotientGroup.eq_one_iff]

lemma normalizerQuotientMk_surjective (H : Subgroup G) :
    Function.Surjective H.normalizerQuotientMk :=
  QuotientGroup.mk'_surjective
    (H.subgroupOf (normalizer (H : Set G)))

end Subgroup

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.SU2.WeylGroup
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/SU2/Weyl/Basic.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace DedekindZetaZeroFree.TauCeti

namespace SU2

def weylMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

theorem weylMatrix_mem : weylMatrix ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  · simp [weylMatrix, Matrix.det_fin_two]

def weylElement : SU2 := ⟨weylMatrix, weylMatrix_mem⟩

@[simp]
theorem coe_weylElement : (weylElement : Matrix (Fin 2) (Fin 2) ℂ) = weylMatrix := (rfl)

theorem weylElement_notMem_torus : weylElement ∉ torus := by
  intro hmem
  have h01 : (weylElement : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := mem_torus_iff.mp hmem (by decide)
  rw [coe_weylElement] at h01
  simp [weylMatrix] at h01

theorem weylMatrix_mul_torusMatrix (z : Circle) :
    weylMatrix * torusMatrix z = torusMatrix z⁻¹ * weylMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weylMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem weylElement_mul_torusHom (z : Circle) :
    weylElement * torusHom z = torusHom z⁻¹ * weylElement := by
  refine Subtype.ext ?_
  simp only [Submonoid.coe_mul, coe_weylElement, coe_torusHom]
  exact weylMatrix_mul_torusMatrix z

@[simp]
theorem weylElement_conj_torusHom (z : Circle) :
    weylElement * torusHom z * weylElement⁻¹ = torusHom z⁻¹ :=
  mul_inv_eq_iff_eq_mul.mpr (weylElement_mul_torusHom z)

theorem weylElement_mem_normalizer :
    weylElement ∈ Subgroup.normalizer (torus : Set SU2) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.mp hh
    rw [weylElement_conj_torusHom]
    exact torusHom_mem_torus z⁻¹
  · intro hh
    obtain ⟨u, hu⟩ := mem_torus_iff_exists_torusHom.mp hh
    have hcancel : weylElement * torusHom u⁻¹ * weylElement⁻¹
        = weylElement * h * weylElement⁻¹ := by
      rw [weylElement_conj_torusHom, inv_inv, hu]
    rw [← mul_left_cancel (mul_right_cancel hcancel)]
    exact torusHom_mem_torus u⁻¹

theorem mem_normalizer_torus_iff {g : SU2} :
    g ∈ Subgroup.normalizer (torus : Set SU2) ↔ g ∈ torus ∨ weylElement⁻¹ * g ∈ torus := by

  obtain ⟨z, hz⟩ := exists_centralizer_torusHom_eq_torus
  have hdetect : ∀ h : SU2, torusHom z * h = h * torusHom z → h ∈ torus := fun h hh => by
    rw [← hz, Subgroup.mem_centralizer_iff]
    rintro _ rfl
    exact hh
  constructor
  · intro hg
    obtain ⟨u, hu⟩ := mem_torus_iff_exists_torusHom.mp
      ((Subgroup.mem_normalizer_iff.mp hg (torusHom z)).mp (torusHom_mem_torus z))
    rcases eq_or_eq_inv_of_conj_torusHom hu.symm with rfl | rfl
    · refine Or.inl (hdetect _ ?_)
      conv_lhs => rw [hu]
      group
    · refine Or.inr (hdetect _ ?_)
      have hconj : weylElement * torusHom z * weylElement⁻¹
          = g * torusHom z * g⁻¹ := by rw [weylElement_conj_torusHom, hu]
      calc torusHom z * (weylElement⁻¹ * g)
          = weylElement⁻¹ * (weylElement * torusHom z * weylElement⁻¹) * g := by group
        _ = weylElement⁻¹ * (g * torusHom z * g⁻¹) * g := by rw [hconj]
        _ = weylElement⁻¹ * g * torusHom z := by group
  · rintro (hg | hg)
    · exact Subgroup.le_normalizer hg
    · have hgeq : g = weylElement * (weylElement⁻¹ * g) := by group
      rw [hgeq]
      exact mul_mem weylElement_mem_normalizer (Subgroup.le_normalizer hg)

abbrev weylGroup : Type := Subgroup.normalizerQuotient torus

noncomputable def weylNormalizerElement : ↥(Subgroup.normalizer (torus : Set SU2)) :=
  ⟨weylElement, weylElement_mem_normalizer⟩

@[simp]
theorem coe_weylNormalizerElement : (weylNormalizerElement : SU2) = weylElement := (rfl)

noncomputable def weylClass : weylGroup :=
  Subgroup.normalizerQuotientMk torus weylNormalizerElement

theorem weylClass_ne_one : weylClass ≠ 1 := fun h =>
  weylElement_notMem_torus
    ((Subgroup.normalizerQuotientMk_eq_one_iff torus weylNormalizerElement).mp h)

@[simp]
theorem weylClass_sq : weylClass ^ 2 = 1 := by
  rw [weylClass, ← map_pow]
  refine (Subgroup.normalizerQuotientMk_eq_one_iff torus _).mpr ?_
  have hcoe : ((weylNormalizerElement ^ 2 : ↥(Subgroup.normalizer (torus : Set SU2))) : SU2)
      = weylElement * weylElement := by
    rw [SubmonoidClass.coe_pow, coe_weylNormalizerElement, sq]
  rw [hcoe]
  refine mem_torus_iff.mpr fun i j hij => ?_
  fin_cases i <;> fin_cases j <;>
    simp_all [weylMatrix, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem weylClass_inv : weylClass⁻¹ = weylClass :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, weylClass_sq])

theorem eq_one_or_eq_weylClass (q : weylGroup) : q = 1 ∨ q = weylClass := by
  obtain ⟨n, rfl⟩ := Subgroup.normalizerQuotientMk_surjective torus q
  rcases mem_normalizer_torus_iff.mp n.2 with h | h
  · exact Or.inl ((Subgroup.normalizerQuotientMk_eq_one_iff torus n).mpr h)
  · refine Or.inr ?_
    have hq : Subgroup.normalizerQuotientMk torus (weylNormalizerElement⁻¹ * n) = 1 :=
      (Subgroup.normalizerQuotientMk_eq_one_iff torus _).mpr (by simpa using h)
    rw [map_mul, map_inv, inv_mul_eq_one] at hq
    exact hq.symm

theorem card_weylGroup : Nat.card weylGroup = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨1, weylClass, weylClass_ne_one.symm, ?_⟩
  refine Set.eq_univ_iff_forall.mpr fun q => ?_
  rcases eq_one_or_eq_weylClass q with rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ rfl

instance instFiniteWeylGroup : Finite weylGroup :=
  Nat.finite_of_card_ne_zero (by rw [card_weylGroup]; norm_num)

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.SU2.TorusConjugacy
section








/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/SU2/TorusConjugacy.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace DedekindZetaZeroFree.TauCeti

namespace SU2

private theorem isDiag_star_left_conjugate_of_eq_smul_one_add_smul {R n : Type*}
    [CommSemiring R] [Star R] [Fintype n] [DecidableEq n] {G H U : Matrix n n R} {a b : R}
    (hdecomp : G = a • (1 : Matrix n n R) + b • H)
    (hUU : star U * U = 1) (hdiagH : (star U * H * U).IsDiag) :
    (star U * G * U).IsDiag := by
  have hexpand : star U * G * U = a • (1 : Matrix n n R) + b • (star U * H * U) := by
    conv_lhs => rw [hdecomp]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hUU]
  rw [hexpand]
  exact (Matrix.isDiag_one.smul _).add (hdiagH.smul _)

private theorem coe_eq_smul_one_add_smul_I_smul_sub_star (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)
      = (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        + (-Complex.I / 2) •
          (Complex.I • ((g : Matrix (Fin 2) (Fin 2) ℂ) - star (g : Matrix (Fin 2) (Fin 2) ℂ))) := by
  have hscalar : (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) / 2) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ)
      = (2⁻¹ : ℂ) • ((g : Matrix (Fin 2) (Fin 2) ℂ) + star (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [coe_add_star g, smul_smul]
    congr 1
    ring
  have hI : (-Complex.I / 2) * Complex.I = 2⁻¹ := by
    rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I]
    norm_num
  rw [smul_smul, hI, hscalar]
  module

private theorem exists_conj_mem_torus_of_isDiag_star_left_conjugate (g : SU2)
    {U : Matrix.unitaryGroup (Fin 2) ℂ}
    (hdiagG : (star (U : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)
      * (U : Matrix (Fin 2) (Fin 2) ℂ)).IsDiag) :
    ∃ u : SU2, u * g * u⁻¹ ∈ torus := by
  obtain ⟨c, hc⟩ := Matrix.exists_circle_smul_mem_specialUnitaryGroup U
  obtain ⟨u, hu⟩ : ∃ u : SU2,
    (u : Matrix (Fin 2) (Fin 2) ℂ) = (c : ℂ) • (U : Matrix (Fin 2) (Fin 2) ℂ) := ⟨⟨_, hc⟩, rfl⟩
  refine ⟨u⁻¹, mem_torus_iff.mpr ?_⟩

  have hcoe : ((u⁻¹ * g * (u⁻¹)⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)
      = star (u : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)
        * (u : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [inv_inv, Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.star_eq_inv,
      Matrix.specialUnitaryGroup.coe_star]
  have hcmul : (c : ℂ) * star (c : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  rw [hcoe, hu]
  simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcmul, one_smul]
  exact hdiagG

theorem exists_conj_mem_torus (g : SU2) : ∃ u : SU2, u * g * u⁻¹ ∈ torus := by
  set G : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  set H : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (G - star G) with hHdef

  have hHerm : H.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint, isSelfAdjoint_iff, hHdef, star_smul, star_sub,
      star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

  obtain ⟨U, hdiagH⟩ : ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      (star (U : Matrix (Fin 2) (Fin 2) ℂ) * H * (U : Matrix (Fin 2) (Fin 2) ℂ)).IsDiag := by
    refine ⟨hHerm.eigenvectorUnitary, ?_⟩
    have h := hHerm.conjStarAlgAut_star_eigenvectorUnitary (𝕜 := ℂ)
    rw [Unitary.conjStarAlgAut_star_apply] at h
    rw [h]
    exact Matrix.isDiag_diagonal _

  exact exists_conj_mem_torus_of_isDiag_star_left_conjugate g
    (isDiag_star_left_conjugate_of_eq_smul_one_add_smul
      (coe_eq_smul_one_add_smul_I_smul_sub_star g) (Matrix.UnitaryGroup.star_mul_self U) hdiagH)

theorem exists_isConj_torusHom (g : SU2) : ∃ z : Circle, IsConj g (torusHom z) := by
  obtain ⟨u, hu⟩ := exists_conj_mem_torus g
  obtain ⟨z, hz⟩ := mem_torus_iff_exists_torusHom.mp hu
  exact ⟨z, isConj_iff.mpr ⟨u, hz.symm⟩⟩

theorem exists_isConj_torusExp (g : SU2) : ∃ θ : ℝ, IsConj g (torusExp θ) := by
  obtain ⟨z, hz⟩ := exists_isConj_torusHom g
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  exact ⟨θ, by rwa [torusExp_def]⟩

theorem isConj_inv_of_mem_torus {g : SU2} (hg : g ∈ torus) : IsConj g g⁻¹ := by
  obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.mp hg
  exact isConj_iff.mpr ⟨weylElement, by rw [weylElement_conj_torusHom, map_inv]⟩

theorem isConj_torusHom_iff {z w : Circle} :
    IsConj (torusHom z) (torusHom w) ↔ w = z ∨ w = z⁻¹ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := isConj_iff.mp h
    exact eq_or_eq_inv_of_conj_torusHom hu
  · rintro (rfl | rfl)
    · exact IsConj.refl _
    · rw [map_inv]
      exact isConj_inv_of_mem_torus (torusHom_mem_torus z)

theorem eq_of_conjInvariant_of_eqOn_torus {α : Type*} {f₁ f₂ : SU2 → α}
    (h₁ : ∀ u g : SU2, f₁ (u * g * u⁻¹) = f₁ g) (h₂ : ∀ u g : SU2, f₂ (u * g * u⁻¹) = f₂ g)
    (h : Set.EqOn f₁ f₂ (torus : Set SU2)) : f₁ = f₂ := by
  funext g
  obtain ⟨u, hu⟩ := exists_conj_mem_torus g
  rw [← h₁ u g, ← h₂ u g]
  exact h hu

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.SU2.ConjugacyClasses
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/SU2/ConjugacyClasses.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace DedekindZetaZeroFree.TauCeti

namespace SU2

theorem isConj_iff_trace_eq {g h : SU2} :
    IsConj g h ↔ Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.trace (h : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨trace_eq_of_isConj, fun htr => ?_⟩
  obtain ⟨z, hz⟩ := exists_isConj_torusHom g
  obtain ⟨w, hw⟩ := exists_isConj_torusHom h
  have hg := trace_eq_of_isConj hz
  have hh := trace_eq_of_isConj hw
  rw [coe_torusHom] at hg hh
  refine hz.trans (IsConj.trans (isConj_torusHom_iff.mpr ?_) hw.symm)
  exact eq_or_eq_inv_of_trace_torusMatrix_eq (by rw [← hg, ← hh]; exact htr.symm)

theorem isConj_torusExp_iff_cos_eq {θ φ : ℝ} :
    IsConj (torusExp θ) (torusExp φ) ↔ Real.cos φ = Real.cos θ := by
  rw [isConj_iff_trace_eq, trace_torusExp, trace_torusExp]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  exact_mod_cast (mul_left_cancel₀ (a := (2 : ℂ)) (by norm_num) h).symm

theorem exists_isConj_torusExp_mem_Icc (g : SU2) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, IsConj g (torusExp θ) := by
  obtain ⟨φ, hφ⟩ := exists_isConj_torusExp g
  refine ⟨Real.arccos (Real.cos φ), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  exact hφ.trans (isConj_torusExp_iff_cos_eq.mpr
    (Real.cos_arccos (Real.neg_one_le_cos φ) (Real.cos_le_one φ)))

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.Algebra.LocalRings.IdempotentsAndUnits
section









/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RingTheory/LocalRing/Basic.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

namespace DedekindZetaZeroFree.TauCeti

theorem IsLocalRing.eq_zero_or_eq_one_of_isIdempotentElem {R : Type*} [Ring R] [IsLocalRing R]
    {a : R} (ha : IsIdempotentElem a) : a = 0 ∨ a = 1 := by
  have hsum : IsUnit (a + (1 - a)) := by simp
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with hu | hu
  · exact Or.inr (hu.mul_left_cancel (by rw [ha, mul_one]))
  · refine Or.inl ?_
    have hidem : IsIdempotentElem (1 - a) := IsIdempotentElem.one_sub ha
    have hone : (1 : R) - a = 1 := hu.mul_left_cancel (by rw [hidem, mul_one])
    exact sub_eq_self.mp hone

instance IsLocalRing.isDedekindFiniteMonoid {R : Type*} [Ring R] [IsLocalRing R] :
    IsDedekindFiniteMonoid R where
  mul_eq_one_symm := by
    intro p q hpq
    have he : IsIdempotentElem (q * p) := by
      rw [IsIdempotentElem]
      calc
        (q * p) * (q * p) = q * (p * q) * p := by simp only [mul_assoc]
        _ = q * p := by rw [hpq, mul_one]
    rcases IsLocalRing.eq_zero_or_eq_one_of_isIdempotentElem he with h0 | h1
    · have hp0 : p = 0 := by
        calc
          p = (p * q) * p := by rw [hpq, one_mul]
          _ = p * (q * p) := by rw [mul_assoc]
          _ = 0 := by rw [h0, mul_zero]
      simpa only [hp0, mul_zero, zero_mul] using hpq
    · exact h1

@[simp]
theorem IsLocalRing.sq_add_self_eq_zero_iff {R : Type*} [Ring R] [IsLocalRing R] [CharP R 2]
    (t : R) : t ^ 2 + t = 0 ↔ t = 0 ∨ t = 1 := by
  rw [CharTwo.add_eq_zero, pow_two]
  constructor
  · exact IsLocalRing.eq_zero_or_eq_one_of_isIdempotentElem
  · rintro (rfl | rfl) <;> simp

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.Algebra.SemisimpleModules.AnnihilatorsAndEndomorphisms
section




/-
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RingTheory/SimpleModule/Basic.lean`. Original Apache-2.0 copyright and authors retained.
-/



namespace DedekindZetaZeroFree.TauCeti

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

instance IsSemisimpleModule.prod [IsSemisimpleModule R M] [IsSemisimpleModule R N] :
    IsSemisimpleModule R (M × N) := by

  have hsup := _root_.IsSemisimpleModule.sup
    (_root_.IsSemisimpleModule.range (LinearMap.inl R M N))
    (_root_.IsSemisimpleModule.range (LinearMap.inr R M N))
  rw [LinearMap.sup_range_inl_inr] at hsup
  exact .congr Submodule.topEquiv.symm

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Irreducible.SubrepresentationsAndEigenvectors
section













/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/Irreducible.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

open DedekindZetaZeroFree.TauCeti
open scoped TensorProduct

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

open scoped MonoidAlgebra in

theorem IsIrreducible.nontrivial {ρ : Representation k G V}
    (h : ρ.IsIrreducible) : Nontrivial V :=
  have _ : ρ.IsIrreducible := h
  have _ := IsSimpleModule.nontrivial k[G] ρ.asModule
  ρ.asModuleEquiv.symm.toEquiv.nontrivial

theorem IsIrreducible.finrank_pos [FiniteDimensional k V]
    {ρ : Representation k G V} (h : ρ.IsIrreducible) : 0 < Module.finrank k V :=
  have := h.nontrivial
  Module.finrank_pos

theorem IsIrreducible.natCast_finrank_ne_zero [CharZero k]
    [FiniteDimensional k V] {ρ : Representation k G V} (h : ρ.IsIrreducible) :
    (Module.finrank k V : k) ≠ 0 :=
  Nat.cast_ne_zero.mpr h.finrank_pos.ne'

theorem isIrreducible_of_finrank_eq_one (ρ : Representation k G V)
    (h : Module.finrank k V = 1) : ρ.IsIrreducible := by
  have : IsSimpleModule k V := isSimpleModule_iff_finrank_eq_one.mpr h
  have : Nontrivial V := IsSimpleModule.nontrivial k V
  refine ⟨fun σ => (eq_bot_or_eq_top σ.toSubmodule).imp (fun hσ => ?_) fun hσ => ?_⟩
  · exact Subrepresentation.toSubmodule_injective (hσ.trans Subrepresentation.toSubmodule_bot.symm)
  · exact Subrepresentation.toSubmodule_injective (hσ.trans Subrepresentation.toSubmodule_top.symm)

instance isIrreducible_trivial_self : (trivial k G k).IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ (Module.finrank_self k)

theorem isIrreducible_of_linearEquiv {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : V ≃ₗ[k] W)
    (he : ∀ g v, e (ρ g v) = σ g (e v)) (h : ρ.IsIrreducible) : σ.IsIrreducible := by
  have := h.nontrivial
  have : Nontrivial W := e.symm.toEquiv.nontrivial
  refine ⟨fun τ => ?_⟩

  let τ' : Subrepresentation ρ :=
    { toSubmodule := τ.toSubmodule.comap (e : V →ₗ[k] W)
      apply_mem_toSubmodule g v hv := by
        simp only [Submodule.mem_comap, LinearEquiv.coe_coe] at hv ⊢
        rw [he]
        exact τ.apply_mem_toSubmodule g hv }
  have hmap : (τ'.toSubmodule).map (e : V →ₗ[k] W) = τ.toSubmodule :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  refine (eq_bot_or_eq_top τ').imp (fun hτ => ?_) fun hτ => ?_
  · refine Subrepresentation.toSubmodule_injective ?_
    rw [← hmap, hτ, Subrepresentation.toSubmodule_bot, Submodule.map_bot,
      Subrepresentation.toSubmodule_bot]
  · refine Subrepresentation.toSubmodule_injective ?_
    rw [← hmap, hτ, Subrepresentation.toSubmodule_top, Submodule.map_top, LinearEquiv.range,
      Subrepresentation.toSubmodule_top]

end Representation

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Continuous.TransportOfStructure
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Continuous/Transport.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open scoped InnerProductSpace

namespace DedekindZetaZeroFree.TauCeti

namespace ContRepresentation

section Congr

variable {𝕜 G V W : Type*} [NormedField 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

noncomputable def congr (e : V ≃L[𝕜] W) (π : ContRepresentation 𝕜 G V) :
    ContRepresentation 𝕜 G W :=
  .ofMonoidHom
    { toFun g := e.conjContinuousAlgEquiv (π g)
      map_one' := by simp
      map_mul' g h := by rw [map_mul, map_mul] }

omit [TopologicalSpace G] in

theorem congr_apply (e : V ≃L[𝕜] W) (π : ContRepresentation 𝕜 G V) (g : G) (x : W) :
    congr e π g x = e (π g (e.symm x)) :=
  (rfl)

omit [TopologicalSpace G] in

@[simp]
theorem coe_congr (e : V ≃L[𝕜] W) (π : ContRepresentation 𝕜 G V) :
    ⇑(congr e π) = fun g ↦ e.conjContinuousAlgEquiv (π g) := by
  funext g
  apply ContinuousLinearMap.ext
  intro x
  exact congr_apply e π g x

theorem continuous_congr (e : V ≃L[𝕜] W) {π : ContRepresentation 𝕜 G V} (hπ : Continuous π) :
    Continuous (congr e π) :=
  (map_continuous e.conjContinuousAlgEquiv).comp hπ

omit [TopologicalSpace G] in

theorem isIrreducible_congr (e : V ≃L[𝕜] W) {π : ContRepresentation 𝕜 G V}
    (hπ : π.toRepresentation.IsIrreducible) : (congr e π).toRepresentation.IsIrreducible :=
  Representation.isIrreducible_of_linearEquiv (e : V ≃ₗ[𝕜] W)
    (fun g v ↦ by simp [_root_.ContRepresentation.toMonoidHom_apply]) hπ

omit [TopologicalSpace G] in

@[simp]
theorem congr_refl (π : ContRepresentation 𝕜 G V) :
    congr (ContinuousLinearEquiv.refl 𝕜 V) π = π :=
  DFunLike.ext _ _ fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp

omit [TopologicalSpace G] in

@[simp]
theorem congr_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (e : V ≃L[𝕜] W)
    (f : W ≃L[𝕜] X) (π : ContRepresentation 𝕜 G V) :
    congr f (congr e π) = congr (e.trans f) π :=
  DFunLike.ext _ _ fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp

end Congr

section CongrIsometry

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

@[simp]
theorem matrixCoeff_congr (e : V ≃ₗᵢ[𝕜] W) {π : ContRepresentation 𝕜 G V}
    (hπ : Continuous (congr e.toContinuousLinearEquiv π)) (v w : V) :
    matrixCoeff (congr e.toContinuousLinearEquiv π) hπ (e v) (e w) =
      matrixCoeff π (by simpa using continuous_congr e.toContinuousLinearEquiv.symm hπ) v w := by
  ext g
  simp

end CongrIsometry

end ContRepresentation

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Continuous.RepresentativeFunctions
section









/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Continuous/Representative.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open _root_.ContRepresentation

open scoped InnerProductSpace

namespace DedekindZetaZeroFree.TauCeti

open _root_.DedekindZetaZeroFree.TauCeti.ContRepresentation

section Defs

variable {𝕜 G : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]

def IsRepresentative (f : C(G, 𝕜)) : Prop :=
  ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n))) (hπ : Continuous π)
    (v w : EuclideanSpace 𝕜 (Fin n)), f = matrixCoeff π hπ v w

theorem isRepresentative_iff {f : C(G, 𝕜)} :
    IsRepresentative f ↔ ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (hπ : Continuous π) (v w : EuclideanSpace 𝕜 (Fin n)), f = matrixCoeff π hπ v w :=
  (Iff.rfl)

variable (𝕜 G) in

def representativeSubmodule : Submodule 𝕜 C(G, 𝕜) :=
  Submodule.span 𝕜 {f : C(G, 𝕜) | IsRepresentative f}

variable (𝕜 G) in

theorem representativeSubmodule_eq_span :
    representativeSubmodule 𝕜 G = Submodule.span 𝕜 {f : C(G, 𝕜) | IsRepresentative f} :=
  (rfl)

theorem mem_representativeSubmodule_of_isRepresentative {f : C(G, 𝕜)} (hf : IsRepresentative f) :
    f ∈ representativeSubmodule 𝕜 G :=
  Submodule.subset_span hf

end Defs

section Membership

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

theorem isRepresentative_matrixCoeff (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (v w : V) :
    IsRepresentative (matrixCoeff π hπ v w) :=
  ⟨Module.finrank 𝕜 V,
    ContRepresentation.congr (stdOrthonormalBasis 𝕜 V).repr.toContinuousLinearEquiv π,
    continuous_congr _ hπ, _, _,
    (matrixCoeff_congr (stdOrthonormalBasis 𝕜 V).repr (continuous_congr _ hπ) v w).symm⟩

end Membership

section Algebra

variable {𝕜 G : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]

variable (𝕜 G) in

theorem isRepresentative_zero : IsRepresentative (0 : C(G, 𝕜)) := by
  simpa only [matrixCoeff_zero_left (ContRepresentation.trivial 𝕜 G 𝕜) continuous_const] using
    isRepresentative_matrixCoeff (ContRepresentation.trivial 𝕜 G 𝕜) continuous_const
      (0 : 𝕜) (0 : 𝕜)

theorem IsRepresentative.star {a : C(G, 𝕜)} (ha : IsRepresentative a) :
    IsRepresentative (star a) := by
  obtain ⟨n, π, hπ, v, w, rfl⟩ := ha
  rw [star_matrixCoeff_eq_matrixCoeff_conjugate (EuclideanSpace.basisFun (Fin n) 𝕜) π hπ v w]
  exact isRepresentative_matrixCoeff _ _ _ _

end Algebra

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.Algebra.SymmetricPolynomials.CompleteHomogeneous
section








/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RingTheory/MvPolynomial/Symmetric/Complete.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

namespace DedekindZetaZeroFree.TauCeti

theorem eval_hsymm {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] (f : σ → R)
    (d : ℕ) : MvPolynomial.eval f (MvPolynomial.hsymm σ R d)
      = ∑ s : Sym σ d, ((s : Multiset σ).map f).prod := by
  rw [MvPolynomial.hsymm, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_multiset_prod, Multiset.map_map]
  simp [Function.comp_def]

theorem eval_hsymm_fin_two {R : Type*} [CommSemiring R] (f : Fin 2 → R) (d : ℕ) :
    MvPolynomial.eval f (MvPolynomial.hsymm (Fin 2) R d)
      = ∑ i ∈ Finset.range (d + 1), f 0 ^ i * f 1 ^ (d - i) := by
  rw [eval_hsymm, ← Fin.sum_univ_eq_sum_range _ (d + 1),
    ← Equiv.sum_comp (symFinTwoEquiv d).symm]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [coe_symFinTwoEquiv_symm_apply]
  simp

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.ClassicalGroups.SymmetricPowerCharacters
section









/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/ClassicalGroups/SymmetricPower.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

open Matrix
open scoped TensorProduct

namespace DedekindZetaZeroFree.TauCeti

variable (k : Type) (n d : ℕ)

section CommRing

variable [CommRing k]

noncomputable abbrev symPowerRep :
    Representation k (GL (Fin n) k) (Sym[k]^d (Fin n → k)) :=
  (stdRep k n).symmetricPower d

end CommRing

section Field

variable [Field k]

@[simp]
theorem char_symPowerRep_diagonal (t : Fin n → kˣ) : (symPowerRep k n d).character (diagGL t) =
      MvPolynomial.eval (fun i => (t i : k)) (MvPolynomial.hsymm (Fin n) k d) := by
  rw [Representation.character, Representation.symmetricPower_apply,
    Module.Basis.trace_map_symmetricPower_of_apply (Pi.basisFun k (Fin n))
      (stdRep k n (diagGL t)) (fun i => (t i : k)) d (stdRep_diagGL_apply_basisFun t)]

  rw [eval_hsymm]

end Field

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.Algebra.SymmetricPower.Coordinates
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/LinearAlgebra/SymmetricPower/Coordinates.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

open Finset Module

universe v w

variable {R : Type} {M : Type v} {κ : Type w} {n : ℕ}

namespace SymmetricPower

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

private theorem prod_eq_of_ofFn_eq (c : κ → R) {p q : Fin n → κ}
    (h : DedekindZetaZeroFree.TauCeti.Sym.ofFn p = DedekindZetaZeroFree.TauCeti.Sym.ofFn q) : ∏ i, c (p i) = ∏ i, c (q i) := by
  obtain ⟨σ, rfl⟩ := DedekindZetaZeroFree.TauCeti.Sym.ofFn_eq_ofFn_iff.1 h
  exact (Equiv.prod_comp σ fun i => c (p i)).symm

private theorem eq_const_of_ofFn_eq_ofFn_const {p : Fin n → κ} {k : κ}
    (h : DedekindZetaZeroFree.TauCeti.Sym.ofFn p = DedekindZetaZeroFree.TauCeti.Sym.ofFn fun _ => k) : p = fun _ => k := by
  obtain ⟨σ, hσ⟩ := DedekindZetaZeroFree.TauCeti.Sym.ofFn_eq_ofFn_iff.1 h
  exact funext fun i => by simpa using congrFun hσ (σ.symm i)

variable (b : Basis κ R M)

private theorem repr_basis_symmetricPower_tprod_smul_basis [DecidableEq κ] (c : Fin n → R)
    (p : Fin n → κ) (s : Sym κ n) :
    (b.symmetricPower n).repr (⨂ₛ[R] i, c i • b (p i)) s =
      if DedekindZetaZeroFree.TauCeti.Sym.ofFn p = s then ∏ i, c i else 0 := by
  have hbasis : (tprod R fun i => b (p i)) = b.symmetricPower n (DedekindZetaZeroFree.TauCeti.Sym.ofFn p) := by
    rw [Basis.symmetricPower_apply, tprodOfSym_ofFn]
  rw [(tprod R).map_smul_univ c fun i => b (p i), hbasis, map_smul, Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
  simp only [RingHom.id_apply]

theorem repr_basis_symmetricPower_tprod [Fintype κ] [DecidableEq κ] (v : Fin n → M) (s : Sym κ n) :
    (b.symmetricPower n).repr (⨂ₛ[R] i, v i) s =
      ∑ p ∈ {p : Fin n → κ | DedekindZetaZeroFree.TauCeti.Sym.ofFn p = s}, ∏ i, b.repr (v i) (p i) := by
  have hv : (⨂ₛ[R] i, v i) = ⨂ₛ[R] i, ∑ k, b.repr (v i) k • b k :=
    congrArg _ (funext fun i => (b.sum_repr (v i)).symm)
  rw [hv, (tprod R).map_sum fun (i : Fin n) (k : κ) => b.repr (v i) k • b k, map_sum,
    Finsupp.finsetSum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ =>
    repr_basis_symmetricPower_tprod_smul_basis b (fun i => b.repr (v i) (p i)) p s

@[simp]
theorem repr_basis_symmetricPower_tprod_ofFn_const (v : Fin n → M) (k : κ) :
    (b.symmetricPower n).repr (⨂ₛ[R] i, v i) (DedekindZetaZeroFree.TauCeti.Sym.ofFn fun _ => k) =
      ∏ i, b.repr (v i) k := by
  classical
  have hvi : ∀ i, ∑ j ∈ insert k (b.repr (v i)).support, b.repr (v i) j • b j = v i := fun i => by
    conv_rhs => rw [← b.linearCombination_repr (v i), Finsupp.linearCombination_apply, Finsupp.sum]
    exact (Finset.sum_subset (Finset.subset_insert k _)
      fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, zero_smul]).symm
  have hv : (⨂ₛ[R] i, v i) =
      ⨂ₛ[R] i, ∑ j ∈ insert k (b.repr (v i)).support, b.repr (v i) j • b j :=
    congrArg _ (funext fun i => (hvi i).symm)
  rw [hv, (tprod R).map_sum_finset (fun (i : Fin n) (j : κ) => b.repr (v i) j • b j)
      fun i => insert k (b.repr (v i)).support, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_congr rfl fun p _ =>
      repr_basis_symmetricPower_tprod_smul_basis b (fun i => b.repr (v i) (p i)) p _,
    Finset.sum_eq_single_of_mem (fun _ => k) (by simp)]
  · simp
  · intro p _ hne
    simpa using fun h => absurd (eq_const_of_ofFn_eq_ofFn_const h) hne

end CommSemiring

section Domain

variable [CommSemiring R] [IsDomain R] [CharZero R] [AddCommMonoid M] [Module R M]
variable (b : Basis κ R M)

theorem repr_basis_symmetricPower_tprod_const_ne_zero {u : M}
    (hu : ∀ k, b.repr u k ≠ 0) (s : Sym κ n) :
    (b.symmetricPower n).repr (⨂ₛ[R] (_ : Fin n), u) s ≠ 0 := by
  classical

  have : Finite κ := Finite.of_injective
    (fun k : κ => (⟨k, Finsupp.mem_support_iff.2 (hu k)⟩ : {j // j ∈ (b.repr u).support}))
    fun _ _ h => congrArg Subtype.val h
  have := Fintype.ofFinite κ
  obtain ⟨p₀, hp₀⟩ := DedekindZetaZeroFree.TauCeti.Sym.ofFn_surjective s
  have hne : ({p : Fin n → κ | DedekindZetaZeroFree.TauCeti.Sym.ofFn p = s} : Finset (Fin n → κ)).Nonempty :=
    ⟨p₀, by simp [hp₀]⟩
  rw [repr_basis_symmetricPower_tprod,
    Finset.sum_congr rfl fun p hp => prod_eq_of_ofFn_eq (fun k => b.repr u k) (p := p) (q := p₀)
      (by rw [(Finset.mem_filter.1 hp).2, hp₀]),
    Finset.sum_const, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 hne).ne')
    (Finset.prod_ne_zero_iff.2 fun i _ => hu _)

end Domain

end SymmetricPower

end

-- Begin source: DedekindZetaZeroFree.Algebra.LinearAlgebra.BasisCoordinates
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/LinearAlgebra/Basis/Basic.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

namespace Module.Basis

variable {ι K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

theorem eq_smul_of_repr_support_subset_singleton (b : Module.Basis ι K V) {w : V} {i : ι}
    (h : (b.repr w).support ⊆ {i}) : w = b.repr w i • b i :=
  calc w = b.repr.symm (b.repr w) := (b.repr.symm_apply_apply w).symm
    _ = b.repr.symm (Finsupp.single i (b.repr w i)) :=
        congrArg _ (Finsupp.support_subset_singleton.1 h)
    _ = b.repr w i • b i := b.repr_symm_single i _

end Module.Basis

end

-- Begin source: DedekindZetaZeroFree.Algebra.LinearAlgebra.DiagonalEigenspaces
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/LinearAlgebra/Eigenspace/DiagonalBasis.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

namespace DedekindZetaZeroFree.TauCeti

variable {ι K V : Type*}

section CommSemiring

variable [CommSemiring K] [AddCommMonoid V] [Module K V] {f : V →ₗ[K] V} {a : ι → K}

theorem _root_.Module.Basis.repr_apply_of_apply_basis (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (w : V) (i : ι) :
    b.repr (f w) i = a i * b.repr w i := by
  have key : (Finsupp.lapply i).comp ((b.repr : V →ₗ[K] ι →₀ K).comp f)
      = (a i • Finsupp.lapply i).comp (b.repr : V →ₗ[K] ι →₀ K) := by
    refine b.ext fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [hf j]
    · simp [hf j, hj]
  simpa using LinearMap.congr_fun key w

end CommSemiring

section CoordinateSubtraction

variable [CommRing K] [AddCommGroup V] [Module K V] {f : V →ₗ[K] V} {a : ι → K}

private theorem repr_sub_smul_apply (b : Module.Basis ι K V) (hf : ∀ i, f (b i) = a i • b i)
    (w : V) (j k : ι) :
    b.repr (f w - a j • w) k = (a k - a j) * b.repr w k := by
  rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
    b.repr_apply_of_apply_basis hf, smul_eq_mul, sub_mul]

private theorem support_repr_sub_smul_subset [DecidableEq ι] (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (w : V) (j : ι) :
    (b.repr (f w - a j • w)).support ⊆ (b.repr w).support.erase j := by
  intro k hk
  have hk0 : b.repr (f w - a j • w) k ≠ 0 := Finsupp.mem_support_iff.1 hk
  rw [repr_sub_smul_apply b hf w j k] at hk0
  refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hk0)⟩
  rintro rfl
  exact hk0 (by rw [sub_self, zero_mul])

end CoordinateSubtraction

section Field

variable [Field K] [AddCommGroup V] [Module K V] {f : V →ₗ[K] V} {a : ι → K}
  {W : Submodule K V}

private theorem self_mem_aux (b : Module.Basis ι K V) (hf : ∀ i, f (b i) = a i • b i)
    (ha : Function.Injective a) (hW : ∀ v ∈ W, f v ∈ W) :
    ∀ (n : ℕ) (w : V), w ∈ W → (b.repr w).support.card ≤ n →
      ∀ i : ι, b.repr w i ≠ 0 → b i ∈ W := by
  classical
  intro n
  induction n with
  | zero =>
    intro w _ hcard i hi
    have hsupp : (b.repr w).support = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    exact absurd (Finsupp.notMem_support_iff.1 (by rw [hsupp]; exact Finset.notMem_empty i)) hi
  | succ n ih =>
    intro w hw hcard i hi
    by_cases hsub : (b.repr w).support ⊆ {i}
    ·

      set c := b.repr w i
      have hmem : c⁻¹ • w ∈ W := W.smul_mem _ hw
      rwa [b.eq_smul_of_repr_support_subset_singleton hsub, smul_smul, inv_mul_cancel₀ hi,
        one_smul] at hmem
    ·
      obtain ⟨j, hjs, hji⟩ := Finset.not_subset.1 hsub
      have hjne : j ≠ i := fun h => hji (Finset.mem_singleton.2 h)
      have hmem : f w - a j • w ∈ W := W.sub_mem (hW w hw) (W.smul_mem _ hw)
      have hcard' : (b.repr (f w - a j • w)).support.card ≤ n := by
        have hle := Finset.card_le_card (support_repr_sub_smul_subset b hf w j)
        rw [Finset.card_erase_of_mem hjs] at hle
        have hpos : 0 < (b.repr w).support.card := Finset.card_pos.2 ⟨j, hjs⟩
        omega
      refine ih _ hmem hcard' i ?_
      rw [repr_sub_smul_apply b hf w j i]
      exact mul_ne_zero (sub_ne_zero.2 fun h => hjne (ha h).symm) hi

theorem _root_.Module.Basis.self_mem_of_repr_ne_zero (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (ha : Function.Injective a) (hW : ∀ v ∈ W, f v ∈ W) {w : V}
    (hw : w ∈ W) {i : ι} (hi : b.repr w i ≠ 0) : b i ∈ W :=
  self_mem_aux b hf ha hW _ w hw le_rfl i hi

theorem _root_.Module.Basis.eq_span_self_mem (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (ha : Function.Injective a) (hW : ∀ v ∈ W, f v ∈ W) :
    W = Submodule.span K {v | ∃ i : ι, b i = v ∧ v ∈ W} := by
  refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 ?_)
  · rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun k hk => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨k, rfl, b.self_mem_of_repr_ne_zero hf ha hW hw (Finsupp.mem_support_iff.1 hk)⟩)
  · rintro v ⟨-, -, hv⟩
    exact hv

end Field

end DedekindZetaZeroFree.TauCeti

end
