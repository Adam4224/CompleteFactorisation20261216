-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import DZ436.P0239
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Geometry.Circle.InverseSeparation
section




/-
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/Topology/Circle/Basic.lean`. Original Apache-2.0 copyright and authors retained.
-/



namespace DedekindZetaZeroFree.TauCeti

theorem circle_sub_inv_ne_zero {z : Circle} (hz : (z : ℂ) ^ 2 ≠ 1) :
    (z : ℂ) - ((z : ℂ))⁻¹ ≠ 0 := by
  intro hc
  refine hz ?_
  rw [sub_eq_zero] at hc
  calc (z : ℂ) ^ 2 = (z : ℂ) * ((z : ℂ))⁻¹ := by rw [← hc, sq]
    _ = 1 := mul_inv_cancel₀ z.coe_ne_zero

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.Geometry.UnitaryGroups.Compactness
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/Topology/Algebra/UnitaryGroup.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

open Metric Set

namespace DedekindZetaZeroFree.TauCeti

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable [CommRing 𝕜] [StarRing 𝕜]

variable [TopologicalSpace 𝕜] [ContinuousStar 𝕜]

instance : ContinuousInv (Matrix.specialUnitaryGroup n 𝕜) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

section TopologicalSemiring

variable [IsTopologicalSemiring 𝕜]

instance : IsTopologicalGroup (Matrix.specialUnitaryGroup n 𝕜) where

end TopologicalSemiring

variable [IsTopologicalRing 𝕜]

theorem isClosed_specialUnitaryGroup [T1Space 𝕜] :
    IsClosed (Matrix.specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
  have hinter : (Matrix.specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜))
      = (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) ∩ {A | A.det = 1} := by
    ext A
    simpa using Matrix.mem_specialUnitaryGroup_iff
  rw [hinter]
  exact isClosed_unitary.inter
    (isClosed_singleton.preimage (Continuous.matrix_det continuous_id))

end CommRing

section RCLike

variable [RCLike 𝕜]

theorem isCompact_unitaryGroup :
    IsCompact (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact ((isCompact_closedBall (0 : 𝕜) 1).matrix).of_isClosed_subset isClosed_unitary
    fun _ hA _ _ => mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hA _ _)

instance : CompactSpace (Matrix.unitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup

theorem isCompact_specialUnitaryGroup :
    IsCompact (Matrix.specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) :=
  isCompact_unitaryGroup.of_isClosed_subset isClosed_specialUnitaryGroup
    fun _ hA => Matrix.specialUnitaryGroup_le_unitaryGroup hA

instance : CompactSpace (Matrix.specialUnitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.mp isCompact_specialUnitaryGroup

end RCLike

end Matrix

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.SU2.MaximalTorus
section










/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/SU2/Basic.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

namespace DedekindZetaZeroFree.TauCeti

abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ

namespace SU2

theorem coe_add_star (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) + star (g : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) • 1 := by
  simp [Matrix.specialUnitaryGroup.star_eq_adjugate,
    Matrix.adjugate_fin_two_eq_trace_smul_one_sub]

theorem trace_eq_of_isConj {g h : SU2} (hgh : IsConj g h) :
    Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.trace (h : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp hgh

  simpa using
    (Matrix.trace_units_conj (Units.map (Submonoid.subtype _) (toUnits u))
      (g : Matrix (Fin 2) (Fin 2) ℂ)).symm

noncomputable def torusMatrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(z : ℂ), ((z : ℂ))⁻¹]

@[simp]
theorem torusMatrix_apply_zero_zero (z : Circle) : torusMatrix z 0 0 = (z : ℂ) := by
  simp [torusMatrix]

@[simp]
theorem torusMatrix_apply_one_one (z : Circle) : torusMatrix z 1 1 = ((z : ℂ))⁻¹ := by
  simp [torusMatrix]

@[simp]
theorem torusMatrix_apply_zero_one (z : Circle) : torusMatrix z 0 1 = 0 := by
  simp [torusMatrix]

@[simp]
theorem torusMatrix_apply_one_zero (z : Circle) : torusMatrix z 1 0 = 0 := by
  simp [torusMatrix]

@[simp]
theorem torusMatrix_one : torusMatrix 1 = 1 := by
  rw [torusMatrix, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

@[simp]
theorem torusMatrix_mul (z w : Circle) :
    torusMatrix (z * w) = torusMatrix z * torusMatrix w := by
  rw [torusMatrix, torusMatrix, torusMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [mul_comm]

@[simp]
theorem star_torusMatrix (z : Circle) : star (torusMatrix z) = torusMatrix z⁻¹ := by
  have hz : star (z : ℂ) = ((z : ℂ))⁻¹ := by simpa using (Circle.coe_inv_eq_conj z).symm
  rw [Matrix.star_eq_conjTranspose, torusMatrix, torusMatrix, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  fin_cases i <;> simp [hz]

@[simp]
theorem trace_torusMatrix (z : Circle) :
    (torusMatrix z).trace = (z : ℂ) + ((z : ℂ))⁻¹ := by
  rw [Matrix.trace_fin_two, torusMatrix_apply_zero_zero, torusMatrix_apply_one_one]

@[simp]
theorem det_torusMatrix (z : Circle) : (torusMatrix z).det = 1 := by
  rw [torusMatrix, Matrix.det_diagonal]
  simp [Fin.prod_univ_two]

theorem torusMatrix_mem (z : Circle) :
    torusMatrix z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, det_torusMatrix z⟩
  rw [Matrix.mem_unitaryGroup_iff, star_torusMatrix, ← torusMatrix_mul, mul_inv_cancel,
    torusMatrix_one]

theorem continuous_torusMatrix : Continuous torusMatrix := by
  have hcoe : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hinv : Continuous fun z : Circle => ((z : ℂ))⁻¹ := hcoe.inv₀ fun z => z.coe_ne_zero
  refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
  fin_cases i
  · exact hcoe
  · exact hinv

noncomputable def torusHom : Circle →* SU2 where
  toFun z := ⟨torusMatrix z, torusMatrix_mem z⟩
  map_one' := Subtype.ext torusMatrix_one
  map_mul' z w := Subtype.ext (torusMatrix_mul z w)

@[simp]
theorem coe_torusHom (z : Circle) : (torusHom z : Matrix (Fin 2) (Fin 2) ℂ) = torusMatrix z := (rfl)

theorem continuous_torusHom : Continuous torusHom :=
  continuous_induced_rng.mpr continuous_torusMatrix

noncomputable def torus : Subgroup SU2 := torusHom.range

theorem torusHom_mem_torus (z : Circle) : torusHom z ∈ torus := ⟨z, rfl⟩

theorem mem_torus_iff_exists_torusHom {g : SU2} : g ∈ torus ↔ ∃ z : Circle, torusHom z = g :=
  torusHom.mem_range

@[simp]
theorem mem_torus_iff {g : SU2} :
    g ∈ torus ↔ Matrix.IsDiag (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [coe_torusHom, torusMatrix]
    exact Matrix.isDiag_diagonal _
  · intro hdiag
    have h01 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := hdiag (by decide)
    have h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hdiag (by decide)
    have hunit : (g : Matrix (Fin 2) (Fin 2) ℂ) * star (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
    have hmul : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
        = 1 := by
      have h := congrFun (congrFun hunit 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply,
        h01] using h
    have hnorm : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ = 1 := by
      have h := congrArg norm hmul
      rw [norm_mul, norm_star, norm_one] at h
      nlinarith [norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)]
    have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
      have h := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
      rw [Matrix.det_fin_two, h01] at h
      simpa using h
    have h11 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)⁻¹ :=
      eq_inv_of_mul_eq_one_right hdet
    obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) = (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      ⟨⟨_, mem_sphere_zero_iff_norm.mpr hnorm⟩, rfl⟩
    refine ⟨z, Subtype.ext ?_⟩
    rw [coe_torusHom, torusMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hz, h01, h10, h11]

theorem torusHom_injective : Function.Injective torusHom := fun z w h => by
  have h00 := congrArg (fun g : SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  exact Circle.ext (by simpa using h00)

noncomputable def torusContinuousMulEquiv : Circle ≃ₜ* torus where
  __ := MonoidHom.ofInjective torusHom_injective
  continuous_toFun := continuous_torusHom.subtype_mk _
  continuous_invFun :=
    (Continuous.homeoOfEquivCompactToT2
      (f := (MonoidHom.ofInjective torusHom_injective).toEquiv)
      (continuous_torusHom.subtype_mk _)).continuous_invFun

instance : CompactSpace torus := torusContinuousMulEquiv.toHomeomorph.compactSpace

@[simp]
theorem torusContinuousMulEquiv_apply (z : Circle) :
    (torusContinuousMulEquiv z : SU2) = torusHom z := (rfl)

@[simp]
theorem torusHom_torusContinuousMulEquiv_symm (g : torus) :
    torusHom (torusContinuousMulEquiv.symm g) = (g : SU2) :=
  (torusContinuousMulEquiv_apply _).symm.trans
    (congrArg Subtype.val (torusContinuousMulEquiv.apply_symm_apply g))

instance : IsMulCommutative torus :=
  .of_setLike_mul_comm <| by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]

def circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private theorem coe_circleI : (circleI : ℂ) = Complex.I := (rfl)

private theorem circleI_sq_ne_one : (circleI : ℂ) ^ 2 ≠ 1 := by
  rw [coe_circleI, Complex.I_sq]
  norm_num

theorem mem_torus_of_commute_torusHom {z : Circle} (hz : (z : ℂ) ^ 2 ≠ 1) {g : SU2}
    (h : torusHom z * g = g * torusHom z) : g ∈ torus := by
  have hsub : (z : ℂ) - ((z : ℂ))⁻¹ ≠ 0 := circle_sub_inv_ne_zero hz
  have hmat : torusMatrix z * (g : Matrix (Fin 2) (Fin 2) ℂ)
      = (g : Matrix (Fin 2) (Fin 2) ℂ) * torusMatrix z := by
    have hval := congrArg Subtype.val h
    simpa only [Submonoid.coe_mul, coe_torusHom] using hval
  have h01 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    have hentry := congrFun (congrFun hmat 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, torusMatrix_apply_zero_zero,
      torusMatrix_apply_zero_one, torusMatrix_apply_one_one, zero_mul, mul_zero, add_zero,
      zero_add] at hentry
    have hmul : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * ((z : ℂ) - ((z : ℂ))⁻¹) = 0 := by
      linear_combination hentry
    exact (mul_eq_zero.mp hmul).resolve_right hsub
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have hentry := congrFun (congrFun hmat 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, torusMatrix_apply_zero_zero,
      torusMatrix_apply_one_one, torusMatrix_apply_one_zero, zero_mul, mul_zero, add_zero,
      zero_add] at hentry
    have hmul : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * ((z : ℂ) - ((z : ℂ))⁻¹) = 0 := by
      linear_combination -hentry
    exact (mul_eq_zero.mp hmul).resolve_right hsub
  refine mem_torus_iff.mpr fun i j hij => ?_
  fin_cases i <;> fin_cases j <;> simp_all

theorem centralizer_torusHom {z : Circle} (hz : (z : ℂ) ^ 2 ≠ 1) :
    Subgroup.centralizer ({torusHom z} : Set SU2) = torus := by
  refine le_antisymm (fun g hg => ?_) (fun g hg => ?_)
  · exact mem_torus_of_commute_torusHom hz (Subgroup.mem_centralizer_iff.mp hg _ rfl)
  · obtain ⟨u, rfl⟩ := hg
    rw [Subgroup.mem_centralizer_iff]
    rintro h rfl
    rw [← map_mul, ← map_mul, mul_comm]

theorem exists_centralizer_torusHom_eq_torus :
    ∃ z : Circle, Subgroup.centralizer ({torusHom z} : Set SU2) = torus :=
  ⟨circleI, centralizer_torusHom circleI_sq_ne_one⟩

theorem eq_or_eq_inv_of_trace_torusMatrix_eq {z w : Circle}
    (h : (torusMatrix w).trace = (torusMatrix z).trace) : w = z ∨ w = z⁻¹ := by
  rw [trace_torusMatrix, trace_torusMatrix] at h
  have hfac : ((w : ℂ) - (z : ℂ)) * ((w : ℂ) - ((z : ℂ))⁻¹) = 0 := by
    have hw : (w : ℂ) * ((w : ℂ))⁻¹ = 1 := mul_inv_cancel₀ w.coe_ne_zero
    have hzz : (z : ℂ) * ((z : ℂ))⁻¹ = 1 := mul_inv_cancel₀ z.coe_ne_zero
    linear_combination (w : ℂ) * h - hw + hzz
  rcases mul_eq_zero.mp hfac with hc | hc
  · exact Or.inl (Circle.ext (sub_eq_zero.mp hc))
  · exact Or.inr (Circle.ext (by rw [Circle.coe_inv]; exact sub_eq_zero.mp hc))

theorem eq_or_eq_inv_of_conj_torusHom {z w : Circle} {g : SU2}
    (h : g * torusHom z * g⁻¹ = torusHom w) : w = z ∨ w = z⁻¹ :=
  eq_or_eq_inv_of_trace_torusMatrix_eq
    (by simpa only [coe_torusHom] using (trace_eq_of_isConj (isConj_iff.mpr ⟨g, h⟩)).symm)

noncomputable def torusExp (θ : ℝ) : SU2 := torusHom (Circle.exp θ)

theorem torusExp_def (θ : ℝ) : torusExp θ = torusHom (Circle.exp θ) := (rfl)

@[simp]
theorem coe_torusExp (θ : ℝ) :
    (torusExp θ : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))] := by
  rw [torusExp, coe_torusHom, torusMatrix]
  congr 1
  ext i
  fin_cases i <;> simp [← Complex.exp_neg]

theorem trace_torusExp (θ : ℝ) :
    Matrix.trace ((torusExp θ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 2 * (Real.cos θ : ℂ) := by

  simp [Complex.two_cos]

@[simp]
theorem torusExp_add (θ φ : ℝ) : torusExp (θ + φ) = torusExp θ * torusExp φ := by
  rw [torusExp, torusExp, torusExp, Circle.exp_add, map_mul]

@[simp]
theorem torusExp_zero : torusExp 0 = 1 := by rw [torusExp, Circle.exp_zero, map_one]

@[simp]
theorem torusExp_neg (θ : ℝ) : torusExp (-θ) = (torusExp θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← torusExp_add, neg_add_cancel, torusExp_zero])

theorem continuous_torusExp : Continuous torusExp :=
  (continuous_torusHom.comp Circle.exp.continuous).congr fun θ => by
    rw [Function.comp_apply, torusExp]

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.SU2.BorelMeasurability
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/SU2/Borel.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace DedekindZetaZeroFree.TauCeti

namespace SU2

noncomputable instance : MeasurableSpace SU2 := borel SU2

instance : BorelSpace SU2 := ⟨rfl⟩

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.Geometry.Circle.ArcAndChord
section








/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/Topology/Circle/Metric.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace DedekindZetaZeroFree.TauCeti

open Metric Set

open scoped Real

theorem exp_mul_I_sub_exp_mul_I (α β : ℝ) :
    Complex.exp (α * Complex.I) - Complex.exp (β * Complex.I) =
      2 * (Real.sin ((α - β) / 2) : ℂ) * Complex.I *
        Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * Complex.I) := by
  have hsin : Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-(((α - β) / 2 : ℝ) : ℂ) * Complex.I) =
      2 * Complex.sin (((α - β) / 2 : ℝ) : ℂ) * Complex.I := by
    have h2 := Complex.two_sin ((((α - β) / 2 : ℝ) : ℂ))
    linear_combination (-Complex.I) * h2 +
      (Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((α - β) / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
  have h1 : (α : ℂ) * Complex.I =
      ((α + β) / 2 : ℝ) * Complex.I + (((α - β) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : (β : ℂ) * Complex.I =
      ((α + β) / 2 : ℝ) * Complex.I + -(((α - β) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub, hsin, ← Complex.ofReal_sin]
  ring

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.Geometry.TranslatedLatticeGap
section







namespace DedekindZetaZeroFree

theorem thetaTranslateGap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (z : E) :
    ∃ η : ℝ, 0 < η ∧ ∀ ℓ : L, z + (ℓ : E) ≠ 0 → η ≤ ‖z + (ℓ : E)‖ := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hdisc : IsDiscrete ((L : Set E)) := DiscreteTopology.isDiscrete
  have hclosed : IsClosed ((L : Set E)) :=
    AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup)

  have hbdd : Bornology.IsBounded (Metric.closedBall (0 : E) (1 + ‖z‖)) :=
    Metric.isBounded_closedBall
  have hSfin : Set.Finite ({x : E | x ∈ (L : Set E) ∧ ‖z + x‖ ≤ 1}) := by
    refine (Metric.finite_isBounded_inter_isClosed hdisc hbdd hclosed).subset ?_
    intro x hx
    refine ⟨?_, hx.1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖x‖ ≤ ‖z + x‖ + ‖z‖ := by
      have := norm_sub_le (z + x) z
      simpa using this
    linarith [hx.2]
  have hfin : Set.Finite ({ℓ : L | ‖z + (ℓ : E)‖ ≤ 1} : Set L) :=
    (hSfin.preimage_embedding (Function.Embedding.subtype (· ∈ (L : Set E)))).subset
      (by intro ℓ hℓ; exact ⟨ℓ.2, hℓ⟩)
  rcases Set.eq_empty_or_nonempty
      ({ℓ : L | z + (ℓ : E) ≠ 0 ∧ ‖z + (ℓ : E)‖ ≤ 1} : Set L) with hempty | hne
  ·
    refine ⟨1, one_pos, fun ℓ hℓ => ?_⟩
    by_contra hcon
    have h2 : ‖z + (ℓ : E)‖ ≤ 1 := le_of_lt (not_le.mp hcon)
    have hmem : ℓ ∈ ({ℓ : L | z + (ℓ : E) ≠ 0 ∧ ‖z + (ℓ : E)‖ ≤ 1} : Set L) := ⟨hℓ, h2⟩
    rw [hempty] at hmem
    exact hmem
  · have hfin' : ({ℓ : L | z + (ℓ : E) ≠ 0 ∧ ‖z + (ℓ : E)‖ ≤ 1} : Set L).Finite :=
      hfin.subset (by intro ℓ hℓ; exact hℓ.2)
    obtain ⟨b, hb, hmin⟩ :=
      Set.exists_min_image _ (fun ℓ : L => ‖z + (ℓ : E)‖) hfin' hne
    refine ⟨min 1 ‖z + (b : E)‖, lt_min one_pos (norm_pos_iff.mpr hb.1), fun ℓ hℓ => ?_⟩
    by_cases h2 : ‖z + (ℓ : E)‖ ≤ 1
    · have hmem : ℓ ∈ ({ℓ : L | z + (ℓ : E) ≠ 0 ∧ ‖z + (ℓ : E)‖ ≤ 1} : Set L) :=
        ⟨hℓ, h2⟩
      exact (min_le_right _ _).trans (hmin ℓ hmem)
    · exact (min_le_left _ _).trans (le_of_lt (not_le.mp h2))

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Geometry.Hyperbolic.Laplacian.ChartGreenIdentities
section







noncomputable section

open scoped ContDiff
open MeasureTheory

namespace DedekindZetaZeroFree
namespace HyperbolicChart

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin 3)

abbrev Cotangent (d : ℕ) := Fin d → Fin 3 → ℂ

def coordinateVector (d : ℕ) (i : Fin d) (k : Fin 3) : Space d :=
  WithLp.toLp 2 (fun j => if j = (i, k) then 1 else 0)

def coordinateDerivative (d : ℕ) (i : Fin d) (k : Fin 3) (f : Space d → ℂ)
    (p : Space d) : ℂ := fderiv ℝ f p (coordinateVector d i k)

def metric (d : ℕ) (p v w : Space d) : ℝ :=
  ∑ i : Fin d, (v (i, 2) * w (i, 2) + Real.exp (-2 * p (i, 2)) *
    (v (i, 0) * w (i, 0) + v (i, 1) * w (i, 1)))

def density (d : ℕ) (p : Space d) : ℝ :=
  Real.exp (-2 * ∑ i : Fin d, p (i, 2))

def measure (d : ℕ) : MeasureTheory.Measure (Space d) :=
  MeasureTheory.volume.withDensity (fun p => ENNReal.ofReal (density d p))

def chartMeasure (d : ℕ) (c : ℝ) (m : ℕ) : MeasureTheory.Measure (Space d) :=
  ENNReal.ofReal (c / (m : ℝ)) • measure d

def differential (d : ℕ) (f : Space d → ℂ) (p : Space d) : Cotangent d :=
  fun i => ![coordinateDerivative d i 2 f p,
    (Real.exp (p (i, 2)) : ℂ) * coordinateDerivative d i 0 f p,
    (Real.exp (p (i, 2)) : ℂ) * coordinateDerivative d i 1 f p]

def codifferential (d : ℕ) (W : Space d → Cotangent d) (p : Space d) : ℂ :=
  ∑ i : Fin d, (-coordinateDerivative d i 2 (fun q => W q i 0) p + 2 * W p i 0 -
    (Real.exp (p (i, 2)) : ℂ) * coordinateDerivative d i 0 (fun q => W q i 1) p -
    (Real.exp (p (i, 2)) : ℂ) * coordinateDerivative d i 1 (fun q => W q i 2) p)

def laplacian (d : ℕ) (f : Space d → ℂ) (p : Space d) : ℂ :=
  ∑ i : Fin d, (-coordinateDerivative d i 2 (coordinateDerivative d i 2 f) p + 2 * coordinateDerivative d i 2 f p -
    (Real.exp (2 * p (i, 2)) : ℂ) *
      (coordinateDerivative d i 0 (coordinateDerivative d i 0 f) p + coordinateDerivative d i 1 (coordinateDerivative d i 1 f) p))

def pairing (d : ℕ) (U W : Cotangent d) : ℂ :=
  ∑ i : Fin d, ∑ k : Fin 3, star (U i k) * W i k

def IsTestFunction (d : ℕ) (Ω : Set (Space d)) (f : Space d → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω

def IsTestField (d : ℕ) (Ω : Set (Space d)) (W : Space d → Cotangent d) : Prop :=
  ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ Ω

private theorem smooth_coordinateDerivative (d : ℕ) (f : Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) (i : Fin d) (k : Fin 3) :
    ContDiff ℝ ∞ (coordinateDerivative d i k f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem coordinateDerivative_exp_mul (d : ℕ) (i : Fin d) (k : Fin 3)
    (hk : k ≠ 2) (f : Space d → ℂ) (hf : Differentiable ℝ f) (p : Space d) :
    coordinateDerivative d i k (fun q => (Real.exp (q (i, 2)) : ℂ) * f q) p =
      (Real.exp (p (i, 2)) : ℂ) * coordinateDerivative d i k f p := by
  have he : HasFDerivAt (fun q : Space d => (Real.exp (q (i, 2)) : ℂ))
      (Complex.ofRealCLM.comp (Real.exp (p (i, 2)) • EuclideanSpace.proj (i, 2))) p := by
    simpa only [Function.comp_def, PiLp.proj_apply, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasFDerivAt.comp p
        ((EuclideanSpace.proj (i, 2)).hasFDerivAt.exp))
  have hh := congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k))
    (he.mul (hf p).hasFDerivAt).fderiv
  simpa [coordinateDerivative, coordinateVector, hk, Ne.symm hk, Pi.mul_def] using hh

private theorem smooth_star (d : ℕ) (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f) :
 ContDiff ℝ ∞ (fun p => star (f p)) := by
 exact (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hf

private theorem deriv_mul (d : ℕ) (i : Fin d) (k : Fin 3) (f g : Space d → ℂ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (p : Space d) :
 coordinateDerivative d i k (fun q => f q * g q) p =
  f p * coordinateDerivative d i k g p + g p * coordinateDerivative d i k f p := by
 simpa [coordinateDerivative, Pi.mul_def] using congrArg
  (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k)) ((hf p).hasFDerivAt.mul (hg p).hasFDerivAt).fderiv

private theorem deriv_star (d : ℕ) (i : Fin d) (k : Fin 3) (f : Space d → ℂ) (p : Space d) :
 coordinateDerivative d i k (fun q => star (f q)) p = star (coordinateDerivative d i k f p) := by
 unfold coordinateDerivative
 rw [fderiv_star]
 rfl

private theorem compact_star (d : ℕ) (f : Space d → ℂ) (hf : HasCompactSupport f) :
 HasCompactSupport (fun p => star (f p)) :=
 hf.comp_left (g := star) (by simp)

private theorem smooth_density (d : ℕ) : ContDiff ℝ ∞ (density d) := by
 unfold density
 apply ContDiff.exp
 apply ContDiff.mul contDiff_const
 apply ContDiff.sum
 intro i hi
 convert (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin 3 => ℝ) (i, 2)).contDiff (n := ∞) using 1
 rfl

private theorem deriv_density (d : ℕ) (i : Fin d) (k : Fin 3) (p : Space d) :
 coordinateDerivative d i k (fun q => (density d q : ℂ)) p =
 (if k = 2 then -2 else 0) * (density d p : ℂ) := by
 have hs : HasFDerivAt (fun q : Space d => ∑ j : Fin d, q (j,2))
  (∑ j : Fin d, EuclideanSpace.proj (𝕜 := ℝ) (j,(2 : Fin 3))) p := by
  apply HasFDerivAt.fun_sum
  intro j hj
  convert (EuclideanSpace.proj (𝕜 := ℝ) (j,(2 : Fin 3))).hasFDerivAt (x := p) using 1
  rfl
 have hh := Complex.ofRealCLM.hasFDerivAt.comp p (hs.const_mul (-2)).exp
 have hhe := congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k)) hh.fderiv
 by_cases hk : k = 2
 · subst k
   simpa [coordinateDerivative, density, PiLp.proj_apply, Function.comp_def, coordinateVector,
    Finset.sum_apply, Pi.mul_def, Finset.sum_ite, mul_comm, mul_left_comm] using hhe
 · simpa [coordinateDerivative, density, PiLp.proj_apply, Function.comp_def, coordinateVector,
    Finset.sum_apply, Pi.mul_def, Finset.sum_ite, mul_comm, mul_left_comm, hk, Ne.symm hk] using hhe

private theorem smooth_exp (d : ℕ) (i : Fin d) :
    ContDiff ℝ ∞ (fun p : Space d => (Real.exp (p (i, 2)) : ℂ)) := by
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.exp
  convert (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff (n := ∞) using 1
  rfl

private theorem smooth_density_complex (d : ℕ) :
    ContDiff ℝ ∞ (fun p => (density d p : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (smooth_density d)

private theorem smooth_differential (d : ℕ) (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (differential d f) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro k
  fin_cases k
  · simpa [differential] using smooth_coordinateDerivative d f hf i 2
  · simpa [differential] using (smooth_exp d i).mul (smooth_coordinateDerivative d f hf i 0)
  · simpa [differential] using (smooth_exp d i).mul (smooth_coordinateDerivative d f hf i 1)

private theorem differential_zero_off (d : ℕ) (f : Space d → ℂ) (p : Space d)
    (hp : p ∉ tsupport f) : differential d f p = 0 := by
  funext i k
  fin_cases k <;> simp [differential, coordinateDerivative, fderiv_of_notMem_tsupport ℝ hp]

private theorem compact_differential (d : ℕ) (f : Space d → ℂ) (hf : HasCompactSupport f) :
    HasCompactSupport (differential d f) := by
  apply HasCompactSupport.of_support_subset_isCompact hf
  intro p hp
  by_contra hn
  exact hp (differential_zero_off d f p hn)

private theorem continuous_codifferential (d : ℕ) (W : Space d → Cotangent d)
    (hW : ContDiff ℝ ∞ W) : Continuous (codifferential d W) := by
  apply continuous_finsetSum
  intro i hi
  have h (k : Fin 3) : ContDiff ℝ ∞ (fun p => W p i k) :=
    contDiff_pi.mp (contDiff_pi.mp hW i) k
  exact ((((smooth_coordinateDerivative d _ (h 0) i 2).continuous.neg.add
    (continuous_const.mul (h 0).continuous)).sub
    ((smooth_exp d i).continuous.mul (smooth_coordinateDerivative d _ (h 1) i 0).continuous)).sub
    ((smooth_exp d i).continuous.mul (smooth_coordinateDerivative d _ (h 2) i 1).continuous))

private theorem continuous_pairing (d : ℕ) (U W : Space d → Cotangent d)
    (hU : Continuous U) (hW : Continuous W) : Continuous (fun p => pairing d (U p) (W p)) := by
  apply continuous_finsetSum
  intro i hi
  apply continuous_finsetSum
  intro k hk
  exact ((continuous_apply k).comp ((continuous_apply i).comp hU)).star.mul
    ((continuous_apply k).comp ((continuous_apply i).comp hW))

private theorem integrable_measure (d : ℕ) (F : Space d → ℂ)
    (hF : Continuous F) (hc : HasCompactSupport F) : Integrable F (measure d) := by
  unfold measure
  rw [integrable_withDensity_iff_integrable_smul'
    ((smooth_density d).continuous.measurable.ennreal_ofReal) (Filter.Eventually.of_forall (fun p => ENNReal.ofReal_lt_top))]
  have hi : Integrable (fun p => density d p • F p) volume :=
    ((smooth_density d).continuous.smul hF).integrable_of_hasCompactSupport
      (μ := volume) hc.smul_left
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ density d _ from le_of_lt (Real.exp_pos _))] using hi

private theorem integral_measure (d : ℕ) (F : Space d → ℂ) :
    (∫ p, F p ∂measure d) = ∫ p, (density d p : ℂ) * F p := by
  unfold measure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((smooth_density d).continuous.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun p => ENNReal.ofReal_lt_top))]
  congr 1
  funext p
  rw [ENNReal.toReal_ofReal (show 0 ≤ density d p from le_of_lt (Real.exp_pos _))]
  exact Complex.real_smul

private theorem weighted_parts (d : ℕ) (i : Fin d) (k : Fin 3)
 (f g w : Space d → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
 (hw : ContDiff ℝ ∞ w) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
 (∫ p, w p * star (coordinateDerivative d i k f p) * g p) =
 (∫ p, star (f p) * (-w p * coordinateDerivative d i k g p - coordinateDerivative d i k w p * g p)) := by
 have hd : ∀ h : Space d → ℂ, ContDiff ℝ ∞ h → Differentiable ℝ h := fun h hh => hh.differentiable (by simp)
 have h1 := ((hw.mul ((smooth_star d f hf))).mul (smooth_coordinateDerivative d g hg i k)).continuous.integrable_of_hasCompactSupport (μ := volume)
  ((compact_star d f hfc).mul_left.mul_right)
 have h2 := (((smooth_coordinateDerivative d (fun p => w p * star (f p)) (hw.mul (smooth_star d f hf)) i k)).mul hg).continuous.integrable_of_hasCompactSupport (μ := volume)
  (hgc.mul_left)
 have h3 := ((hw.mul (smooth_star d f hf)).mul hg).continuous.integrable_of_hasCompactSupport (μ := volume) (hgc.mul_left)
 have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  (μ := volume) (v := coordinateVector d i k) h2 h1 h3
  (fun p hp => hd _ (hw.mul (smooth_star d f hf)) p) (fun p hp => hd _ hg p)
 have eq : (fun p => coordinateDerivative d i k (fun q => w q * star (f q)) p * g p) =
  (fun p => w p * star (coordinateDerivative d i k f p) * g p +
   star (f p) * coordinateDerivative d i k w p * g p) := by
  funext p
  rw [deriv_mul d i k w (fun q => star (f q)) (hd _ hw) (hd _ (smooth_star d f hf)), deriv_star]
  ring
 have ha := ((hw.mul (smooth_star d (coordinateDerivative d i k f) (smooth_coordinateDerivative d f hf i k))).mul hg).continuous.integrable_of_hasCompactSupport (μ := volume) (hgc.mul_left)
 have hb := (((smooth_star d f hf).mul (smooth_coordinateDerivative d w hw i k)).mul hg).continuous.integrable_of_hasCompactSupport (μ := volume) (hgc.mul_left)
 change (∫ p, w p * star (f p) * coordinateDerivative d i k g p) =
  -(∫ p, coordinateDerivative d i k (fun q => w q * star (f q)) p * g p) at ibp
 rw [eq, integral_add ha hb] at ibp
 have hr : (fun p => star (f p) * (-w p * coordinateDerivative d i k g p - coordinateDerivative d i k w p * g p)) =
   (fun p => -(w p * star (f p) * coordinateDerivative d i k g p) - star (f p) * coordinateDerivative d i k w p * g p) := by
  funext p; ring
 rw [hr]
 rw [integral_sub (show Integrable (fun p => -(w p * star (f p) * coordinateDerivative d i k g p)) volume from h1.neg) hb, integral_neg]
 linear_combination ibp

private theorem component_parts (d : ℕ) (i : Fin d) (k : Fin 3)
    (f g : Space d → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (∫ p, (if k = 2 then (1 : ℂ) else (Real.exp (p (i, 2)) : ℂ)) *
        star (coordinateDerivative d i k f p) * g p ∂measure d) =
      ∫ p, star (f p) *
        (-(if k = 2 then (1 : ℂ) else (Real.exp (p (i, 2)) : ℂ)) *
          coordinateDerivative d i k g p + (if k = 2 then 2 else 0) * g p) ∂measure d := by
  rw [integral_measure, integral_measure]
  by_cases hk : k = 2
  · subst k
    have ibp := weighted_parts d i 2 f g (fun p => (density d p : ℂ)) hf hg
      (smooth_density_complex d) hfc hgc
    simp only [ite_true, one_mul]
    calc
      _ = ∫ p, (density d p : ℂ) * star (coordinateDerivative d i 2 f p) * g p := by
        congr 1; funext p; ring
      _ = _ := ibp
      _ = _ := by
        congr 1; funext p
        rw [deriv_density]
        simp only [ite_true]
        ring
  · have hw := (smooth_exp d i).mul (smooth_density_complex d)
    have hder (p : Space d) :
        coordinateDerivative d i k (fun q => (Real.exp (q (i,2)) : ℂ) * (density d q : ℂ)) p = 0 := by
      rw [coordinateDerivative_exp_mul d i k hk _ ((smooth_density_complex d).differentiable (by simp)),
        deriv_density]
      simp [hk]
    have ibp := weighted_parts d i k f g
      (fun p => (Real.exp (p (i,2)) : ℂ) * (density d p : ℂ)) hf hg hw hfc hgc
    simp only [hder, zero_mul, sub_zero] at ibp
    simp only [hk, ite_false, zero_mul, add_zero]
    calc
      _ = ∫ p, ((Real.exp (p (i,2)) : ℂ) * (density d p : ℂ)) *
          star (coordinateDerivative d i k f p) * g p := by
        congr 1; funext p; ring
      _ = _ := ibp
      _ = _ := by congr 1; funext p; ring

private theorem compact_pairing_right (d : ℕ) (U W : Space d → Cotangent d)
    (hW : HasCompactSupport W) : HasCompactSupport (fun p => pairing d (U p) (W p)) := by
  apply hW.mono
  intro p hp hn
  apply hp
  simp [pairing, hn]

 theorem first_order_green (d : ℕ) (f : Space d → ℂ) (W : Space d → Cotangent d)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) :
    Integrable (fun p => pairing d (differential d f p) (W p)) (measure d) ∧
    Integrable (fun p => star (f p) * codifferential d W p) (measure d) ∧
    (∫ p, pairing d (differential d f p) (W p) ∂measure d) =
      ∫ p, star (f p) * codifferential d W p ∂measure d := by
  have hs (i : Fin d) (k : Fin 3) : ContDiff ℝ ∞ (fun p => W p i k) :=
    contDiff_pi.mp (contDiff_pi.mp hW i) k
  have hcs (i : Fin d) (k : Fin 3) : HasCompactSupport (fun p => W p i k) :=
    hWc.comp_left (g := fun a : Cotangent d => a i k) (by simp)
  have hleft := integrable_measure d _
    (continuous_pairing d _ W (smooth_differential d f hf).continuous hW.continuous)
    (compact_pairing_right d _ W hWc)
  have hright := integrable_measure d _
    ((smooth_star d f hf).continuous.mul (continuous_codifferential d W hW))
    (compact_star d f hfc).mul_right
  refine ⟨hleft, hright, ?_⟩
  let A (i : Fin d) (k : Fin 3) (p : Space d) :=
    star (differential d f p i k) * W p i k
  let B (i : Fin d) (p : Space d) := star (f p) *
    (-coordinateDerivative d i 2 (fun q => W q i 0) p + 2 * W p i 0 -
      (Real.exp (p (i,2)) : ℂ) * coordinateDerivative d i 0 (fun q => W q i 1) p -
      (Real.exp (p (i,2)) : ℂ) * coordinateDerivative d i 1 (fun q => W q i 2) p)
  have hA (i : Fin d) (k : Fin 3) : Integrable (A i k) (measure d) := by
    apply integrable_measure d
    · exact ((smooth_star d _ (contDiff_pi.mp (contDiff_pi.mp (smooth_differential d f hf) i) k)).continuous.mul (hs i k).continuous)
    · exact (hcs i k).mul_left
  have hB (i : Fin d) : Integrable (B i) (measure d) := by
    apply integrable_measure d
    · exact (smooth_star d f hf).continuous.mul
        (((((smooth_coordinateDerivative d _ (hs i 0) i 2).continuous.neg.add
          (continuous_const.mul (hs i 0).continuous)).sub
          ((smooth_exp d i).continuous.mul (smooth_coordinateDerivative d _ (hs i 1) i 0).continuous)).sub
          ((smooth_exp d i).continuous.mul (smooth_coordinateDerivative d _ (hs i 2) i 1).continuous)))
    · exact (compact_star d f hfc).mul_right
  have hAB (i : Fin d) : (∫ p, ∑ k : Fin 3, A i k p ∂measure d) =
      ∫ p, B i p ∂measure d := by
    rw [integral_finsetSum _ (fun k hk => hA i k)]
    simp only [Fin.sum_univ_three]
    have ht := component_parts d i 2 f (fun p => W p i 0) hf (hs i 0) hfc (hcs i 0)
    have hx := component_parts d i 0 f (fun p => W p i 1) hf (hs i 1) hfc (hcs i 1)
    have hy := component_parts d i 1 f (fun p => W p i 2) hf (hs i 2) hfc (hcs i 2)
    simp only [ite_true, one_mul] at ht
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      ite_false, zero_mul, add_zero] at hx hy
    have hAe : ∀ k : Fin 3, A i k = fun p =>
      (if k = 0 then star (coordinateDerivative d i 2 f p) * W p i 0
       else if k = 1 then (Real.exp (p (i,2)) : ℂ) * star (coordinateDerivative d i 0 f p) * W p i 1
       else (Real.exp (p (i,2)) : ℂ) * star (coordinateDerivative d i 1 f p) * W p i 2) := by
      intro k; funext p
      have he : star (Real.exp (p (i,2)) : ℂ) = (Real.exp (p (i,2)) : ℂ) := by
        apply Complex.ext <;> simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero]
      fin_cases k
      · change A i 0 p = _
        simp [A, differential]
      · change A i 1 p = _
        change star ((Real.exp (p (i,2)) : ℂ) * coordinateDerivative d i 0 f p) * W p i 1 =
          (Real.exp (p (i,2)) : ℂ) * star (coordinateDerivative d i 0 f p) * W p i 1
        rw [star_mul, he]
        ring
      · change A i 2 p = _
        change star ((Real.exp (p (i,2)) : ℂ) * coordinateDerivative d i 1 f p) * W p i 2 =
          (Real.exp (p (i,2)) : ℂ) * star (coordinateDerivative d i 1 f p) * W p i 2
        rw [star_mul, he]
        ring
    rw [hAe 0, hAe 1, hAe 2]
    simp only [ite_true, ite_false, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
    rw [ht, hx, hy]
    have hrt : Integrable (fun p => star (f p) * (-1 * coordinateDerivative d i 2 (fun q => W q i 0) p + 2 * W p i 0)) (measure d) := by
      apply integrable_measure d _ _ (compact_star d f hfc).mul_right
      exact (smooth_star d f hf).continuous.mul
        ((continuous_const.mul (smooth_coordinateDerivative d _ (hs i 0) i 2).continuous).add
          (continuous_const.mul (hs i 0).continuous))
    have hrx : Integrable (fun p => star (f p) * (-(Real.exp (p (i,2)) : ℂ) * coordinateDerivative d i 0 (fun q => W q i 1) p)) (measure d) := by
      apply integrable_measure d _ _ (compact_star d f hfc).mul_right
      exact (smooth_star d f hf).continuous.mul ((smooth_exp d i).continuous.neg.mul (smooth_coordinateDerivative d _ (hs i 1) i 0).continuous)
    have hry : Integrable (fun p => star (f p) * (-(Real.exp (p (i,2)) : ℂ) * coordinateDerivative d i 1 (fun q => W q i 2) p)) (measure d) := by
      apply integrable_measure d _ _ (compact_star d f hfc).mul_right
      exact (smooth_star d f hf).continuous.mul ((smooth_exp d i).continuous.neg.mul (smooth_coordinateDerivative d _ (hs i 2) i 1).continuous)
    rw [← integral_add hrt hrx]
    have htxy : Integrable (fun p =>
        star (f p) * (-1 * coordinateDerivative d i 2 (fun q => W q i 0) p + 2 * W p i 0) +
        star (f p) * (-(Real.exp (p (i,2)) : ℂ) * coordinateDerivative d i 0 (fun q => W q i 1) p)) (measure d) := hrt.add hrx
    rw [← integral_add htxy hry]
    congr 1; funext p; dsimp [B]; ring
  change (∫ p, ∑ i : Fin d, ∑ k : Fin 3, A i k p ∂measure d) = _
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun k hk => hA i k))]
  have hBe : (fun p => star (f p) * codifferential d W p) = fun p => ∑ i : Fin d, B i p := by
    funext p; simp only [codifferential, Finset.mul_sum]; rfl
  rw [hBe, integral_finsetSum _ (fun i hi => hB i)]
  exact Finset.sum_congr rfl (fun i hi => hAB i)

theorem codifferential_differential (d : ℕ) (hd : 1 ≤ d)
    (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f) :
    codifferential d (differential d f) = laplacian d f := by
  funext p
  unfold codifferential laplacian
  apply Finset.sum_congr rfl
  intro i hi
  simp only [differential, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_def,
    Fin.succ_zero_eq_one]
  rw [coordinateDerivative_exp_mul d i 0 (by decide)
      (coordinateDerivative d i 0 f) ((smooth_coordinateDerivative d f hf i 0).differentiable (by simp)),
    coordinateDerivative_exp_mul d i 1 (by decide)
      (coordinateDerivative d i 1 f) ((smooth_coordinateDerivative d f hf i 1).differentiable (by simp))]
  rw [show (Real.exp (2 * p (i, 2)) : ℂ) =
      (Real.exp (p (i, 2)) : ℂ) * (Real.exp (p (i, 2)) : ℂ) by
    rw [two_mul, Real.exp_add, Complex.ofReal_mul]]
  ring

end HyperbolicChart

open MeasureTheory HyperbolicChart

theorem kp_cont_hyperbolic_chart_green (d : ℕ) (hd : 1 ≤ d)
    (Ω : Set (HyperbolicChart.Space d)) (hΩ : IsOpen Ω)
    (f g : HyperbolicChart.Space d → ℂ)
    (W : HyperbolicChart.Space d → HyperbolicChart.Cotangent d)
    (hf : HyperbolicChart.IsTestFunction d Ω f)
    (hg : HyperbolicChart.IsTestFunction d Ω g)
    (hW : HyperbolicChart.IsTestField d Ω W)
    (c : ℝ) (hc : 0 < c) (m : ℕ) (hm : 1 ≤ m) :
    let μ := HyperbolicChart.chartMeasure d c m
    IntegrableOn (fun p => pairing d (differential d f p) (W p)) Ω μ ∧
    IntegrableOn (fun p => star (f p) * codifferential d W p) Ω μ ∧
    IntegrableOn (fun p => star (f p) * laplacian d g p) Ω μ ∧
    IntegrableOn (fun p => pairing d (differential d f p) (differential d g p)) Ω μ ∧
    (∫ p in Ω, pairing d (differential d f p) (W p) ∂μ) =
      (∫ p in Ω, star (f p) * codifferential d W p ∂μ) ∧
    (∫ p in Ω, star (f p) * laplacian d g p ∂μ) =
      (∫ p in Ω, pairing d (differential d f p) (differential d g p) ∂μ) := by
  dsimp only
  obtain ⟨hf, hfc, hfs⟩ := hf
  obtain ⟨hg, hgc, hgs⟩ := hg
  obtain ⟨hW, hWc, hWs⟩ := hW
  have hfg := HyperbolicChart.first_order_green d f (differential d g) hf hfc
    (HyperbolicChart.smooth_differential d g hg) (HyperbolicChart.compact_differential d g hgc)
  have hfW := HyperbolicChart.first_order_green d f W hf hfc hW hWc
  rw [codifferential_differential d hd g hg] at hfg
  have int (F : Space d → ℂ) (hF : Integrable F (measure d)) :
      IntegrableOn F Ω (chartMeasure d c m) :=
    (hF.smul_measure ENNReal.ofReal_ne_top).integrableOn
  have eq (F : Space d → ℂ) (hF : ∀ p ∉ Ω, F p = 0) :
      (∫ p in Ω, F p ∂chartMeasure d c m) =
        (ENNReal.ofReal (c / (m : ℝ))).toReal • ∫ p, F p ∂measure d := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF]
    exact integral_smul_measure _ _
  have fzero (p : Space d) (hp : p ∉ Ω) : f p = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun hs => hp (hfs hs)
  have dzero (p : Space d) (hp : p ∉ Ω) : differential d f p = 0 :=
    HyperbolicChart.differential_zero_off d f p (fun hs => hp (hfs hs))
  have pzero (U : Space d → Cotangent d) (p : Space d) (hp : p ∉ Ω) :
      pairing d (differential d f p) (U p) = 0 := by
    simp [dzero p hp, pairing]
  have szero (F : Space d → ℂ) (p : Space d) (hp : p ∉ Ω) : star (f p) * F p = 0 := by
    rw [fzero p hp, star_zero, zero_mul]
  refine ⟨int _ hfW.1, int _ hfW.2.1, int _ hfg.2.1, int _ hfg.1, ?_, ?_⟩
  · rw [eq _ (pzero W), eq _ (szero (codifferential d W)), hfW.2.2]
  · rw [eq _ (szero (laplacian d g)), eq _ (pzero (differential d g)), hfg.2.2]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSector.TestEnergy
section








noncomputable section
namespace DedekindZetaZeroFree
namespace KPTestOperator
variable {S T H V : Type*}
  [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

abbrev testDomain (ι : S →ₗ[ℂ] H) : Submodule ℂ H := ι.range

def representative (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι) :
    testDomain ι ≃ₗ[ℂ] S := (LinearEquiv.ofInjective ι hι).symm

def descend (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (A : S →ₗ[ℂ] T) : H →ₗ.[ℂ] V :=
  ⟨testDomain ι, j.comp (A.comp (representative ι hι).toLinearMap)⟩

@[simp] theorem descend_domain (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (A : S →ₗ[ℂ] T) :
    (descend ι hι j A).domain = testDomain ι := rfl

@[simp] theorem representative_image (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (f : S) : representative ι hι ⟨ι f, LinearMap.mem_range_self ι f⟩ = f := by
  exact (LinearEquiv.ofInjective ι hι).symm_apply_apply f

@[simp] theorem image_representative (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (f : testDomain ι) : ι (representative ι hι f) = f :=
  LinearEquiv.ofInjective_symm_apply ι f

@[simp] theorem descend_image (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (A : S →ₗ[ℂ] T) (f : S) :
    descend ι hι j A ⟨ι f, LinearMap.mem_range_self ι f⟩ = j (A f) := by
  change j (A (representative ι hι ⟨ι f, _⟩)) = _
  rw [representative_image]

theorem descend_mem (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (A : S →ₗ[ℂ] T) (f : testDomain ι) :
    descend ι hι j A f ∈ testDomain j :=
  LinearMap.mem_range_self j _

def laplacian (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (A : S →ₗ[ℂ] T) (B : T →ₗ[ℂ] S) : testDomain ι →ₗ[ℂ] H :=
  ι.comp (B.comp (A.comp (representative ι hι).toLinearMap))

theorem laplacian_eq_divergence_differential
    (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (hj : Function.Injective j)
    (A : S →ₗ[ℂ] T) (B : T →ₗ[ℂ] S) (f : testDomain ι) :
    laplacian ι hι A B f =
      descend j hj ι B ⟨descend ι hι j A f, descend_mem ι hι j A f⟩ := by
  change ι (B (A (representative ι hι f))) =
    ι (B (representative j hj ⟨j (A (representative ι hι f)), _⟩))
  rw [representative_image]

theorem descend_formalAdjoint
    (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (hj : Function.Injective j)
    (A : S →ₗ[ℂ] T) (B : T →ₗ[ℂ] S)
    (hgreen : ∀ f : S, ∀ w : T,
      inner ℂ (j (A f)) (j w) = inner ℂ (ι f) (ι (B w))) :
    (descend ι hι j A).IsFormalAdjoint (descend j hj ι B) := by
  intro f w
  change inner ℂ (j (A (representative ι hι f))) (w : V) =
    inner ℂ (f : H) (ι (B (representative j hj w)))
  rw [← image_representative j hj w, ← image_representative ι hι f]
  exact hgreen _ _

end KPTestOperator

namespace KPTestL2
open MeasureTheory
variable {S X W : Type*} [AddCommGroup S] [Module ℂ S]
  [MeasurableSpace X] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def embedding (μ : Measure X) (e : S →ₗ[ℂ] (X → W))
    (he : ∀ f : S, MemLp (e f) 2 μ) : S →ₗ[ℂ] Lp W 2 μ where
  toFun f := (he f).toLp (e f)
  map_add' f g := by
    simpa only [map_add] using (MemLp.toLp_add (he f) (he g))
  map_smul' c f := by
    simpa only [map_smul, RingHom.id_apply] using (MemLp.toLp_const_smul c (he f))

theorem integrable_pairing (μ : Measure X) (f g : X → W)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℂ (f x) (g x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

end KPTestL2
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.UnboundedOperators.DenseTestsAndGreenIdentity
section






noncomputable section
namespace DedekindZetaZeroFree
namespace KPTestGreenTransfer

variable {S T H V : Type*}
  [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem laplacian_pairing
    (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (hj : Function.Injective j)
    (A : S →ₗ[ℂ] T) (B : T →ₗ[ℂ] S)
    (hgreen : ∀ f : S, ∀ w : T,
      inner ℂ (j (A f)) (j w) = inner ℂ (ι f) (ι (B w)))
    (f g : KPTestOperator.testDomain ι) :
    inner ℂ (KPTestOperator.descend ι hι j A f)
        (KPTestOperator.descend ι hι j A g) =
      inner ℂ (f : H) (KPTestOperator.laplacian ι hι A B g) := by
  rw [KPTestOperator.laplacian_eq_divergence_differential ι hι j hj A B g]
  exact KPTestOperator.descend_formalAdjoint ι hι j hj A B hgreen f
    ⟨KPTestOperator.descend ι hι j A g, KPTestOperator.descend_mem ι hι j A g⟩

theorem descend_dense_green
    (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (hj : Function.Injective j)
    (A : S →ₗ[ℂ] T) (B : T →ₗ[ℂ] S)
    (hscalar : DenseRange ι) (hcotangent : DenseRange j)
    (hgreen : ∀ f : S, ∀ w : T,
      inner ℂ (j (A f)) (j w) = inner ℂ (ι f) (ι (B w))) :
    Dense (KPTestOperator.testDomain ι : Set H) ∧
      Dense (KPTestOperator.testDomain j : Set V) ∧
      (KPTestOperator.descend ι hι j A).IsFormalAdjoint
        (KPTestOperator.descend j hj ι B) ∧
      (∀ (f : KPTestOperator.testDomain ι) (w : KPTestOperator.testDomain j),
        inner ℂ (KPTestOperator.descend ι hι j A f) (w : V) =
          inner ℂ (f : H) (KPTestOperator.descend j hj ι B w)) ∧
      (∀ f g : KPTestOperator.testDomain ι,
        inner ℂ (KPTestOperator.descend ι hι j A f)
            (KPTestOperator.descend ι hι j A g) =
          inner ℂ (f : H) (KPTestOperator.laplacian ι hι A B g)) := by
  have hs : Dense (KPTestOperator.testDomain ι : Set H) := by
    simpa only [KPTestOperator.testDomain, LinearMap.coe_range, DenseRange] using hscalar
  have ht : Dense (KPTestOperator.testDomain j : Set V) := by
    simpa only [KPTestOperator.testDomain, LinearMap.coe_range, DenseRange] using hcotangent
  have hf := KPTestOperator.descend_formalAdjoint ι hι j hj A B hgreen
  exact ⟨hs, ht, hf, hf, laplacian_pairing ι hι j hj A B hgreen⟩

end KPTestGreenTransfer
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EquivariantSections.L2.MeasurableFixedFibers
section






noncomputable section

namespace DedekindZetaZeroFree
namespace KPMeasurableLocalL2

open MeasureTheory Filter
open scoped Topology

variable {X E Γ : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [Group Γ] [Fintype Γ]

structure Data (X E Γ : Type*) [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] [Group Γ] [Fintype Γ] where
  measure : Measure X
  action : Γ → X ≃ᵐ X
  action_one : ∀ x, action 1 x = x
  action_mul : ∀ γ δ x, action (γ * δ) x = action γ (action δ x)
  invariant_measure : ∀ γ, MeasurePreserving (action γ) measure measure
  tensor : Γ → X → E ≃ₗᵢ[ℂ] E
  measurable_tensor : ∀ γ, Measurable (fun p : X × E => tensor γ p.1 p.2)
  tensor_one : ∀ x, tensor 1 x = LinearIsometryEquiv.refl ℂ E
  tensor_mul : ∀ γ δ x v,
    tensor (γ * δ) x v = tensor γ (action δ x) (tensor δ x v)

variable (D : Data X E Γ)

structure Piece where
  set : Set X
  measurableSet : MeasurableSet set
  invariant : ∀ γ x, D.action γ x ∈ set ↔ x ∈ set

def SupportedCovariant (S : Piece D) (f : Lp E 2 D.measure) : Prop :=
  (∀ γ : Γ, ∀ᵐ x ∂D.measure, f (D.action γ x) = D.tensor γ x (f x)) ∧
    (∀ᵐ x ∂D.measure, x ∉ S.set → f x = 0)

def Q (S : Piece D) : Submodule ℂ (Lp E 2 D.measure) where
  carrier := {f | SupportedCovariant D S f}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · intro γ
      filter_upwards [(D.invariant_measure γ).quasiMeasurePreserving.ae
        (Lp.coeFn_zero E 2 D.measure), Lp.coeFn_zero E 2 D.measure] with x h1 h2
      rw [h1, h2, Pi.zero_apply, Pi.zero_apply, map_zero]
    · filter_upwards [Lp.coeFn_zero E 2 D.measure] with x hx _
      exact hx
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, ?_⟩
    · intro γ
      filter_upwards [(D.invariant_measure γ).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_add f g), Lp.coeFn_add f g, hf.1 γ, hg.1 γ] with x h1 h2 h3 h4
      simp only [Function.comp_apply] at h1
      simp only [h1, h2, Pi.add_apply, map_add, h3, h4]
    · filter_upwards [Lp.coeFn_add f g, hf.2, hg.2] with x h1 h2 h3 hx
      rw [h1, Pi.add_apply, h2 hx, h3 hx, add_zero]
  smul_mem' := by
    intro c f hf
    refine ⟨?_, ?_⟩
    · intro γ
      filter_upwards [(D.invariant_measure γ).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_smul c f), Lp.coeFn_smul c f, hf.1 γ] with x h1 h2 h3
      simp only [Function.comp_apply, Pi.smul_apply] at h1 h2
      rw [h1, h2, map_smul, h3]
    · filter_upwards [Lp.coeFn_smul c f, hf.2] with x h1 h2 hx
      rw [h1, Pi.smul_apply, h2 hx, smul_zero]

@[simp] theorem mem_Q_iff (S : Piece D) (f : Lp E 2 D.measure) :
    f ∈ Q D S ↔ SupportedCovariant D S f := Iff.rfl

theorem Q_isClosed (S : Piece D) : IsClosed (Q D S : Set (Lp E 2 D.measure)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  have hu' : ∀ n, SupportedCovariant D S (u n) := fun n => (mem_Q_iff D S (u n)).mp (hu n)
  refine (mem_Q_iff D S f).mpr ⟨?_, ?_⟩
  · intro γ
    obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hcov : ∀ᵐ x ∂D.measure, ∀ k, u (ns k) (D.action γ x) = D.tensor γ x (u (ns k) x) :=
      ae_all_iff.mpr fun k => (hu' (ns k)).1 γ
    have hconv2 : ∀ᵐ x ∂D.measure,
        Tendsto (fun k => u (ns k) (D.action γ x)) atTop (𝓝 (f (D.action γ x))) :=
      (D.invariant_measure γ).quasiMeasurePreserving.ae hns
    filter_upwards [hns, hcov, hconv2] with x hx hcovx hx2
    have h3 : Tendsto (fun k => D.tensor γ x (u (ns k) x)) atTop
        (𝓝 (D.tensor γ x (f x))) :=
      ((D.tensor γ x).continuous.tendsto (f x)).comp hx
    have h4 : Tendsto (fun k => D.tensor γ x (u (ns k) x)) atTop (𝓝 (f (D.action γ x))) := by
      rw [show (fun k => D.tensor γ x (u (ns k) x)) =
        (fun k => u (ns k) (D.action γ x)) from funext fun k => (hcovx k).symm]
      exact hx2
    exact tendsto_nhds_unique h4 h3
  · obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hsup : ∀ᵐ x ∂D.measure, ∀ k, x ∉ S.set → u (ns k) x = 0 :=
      ae_all_iff.mpr fun k => (hu' (ns k)).2
    filter_upwards [hns, hsup] with x hx hsupx
    intro hxs
    have h0 : Tendsto (fun k => u (ns k) x) atTop (𝓝 (0 : E)) := by
      rw [show (fun k => u (ns k) x) = fun _ => (0 : E) from funext fun k => hsupx k hxs]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hx h0

instance Q_innerProductSpace (S : Piece D) : InnerProductSpace ℂ (Q D S) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(Q D S))

instance Q_completeSpace (S : Piece D) : CompleteSpace (Q D S) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  exact (Q_isClosed D S).completeSpace_coe

theorem Q_inner_eq_integral (S : Piece D) (f g : Q D S) :
    inner ℂ f g = ∫ x, inner ℂ ((f : Lp E 2 D.measure) x)
      ((g : Lp E 2 D.measure) x) ∂D.measure := by
  rw [Submodule.coe_inner, L2.inner_def]

theorem Q_integrable_inner (S : Piece D) (f g : Q D S) :
    Integrable (fun x => inner ℂ ((f : Lp E 2 D.measure) x)
      ((g : Lp E 2 D.measure) x)) D.measure :=
  L2.integrable_inner (f : Lp E 2 D.measure) (g : Lp E 2 D.measure)

def fixedFiber (x : X) : Submodule ℂ E where
  carrier := {v | ∀ γ : Γ, D.action γ x = x → D.tensor γ x v = v}
  zero_mem' := by intro γ _; simp
  add_mem' := by
    intro a b ha hb γ hγ
    rw [map_add, ha γ hγ, hb γ hγ]
  smul_mem' := by
    intro c a ha γ hγ
    rw [map_smul, ha γ hγ]

@[simp] theorem mem_fixedFiber_iff (x : X) (v : E) :
    v ∈ fixedFiber D x ↔
      ∀ γ : Γ, D.action γ x = x → D.tensor γ x v = v := Iff.rfl

def supportedAverage (S : Piece D) (h : X → E) : X → E :=
  S.set.indicator (fun x => (Fintype.card Γ : ℂ)⁻¹ •
    ∑ γ : Γ, (D.tensor γ x).symm (h (D.action γ x)))

 def avgField (h : X → E) : X → E :=
  fun y => (Fintype.card Γ : ℂ)⁻¹ •
    ∑ γ : Γ, (D.tensor γ y).symm (h (D.action γ y))

private lemma supportedAverage_eq (S : Piece D) (h : X → E) :
    supportedAverage D S h = S.set.indicator (avgField D h) := rfl

private lemma tensor_mul_symm (δ γ : Γ) (x : X) (w : E) :
    (D.tensor δ (D.action γ x)).symm w =
      D.tensor γ x ((D.tensor (δ * γ) x).symm w) := by
  have h := D.tensor_mul δ γ x ((D.tensor (δ * γ) x).symm w)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact h

private lemma avgField_covariant (h : X → E) (γ : Γ) (x : X) :
    avgField D h (D.action γ x) = D.tensor γ x (avgField D h x) := by
  rw [show avgField D h = (fun y => (Fintype.card Γ : ℂ)⁻¹ •
      ∑ δ : Γ, (D.tensor δ y).symm (h (D.action δ y))) from rfl]
  dsimp only
  rw [map_smul, map_sum]
  congr 1
  rw [show ∑ δ : Γ, (D.tensor δ (D.action γ x)).symm (h (D.action δ (D.action γ x)))
      = ∑ δ : Γ, D.tensor γ x ((D.tensor (δ * γ) x).symm (h (D.action (δ * γ) x))) from
    Finset.sum_congr rfl fun δ _ => by
      rw [tensor_mul_symm D δ γ x]
      congr 1
      rw [← D.action_mul]]
  exact Equiv.sum_comp (Equiv.mulRight γ)
    (fun δ => D.tensor γ x ((D.tensor δ x).symm (h (D.action δ x))))

private lemma symm_apply_eq_sum (T : E ≃ₗᵢ[ℂ] E) (w : E) :
    T.symm w = ∑ i, inner ℂ (T ((stdOrthonormalBasis ℂ E) i)) w •
      (stdOrthonormalBasis ℂ E) i := by
  conv_lhs => rw [← (stdOrthonormalBasis ℂ E).sum_repr' (T.symm w)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LinearIsometryEquiv.inner_map_map T ((stdOrthonormalBasis ℂ E) i) (T.symm w),
    LinearIsometryEquiv.apply_symm_apply]

theorem supportedAverage_measurable (S : Piece D) (h : X → E)
    (hh : Measurable h) : Measurable (supportedAverage D S h) := by
  haveI : SecondCountableTopology E := by
    let d := Module.finrank ℂ E
    let e₁ : E ≃L[ℂ] Fin d → ℂ :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun (R := ℂ)).symm
    exact e₁.toHomeomorph.secondCountableTopology
  haveI : MeasurableAdd₂ E := inferInstance
  rw [supportedAverage_eq]
  refine Measurable.indicator ?_ S.measurableSet
  change Measurable (fun y => (Fintype.card Γ : ℂ)⁻¹ •
    ∑ δ : Γ, (D.tensor δ y).symm (h (D.action δ y)))
  refine Measurable.const_smul ?_ _
  refine Finset.measurable_sum _ fun δ _ => ?_
  have hsymm : Measurable (fun x => (D.tensor δ x).symm (h (D.action δ x))) := by
    have hfun : (fun x => (D.tensor δ x).symm (h (D.action δ x)))
        = fun x => ∑ i, inner ℂ (D.tensor δ x ((stdOrthonormalBasis ℂ E) i))
            (h (D.action δ x)) • (stdOrthonormalBasis ℂ E) i := by
      funext x
      exact symm_apply_eq_sum (D.tensor δ x) (h (D.action δ x))
    rw [hfun]
    refine Finset.measurable_sum _ fun i _ => ?_
    refine ((continuous_id.smul continuous_const).measurable.comp ?_)
    have hAB : Measurable (fun x =>
        ((D.tensor δ x ((stdOrthonormalBasis ℂ E) i)), h (D.action δ x))) :=
      Measurable.prodMk
        ((D.measurable_tensor δ).comp (measurable_id.prodMk measurable_const))
        (hh.comp (D.action δ).measurable)
    exact (continuous_inner (𝕜 := ℂ) (E := E)).measurable.comp hAB
  exact hsymm

theorem supportedAverage_covariant (S : Piece D) (h : X → E) (γ : Γ) (x : X) :
    supportedAverage D S h (D.action γ x) =
      D.tensor γ x (supportedAverage D S h x) := by
  rw [supportedAverage_eq]
  by_cases hx : x ∈ S.set
  · have hx' : D.action γ x ∈ S.set := (S.invariant γ x).mpr hx
    rw [Set.indicator_of_mem hx' _, Set.indicator_of_mem hx _]
    exact avgField_covariant D h γ x
  · have hx' : D.action γ x ∉ S.set := fun hc => hx ((S.invariant γ x).mp hc)
    rw [Set.indicator_of_notMem hx' _, Set.indicator_of_notMem hx _, map_zero]

theorem supportedAverage_zero_off (S : Piece D) (h : X → E) (x : X)
    (hx : x ∉ S.set) : supportedAverage D S h x = 0 := by
  rw [supportedAverage_eq, Set.indicator_of_notMem hx _]

theorem supportedAverage_ae_eq (S : Piece D) (f : Q D S) (h : X → E)
    (hh : h =ᵐ[D.measure] (f : Lp E 2 D.measure)) :
    supportedAverage D S h =ᵐ[D.measure] (f : Lp E 2 D.measure) := by
  have hcov : ∀ᵐ x ∂D.measure, ∀ δ : Γ,
      h (D.action δ x) = D.tensor δ x ((f : Lp E 2 D.measure) x) := by
    refine ae_all_iff.mpr fun δ => ?_
    filter_upwards [(D.invariant_measure δ).quasiMeasurePreserving.ae hh, (f.2).1 δ] with x h1 h2
    rw [h1, h2]
  filter_upwards [hcov, (f.2).2] with x hcovx hsupx
  rw [supportedAverage_eq]
  by_cases hx : x ∈ S.set
  · rw [Set.indicator_of_mem hx _, avgField]
    have hsum : ∀ δ : Γ, (D.tensor δ x).symm (h (D.action δ x)) =
        (f : Lp E 2 D.measure) x := by
      intro δ
      rw [hcovx δ, LinearIsometryEquiv.symm_apply_apply]
    rw [Finset.sum_congr rfl fun δ _ => hsum δ, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    have hcard : (Fintype.card Γ : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_smul, inv_mul_cancel₀ hcard, one_smul]
  · rw [Set.indicator_of_notMem hx _, hsupx hx]

def borelVersion (f : Lp E 2 D.measure) : X → E :=
  (Lp.aestronglyMeasurable f).mk f

def representative (S : Piece D) (f : Q D S) : X → E :=
  supportedAverage D S (borelVersion D (f : Lp E 2 D.measure))

theorem representative_spec (S : Piece D) (f : Q D S) :
    Measurable (representative D S f) ∧
    (representative D S f =ᵐ[D.measure] (f : Lp E 2 D.measure)) ∧
    (∀ x, x ∉ S.set → representative D S f x = 0) ∧
    (∀ γ x, representative D S f (D.action γ x) =
      D.tensor γ x (representative D S f x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact supportedAverage_measurable D S _
      (Lp.aestronglyMeasurable (f : Lp E 2 D.measure)).stronglyMeasurable_mk.measurable
  · exact supportedAverage_ae_eq D S f _
      (Lp.aestronglyMeasurable (f : Lp E 2 D.measure)).ae_eq_mk.symm
  · intro x hx
    exact supportedAverage_zero_off D S _ x hx
  · intro γ x
    exact supportedAverage_covariant D S _ γ x

theorem representative_memLp (S : Piece D) (f : Q D S) :
    MemLp (representative D S f) 2 D.measure :=
  (Lp.memLp (f : Lp E 2 D.measure)).ae_eq (representative_spec D S f).2.1.symm

end KPMeasurableLocalL2
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.DiscreteCocompactQuotientSlices
section






namespace DedekindZetaZeroFree

theorem exists_finite_relativelyCompact_quotient_slices
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (Γ : Subgroup G)
    [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] :
    ∃ (n : ℕ) (V : Fin n → Set G),
      (∀ i, IsOpen (V i) ∧ IsCompact (closure (V i)) ∧
        Set.InjOn (QuotientGroup.mk : G → G ⧸ Γ) (V i)) ∧
      (⋃ i : Fin n, (QuotientGroup.mk : G → G ⧸ Γ) '' V i) = Set.univ := by
  classical
  have hlocal := (Γ.isQuotientCoveringMap_of_comm
    (isDiscrete_iff_discreteTopology.mpr inferInstance)).isLocalHomeomorph.isLocallyInjective
  have hslices : ∀ g : G, ∃ U : Set G, IsOpen U ∧ g ∈ U ∧
      IsCompact (closure U) ∧ Set.InjOn (QuotientGroup.mk : G → G ⧸ Γ) U := by
    intro g
    obtain ⟨U, hU, hgU, hinj⟩ := hlocal g
    obtain ⟨T, hT, hgT, hcT⟩ := exists_isOpen_mem_isCompact_closure g
    refine ⟨U ∩ T, hU.inter hT, ⟨hgU, hgT⟩, ?_, hinj.mono Set.inter_subset_left⟩
    exact hcT.of_isClosed_subset isClosed_closure (closure_mono Set.inter_subset_right)
  choose U hopen hmem hcompact hinj using hslices
  have hcover : Set.univ ⊆ ⋃ g : G, (QuotientGroup.mk : G → G ⧸ Γ) '' U g := by
    intro x _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact Set.mem_iUnion.mpr ⟨g, Set.mem_image_of_mem _ (hmem g)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G => (QuotientGroup.mk : G → G ⧸ Γ) '' U g)
    (fun g => QuotientGroup.isOpenMap_coe _ (hopen g)) hcover
  let e := s.equivFin
  refine ⟨s.card, fun i => U (e.symm i), ?_, ?_⟩
  · intro i
    exact ⟨hopen _, hcompact _, hinj _⟩
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x hx
    obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion.mpr ⟨e ⟨g, hg⟩, by simpa using hxg⟩

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.BorelCocompactTransversals
section







namespace DedekindZetaZeroFree

open Set

theorem exists_measurable_relativelyCompact_exact_transversal_of_finite_slices
    (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) (n : ℕ) (V : Fin n → Set G)
    (hopen : ∀ i : Fin n, IsOpen (V i))
    (hcompact : ∀ i : Fin n, IsCompact (closure (V i)))
    (hinj : ∀ i : Fin n, Set.InjOn (QuotientGroup.mk : G → G ⧸ Γ) (V i))
    (hcover : (⋃ i : Fin n, (QuotientGroup.mk : G → G ⧸ Γ) '' V i) = Set.univ) :
    ∃ D : Set G, MeasurableSet D ∧ IsCompact (closure D) ∧
      ∀ y : G, ∃! γ : Γ, (γ : G) * y ∈ D := by
  classical

  set Rem : Fin n → Set G :=
    fun i => ⋃ (j : Fin n) (_ : j < i) (γ : Γ), {x : G | (γ : G) * x ∈ V j} with hRem
  set D : Set G := ⋃ i : Fin n, V i \ Rem i with hD
  have hRem_mem : ∀ (i : Fin n) (x : G),
      x ∈ Rem i ↔ ∃ (j : Fin n) (_ : j < i) (γ : Γ), (γ : G) * x ∈ V j := by
    intro i x
    rw [hRem]
    simp only [mem_iUnion, mem_setOf_eq]
  have hRem_open : ∀ i : Fin n, IsOpen (Rem i) := by
    intro i
    rw [hRem]
    refine isOpen_iUnion (fun j => isOpen_iUnion (fun _ => isOpen_iUnion (fun γ => ?_)))
    exact (hopen j).preimage (continuous_const.mul continuous_id)
  refine ⟨D, ?_, ?_, ?_⟩
  ·
    rw [hD]
    refine MeasurableSet.iUnion (fun i => ?_)
    exact ((hopen i).measurableSet.diff (hRem_open i).measurableSet)
  ·
    have hsub : D ⊆ ⋃ i : Fin n, closure (V i) := by
      rw [hD]
      refine iUnion_mono (fun i => ?_)
      exact Subset.trans diff_subset subset_closure
    exact IsCompact.of_isClosed_subset (isCompact_iUnion (fun i => hcompact i))
      isClosed_closure (closure_minimal hsub (isClosed_iUnion_of_finite fun i => isClosed_closure))
  ·
    intro y
    have hex : ∃ i : Fin n, (QuotientGroup.mk : G → G ⧸ Γ) y ∈
        (QuotientGroup.mk : G → G ⧸ Γ) '' V i := by
      have h : (QuotientGroup.mk y) ∈ ⋃ i : Fin n, (QuotientGroup.mk : G → G ⧸ Γ) '' V i := by
        rw [hcover]
        exact Set.mem_univ _
      exact Set.mem_iUnion.mp h

    obtain ⟨i₀, hi₀mem, hi₀min⟩ :
        ∃ i : Fin n, (QuotientGroup.mk : G → G ⧸ Γ) y ∈ (QuotientGroup.mk : G → G ⧸ Γ) '' V i ∧
          ∀ j : Fin n, j < i → (QuotientGroup.mk : G → G ⧸ Γ) y ∉
            (QuotientGroup.mk : G → G ⧸ Γ) '' V j :=
      ⟨Fin.find (fun i : Fin n => (QuotientGroup.mk : G → G ⧸ Γ) y ∈
          (QuotientGroup.mk : G → G ⧸ Γ) '' V i) hex,
        Fin.find_spec hex, fun j hj => Fin.find_min hex hj⟩
    obtain ⟨v, hv, hqv⟩ := hi₀mem

    have hmemΓ : v * y⁻¹ ∈ Γ :=
      (QuotientGroup.eq_one_iff (v * y⁻¹)).mp (by
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hqv, mul_inv_cancel])
    refine ⟨⟨v * y⁻¹, hmemΓ⟩, ?_, ?_⟩
    · have hvD : v ∈ D := by
        rw [hD]
        refine Set.mem_iUnion.mpr ⟨i₀, hv, ?_⟩
        rw [hRem_mem]
        rintro ⟨j, hj, γ, hγ⟩
        refine hi₀min j hj ⟨(γ : G) * v, hγ, ?_⟩
        have h1 : ((γ : G) : G ⧸ Γ) = 1 := (QuotientGroup.eq_one_iff (γ : G)).mpr γ.2
        simpa only [QuotientGroup.mk_mul, h1, one_mul] using hqv
      simpa only [Subtype.coe_mk, mul_assoc, inv_mul_cancel, mul_one] using hvD
    · intro γ' hγ'
      rw [hD] at hγ'
      obtain ⟨i', hi'V, hi'not⟩ := Set.mem_iUnion.mp hγ'
      rw [hRem_mem] at hi'not
      have hii : i' = i₀ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        ·
          refine hi₀min i' hlt ⟨(γ' : G) * y, hi'V, ?_⟩
          have h1 : ((γ' : G) : G ⧸ Γ) = 1 := (QuotientGroup.eq_one_iff (γ' : G)).mpr γ'.2
          simpa only [QuotientGroup.mk_mul, h1, one_mul]
        ·
          refine hi'not ⟨i₀, hlt, ⟨(⟨v * y⁻¹, hmemΓ⟩ : Γ) * γ'⁻¹, ?_⟩⟩
          have hprod : (((⟨v * y⁻¹, hmemΓ⟩ : Γ) * γ'⁻¹ : Γ) : G) * ((γ' : G) * y) = v := by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subtype.coe_mk, mul_assoc,
              inv_mul_cancel_left, inv_mul_cancel, mul_one]
          rwa [hprod]
      rw [hii] at hi'V
      have hEq : (γ' : G) * y = v := by
        refine (hinj i₀) hi'V hv ?_
        have h1 : ((γ' : G) : G ⧸ Γ) = 1 := (QuotientGroup.eq_one_iff (γ' : G)).mpr γ'.2
        simpa only [QuotientGroup.mk_mul, h1, one_mul] using hqv.symm
      have hvy : ((⟨v * y⁻¹, hmemΓ⟩ : Γ) : G) * y = v := by
        simp only [Subtype.coe_mk, mul_assoc, inv_mul_cancel, mul_one]
      exact Subtype.ext (mul_right_cancel (hEq.trans hvy.symm))

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Geometry.CompactQuotientLifts
section






namespace DedekindZetaZeroFree

theorem exists_compact_leftOrbit_lifts
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (L : Subgroup G)
    [CompactSpace (Quotient (MulAction.orbitRel L G))] :
    ∃ K : Set G, IsCompact K ∧
      (Quotient.mk (MulAction.orbitRel L G)) '' K = Set.univ := by
  classical
  have hq : IsOpenMap (Quotient.mk (MulAction.orbitRel L G)) :=
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  choose V hVopen hgV hVcomp using fun g : G => exists_isOpen_mem_isCompact_closure g
  have hcover : (Set.univ : Set (Quotient (MulAction.orbitRel L G))) ⊆
      ⋃ g, Quotient.mk (MulAction.orbitRel L G) '' V g := by
    intro y _
    obtain ⟨x, rfl⟩ := MulAction.isOpenQuotientMap_quotientMk.surjective y
    exact Set.mem_iUnion.2 ⟨x, x, hgV x, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun g => hq _ (hVopen g)) hcover
  refine ⟨⋃ g ∈ t, closure (V g), t.isCompact_biUnion fun g _ => hVcomp g, ?_⟩
  rw [Set.eq_univ_iff_forall]
  intro y
  obtain ⟨x, rfl⟩ := MulAction.isOpenQuotientMap_quotientMk.surjective y
  have hx : Quotient.mk (MulAction.orbitRel L G) x ∈
      ⋃ g ∈ t, Quotient.mk (MulAction.orbitRel L G) '' V g := ht (Set.mem_univ _)
  obtain ⟨g, hg⟩ := Set.mem_iUnion.1 hx
  obtain ⟨hgt, hv⟩ := Set.mem_iUnion.1 hg
  obtain ⟨v, hvV, hvq⟩ := hv
  exact ⟨v, Set.mem_iUnion.2 ⟨g, Set.mem_iUnion.2 ⟨hgt, subset_closure hvV⟩⟩, hvq⟩

theorem exists_compact_subgroup_left_translates
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (L : Subgroup G)
    [CompactSpace (Quotient (MulAction.orbitRel L G))] :
    ∃ K : Set G, IsCompact K ∧ ∀ g : G, ∃ l : L, (l : G) * g ∈ K := by
  obtain ⟨K, hKc, hK⟩ := exists_compact_leftOrbit_lifts L
  refine ⟨K, hKc, fun g => ?_⟩
  have hmem : Quotient.mk (MulAction.orbitRel L G) g ∈
      Quotient.mk (MulAction.orbitRel L G) '' K := by rw [hK]; exact Set.mem_univ _
  obtain ⟨k, hkK, hkq⟩ := hmem
  have hrel : MulAction.orbitRel L G k g := Quotient.exact hkq
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
  obtain ⟨l, hl⟩ := hrel
  have : (l : G) * g = k := (show (l : G) * g = l • g from rfl).trans hl
  exact ⟨l, this ▸ hkK⟩

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Geometry.RestrictedProductCoordinateDensity
section






open Set Filter

noncomputable section

namespace DedekindZetaZeroFree.RestrictedProductDensity

variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Group (R i)]
  [∀ i, TopologicalSpace (R i)]

def singleSet (A S : ∀ i, Subgroup (R i)) :
    Set (RestrictedProduct R (fun i => (A i : Set (R i))) Filter.cofinite) :=
  {x | ∃ i, ∃ h : R i, h ∈ S i ∧ RestrictedProduct.mulSingle A i h = x}

theorem closure_closure_singleSet_eq_forall_mem (A S : ∀ i, Subgroup (R i))
    (hSclosed : ∀ i, IsClosed (S i : Set (R i))) :
    closure (Subgroup.closure (singleSet A S)) =
      {x : RestrictedProduct R (fun i => (A i : Set (R i))) Filter.cofinite |
        ∀ i, x i ∈ S i} := by
  classical
  let P : Set (RestrictedProduct R (fun i => (A i : Set (R i))) Filter.cofinite) :=
    {x | ∀ i, x i ∈ S i}
  let hPsub : Subgroup (RestrictedProduct R (fun i => (A i : Set (R i))) Filter.cofinite) :=
    { carrier := P
      one_mem' := fun i => (S i).one_mem
      mul_mem' := fun {_ _} hx hy i => by
        rw [RestrictedProduct.mul_apply]; exact (S i).mul_mem (hx i) (hy i)
      inv_mem' := fun {_} hx i => by
        rw [RestrictedProduct.inv_apply]; exact (S i).inv_mem (hx i) }
  have hPclosed : IsClosed P := by
    have heq : P = ⋂ i, {x | x i ∈ S i} := by
      ext x; simp [P]
    rw [heq]
    exact isClosed_iInter fun i =>
      (hSclosed i).preimage (RestrictedProduct.continuous_eval i)
  have hTsub : singleSet A S ⊆ (hPsub : Set (RestrictedProduct R (fun i => (A i : Set (R i))) Filter.cofinite)) := by
    rintro x ⟨i, h, hh, rfl⟩ j
    rcases eq_or_ne j i with rfl | hj
    · simpa [P] using hh
    · rw [RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_of_ne hj]
      exact (S j).one_mem
  have hclosure_le : closure (Subgroup.closure (singleSet A S)) ⊆ (hPsub : Set (RestrictedProduct R (fun i => (A i : Set (R i))) Filter.cofinite)) := by
    have h2 : Subgroup.closure (singleSet A S) ≤ hPsub :=
      (Subgroup.closure_le hPsub).mpr hTsub
    exact closure_minimal h2 hPclosed
  apply Set.Subset.antisymm hclosure_le
  intro x hx
  rw [mem_closure_iff]
  intro V hVopen hxV

  have hsfin : ({i | x i ∉ A i} : Set ι).Finite := by
    have h : ({i | x i ∈ A i}ᶜ : Set ι).Finite := Filter.mem_cofinite.mp x.2
    simpa only [Set.compl_setOf] using h
  let s : Finset ι := hsfin.toFinset
  have hsc : Filter.cofinite ≤ Filter.principal ((s : Set ι)ᶜ) := by
    rw [Filter.le_principal_iff]
    exact s.finite_toSet.compl_mem_cofinite
  let inc := RestrictedProduct.inclusion R (fun i => (A i : Set (R i))) hsc
  let x' : RestrictedProduct R (fun i => (A i : Set (R i)))
      (Filter.principal ((s : Set ι)ᶜ)) :=
    ⟨x.1, by
      intro i hi
      change x i ∈ A i
      simpa only [Set.mem_compl_iff, Finset.mem_coe, s, hsfin.mem_toFinset,
        Set.mem_setOf_eq, not_not] using hi⟩
  have hx' : x' ∈ inc ⁻¹' V := by
    change inc x' ∈ V
    have hinc : inc x' = x := by ext i; rfl
    rw [hinc]; exact hxV
  have hopen : IsOpen (inc ⁻¹' V) :=
    hVopen.preimage (RestrictedProduct.continuous_inclusion hsc)
  obtain ⟨W, hW, hWV⟩ :=
    RestrictedProduct.isEmbedding_coe_of_principal.toIsInducing.isOpen_iff.mp hopen
  have hx'W : x.1 ∈ W := by
    have h : x' ∈ (DFunLike.coe : RestrictedProduct R (fun i => (A i : Set (R i)))
        (Filter.principal ((s : Set ι)ᶜ)) → Π i, R i) ⁻¹' W := by
      rw [hWV]; exact hx'
    exact h
  obtain ⟨t, u, hu, huW⟩ := isOpen_pi_iff.mp hW x.1 hx'W

  have hgfun : ∀ t : Finset ι, ∀ᶠ i in Filter.cofinite,
      (fun i => if i ∈ t then x i else 1) i ∈ A i := by
    intro t
    refine Filter.mem_of_superset ((t ∪ s).finite_toSet.compl_mem_cofinite) ?_
    intro i hi
    simp only [Finset.mem_coe, Set.mem_compl_iff, Finset.mem_union, not_or] at hi
    change (if i ∈ t then x i else 1) ∈ A i
    rw [if_neg hi.1]
    exact (A i).one_mem
  let G : Finset ι → RestrictedProduct R (fun i => (A i : Set (R i))) Filter.cofinite :=
    fun t => ⟨fun i => if i ∈ t then x i else 1, hgfun t⟩
  have hGmem : ∀ t : Finset ι, G t ∈ Subgroup.closure (singleSet A S) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      have h1 : G ∅ = 1 := by
        apply Subtype.ext
        funext i
        show (if i ∈ (∅ : Finset ι) then x i else 1) = 1
        simp
      rw [h1]
      exact (Subgroup.closure (singleSet A S)).one_mem
    | insert a t ha ih =>
      have hstep : G (insert a t) =
          G t * RestrictedProduct.mulSingle A a (x a) := by
        apply Subtype.ext
        funext i
        show (if i ∈ insert a t then x i else 1) =
          (if i ∈ t then x i else 1) * Pi.mulSingle a (x a) i
        by_cases hia : i = a
        · rw [hia, if_pos (Finset.mem_insert_self a t), if_neg ha,
            Pi.mulSingle_eq_same, one_mul]
        · rw [Pi.mulSingle_eq_of_ne hia, mul_one]
          congr 1
          simp only [Finset.mem_insert, hia, false_or]
      rw [hstep]
      exact (Subgroup.closure (singleSet A S)).mul_mem ih
        (Subgroup.subset_closure ⟨a, x a, hx a, rfl⟩)
  have hgcoord : ∀ i ∈ t, G t i = x i := by
    intro i hi
    show (if i ∈ t then x i else 1) = x i
    exact if_pos hi
  have hgone : ∀ i ∉ t, G t i = 1 := by
    intro i hi
    show (if i ∈ t then x i else 1) = 1
    exact if_neg hi
  have hgH : G t ∈ Subgroup.closure (singleSet A S) := hGmem t
  have hgV : G t ∈ V := by
    let g' : RestrictedProduct R (fun i => (A i : Set (R i)))
        (Filter.principal ((s : Set ι)ᶜ)) :=
      ⟨fun i => if i ∈ t then x i else 1, by
        intro i hi
        change (if i ∈ t then x i else 1) ∈ A i
        by_cases hit : i ∈ t
        · rw [if_pos hit]
          simpa only [Set.mem_compl_iff, Finset.mem_coe, s, hsfin.mem_toFinset,
            Set.mem_setOf_eq, not_not] using hi
        · rw [if_neg hit]; exact (A i).one_mem⟩
    have hg'W : g'.1 ∈ W := by
      apply huW
      intro i hi
      show (if i ∈ t then x i else 1) ∈ u i
      rw [if_pos (by simpa using hi)]
      exact (hu i hi).2
    have hg'V : g' ∈ inc ⁻¹' V := by
      rw [← hWV]
      exact hg'W
    have hinc : inc g' = G t := by ext i; rfl
    rw [← hinc]
    exact hg'V
  exact ⟨G t, hgV, hgH⟩

end DedekindZetaZeroFree.RestrictedProductDensity

end

end
