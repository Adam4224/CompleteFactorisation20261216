-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import DZ436.P0274
public import DZ436.P0253
public import Mathlib.MeasureTheory.Function.L2Space
public import DZ436.P0265
public import Mathlib.Analysis.InnerProductSpace.Positive
public import DZ436.P0276
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CompactProbabilityMeasure
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/Compact/Haar.lean`.
Original Apache-2.0 copyright and author notice retained above.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Only the enclosing namespace/module surface is adapted; proof bodies are unchanged.
Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

/-
https://github.com/TauCetiProject/TauCetiRoadmap/blob/roadmap/representation-theory/TauCetiRoadmap/RepresentationTheory/CompactGroups/README.md
Source: Suggested.lean.
-/

open MeasureTheory Set

namespace DedekindZetaZeroFree.TauCeti

section LocallyCompactGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem haar_univ_ne_zero : (Measure.haar : Measure G) univ ≠ 0 :=
  (Measure.measure_pos_of_nonempty_interior (μ := Measure.haar) (by simp)).ne'

theorem isMulRightInvariant_of_isHaarMeasure_of_isProbabilityMeasure (μ : Measure G)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] : μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have : (Measure.map (· * g) μ).IsHaarMeasure :=
      Measure.isHaarMeasure_map_mul_right μ g
    have : IsProbabilityMeasure (Measure.map (· * g) μ) :=
      inferInstance
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem isInvInvariant_of_isHaarMeasure_of_isProbabilityMeasure (μ : Measure G)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] : μ.IsInvInvariant := by
  have : μ.IsMulRightInvariant :=
    isMulRightInvariant_of_isHaarMeasure_of_isProbabilityMeasure (G := G) μ
  constructor
  let : μ.inv.IsHaarMeasure := {
    toIsFiniteMeasureOnCompacts := inferInstance
    toIsMulLeftInvariant := inferInstance
    toIsOpenPosMeasure := inferInstance }
  let : IsProbabilityMeasure μ.inv := by
    rw [Measure.inv_def]
    infer_instance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end LocallyCompactGroup

section CompactGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

noncomputable def haarFinite : FiniteMeasure G :=
  ⟨Measure.haar, inferInstance⟩

private theorem haarFinite_toMeasure : (haarFinite G : Measure G) = Measure.haar := by
  ext s hs
  rfl

private theorem haarFinite_ne_zero : haarFinite G ≠ 0 := by
  rw [← FiniteMeasure.mass_nonzero_iff]
  apply ENNReal.coe_ne_zero.mp
  rw [FiniteMeasure.ennreal_mass, haarFinite_toMeasure]
  exact haar_univ_ne_zero G

noncomputable def haarProb : Measure G :=
  (haarFinite G).normalize

theorem haarProb_def :
    haarProb G = ((Measure.haar : Measure G) univ)⁻¹ • Measure.haar :=
  by
    rw [haarProb,
      FiniteMeasure.toMeasure_normalize_eq_of_nonzero (haarFinite G) (haarFinite_ne_zero G)]
    rw [← haarFinite_toMeasure, ← FiniteMeasure.ennreal_mass, ← ENNReal.coe_inv]
    · rfl
    · exact (FiniteMeasure.mass_nonzero_iff (haarFinite G)).mpr (haarFinite_ne_zero G)

instance isProbabilityMeasure_haarProb : IsProbabilityMeasure (haarProb G) := by
  exact (haarFinite G).normalize.property

instance isMulLeftInvariant_haarProb : (haarProb G).IsMulLeftInvariant := by
  rw [haarProb_def]
  infer_instance

instance isHaarMeasure_haarProb : (haarProb G).IsHaarMeasure := by
  rw [haarProb_def]
  exact Measure.IsHaarMeasure.smul Measure.haar
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (NeZero.ne _))

instance isMulRightInvariant_haarProb : (haarProb G).IsMulRightInvariant :=
  isMulRightInvariant_of_isHaarMeasure_of_isProbabilityMeasure (G := G) _

instance isInvInvariant_haarProb : (haarProb G).IsInvInvariant :=
  isInvInvariant_of_isHaarMeasure_of_isProbabilityMeasure (G := G) _

theorem eq_haarProb_of_isHaarMeasure_of_isProbabilityMeasure (μ : Measure G)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] : μ = haarProb G :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end CompactGroup

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ContinuousAveraging
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Compact/Averaging.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

/-
https://github.com/TauCetiProject/TauCetiRoadmap/blob/roadmap/representation-theory/TauCetiRoadmap/RepresentationTheory/CompactGroups/README.md
-/

open MeasureTheory

namespace DedekindZetaZeroFree.TauCeti

section CompactGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {V : Type*} [NormedAddCommGroup V]

theorem integrable_continuousMap (f : C(G, V)) :
    Integrable f (haarProb G) := by
  simpa only [integrableOn_univ] using
    f.continuous.continuousOn.integrableOn_compact' (μ := haarProb G) isCompact_univ
      MeasurableSet.univ

section NormedFieldScalars

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  [SMulCommClass ℝ 𝕜 V]

noncomputable def haarAverage : C(G, V) →L[𝕜] V :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ g, f g ∂haarProb G
      map_add' := fun f h ↦ integral_add
        (integrable_continuousMap G f) (integrable_continuousMap G h)
      map_smul' := fun c f ↦ integral_smul c f }
    1 fun f ↦ by
      rw [one_mul]
      simpa using norm_integral_le_of_norm_le_const
        (μ := haarProb G) (Filter.Eventually.of_forall f.norm_coe_le_norm)

theorem haarAverage_apply (f : C(G, V)) :
    haarAverage G (𝕜 := 𝕜) f = ∫ g, f g ∂haarProb G :=
  (rfl)

@[simp]
theorem haarAverage_const [CompleteSpace V] (v : V) :
    haarAverage G (𝕜 := 𝕜) (ContinuousMap.const G v) = v := by
  simp [haarAverage_apply]

@[simp]
theorem haarAverage_comp_mulLeft (f : C(G, V)) (g : G) :
    haarAverage G (𝕜 := 𝕜) (f.comp (ContinuousMap.mulLeft g)) =
      haarAverage G (𝕜 := 𝕜) f := by
  simp only [haarAverage_apply, ContinuousMap.coe_comp, Function.comp_apply,
    ContinuousMap.coe_mulLeft]
  exact integral_mul_left_eq_self f g

@[simp]
theorem haarAverage_comp_mulRight (f : C(G, V)) (g : G) :
    haarAverage G (𝕜 := 𝕜) (f.comp (ContinuousMap.mulRight g)) =
      haarAverage G (𝕜 := 𝕜) f := by
  simp only [haarAverage_apply, ContinuousMap.coe_comp, Function.comp_apply,
    ContinuousMap.coe_mulRight]
  exact integral_mul_right_eq_self f g

@[simp]
theorem haarAverage_comp_inv (f : C(G, V)) :
    haarAverage G (𝕜 := 𝕜) (f.comp (Homeomorph.inv G : C(G, G))) =
      haarAverage G (𝕜 := 𝕜) f := by
  simp only [haarAverage_apply, ContinuousMap.coe_comp, Function.comp_apply,
    ContinuousMap.coe_coe, Homeomorph.coe_inv]
  exact integral_inv_eq_self f (haarProb G)

end NormedFieldScalars

section RCLikeScalars

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]

@[simp]
theorem _root_.ContinuousLinearMap.haarAverage_comp_comm {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedSpace 𝕜 W] [SMulCommClass ℝ 𝕜 W] [CompleteSpace V] [CompleteSpace W]
    (L : V →L[𝕜] W) (f : C(G, V)) :
    haarAverage G (𝕜 := 𝕜) ((L : C(V, W)).comp f) = L (haarAverage G (𝕜 := 𝕜) f) := by
  simp only [haarAverage_apply, ContinuousMap.coe_comp, Function.comp_apply,
    ContinuousMap.coe_coe]
  exact L.integral_comp_comm (integrable_continuousMap G f)

end RCLikeScalars

end CompactGroup

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.L2MatrixCoefficients
section









/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Compact/MatrixCoefficient.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace DedekindZetaZeroFree.TauCeti

namespace ContRepresentation

section CompactGroup

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

noncomputable def matrixCoeffLp (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (v w : V) : Lp 𝕜 2 (haarProb G) :=
  ContinuousMap.toLp 2 (haarProb G) 𝕜 (matrixCoeff π hπ v w)

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

theorem matrixCoeffLp_def (v w : V) :
    matrixCoeffLp π hπ v w = ContinuousMap.toLp 2 (haarProb G) 𝕜 (matrixCoeff π hπ v w) :=
  (rfl)

@[simp]
theorem matrixCoeffLp_zero_left (w : V) : matrixCoeffLp π hπ 0 w = 0 := by
  simp [matrixCoeffLp_def]

@[simp]
theorem matrixCoeffLp_zero_right (v : V) : matrixCoeffLp π hπ v 0 = 0 := by
  simp [matrixCoeffLp_def]

@[simp]
theorem matrixCoeffLp_add_left (v₁ v₂ w : V) :
    matrixCoeffLp π hπ (v₁ + v₂) w = matrixCoeffLp π hπ v₁ w + matrixCoeffLp π hπ v₂ w := by
  simp [matrixCoeffLp_def]

@[simp]
theorem matrixCoeffLp_add_right (v w₁ w₂ : V) :
    matrixCoeffLp π hπ v (w₁ + w₂) = matrixCoeffLp π hπ v w₁ + matrixCoeffLp π hπ v w₂ := by
  simp [matrixCoeffLp_def]

@[simp]
theorem matrixCoeffLp_smul_left (c : 𝕜) (v w : V) :
    matrixCoeffLp π hπ (c • v) w = (starRingEnd 𝕜) c • matrixCoeffLp π hπ v w := by
  simp [matrixCoeffLp_def]

@[simp]
theorem matrixCoeffLp_smul_right (v : V) (c : 𝕜) (w : V) :
    matrixCoeffLp π hπ v (c • w) = c • matrixCoeffLp π hπ v w := by
  simp [matrixCoeffLp_def]

theorem inner_matrixCoeffLp (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ) (v w : V)
    (v' w' : W) :
    ⟪matrixCoeffLp π hπ v w, matrixCoeffLp ρ hρ v' w'⟫_𝕜
      = ∫ g, ⟪ρ g v', w'⟫_𝕜 * (starRingEnd 𝕜) ⟪π g v, w⟫_𝕜 ∂(haarProb G) := by
  rw [matrixCoeffLp_def, matrixCoeffLp_def, ContinuousMap.inner_toLp]
  simp

end CompactGroup

end ContRepresentation

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.AveragedIntertwiners
section








/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Compact/Intertwiner/Basic.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace DedekindZetaZeroFree.TauCeti

private theorem comp_inv_self {𝕜 G W : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (ρ : ContRepresentation 𝕜 G W) (g : G) :
    (ρ g).comp (ρ g⁻¹) = ContinuousLinearMap.id 𝕜 W := by
  rw [← ContinuousLinearMap.mul_def, ← map_mul, mul_inv_cancel, map_one]
  rfl

noncomputable def conjAction {𝕜 G V W : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W) (g : G) :
    (V →L[𝕜] W) →L[𝕜] V →L[𝕜] W :=
  ContRepresentation.linHom π ρ g⁻¹

private theorem conjAction_apply {𝕜 G V W : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W) (g : G) (S : V →L[𝕜] W) :
    conjAction π ρ g S = (ρ g⁻¹).comp (S.comp (π g)) := by
  rw [conjAction, ContRepresentation.linHom_apply, inv_inv]

end DedekindZetaZeroFree.TauCeti

open DedekindZetaZeroFree.TauCeti DedekindZetaZeroFree.TauCeti.ContRepresentation

namespace ContRepresentation

section CompactGroup

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
  (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ)

include hπ hρ

noncomputable def conjFamily (T : V →L[𝕜] W) : C(G, V →L[𝕜] W) where
  toFun g := (ρ g⁻¹).comp (T.comp (π g))
  continuous_toFun :=
    (hρ.comp continuous_inv).clm_comp (Continuous.clm_comp continuous_const hπ)

@[simp]
private theorem conjFamily_apply_apply (T : V →L[𝕜] W) (g : G) (v : V) :
    conjFamily π hπ ρ hρ T g v = ρ g⁻¹ (T (π g v)) :=
  rfl

private theorem conjAction_comp_conjFamily (T : V →L[𝕜] W) (g : G) :
    (conjAction π ρ g : C(V →L[𝕜] W, V →L[𝕜] W)).comp (conjFamily π hπ ρ hρ T)
      = (conjFamily π hπ ρ hρ T).comp (ContinuousMap.mulRight g) := by
  ext h v
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, conjAction_apply,
    ContinuousLinearMap.comp_apply, conjFamily_apply_apply, ContinuousMap.coe_mulRight,
    mul_inv_rev, map_mul ρ, map_mul π, mul_apply_eq_comp]

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedSpace ℝ W] [SMulCommClass ℝ 𝕜 W]

noncomputable def averageOperator (T : V →L[𝕜] W) : V →L[𝕜] W :=
  haarAverage G (𝕜 := 𝕜) (conjFamily π hπ ρ hρ T)

@[simp]
theorem averageOperator_zero : averageOperator π hπ ρ hρ 0 = 0 := by
  have hzero : conjFamily π hπ ρ hρ 0 = 0 := by
    ext g v
    simp
  rw [averageOperator, hzero, map_zero]

@[simp]
theorem averageOperator_add (T₁ T₂ : V →L[𝕜] W) :
    averageOperator π hπ ρ hρ (T₁ + T₂)
      = averageOperator π hπ ρ hρ T₁ + averageOperator π hπ ρ hρ T₂ := by
  have hadd : conjFamily π hπ ρ hρ (T₁ + T₂)
      = conjFamily π hπ ρ hρ T₁ + conjFamily π hπ ρ hρ T₂ := by
    ext g v
    simp
  rw [averageOperator, averageOperator, averageOperator, hadd, map_add]

@[simp]
theorem averageOperator_smul (c : 𝕜) (T : V →L[𝕜] W) :
    averageOperator π hπ ρ hρ (c • T) = c • averageOperator π hπ ρ hρ T := by
  have hsmul : conjFamily π hπ ρ hρ (c • T) = c • conjFamily π hπ ρ hρ T := by
    ext g v
    simp
  rw [averageOperator, averageOperator, hsmul, map_smul]

variable [CompleteSpace W]

private theorem conjAction_averageOperator (T : V →L[𝕜] W) (g : G) :
    conjAction π ρ g (averageOperator π hπ ρ hρ T) = averageOperator π hπ ρ hρ T := by
  rw [averageOperator, ← ContinuousLinearMap.haarAverage_comp_comm,
    conjAction_comp_conjFamily π hπ ρ hρ T g, haarAverage_comp_mulRight]

theorem averageOperator_comp (T : V →L[𝕜] W) (g : G) : (averageOperator π hπ ρ hρ T).comp (π g)
      = (ρ g).comp (averageOperator π hπ ρ hρ T) := by
  have h := conjAction_averageOperator π hπ ρ hρ T g
  rw [conjAction_apply] at h
  calc (averageOperator π hπ ρ hρ T).comp (π g)
      = (ContinuousLinearMap.id 𝕜 W).comp ((averageOperator π hπ ρ hρ T).comp (π g)) := by
        rw [ContinuousLinearMap.id_comp]
    _ = ((ρ g).comp (ρ g⁻¹)).comp ((averageOperator π hπ ρ hρ T).comp (π g)) := by
        rw [comp_inv_self ρ g]
    _ = (ρ g).comp ((ρ g⁻¹).comp ((averageOperator π hπ ρ hρ T).comp (π g))) :=
        ContinuousLinearMap.comp_assoc _ _ _
    _ = (ρ g).comp (averageOperator π hπ ρ hρ T) := by rw [h]

noncomputable def averageIntertwiner (T : V →L[𝕜] W) : ContIntertwiningMap π ρ where
  __ := averageOperator π hπ ρ hρ T
  isIntertwining' g := averageOperator_comp π hπ ρ hρ T g

@[simp]
theorem toContinuousLinearMap_averageIntertwiner (T : V →L[𝕜] W) :
    (averageIntertwiner π hπ ρ hρ T).toContinuousLinearMap = averageOperator π hπ ρ hρ T :=
  (rfl)

@[simp]
theorem averageIntertwiner_apply (T : V →L[𝕜] W) (v : V) :
    averageIntertwiner π hπ ρ hρ T v = averageOperator π hπ ρ hρ T v :=
  (rfl)

theorem averageOperator_eq_self (T : V →L[𝕜] W) (hT : ∀ g : G, T.comp (π g) = (ρ g).comp T) :
    averageOperator π hπ ρ hρ T = T := by
  have hT_apply (g : G) (v : V) : T (π g v) = ρ g (T v) :=
    congrArg (fun S : V →L[𝕜] W ↦ S v) (hT g)
  have hconst : conjFamily π hπ ρ hρ T = ContinuousMap.const G T := by
    ext g v
    rw [conjFamily_apply_apply, hT_apply g v]
    exact Representation.inv_self_apply ρ.toRepresentation g (T v)
  rw [averageOperator, hconst, haarAverage_const]

@[simp]
theorem averageOperator_toContinuousLinearMap (f : ContIntertwiningMap π ρ) :
    averageOperator π hπ ρ hρ f.toContinuousLinearMap = f.toContinuousLinearMap :=
  averageOperator_eq_self π hπ ρ hρ _ f.isIntertwining'

@[simp]
theorem averageOperator_averageOperator (T : V →L[𝕜] W) :
    averageOperator π hπ ρ hρ (averageOperator π hπ ρ hρ T) = averageOperator π hπ ρ hρ T :=
  averageOperator_eq_self π hπ ρ hρ _ (averageOperator_comp π hπ ρ hρ T)

end CompactGroup

section SelfAverage

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [CompleteSpace V]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

include hπ

@[simp]
theorem averageOperator_id :
    averageOperator π hπ π hπ (ContinuousLinearMap.id 𝕜 V) = ContinuousLinearMap.id 𝕜 V :=
  averageOperator_eq_self π hπ π hπ _ fun g ↦ by
    rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

end SelfAverage

section Trace

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

include hπ

private theorem trace_conjFamily (T : V →L[𝕜] V) (g : G) :
    LinearMap.trace 𝕜 V (conjFamily π hπ π hπ T g : V →ₗ[𝕜] V)
      = LinearMap.trace 𝕜 V (T : V →ₗ[𝕜] V) := by
  have hconj : ((conjFamily π hπ π hπ T g : V →L[𝕜] V) : V →ₗ[𝕜] V)
      = ↑(π.toRepresentation.asGroupHom g⁻¹) * (T : V →ₗ[𝕜] V)
        * ↑(π.toRepresentation.asGroupHom g⁻¹)⁻¹ := by
    ext v
    simp [← map_inv, Representation.asGroupHom_apply,
      ContRepresentation.toMonoidHom_apply]
  rw [hconj, LinearMap.trace_conj]

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [FiniteDimensional 𝕜 V]

local instance completeSpace_of_finiteDimensional : CompleteSpace V :=
  FiniteDimensional.complete 𝕜 V

theorem trace_averageOperator (T : V →L[𝕜] V) :
    LinearMap.trace 𝕜 V (averageOperator π hπ π hπ T : V →ₗ[𝕜] V)
      = LinearMap.trace 𝕜 V (T : V →ₗ[𝕜] V) := by
  have hconst : (traceCLM 𝕜 V : C(V →L[𝕜] V, 𝕜)).comp (conjFamily π hπ π hπ T)
      = ContinuousMap.const G (LinearMap.trace 𝕜 V (T : V →ₗ[𝕜] V)) :=
    ContinuousMap.ext fun g ↦ by
      rw [ContinuousMap.comp_apply]
      exact (traceCLM_apply _).trans (trace_conjFamily π hπ T g)
  have h := (traceCLM 𝕜 V).haarAverage_comp_comm (G := G) (conjFamily π hπ π hπ T)
  rw [hconst, haarAverage_const] at h
  rw [← traceCLM_apply, averageOperator, ← h]

end Trace

section Orthogonality

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [NormedSpace ℝ W] [SMulCommClass ℝ 𝕜 W]
  [CompleteSpace W]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
  (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ)

include hπ hρ

theorem inner_averageOperator (T : V →L[𝕜] W) (v : V) (w : W) :
    ⟪w, averageOperator π hπ ρ hρ T v⟫_𝕜 = ∫ g, ⟪w, ρ g⁻¹ (T (π g v))⟫_𝕜 ∂haarProb G := by
  have h := ((innerSL 𝕜 w).comp (ContinuousLinearMap.apply 𝕜 W v)).haarAverage_comp_comm
    (G := G) (conjFamily π hπ ρ hρ T)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h
  rw [averageOperator, ← innerSL_apply_apply, ← h, haarAverage_apply]
  rfl

theorem inner_averageOperator_of_isUnitary (hunitary : IsUnitary ρ) (T : V →L[𝕜] W)
    (v : V) (w : W) :
    ⟪w, averageOperator π hπ ρ hρ T v⟫_𝕜 = ∫ g, ⟪ρ g w, T (π g v)⟫_𝕜 ∂haarProb G := by
  rw [inner_averageOperator π hπ ρ hρ T v w]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)

  beta_reduce
  rw [hunitary.inner_map_right g⁻¹ w (T (π g v)), inv_inv]

theorem inner_matrixCoeffLp_eq_inner_averageOperator (hunitary : IsUnitary ρ)
    (v w : V) (v' w' : W) :
    ⟪matrixCoeffLp π hπ v w, matrixCoeffLp ρ hρ v' w'⟫_𝕜
      = ⟪v', averageOperator π hπ ρ hρ (InnerProductSpace.rankOne 𝕜 w' w) v⟫_𝕜 := by
  rw [inner_matrixCoeffLp π hπ ρ hρ v w v' w',
    inner_averageOperator_of_isUnitary π hπ ρ hρ hunitary _ v v']
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)

  beta_reduce
  rw [InnerProductSpace.inner_right_rankOne_apply, inner_conj_symm w (π g v)]

theorem schur_orthogonality_distinct (hunitary : IsUnitary ρ)
    (hdistinct : ∀ f : ContIntertwiningMap π ρ, f.toContinuousLinearMap = 0) (v w : V) (v' w' : W) :
    ⟪matrixCoeffLp π hπ v w, matrixCoeffLp ρ hρ v' w'⟫_𝕜 = 0 := by
  have hzero : averageOperator π hπ ρ hρ (InnerProductSpace.rankOne 𝕜 w' w) = 0 := by
    simpa using hdistinct (averageIntertwiner π hπ ρ hρ (InnerProductSpace.rankOne 𝕜 w' w))
  rw [inner_matrixCoeffLp_eq_inner_averageOperator π hπ ρ hρ hunitary v w v' w', hzero]
  simp

end Orthogonality

end ContRepresentation

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.Unitarizability
section








/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Compact/Unitarizable.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open MeasureTheory RCLike DedekindZetaZeroFree.TauCeti
open scoped InnerProductSpace

namespace ContRepresentation

section NormedField

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [Group G] [TopologicalSpace G]
  [CompactSpace G] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

theorem exists_pos_mul_norm_le_norm_map (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g : G) (v : V), c * ‖v‖ ≤ ‖π g v‖ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun g : G ↦ π g)
    hπ.continuousOn
  set M' := max M 1
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M'⁻¹, inv_pos.mpr hM'pos, fun g v ↦ ?_⟩
  have hcancel : π g⁻¹ (π g v) = v := Representation.inv_self_apply π.toRepresentation g v
  have hstep : ‖v‖ ≤ M' * ‖π g v‖ :=
    calc ‖v‖ = ‖π g⁻¹ (π g v)‖ := by rw [hcancel]
      _ ≤ ‖π g⁻¹‖ * ‖π g v‖ := (π g⁻¹).le_opNorm _
      _ ≤ M' * ‖π g v‖ :=
        mul_le_mul_of_nonneg_right ((hM g⁻¹ (Set.mem_univ _)).trans (le_max_left _ _))
          (norm_nonneg _)
  rw [inv_mul_le_iff₀ hM'pos]
  exact hstep

end NormedField

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

include hπ

noncomputable def gramFamily : C(G, V →L[𝕜] V) where
  toFun g := (ContinuousLinearMap.adjoint (π g)).comp (π g)
  continuous_toFun :=
    (ContinuousLinearMap.compL 𝕜 V V V).continuous₂.comp
      (((ContinuousLinearMap.adjoint (𝕜 := 𝕜) (E := V) (F := V)).continuous.comp hπ).prodMk hπ)

noncomputable def gramOperator : V →L[𝕜] V :=
  letI := NormedSpace.restrictScalars ℝ 𝕜 V
  letI := IsScalarTower.restrictScalars ℝ 𝕜 V
  haarAverage G (𝕜 := 𝕜) (gramFamily π hπ)

theorem inner_gramOperator (v w : V) :
    ⟪v, gramOperator π hπ w⟫_𝕜 = ∫ g, ⟪π g v, π g w⟫_𝕜 ∂haarProb G := by
  let := NormedSpace.restrictScalars ℝ 𝕜 V
  let := IsScalarTower.restrictScalars ℝ 𝕜 V
  have h := ((innerSL 𝕜 v).comp (ContinuousLinearMap.apply 𝕜 V w)).haarAverage_comp_comm
    (G := G) (gramFamily π hπ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h
  rw [gramOperator, ← innerSL_apply_apply, ← h, haarAverage_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [ContinuousMap.comp_apply]
  dsimp [gramFamily]
  exact ContinuousLinearMap.adjoint_inner_right (π g) v (π g w)

theorem inner_gramOperator_left (v w : V) :
    ⟪gramOperator π hπ v, w⟫_𝕜 = ∫ g, ⟪π g v, π g w⟫_𝕜 ∂haarProb G := by
  rw [← inner_conj_symm, inner_gramOperator, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ inner_conj_symm _ _)

theorem isSymmetric_gramOperator : (gramOperator π hπ : V →ₗ[𝕜] V).IsSymmetric := fun v w ↦ by
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_gramOperator_left, inner_gramOperator]

omit [CompleteSpace V] in

private theorem integrable_norm_sq (v : V) :
    Integrable (fun g ↦ ‖π g v‖ ^ 2) (haarProb G) :=
  ((continuous_norm.comp (hπ.clm_apply continuous_const)).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem inner_gramOperator_self (v : V) :
    ⟪gramOperator π hπ v, v⟫_𝕜 = ((∫ g, ‖π g v‖ ^ 2 ∂haarProb G : ℝ) : 𝕜) := by
  rw [inner_gramOperator_left, ← integral_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp [inner_self_eq_norm_sq_to_K]

theorem exists_pos_mul_norm_sq_le_re_inner_gramOperator :
    ∃ c : ℝ, 0 < c ∧ ∀ v : V, c * ‖v‖ ^ 2 ≤ re ⟪gramOperator π hπ v, v⟫_𝕜 := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_le_norm_map π hπ
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun v ↦ ?_⟩
  rw [inner_gramOperator_self, ofReal_re, ← mul_pow]
  have h := integral_mono (integrable_const ((c * ‖v‖) ^ 2)) (integrable_norm_sq π hπ v)
    fun g ↦ pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) (hbound g v) 2
  simpa using h

theorem re_inner_gramOperator_self_pos {v : V} (hv : v ≠ 0) :
    0 < re ⟪gramOperator π hπ v, v⟫_𝕜 := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_sq_le_re_inner_gramOperator π hπ
  exact (mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))).trans_le (hbound v)

@[simp]
theorem inner_gramOperator_map_map (g : G) (v w : V) :
    ⟪π g v, gramOperator π hπ (π g w)⟫_𝕜 = ⟪v, gramOperator π hπ w⟫_𝕜 := by
  rw [inner_gramOperator, inner_gramOperator]
  simpa only [map_mul, mul_apply_eq_comp] using
    integral_mul_right_eq_self (μ := haarProb G) (fun h ↦ ⟪π h v, π h w⟫_𝕜) g

@[simp]
theorem adjoint_comp_gramOperator_comp (g : G) :
    (ContinuousLinearMap.adjoint (π g)).comp ((gramOperator π hπ).comp (π g)) =
      gramOperator π hπ := by
  ext w
  apply ext_inner_left 𝕜
  intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_gramOperator_map_map]

@[simp]
theorem gramOperator_eq_one (hunitary : DedekindZetaZeroFree.TauCeti.ContRepresentation.IsUnitary π) :
    gramOperator π hπ = 1 := by
  let := NormedSpace.restrictScalars ℝ 𝕜 V
  let := IsScalarTower.restrictScalars ℝ 𝕜 V
  have hconst : gramFamily π hπ = ContinuousMap.const G 1 :=
    ContinuousMap.ext fun g ↦ hunitary.adjoint_comp_self g
  rw [gramOperator, hconst, haarAverage_const]

end ContRepresentation

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.IntegratedOperators
section









/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Compact/Integrated.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open _root_.ContRepresentation

open MeasureTheory

namespace DedekindZetaZeroFree.TauCeti

namespace ContRepresentation

section Conjugation

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def conjMap (h : G) : C(G, G) :=
  (ContinuousMap.mulLeft h⁻¹).comp (ContinuousMap.mulRight h)

private theorem conjMap_apply (h g : G) : conjMap h g = h⁻¹ * (g * h) :=
  (rfl)

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private theorem haarAverage_comp_conjMap {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedSpace ℝ W] [SMulCommClass ℝ 𝕜 W] (F : C(G, W)) (h : G) :
    haarAverage G (𝕜 := 𝕜) (F.comp (conjMap h)) = haarAverage G (𝕜 := 𝕜) F := by
  rw [conjMap, ← ContinuousMap.comp_assoc, haarAverage_comp_mulRight, haarAverage_comp_mulLeft]

end Conjugation

section Integrated

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [CompleteSpace V]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

include hπ

omit [CompleteSpace V] in

noncomputable def weightFamily (f : C(G, 𝕜)) : C(G, V →L[𝕜] V) where
  toFun g := f g • π g
  continuous_toFun := f.continuous.smul hπ

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V] [CompleteSpace V] in

@[simp]
private theorem weightFamily_apply (f : C(G, 𝕜)) (g : G) :
    weightFamily π hπ f g = f g • π g :=
  (rfl)

omit [CompleteSpace V] in

noncomputable def integratedOperator (f : C(G, 𝕜)) : V →L[𝕜] V :=
  haarAverage G (𝕜 := 𝕜) (weightFamily π hπ f)

theorem integratedOperator_apply (f : C(G, 𝕜)) (v : V) :
    integratedOperator π hπ f v = ∫ g, f g • π g v ∂haarProb G := by
  have h := (ContinuousLinearMap.apply 𝕜 V v).haarAverage_comp_comm (G := G)
    (weightFamily π hπ f)
  simp only [ContinuousLinearMap.apply_apply] at h
  rw [integratedOperator, ← h, haarAverage_apply]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, ContinuousLinearMap.apply_apply,
    weightFamily_apply, smul_apply]

omit [CompleteSpace V] in
@[simp]
theorem integratedOperator_zero : integratedOperator π hπ (0 : C(G, 𝕜)) = 0 := by
  have hzero : weightFamily π hπ (0 : C(G, 𝕜)) = 0 := by
    ext g v
    simp
  rw [integratedOperator, hzero]
  exact (haarAverage G (𝕜 := 𝕜) (V := V →L[𝕜] V)).map_zero

omit [CompleteSpace V] in
@[simp]
theorem integratedOperator_add (f₁ f₂ : C(G, 𝕜)) :
    integratedOperator π hπ (f₁ + f₂)
      = integratedOperator π hπ f₁ + integratedOperator π hπ f₂ := by
  have hadd : weightFamily π hπ (f₁ + f₂) = weightFamily π hπ f₁ + weightFamily π hπ f₂ := by
    ext g v
    simp [add_smul]
  rw [integratedOperator, integratedOperator, integratedOperator, hadd, map_add]

omit [CompleteSpace V] in
@[simp]
theorem integratedOperator_smul (c : 𝕜) (f : C(G, 𝕜)) :
    integratedOperator π hπ (c • f) = c • integratedOperator π hπ f := by
  have hsmul : weightFamily π hπ (c • f) = c • weightFamily π hπ f := by
    ext g v
    simp [mul_smul]
  rw [integratedOperator, integratedOperator, hsmul, map_smul]

omit [CompleteSpace V] in

noncomputable def integratedOperatorₗ : C(G, 𝕜) →ₗ[𝕜] V →L[𝕜] V where
  toFun := integratedOperator π hπ
  map_add' := integratedOperator_add π hπ
  map_smul' := integratedOperator_smul π hπ

omit [CompleteSpace V] in
@[simp]
theorem integratedOperatorₗ_apply (f : C(G, 𝕜)) :
    integratedOperatorₗ π hπ f = integratedOperator π hπ f :=
  (rfl)

noncomputable def conjOp (h : G) : (V →L[𝕜] V) →L[𝕜] V →L[𝕜] V :=
  (ContinuousLinearMap.compL 𝕜 V V V (π h⁻¹)).comp
    ((ContinuousLinearMap.compL 𝕜 V V V).flip (π h))

omit hπ [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V] [CompleteSpace V] in

private theorem conjOp_apply (h : G) (S : V →L[𝕜] V) :
    conjOp π h S = (π h⁻¹).comp (S.comp (π h)) := by
  simp [conjOp, ContinuousLinearMap.compL_apply]

variable {f : C(G, 𝕜)} (hf : ∀ g h : G, f (h * g * h⁻¹) = f g)

include hf

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ V]
  [SMulCommClass ℝ 𝕜 V] [CompleteSpace V] in

private theorem conjOp_comp_weightFamily (h : G) :
    (conjOp π h : C(V →L[𝕜] V, V →L[𝕜] V)).comp (weightFamily π hπ f)
      = (weightFamily π hπ f).comp (conjMap h) := by
  ext g v
  have hclass : f (h⁻¹ * (g * h)) = f g := by
    have := hf g h⁻¹
    rwa [inv_inv, mul_assoc] at this
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, conjOp_apply,
    ContinuousLinearMap.comp_apply, weightFamily_apply, conjMap_apply, hclass, smul_apply,
    map_smul, map_mul π, mul_apply_eq_comp]

private theorem conjOp_integratedOperator (h : G) :
    conjOp π h (integratedOperator π hπ f) = integratedOperator π hπ f := by
  rw [integratedOperator, ← ContinuousLinearMap.haarAverage_comp_comm,
    conjOp_comp_weightFamily π hπ hf h, haarAverage_comp_conjMap]

theorem integratedOperator_comp (h : G) :
    (integratedOperator π hπ f).comp (π h) = (π h).comp (integratedOperator π hπ f) := by
  have hconj := conjOp_integratedOperator π hπ hf h
  rw [conjOp_apply] at hconj
  have hid : (π h).comp (π h⁻¹) = ContinuousLinearMap.id 𝕜 V := by
    rw [← ContinuousLinearMap.mul_def, ← map_mul, mul_inv_cancel, map_one,
      ContinuousLinearMap.one_def]
  calc (integratedOperator π hπ f).comp (π h)
      = (ContinuousLinearMap.id 𝕜 V).comp ((integratedOperator π hπ f).comp (π h)) := by
        rw [ContinuousLinearMap.id_comp]
    _ = ((π h).comp (π h⁻¹)).comp ((integratedOperator π hπ f).comp (π h)) := by rw [hid]
    _ = (π h).comp ((π h⁻¹).comp ((integratedOperator π hπ f).comp (π h))) :=
        ContinuousLinearMap.comp_assoc _ _ _
    _ = (π h).comp (integratedOperator π hπ f) := by rw [hconj]

noncomputable def integratedIntertwiner : ContIntertwiningMap π π where
  __ := integratedOperator π hπ f
  isIntertwining' h := integratedOperator_comp π hπ hf h

@[simp]
theorem toContinuousLinearMap_integratedIntertwiner :
    (integratedIntertwiner π hπ hf).toContinuousLinearMap = integratedOperator π hπ f :=
  (rfl)

end Integrated

section Trace

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [FiniteDimensional 𝕜 V]

local instance instCompleteSpaceIntegrated : CompleteSpace V :=
  FiniteDimensional.complete 𝕜 V

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

include hπ

theorem trace_integratedOperator (f : C(G, 𝕜)) :
    LinearMap.trace 𝕜 V (integratedOperator π hπ f : V →ₗ[𝕜] V)
      = ∫ g, f g * character π hπ g ∂haarProb G := by
  have h := (traceCLM 𝕜 V).haarAverage_comp_comm (G := G) (weightFamily π hπ f)
  rw [← traceCLM_apply, integratedOperator, ← h, haarAverage_apply]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, weightFamily_apply, map_smul,
    traceCLM_apply, smul_eq_mul, character_apply]

variable [IsAlgClosed 𝕜] {f : C(G, 𝕜)} (hf : ∀ g h : G, f (h * g * h⁻¹) = f g)

include hf

theorem integratedOperator_eq_smul_id
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    integratedOperator π hπ f
      = ((Module.finrank 𝕜 V : 𝕜)⁻¹ * ∫ g, f g * character π hπ g ∂haarProb G) •
        ContinuousLinearMap.id 𝕜 V := by
  have hdim : (Module.finrank 𝕜 V : 𝕜) ≠ 0 :=
    Representation.IsIrreducible.natCast_finrank_ne_zero hirr
  have h := π.eq_finrank_inv_mul_trace_smul_id_of_isIrreducible hdim hirr
    (integratedIntertwiner π hπ hf)
  rwa [toContinuousLinearMap_integratedIntertwiner, trace_integratedOperator] at h

theorem integratedOperator_eq_zero
    (hirr : Representation.IsIrreducible π.toRepresentation)
    (hzero : ∫ g, f g * character π hπ g ∂haarProb G = 0) :
    integratedOperator π hπ f = 0 := by
  rw [integratedOperator_eq_smul_id π hπ hf hirr, hzero, mul_zero, zero_smul]

end Trace

end ContRepresentation

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.SchurOrthogonality
section








/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Compact/SchurOrthogonality.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open MeasureTheory
open scoped InnerProductSpace
open scoped MonoidAlgebra

open DedekindZetaZeroFree.TauCeti DedekindZetaZeroFree.TauCeti.ContRepresentation

namespace ContRepresentation

section Average

variable {𝕜 G V : Type*} [RCLike 𝕜] [IsAlgClosed 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [FiniteDimensional 𝕜 V]

local instance instCompleteSpaceSchurAverage : CompleteSpace V :=
  FiniteDimensional.complete 𝕜 V

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

theorem averageOperator_eq_finrank_inv_mul_trace_smul_id
    (hirr : Representation.IsIrreducible π.toRepresentation) (T : V →L[𝕜] V) :
    averageOperator π hπ π hπ T =
      ((Module.finrank 𝕜 V : 𝕜)⁻¹ * LinearMap.trace 𝕜 V (T : V →ₗ[𝕜] V)) •
        ContinuousLinearMap.id 𝕜 V := by
  have hdim : (Module.finrank 𝕜 V : 𝕜) ≠ 0 :=
    Representation.IsIrreducible.natCast_finrank_ne_zero hirr
  have h := π.eq_finrank_inv_mul_trace_smul_id_of_isIrreducible hdim hirr
    (averageIntertwiner π hπ π hπ T)
  rwa [toContinuousLinearMap_averageIntertwiner, trace_averageOperator] at h

end Average

section Orthogonality

variable {𝕜 G V : Type*} [RCLike 𝕜] [IsAlgClosed 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [FiniteDimensional 𝕜 V]

local instance instCompleteSpaceSchurOrthogonality : CompleteSpace V :=
  FiniteDimensional.complete 𝕜 V

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

theorem schur_orthogonality_self (hunitary : IsUnitary π)
    (hirr : Representation.IsIrreducible π.toRepresentation) (v₁ w₁ v₂ w₂ : V) :
    ⟪matrixCoeffLp π hπ v₁ w₁, matrixCoeffLp π hπ v₂ w₂⟫_𝕜 =
      (Module.finrank 𝕜 V : 𝕜)⁻¹ *
        ((starRingEnd 𝕜) ⟪v₁, v₂⟫_𝕜 * ⟪w₁, w₂⟫_𝕜) := by
  rw [inner_matrixCoeffLp_eq_inner_averageOperator π hπ π hπ hunitary,
    averageOperator_eq_finrank_inv_mul_trace_smul_id π hπ hirr,
    smul_apply, ContinuousLinearMap.id_apply, InnerProductSpace.trace_rankOne, inner_smul_right]
  rw [← inner_conj_symm v₂ v₁]
  ring

theorem schur_orthogonality_basis (hunitary : IsUnitary π)
    (hirr : Representation.IsIrreducible π.toRepresentation)
    {d : ℕ} (e : OrthonormalBasis (Fin d) 𝕜 V) (i j k l : Fin d) :
    ⟪matrixCoeffLp π hπ (e j) (e i), matrixCoeffLp π hπ (e l) (e k)⟫_𝕜 =
      (d : 𝕜)⁻¹ *
        ((if j = l then (1 : 𝕜) else 0) * (if i = k then (1 : 𝕜) else 0)) := by
  rw [schur_orthogonality_self π hπ hunitary hirr]
  rw [Module.finrank_eq_card_basis e.toBasis, Fintype.card_fin]
  simp only [orthonormal_iff_ite.mp e.orthonormal]
  split_ifs <;> simp_all

end Orthogonality

end ContRepresentation

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.Characters.Orthogonality
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Compact/Character/Basic.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open MeasureTheory
open scoped InnerProductSpace

open DedekindZetaZeroFree.TauCeti DedekindZetaZeroFree.TauCeti.ContRepresentation

namespace ContRepresentation

section CharacterLp

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

noncomputable def characterLp (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    Lp 𝕜 2 (haarProb G) :=
  ContinuousMap.toLp 2 (haarProb G) 𝕜 (character π hπ)

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

theorem characterLp_def :
    characterLp π hπ = ContinuousMap.toLp 2 (haarProb G) 𝕜 (character π hπ) :=
  (rfl)

end CharacterLp

section CompactGroup

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

theorem inner_characterLp_eq_sum (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (e : OrthonormalBasis ι 𝕜 V)
    (f : OrthonormalBasis κ 𝕜 W) :
    ⟪characterLp π hπ, characterLp ρ hρ⟫_𝕜 =
      ∑ i, ∑ k, ⟪matrixCoeffLp ρ hρ (f k) (f k), matrixCoeffLp π hπ (e i) (e i)⟫_𝕜 := by

  have hstar :
      ⟪ContinuousMap.toLp 2 (haarProb G) 𝕜 (star (character ρ hρ)),
        ContinuousMap.toLp 2 (haarProb G) 𝕜 (star (character π hπ))⟫_𝕜 =
      ⟪characterLp π hπ, characterLp ρ hρ⟫_𝕜 := by
    simp [characterLp_def, ContinuousMap.inner_toLp, mul_comm]
  rw [star_character ρ hρ f, star_character π hπ e, map_sum, map_sum] at hstar
  simp only [← matrixCoeffLp_def, sum_inner, inner_sum] at hstar
  rw [← hstar, Finset.sum_comm]

end CompactGroup

section Orthogonality

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [NormedSpace ℝ W] [SMulCommClass ℝ 𝕜 W]
  [FiniteDimensional 𝕜 W]

local instance instCompleteSpaceCharacterDomain : CompleteSpace V :=
  FiniteDimensional.complete 𝕜 V

local instance instCompleteSpaceCharacterCodomain : CompleteSpace W :=
  FiniteDimensional.complete 𝕜 W

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

theorem character_orthonormal_self [IsAlgClosed 𝕜] (hunitary : IsUnitary π)
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    ⟪characterLp π hπ, characterLp π hπ⟫_𝕜 = 1 := by
  classical
  let : Representation.IsIrreducible π.toRepresentation := hirr
  have hd : (Module.finrank 𝕜 V : 𝕜) ≠ 0 :=
    Representation.IsIrreducible.natCast_finrank_ne_zero hirr
  set e := stdOrthonormalBasis 𝕜 V

  have hrow : ∀ i, ∑ k, ⟪matrixCoeffLp π hπ (e k) (e k), matrixCoeffLp π hπ (e i) (e i)⟫_𝕜 =
      (Module.finrank 𝕜 V : 𝕜)⁻¹ := by
    intro i
    simp only [π.schur_orthogonality_basis hπ hunitary hirr e]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp
  rw [inner_characterLp_eq_sum π hπ π hπ e e, Finset.sum_congr rfl fun i _ ↦ hrow i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd]

omit [NormedSpace ℝ W] [SMulCommClass ℝ 𝕜 W] in

theorem character_orthonormal_distinct (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ)
    (hunitary : IsUnitary π)
    (hdistinct : ∀ f : ContIntertwiningMap ρ π, f.toContinuousLinearMap = 0) :
    ⟪characterLp π hπ, characterLp ρ hρ⟫_𝕜 = 0 := by
  rw [inner_characterLp_eq_sum π hπ ρ hρ (stdOrthonormalBasis 𝕜 V) (stdOrthonormalBasis 𝕜 W)]
  simp [schur_orthogonality_distinct ρ hρ π hπ hunitary hdistinct]

end Orthogonality

end ContRepresentation

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.UnitaryRepresentativeFunctions
section








/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Compact/UnitaryModel.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open MeasureTheory RCLike DedekindZetaZeroFree.TauCeti DedekindZetaZeroFree.TauCeti.ContRepresentation
open scoped InnerProductSpace

namespace ContRepresentation

section Unitarization

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

local instance instCompleteSpaceUnitaryModel : CompleteSpace V :=
  FiniteDimensional.complete 𝕜 V

theorem exists_isUnitary_congr (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    ∃ e : V ≃L[𝕜] V, IsUnitary (congr e π) := by
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_inner_map_map (π.gramOperator hπ)
    (π.isSymmetric_gramOperator hπ) fun _ hv ↦ π.re_inner_gramOperator_self_pos hπ hv

  have hA' : ∀ x y : V, ⟪A x, π.gramOperator hπ (A y)⟫_𝕜 = ⟪x, y⟫_𝕜 := fun x y ↦ by
    rw [← inner_conj_symm, hA, inner_conj_symm]
  have hunitary : ∀ (g : G) (x y : V), ⟪congr A.symm π g x, congr A.symm π g y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
    intro g x y
    rw [congr_apply, congr_apply, ContinuousLinearEquiv.symm_symm,
      ← hA' (A.symm (π g (A x))) (A.symm (π g (A y))), ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, π.inner_gramOperator_map_map hπ, hA']
  exact ⟨A.symm, (isUnitary_iff_norm_map _).mpr fun g ↦
    (LinearMap.norm_map_iff_inner_map_map _).mpr (hunitary g)⟩

end Unitarization

end ContRepresentation

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.InvariantProjection
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Compact/Invariants.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open MeasureTheory DedekindZetaZeroFree.TauCeti DedekindZetaZeroFree.TauCeti.ContRepresentation

namespace ContRepresentation

section Projection

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [CompleteSpace V]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

include hπ

noncomputable def orbitMap (v : V) : C(G, V) :=
  ⟨fun g ↦ π g v, (ContinuousLinearMap.apply 𝕜 V v).continuous.comp hπ⟩

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V] [CompleteSpace V] in

@[simp]
private theorem orbitMap_apply (v : V) (g : G) : orbitMap π hπ v g = π g v :=
  (rfl)

noncomputable def haarAverageMap : V →L[𝕜] V :=
  integratedOperator π hπ 1

theorem haarAverageMap_apply (v : V) :
    haarAverageMap π hπ v = ∫ g, π g v ∂haarProb G := by
  rw [haarAverageMap, integratedOperator_apply]
  simp

private theorem haarAverageMap_apply_eq_haarAverage (v : V) :
    haarAverageMap π hπ v = haarAverage G (𝕜 := 𝕜) (orbitMap π hπ v) := by
  rw [haarAverageMap_apply, haarAverage_apply]
  simp

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ V]
  [SMulCommClass ℝ 𝕜 V] [CompleteSpace V] in

private theorem orbitMap_comp_mulLeft (h : G) (v : V) :
    (orbitMap π hπ v).comp (ContinuousMap.mulLeft h)
      = (π h : C(V, V)).comp (orbitMap π hπ v) := by
  ext g
  simp [map_mul, mul_apply_eq_comp]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ V]
  [SMulCommClass ℝ 𝕜 V] [CompleteSpace V] in

private theorem orbitMap_comp_mulRight (h : G) (v : V) :
    (orbitMap π hπ v).comp (ContinuousMap.mulRight h) = orbitMap π hπ (π h v) := by
  ext g
  simp [map_mul, mul_apply_eq_comp]

@[simp]
theorem comp_haarAverageMap (h : G) :
    (π h).comp (haarAverageMap π hπ) = haarAverageMap π hπ := by
  ext v
  calc π h (haarAverageMap π hπ v)
      = haarAverage G (𝕜 := 𝕜) ((π h : C(V, V)).comp (orbitMap π hπ v)) := by
        rw [haarAverageMap_apply_eq_haarAverage, ContinuousLinearMap.haarAverage_comp_comm]
    _ = haarAverage G (𝕜 := 𝕜) (orbitMap π hπ v) := by
        rw [← orbitMap_comp_mulLeft, haarAverage_comp_mulLeft]
    _ = haarAverageMap π hπ v := (haarAverageMap_apply_eq_haarAverage π hπ v).symm

@[simp]
theorem comp_haarAverageMap_apply (h : G) (v : V) :
    π h (haarAverageMap π hπ v) = haarAverageMap π hπ v :=
  DFunLike.congr_fun (comp_haarAverageMap π hπ h) v

@[simp]
theorem haarAverageMap_comp (h : G) :
    (haarAverageMap π hπ).comp (π h) = haarAverageMap π hπ := by
  ext v
  calc haarAverageMap π hπ (π h v)
      = haarAverage G (𝕜 := 𝕜) ((orbitMap π hπ v).comp (ContinuousMap.mulRight h)) := by
        rw [orbitMap_comp_mulRight, haarAverageMap_apply_eq_haarAverage]
    _ = haarAverage G (𝕜 := 𝕜) (orbitMap π hπ v) := haarAverage_comp_mulRight G _ _
    _ = haarAverageMap π hπ v := (haarAverageMap_apply_eq_haarAverage π hπ v).symm

@[simp]
theorem haarAverageMap_comp_apply (h : G) (v : V) :
    haarAverageMap π hπ (π h v) = haarAverageMap π hπ v :=
  DFunLike.congr_fun (haarAverageMap_comp π hπ h) v

theorem haarAverageMap_invariant (v : V) : haarAverageMap π hπ v ∈ π.invariants :=
  fun h ↦ comp_haarAverageMap_apply π hπ h v

@[simp]
theorem haarAverageMap_id {v : V} (hv : v ∈ π.invariants) :
    haarAverageMap π hπ v = v := by
  have hconst : ∀ g : G, π g v = v := hv
  rw [haarAverageMap_apply]
  simp [hconst]

theorem isProj_haarAverageMap :
    LinearMap.IsProj π.invariants (haarAverageMap π hπ : V →ₗ[𝕜] V) where
  map_mem := haarAverageMap_invariant π hπ
  map_id _ hv := haarAverageMap_id π hπ hv

@[simp]
theorem haarAverageMap_comp_self :
    (haarAverageMap π hπ).comp (haarAverageMap π hπ) = haarAverageMap π hπ :=
  ContinuousLinearMap.coe_injective (isProj_haarAverageMap π hπ).isIdempotentElem

@[simp]
theorem range_haarAverageMap :
    LinearMap.range (haarAverageMap π hπ : V →ₗ[𝕜] V) = π.invariants :=
  (isProj_haarAverageMap π hπ).range

end Projection

section Trace

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [FiniteDimensional 𝕜 V]

local instance instCompleteSpaceInvariants : CompleteSpace V :=
  FiniteDimensional.complete 𝕜 V

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

include hπ

theorem trace_haarAverageMap :
    LinearMap.trace 𝕜 V (haarAverageMap π hπ : V →ₗ[𝕜] V)
      = ∫ g, character π hπ g ∂haarProb G := by
  rw [haarAverageMap, trace_integratedOperator]
  simp

theorem integral_character_eq_finrank_invariants :
    ∫ g, character π hπ g ∂haarProb G = (Module.finrank 𝕜 π.invariants : 𝕜) := by
  rw [← trace_haarAverageMap π hπ, (isProj_haarAverageMap π hπ).trace]

theorem integral_character_eq_zero_iff :
    ∫ g, character π hπ g ∂haarProb G = 0 ↔ π.invariants = ⊥ := by
  rw [integral_character_eq_finrank_invariants π hπ, Nat.cast_eq_zero,
    Submodule.finrank_eq_zero]

end Trace

end ContRepresentation

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.Convolution
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/









/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/Compact/Convolution.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: retain only the generic compact-group density slice; adapt imports and visibility.
The selected declarations are adapted to the current module interface.
License: repository root LICENSE (Apache-2.0).
-/



open MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

namespace DedekindZetaZeroFree.TauCeti

section CompactGroup

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private theorem norm_toLp_le (F : C(G, 𝕜)) :
    ‖ContinuousMap.toLp (E := 𝕜) 2 (haarProb G) 𝕜 F‖ ≤ ‖F‖ := by
  have hmass : measureUnivNNReal (haarProb G) = 1 :=
    ENNReal.coe_inj.1 (by simp [coe_measureUnivNNReal])
  have hop : ‖(ContinuousMap.toLp (E := 𝕜) 2 (haarProb G) 𝕜)‖ ≤ 1 := by
    simpa [hmass] using ContinuousMap.toLp_norm_le (E := 𝕜) (p := 2) (𝕜 := 𝕜) (haarProb G)
  calc ‖ContinuousMap.toLp (E := 𝕜) 2 (haarProb G) 𝕜 F‖
      ≤ ‖(ContinuousMap.toLp (E := 𝕜) 2 (haarProb G) 𝕜)‖ * ‖F‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖F‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg F)
    _ = ‖F‖ := one_mul _

private theorem inner_toLp_left (F : C(G, 𝕜)) (f : Lp 𝕜 2 (haarProb G)) :
    ⟪ContinuousMap.toLp 2 (haarProb G) 𝕜 F, f⟫_𝕜
      = ∫ x, (starRingEnd 𝕜) (F x) * f x ∂(haarProb G) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := 𝕜) (p := 2) (haarProb G) (𝕜 := 𝕜) F] with x hx
  rw [hx, RCLike.inner_apply]
  ring

noncomputable def convSectionCM (k : C(G, 𝕜)) : C(G, C(G, 𝕜)) :=
  ContinuousMap.curry
    (star (k.comp ⟨fun p : G × G => p.1 * p.2⁻¹, continuous_fst.mul continuous_snd.inv⟩))

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem convSectionCM_apply (k : C(G, 𝕜)) (x y : G) :
    convSectionCM k x y = (starRingEnd 𝕜) (k (x * y⁻¹)) :=
  (rfl)

omit [MeasurableSpace G] [BorelSpace G] in
private theorem norm_convSectionCM_le (k : C(G, 𝕜)) (x : G) : ‖convSectionCM k x‖ ≤ ‖k‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg k)).2 fun y => by
    rw [convSectionCM_apply, RCLike.norm_conj]
    exact k.norm_coe_le_norm _

noncomputable def convSection (k : C(G, 𝕜)) : C(G, Lp 𝕜 2 (haarProb G)) :=
  ⟨fun x => ContinuousMap.toLp 2 (haarProb G) 𝕜 (convSectionCM k x),
    (ContinuousMap.toLp (E := 𝕜) 2 (haarProb G) 𝕜).continuous.comp (convSectionCM k).continuous⟩

private theorem convSection_apply (k : C(G, 𝕜)) (x : G) :
    convSection k x = ContinuousMap.toLp 2 (haarProb G) 𝕜 (convSectionCM k x) :=
  (rfl)

private theorem norm_convSection_le (k : C(G, 𝕜)) (x : G) : ‖convSection k x‖ ≤ ‖k‖ :=
  (norm_toLp_le _).trans (norm_convSectionCM_le k x)

noncomputable def convolutionₗ (k : C(G, 𝕜)) : Lp 𝕜 2 (haarProb G) →ₗ[𝕜] C(G, 𝕜) where
  toFun f := ⟨fun x => ⟪convSection k x, f⟫_𝕜, (convSection k).continuous.inner continuous_const⟩
  map_add' f₁ f₂ := by ext x; exact inner_add_right (convSection k x) f₁ f₂
  map_smul' c f := by ext x; exact inner_smul_right (convSection k x) f c

theorem norm_convolutionₗ_le (k : C(G, 𝕜)) (f : Lp 𝕜 2 (haarProb G)) :
    ‖convolutionₗ k f‖ ≤ ‖k‖ * ‖f‖ :=
  (ContinuousMap.norm_le _ (by positivity)).2 fun x =>
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_convSection_le k x) (norm_nonneg f))

noncomputable def convolutionCLM (k : C(G, 𝕜)) : Lp 𝕜 2 (haarProb G) →L[𝕜] C(G, 𝕜) :=
  LinearMap.mkContinuous (convolutionₗ k) ‖k‖ (norm_convolutionₗ_le k)

private theorem convolutionCLM_apply_apply' (k : C(G, 𝕜)) (f : Lp 𝕜 2 (haarProb G)) (x : G) :
    convolutionCLM k f x = ⟪convSection k x, f⟫_𝕜 :=
  (rfl)

theorem convolutionCLM_apply_apply (k : C(G, 𝕜)) (f : Lp 𝕜 2 (haarProb G)) (x : G) :
    convolutionCLM k f x = ∫ y, k (x * y⁻¹) * f y ∂(haarProb G) := by
  rw [convolutionCLM_apply_apply', convSection_apply, inner_toLp_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [convSectionCM_apply, RCLike.conj_conj]

theorem convolutionCLM_toLp_apply (k f : C(G, 𝕜)) (x : G) :
    convolutionCLM k (ContinuousMap.toLp 2 (haarProb G) 𝕜 f) x
      = ∫ z, k z * f (z⁻¹ * x) ∂(haarProb G) := by
  set F : G → 𝕜 := fun y => k (x * y⁻¹) * f y with hFdef
  have hcoe : convolutionCLM k (ContinuousMap.toLp 2 (haarProb G) 𝕜 f) x
      = ∫ y, F y ∂(haarProb G) := by
    rw [convolutionCLM_apply_apply]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := 𝕜) (p := 2) (haarProb G) (𝕜 := 𝕜) f] with y hy
    rw [hy]
  rw [hcoe]
  calc ∫ y, F y ∂(haarProb G)
      = ∫ z, F (z * x) ∂(haarProb G) := (integral_mul_right_eq_self F x).symm
    _ = ∫ z, F (z⁻¹ * x) ∂(haarProb G) :=
        (integral_inv_eq_self (fun w => F (w * x)) (haarProb G)).symm
    _ = ∫ z, k z * f (z⁻¹ * x) ∂(haarProb G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        have hz : x * (z⁻¹ * x)⁻¹ = z := by group
        rw [hFdef]
        simp only [hz]

theorem convolutionCLM_toLp_sub_apply (k f : C(G, 𝕜))
    (hk : ∫ g, k g ∂(haarProb G) = 1) (x : G) :
    convolutionCLM k (ContinuousMap.toLp 2 (haarProb G) 𝕜 f) x - f x
      = ∫ z, k z * (f (z⁻¹ * x) - f x) ∂(haarProb G) := by
  have h₁ : Integrable (fun z : G => k z * f (z⁻¹ * x)) (haarProb G) :=
    integrable_continuousMap G
      (⟨fun z => k z * f (z⁻¹ * x),
        k.continuous.mul (f.continuous.comp (continuous_id.inv.mul continuous_const))⟩ :
        C(G, 𝕜))
  have h₂ : Integrable (fun z : G => k z * f x) (haarProb G) :=
    (integrable_continuousMap G k).mul_const _
  rw [convolutionCLM_toLp_apply]
  have hsplit : ∫ z, k z * (f (z⁻¹ * x) - f x) ∂(haarProb G)
      = (∫ z, k z * f (z⁻¹ * x) ∂(haarProb G)) - ∫ z, k z * f x ∂(haarProb G) := by
    simp_rw [mul_sub]
    exact integral_sub h₁ h₂
  rw [hsplit, integral_mul_const, hk, one_mul]

theorem norm_convolutionCLM_apply_le (k : C(G, 𝕜)) (f : Lp 𝕜 2 (haarProb G)) :
    ‖convolutionCLM k f‖ ≤ ‖k‖ * ‖f‖ :=
  norm_convolutionₗ_le k f

noncomputable def convolutionOperator (k : C(G, 𝕜)) :
    Lp 𝕜 2 (haarProb G) →L[𝕜] Lp 𝕜 2 (haarProb G) :=
  (ContinuousMap.toLp 2 (haarProb G) 𝕜).comp (convolutionCLM k)

theorem convolutionOperator_apply (k : C(G, 𝕜)) (f : Lp 𝕜 2 (haarProb G)) :
    convolutionOperator k f = ContinuousMap.toLp 2 (haarProb G) 𝕜 (convolutionCLM k f) :=
  (rfl)

theorem coeFn_convolutionOperator (k : C(G, 𝕜)) (f : Lp 𝕜 2 (haarProb G)) :
    convolutionOperator k f =ᵐ[haarProb G] convolutionCLM k f :=
  ContinuousMap.coeFn_toLp (E := 𝕜) (p := 2) (haarProb G) (𝕜 := 𝕜) _

noncomputable def weightedSectionsCM (k H : C(G, 𝕜)) : C(G, C(G, 𝕜)) :=
  ⟨fun x => H x • convSectionCM k x, H.continuous.smul (convSectionCM k).continuous⟩

noncomputable def weightedSections (k H : C(G, 𝕜)) : C(G, Lp 𝕜 2 (haarProb G)) :=
  ⟨fun x => H x • convSection k x, H.continuous.smul (convSection k).continuous⟩

private theorem integrable_weightedSectionsCM (k H : C(G, 𝕜)) :
    Integrable (fun x => H x • convSectionCM k x) (haarProb G) :=
  integrable_continuousMap G (weightedSectionsCM k H)

private theorem integrable_weightedSections (k H : C(G, 𝕜)) :
    Integrable (fun x => H x • convSection k x) (haarProb G) :=
  integrable_continuousMap G (weightedSections k H)

private theorem integral_weightedSections (k H : C(G, 𝕜)) :
    ∫ x, H x • convSection k x ∂(haarProb G)
      = ContinuousMap.toLp 2 (haarProb G) 𝕜
          (∫ x, H x • convSectionCM k x ∂(haarProb G)) := by
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_weightedSectionsCM k H)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_smul, convSection_apply]

private theorem integral_weightedSectionsCM_apply (k H : C(G, 𝕜)) (y : G) :
    (∫ x, H x • convSectionCM k x ∂(haarProb G)) y
      = ∫ x, H x * (starRingEnd 𝕜) (k (x * y⁻¹)) ∂(haarProb G) := by
  have hcomm := (ContinuousMap.evalCLM (R := 𝕜) (M := 𝕜) y).integral_comp_comm
    (integrable_weightedSectionsCM k H)
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, convSectionCM_apply,
    smul_eq_mul] at hcomm
  exact hcomm.symm

private theorem inner_convolutionOperator_toLp (k : C(G, 𝕜)) (f : Lp 𝕜 2 (haarProb G))
    (H : C(G, 𝕜)) :
    ⟪convolutionOperator k f, ContinuousMap.toLp 2 (haarProb G) 𝕜 H⟫_𝕜
      = ⟪f, ∫ x, H x • convSection k x ∂(haarProb G)⟫_𝕜 := by
  rw [convolutionOperator_apply, inner_toLp_left,
    ← integral_inner (integrable_weightedSections k H) f]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := 𝕜) (p := 2) (haarProb G) (𝕜 := 𝕜) H] with x hx
  rw [hx, convolutionCLM_apply_apply', inner_smul_right, ← inner_conj_symm f (convSection k x),
    mul_comm]

theorem isSelfAdjoint_convolutionOperator (k : C(G, 𝕜))
    (hk : ∀ g : G, k g⁻¹ = (starRingEnd 𝕜) (k g)) :
    IsSelfAdjoint (convolutionOperator k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f h
  have key : ∀ H : C(G, 𝕜),
      ⟪convolutionOperator k f, ContinuousMap.toLp 2 (haarProb G) 𝕜 H⟫_𝕜
        = ⟪f, convolutionOperator k (ContinuousMap.toLp 2 (haarProb G) 𝕜 H)⟫_𝕜 := by
    intro H
    rw [inner_convolutionOperator_toLp, integral_weightedSections, convolutionOperator_apply]
    congr 2
    ext y
    rw [integral_weightedSectionsCM_apply, convolutionCLM_apply_apply]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := 𝕜) (p := 2) (haarProb G) (𝕜 := 𝕜) H] with x hx
    have hsym : (starRingEnd 𝕜) (k (x * y⁻¹)) = k (y * x⁻¹) := by
      rw [← hk (x * y⁻¹), mul_inv_rev, inv_inv]
    rw [hx, hsym, mul_comm]
  have hcont₁ : Continuous fun u : Lp 𝕜 2 (haarProb G) => ⟪convolutionOperator k f, u⟫_𝕜 :=
    continuous_const.inner continuous_id
  have hcont₂ : Continuous fun u : Lp 𝕜 2 (haarProb G) => ⟪f, convolutionOperator k u⟫_𝕜 :=
    continuous_const.inner (convolutionOperator k).continuous
  exact congrFun
    ((ContinuousMap.toLp_denseRange (E := 𝕜) (p := 2) (haarProb G) 𝕜
      (by simp)).equalizer hcont₁ hcont₂ (funext key)) h

theorem convolutionCLM_compMeasurePreserving_mul_right (k : C(G, 𝕜))
    (f : Lp 𝕜 2 (haarProb G)) (g₀ x : G) :
    convolutionCLM k
        (Lp.compMeasurePreserving (· * g₀) (measurePreserving_mul_right (haarProb G) g₀) f) x
      = convolutionCLM k f (x * g₀) := by
  have hg : ∀ y : G, x * g₀ * (y * g₀)⁻¹ = x * y⁻¹ := fun y => by group
  rw [convolutionCLM_apply_apply, convolutionCLM_apply_apply,
    ← integral_mul_right_eq_self (fun y => k (x * g₀ * y⁻¹) * (f : G → 𝕜) y) g₀]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (E := 𝕜) (p := 2) f
    (measurePreserving_mul_right (haarProb G) g₀)] with y hy
  rw [hy, hg y]
  rfl

theorem convolutionOperator_compMeasurePreserving_mul_right (k : C(G, 𝕜))
    (f : Lp 𝕜 2 (haarProb G)) (g₀ : G) :
    convolutionOperator k
        (Lp.compMeasurePreserving (· * g₀) (measurePreserving_mul_right (haarProb G) g₀) f)
      = Lp.compMeasurePreserving (· * g₀) (measurePreserving_mul_right (haarProb G) g₀)
          (convolutionOperator k f) := by
  have hqmp := (measurePreserving_mul_right (haarProb G) g₀).quasiMeasurePreserving
  rw [Lp.ext_iff]
  refine (coeFn_convolutionOperator k _).trans ?_
  refine Filter.EventuallyEq.symm (((Lp.coeFn_compMeasurePreserving (E := 𝕜) (p := 2)
    (convolutionOperator k f) (measurePreserving_mul_right (haarProb G) g₀)).trans
      (hqmp.ae_eq_comp (coeFn_convolutionOperator k f))).trans ?_)
  exact Filter.Eventually.of_forall fun y =>
    (convolutionCLM_compMeasurePreserving_mul_right k f g₀ y).symm

private theorem norm_convolutionCLM_apply_sub_apply_le (k : C(G, 𝕜)) (f : Lp 𝕜 2 (haarProb G))
    (x y : G) :
    ‖convolutionCLM k f x - convolutionCLM k f y‖
      ≤ ‖convSection k x - convSection k y‖ * ‖f‖ := by
  rw [convolutionCLM_apply_apply', convolutionCLM_apply_apply', ← inner_sub_left]
  exact norm_inner_le_norm _ _

noncomputable def convolutionUnitBallImage (k : C(G, 𝕜)) : Set (G →ᵇ 𝕜) :=
  (fun f : Lp 𝕜 2 (haarProb G) =>
      ContinuousMap.isometryEquivBoundedOfCompact G 𝕜 (convolutionCLM k f)) ''
    Metric.closedBall 0 1

private theorem convolutionUnitBallImage_apply_mem_closedBall (k : C(G, 𝕜)) (F : G →ᵇ 𝕜) (x : G)
    (hF : F ∈ convolutionUnitBallImage k) : F x ∈ Metric.closedBall (0 : 𝕜) ‖k‖ := by
  obtain ⟨f, hf, rfl⟩ := hF
  rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
  rw [ContinuousMap.isometryEquivBoundedOfCompact_apply,
    BoundedContinuousFunction.mkOfCompact_apply]
  refine ((convolutionCLM k f).norm_coe_le_norm x).trans ?_
  calc ‖convolutionCLM k f‖ ≤ ‖k‖ * ‖f‖ := norm_convolutionCLM_apply_le k f
    _ ≤ ‖k‖ * 1 := by gcongr
    _ = ‖k‖ := mul_one _

private theorem equicontinuous_convolutionUnitBallImage (k : C(G, 𝕜)) :
    Equicontinuous ((↑) : convolutionUnitBallImage k → G → 𝕜) := by
  intro x₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 ((convSection k).continuous.tendsto x₀) ε hε] with x hx
  rintro ⟨-, f, hf, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hf
  rw [dist_eq_norm] at hx ⊢
  calc ‖convolutionCLM k f x₀ - convolutionCLM k f x‖
      ≤ ‖convSection k x₀ - convSection k x‖ * ‖f‖ :=
        norm_convolutionCLM_apply_sub_apply_le k f x₀ x
    _ ≤ ‖convSection k x₀ - convSection k x‖ * 1 := by gcongr
    _ = ‖convSection k x - convSection k x₀‖ := by rw [mul_one, norm_sub_rev]
    _ < ε := hx

private theorem isCompact_closure_convolutionUnitBallImage (k : C(G, 𝕜)) :
    IsCompact (closure (convolutionUnitBallImage k)) :=
  BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0 : 𝕜) ‖k‖) _
    (convolutionUnitBallImage_apply_mem_closedBall k) (equicontinuous_convolutionUnitBallImage k)

theorem isCompactOperator_convolutionCLM (k : C(G, 𝕜)) :
    IsCompactOperator (convolutionCLM (G := G) k) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (convolutionCLM (G := G) k).toLinearMap one_pos).2
    ⟨(ContinuousMap.isometryEquivBoundedOfCompact G 𝕜).symm ''
        closure (convolutionUnitBallImage k),
      (isCompact_closure_convolutionUnitBallImage k).image
        (ContinuousMap.isometryEquivBoundedOfCompact G 𝕜).symm.continuous, ?_⟩
  rintro - ⟨f, hf, rfl⟩
  exact ⟨_, subset_closure ⟨f, hf, rfl⟩,
    (ContinuousMap.isometryEquivBoundedOfCompact G 𝕜).symm_apply_apply _⟩

theorem isCompactOperator_convolutionOperator (k : C(G, 𝕜)) :
    IsCompactOperator (convolutionOperator (G := G) k) :=
  (isCompactOperator_convolutionCLM k).clm_comp (ContinuousMap.toLp 2 (haarProb G) 𝕜)

theorem finiteDimensional_eigenspace_convolutionOperator (k : C(G, 𝕜)) {μ : 𝕜} (hμ : μ ≠ 0) :
    FiniteDimensional 𝕜 (Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (isCompactOperator_convolutionOperator k) μ hμ

theorem convolutionCLM_eq_zero_of_mem_eigenspace_zero (k : C(G, 𝕜))
    {f : Lp 𝕜 2 (haarProb G)}
    (hf : f ∈ Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap 0) :
    convolutionCLM k f = 0 := by
  rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, zero_smul] at hf
  refine ContinuousMap.toLp_injective (E := 𝕜) (𝕜 := 𝕜) (p := 2) (haarProb G) ?_
  rw [← convolutionOperator_apply, hf, map_zero]

theorem compMeasurePreserving_mul_right_mem_eigenspace_convolutionOperator (k : C(G, 𝕜)) (μ : 𝕜)
    (g₀ : G) {f : Lp 𝕜 2 (haarProb G)}
    (hf : f ∈ Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ) :
    Lp.compMeasurePreserving (· * g₀) (measurePreserving_mul_right (haarProb G) g₀) f ∈
      Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ := by
  rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe] at hf ⊢
  rw [convolutionOperator_compMeasurePreserving_mul_right, hf]
  exact (Lp.compMeasurePreservingₗ 𝕜 (· * g₀)
    (measurePreserving_mul_right (haarProb G) g₀)).map_smul μ f

theorem orthogonalComplement_iSup_eigenspaces_convolutionOperator_eq_bot (k : C(G, 𝕜))
    (hk : ∀ g : G, k g⁻¹ = (starRingEnd 𝕜) (k g)) :
    (⨆ μ : 𝕜, Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (isCompactOperator_convolutionOperator k)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_convolutionOperator k hk))

end CompactGroup

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.RegularRepresentation
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/










/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/Compact/RegularRepresentation.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: retain only the generic compact-group density slice; adapt imports and visibility.
The selected declarations are adapted to the current module interface.
License: repository root LICENSE (Apache-2.0).
-/



open MeasureTheory

namespace DedekindZetaZeroFree.TauCeti

section CompactGroup

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (𝕜 G) in

noncomputable def rightRegularLp : ContRepresentation 𝕜 G (Lp 𝕜 2 (haarProb G)) :=
  .ofMonoidHom
    { toFun g := (Lp.compMeasurePreservingₗᵢ 𝕜 (· * g)
        (measurePreserving_mul_right (haarProb G) g)).toContinuousLinearMap

      map_one' := ContinuousLinearMap.ext fun x => one_smul (MulOpposite G)ᵈᵐᵃ x
      map_mul' g h := ContinuousLinearMap.ext fun x => by
        have hfun : (fun y : G => y * (g * h)) = (fun y : G => y * h) ∘ (fun y : G => y * g) :=
          funext fun y => (mul_assoc y g h).symm
        simp only [mul_apply_eq_comp, hfun]
        exact Lp.compMeasurePreserving_comp_apply x (measurePreserving_mul_right (haarProb G) h)
          (measurePreserving_mul_right (haarProb G) g) }

theorem rightRegularLp_apply (g : G) (f : Lp 𝕜 2 (haarProb G)) :
    rightRegularLp 𝕜 G g f
      = Lp.compMeasurePreserving (· * g) (measurePreserving_mul_right (haarProb G) g) f :=
  (rfl)

theorem continuous_rightRegularLp_apply (f : Lp 𝕜 2 (haarProb G)) :
    Continuous fun g : G => rightRegularLp 𝕜 G g f := by
  have hg : Continuous fun g : G => ContinuousMap.mulRight (X := G) g :=
    (ContinuousMap.curry ⟨fun p : G × G => p.2 * p.1, continuous_snd.mul continuous_fst⟩).continuous
  simp only [rightRegularLp_apply]
  exact continuous_const.compMeasurePreservingLp hg _ (by simp)

end CompactGroup

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.EigenspaceRepresentation
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/







/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/Compact/EigenspaceRepresentation.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: retain only the generic compact-group density slice; adapt imports and visibility.
The selected declarations are adapted to the current module interface.
License: repository root LICENSE (Apache-2.0).
-/



open MeasureTheory
open scoped InnerProductSpace

namespace DedekindZetaZeroFree.TauCeti

section CompactGroup

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem convolutionCLM_rightRegularLp (k : C(G, 𝕜)) (f : Lp 𝕜 2 (haarProb G)) (g : G) :
    convolutionCLM k (rightRegularLp 𝕜 G g f)
      = (convolutionCLM k f).comp (.mulRight g) := by
  rw [rightRegularLp_apply]
  exact ContinuousMap.ext fun x => convolutionCLM_compMeasurePreserving_mul_right k f g x

theorem rightRegularLp_mem_eigenspace_convolutionOperator (k : C(G, 𝕜)) (μ : 𝕜) (g : G)
    {f : Lp 𝕜 2 (haarProb G)}
    (hf : f ∈ Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ) :
    rightRegularLp 𝕜 G g f ∈
      Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ := by
  rw [rightRegularLp_apply]
  exact compMeasurePreserving_mul_right_mem_eigenspace_convolutionOperator k μ g hf

noncomputable def convolutionEigenspaceRepresentation (k : C(G, 𝕜)) (μ : 𝕜) :
    ContRepresentation 𝕜 G
      (Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ) :=
  ContRepresentation.subrepresentation (rightRegularLp 𝕜 G) _
    fun g _ hf => rightRegularLp_mem_eigenspace_convolutionOperator k μ g hf

@[simp]
theorem coe_convolutionEigenspaceRepresentation_apply (k : C(G, 𝕜)) (μ : 𝕜) (g : G)
    (f : Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ) :
    ((convolutionEigenspaceRepresentation k μ g f : _) : Lp 𝕜 2 (haarProb G))
      = rightRegularLp 𝕜 G g (f : Lp 𝕜 2 (haarProb G)) :=
  ContRepresentation.coe_subrepresentation_apply g f

theorem continuous_convolutionEigenspaceRepresentation (k : C(G, 𝕜)) {μ : 𝕜} (hμ : μ ≠ 0) :
    Continuous (convolutionEigenspaceRepresentation k μ) := by
  have := finiteDimensional_eigenspace_convolutionOperator k hμ
  rw [continuous_clm_apply]
  intro f
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  simpa only [Function.comp_def, coe_convolutionEigenspaceRepresentation_apply] using
    continuous_rightRegularLp_apply (f : Lp 𝕜 2 (haarProb G))

theorem exists_smul_convolutionCLM_eq_star_matrixCoeff (k : C(G, 𝕜)) {μ : 𝕜} (hμ : μ ≠ 0) :
    ∃ y : Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ,
      ∀ f (hf : f ∈ Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ),
        μ⁻¹ • convolutionCLM k f
          = star (ContRepresentation.matrixCoeff (convolutionEigenspaceRepresentation k μ)
              (continuous_convolutionEigenspaceRepresentation k hμ) ⟨f, hf⟩ y) := by
  have := finiteDimensional_eigenspace_convolutionOperator k hμ
  have hπ := continuous_convolutionEigenspaceRepresentation k hμ
  obtain ⟨y, hy⟩ :
      ∃ y : Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ,
        ∀ h : Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ,
          ⟪y, h⟫_𝕜 = μ⁻¹ * convolutionCLM k (h : Lp 𝕜 2 (haarProb G)) 1 := by
    refine ⟨(InnerProductSpace.toDual 𝕜 _).symm
      (μ⁻¹ • ((ContinuousMap.evalCLM (R := 𝕜) (M := 𝕜) (1 : G)).comp
        ((convolutionCLM k).comp
          (Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ).subtypeL))),
      fun h => ?_⟩
    rw [InnerProductSpace.toDual_symm_apply]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.subtype_apply, ContinuousMap.evalCLM_apply, smul_eq_mul]
  refine ⟨y, fun f hf => ?_⟩
  ext g
  have hg : ⟪y, convolutionEigenspaceRepresentation k μ g ⟨f, hf⟩⟫_𝕜
      = μ⁻¹ * convolutionCLM k f g := by
    rw [hy, coe_convolutionEigenspaceRepresentation_apply, convolutionCLM_rightRegularLp]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mulRight, one_mul]
  rw [ContinuousMap.star_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ContRepresentation.matrixCoeff_apply, RCLike.star_def, inner_conj_symm, hg]

theorem isRepresentative_smul_convolutionCLM_of_mem_eigenspace (k : C(G, 𝕜)) {μ : 𝕜}
    {f : Lp 𝕜 2 (haarProb G)}
    (hf : f ∈ Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ) :
    IsRepresentative (μ⁻¹ • convolutionCLM k f) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [inv_zero, zero_smul]
    exact isRepresentative_zero 𝕜 G
  have := finiteDimensional_eigenspace_convolutionOperator k hμ
  obtain ⟨y, hy⟩ := exists_smul_convolutionCLM_eq_star_matrixCoeff k hμ
  rw [hy f hf]
  exact (isRepresentative_matrixCoeff _ _ _ _).star

theorem convolutionCLM_mem_representativeSubmodule_of_mem_iSup_eigenspace (k : C(G, 𝕜))
    {f : Lp 𝕜 2 (haarProb G)}
    (hf : f ∈ ⨆ μ : 𝕜, Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ) :
    convolutionCLM k f ∈ representativeSubmodule 𝕜 G := by
  refine Submodule.iSup_induction (motive := fun x => convolutionCLM k x ∈
    representativeSubmodule 𝕜 G) _ hf (fun μ x hx => ?_) (by rw [map_zero]; exact zero_mem _)
    fun x y hx hy => ?_
  · rcases eq_or_ne μ 0 with rfl | hμ
    · rw [convolutionCLM_eq_zero_of_mem_eigenspace_zero k hx]
      exact zero_mem _
    · have hsmul : convolutionCLM k x = μ • (μ⁻¹ • convolutionCLM k x) := by
        rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
      rw [hsmul]
      exact Submodule.smul_mem _ _ (mem_representativeSubmodule_of_isRepresentative
        (isRepresentative_smul_convolutionCLM_of_mem_eigenspace k hx))
  · rw [map_add]
    exact add_mem hx hy

theorem convolutionCLM_mem_closure_representativeSubmodule (k : C(G, 𝕜))
    (hk : ∀ g : G, k g⁻¹ = (starRingEnd 𝕜) (k g)) (f : Lp 𝕜 2 (haarProb G)) :
    convolutionCLM k f ∈ closure (representativeSubmodule 𝕜 G : Set C(G, 𝕜)) := by
  set S := ⨆ μ : 𝕜, Module.End.eigenspace (convolutionOperator (G := G) k).toLinearMap μ
  have htop : S.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.2
      (orthogonalComplement_iSup_eigenspaces_convolutionOperator_eq_bot k hk)
  have hf : f ∈ closure (S : Set (Lp 𝕜 2 (haarProb G))) := by
    rw [← Submodule.topologicalClosure_coe, htop]
    exact Submodule.mem_top
  refine closure_mono ?_
    (image_closure_subset_closure_image (convolutionCLM (G := G) k).continuous ⟨f, hf, rfl⟩)
  rintro - ⟨h, hh, rfl⟩
  exact convolutionCLM_mem_representativeSubmodule_of_mem_iSup_eigenspace k hh

end CompactGroup

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.ApproximateIdentity
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/Compact/ApproximateIdentity.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: retain only the generic compact-group density slice; adapt imports and visibility.
The selected declarations are adapted to the current module interface.
License: repository root LICENSE (Apache-2.0).
-/



open Filter MeasureTheory Set
open scoped ComplexOrder Pointwise Topology

namespace DedekindZetaZeroFree.TauCeti

section CompactGroup

variable {𝕜 E G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

noncomputable def leftTranslateCM (f : C(G, E)) : C(G, C(G, E)) :=
  ContinuousMap.curry
    (f.comp ⟨fun p : G × G => p.1⁻¹ * p.2, continuous_fst.inv.mul continuous_snd⟩)

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem leftTranslateCM_apply (f : C(G, E)) (z x : G) :
    leftTranslateCM f z x = f (z⁻¹ * x) :=
  (rfl)

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem leftTranslateCM_one (f : C(G, E)) : leftTranslateCM f 1 = f := by
  ext x
  rw [leftTranslateCM_apply, inv_one, one_mul]

omit [MeasurableSpace G] [BorelSpace G] in

theorem exists_mem_nhds_one_norm_sub_le (f : C(G, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (1 : G), ∀ z ∈ V, ∀ x : G, ‖f (z⁻¹ * x) - f x‖ ≤ ε := by
  have htendsto : Tendsto (leftTranslateCM (E := E) (G := G) f) (𝓝 1) (𝓝 f) := by
    simpa only [leftTranslateCM_one] using (leftTranslateCM f).continuous.tendsto 1
  refine ⟨leftTranslateCM f ⁻¹' Metric.closedBall f ε,
    htendsto (Metric.closedBall_mem_nhds f hε), fun z hz x => ?_⟩
  have hz' : ‖leftTranslateCM f z - f‖ ≤ ε := by
    simpa only [mem_preimage, Metric.mem_closedBall, dist_eq_norm] using hz
  calc ‖f (z⁻¹ * x) - f x‖
      = ‖(leftTranslateCM f z - f) x‖ := by rw [ContinuousMap.sub_apply, leftTranslateCM_apply]
    _ ≤ ‖leftTranslateCM f z - f‖ := (leftTranslateCM f z - f).norm_coe_le_norm x
    _ ≤ ε := hz'

structure IsMollifier (U : Set G) (k : C(G, 𝕜)) : Prop where

  nonneg : ∀ g, 0 ≤ k g

  inv_apply : ∀ g, k g⁻¹ = k g

  integral_eq_one : ∫ g, k g ∂(haarProb G) = 1

  eq_zero_of_notMem : ∀ g ∉ U, k g = 0

namespace IsMollifier

variable {U U' : Set G} {k : C(G, 𝕜)}

theorem mono (h : IsMollifier U k) (hUU' : U ⊆ U') : IsMollifier U' k :=
  { h with eq_zero_of_notMem := fun g hg => h.eq_zero_of_notMem g fun hg' => hg (hUU' hg') }

theorem apply_eq_norm (h : IsMollifier U k) (g : G) : k g = (‖k g‖ : 𝕜) :=
  (RCLike.norm_of_nonneg' (h.nonneg g)).symm

theorem inv_apply_eq_conj (h : IsMollifier U k) (g : G) : k g⁻¹ = (starRingEnd 𝕜) (k g) := by
  rw [h.inv_apply]
  exact (RCLike.conj_eq_iff_im.2 (RCLike.nonneg_iff.1 (h.nonneg g)).2).symm

theorem integral_norm_eq_one (h : IsMollifier U k) : ∫ g, ‖k g‖ ∂(haarProb G) = 1 := by
  have hcast : ((∫ g, ‖k g‖ ∂(haarProb G) : ℝ) : 𝕜) = 1 := by
    rw [← integral_ofReal, ← h.integral_eq_one]
    exact integral_congr_ae (Eventually.of_forall fun g => (h.apply_eq_norm g).symm)
  exact_mod_cast hcast

end IsMollifier

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in

private theorem exists_symmetric_bump [LocallyCompactSpace G] {W : Set G} (hWopen : IsOpen W)
    (hW1 : (1 : G) ∈ W) (hWsymm : ∀ g ∈ W, g⁻¹ ∈ W) :
    ∃ ψ : C(G, ℝ), (∀ g, 0 ≤ ψ g) ∧ (∀ g, ψ g⁻¹ = ψ g) ∧ (∀ g ∉ W, ψ g = 0) ∧ 0 < ψ 1 := by
  obtain ⟨φ, hφ1, hφ0, -, hφIcc⟩ :=
    exists_continuous_one_zero_of_isCompact (X := G) isCompact_singleton hWopen.isClosed_compl
      (disjoint_compl_right_iff_subset.2 (singleton_subset_iff.2 hW1))

  refine ⟨φ + φ.comp ⟨Inv.inv, continuous_inv⟩, fun g => ?_, fun g => ?_, fun g hg => ?_, ?_⟩
  · simpa only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk] using
      add_nonneg (hφIcc g).1 (hφIcc g⁻¹).1
  · simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, inv_inv]
    exact add_comm _ _
  · have hg' : g⁻¹ ∉ W := fun hc => hg (by simpa using hWsymm _ hc)
    simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      hφ0 hg, hφ0 hg', Pi.zero_apply, add_zero]
  · simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, inv_one,
      hφ1 rfl]
    norm_num

variable (𝕜) in

theorem exists_isMollifier {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ k : C(G, 𝕜), IsMollifier U k := by
  obtain ⟨V, hVU, hVopen, hV1⟩ := mem_nhds_iff.1 hU

  set W : Set G := V ∩ V⁻¹
  have hWopen : IsOpen W := hVopen.inter hVopen.inv
  have hW1 : (1 : G) ∈ W := ⟨hV1, by simpa using hV1⟩
  have hWU : W ⊆ U := inter_subset_left.trans hVU
  have hWsymm : ∀ g : G, g ∈ W → g⁻¹ ∈ W := by
    rintro g ⟨h1, h2⟩
    exact ⟨by simpa using h2, by simpa using h1⟩
  obtain ⟨ψ, hψ_nonneg, hψ_inv, hψ_zero, hψ_one⟩ := exists_symmetric_bump hWopen hW1 hWsymm

  have hψ_int : Integrable ψ (haarProb G) := integrable_continuousMap G ψ
  have hmass : 0 < ∫ g, ψ g ∂(haarProb G) := by
    refine (integral_pos_iff_support_of_nonneg hψ_nonneg hψ_int).2 ?_
    exact ψ.continuous.isOpen_support.measure_pos _
      ⟨1, by simp [Function.mem_support, hψ_one.ne']⟩
  set c : ℝ := ∫ g, ψ g ∂(haarProb G) with hcdef
  refine ⟨⟨fun g => ((c⁻¹ * ψ g : ℝ) : 𝕜),
    RCLike.continuous_ofReal.comp (continuous_const.mul ψ.continuous)⟩, ?_, ?_, ?_, ?_⟩
  · exact fun g => RCLike.ofReal_nonneg.2 (mul_nonneg (inv_nonneg.2 hmass.le) (hψ_nonneg g))
  · exact fun g => by simp only [ContinuousMap.coe_mk, hψ_inv]
  · simp only [ContinuousMap.coe_mk]
    rw [integral_ofReal, integral_const_mul, ← hcdef, inv_mul_cancel₀ hmass.ne',
      RCLike.ofReal_one]
  · exact fun g hg => by
      simp only [ContinuousMap.coe_mk, hψ_zero g fun hc => hg (hWU hc), mul_zero,
        RCLike.ofReal_zero]

theorem IsMollifier.norm_convolutionCLM_toLp_sub_le {U : Set G} {k : C(G, 𝕜)}
    (h : IsMollifier U k) (f : C(G, 𝕜)) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ z ∈ U, ∀ x : G, ‖f (z⁻¹ * x) - f x‖ ≤ ε) :
    ‖convolutionCLM k (ContinuousMap.toLp 2 (haarProb G) 𝕜 f) - f‖ ≤ ε := by
  refine (ContinuousMap.norm_le _ hε).2 fun x => ?_
  have hval : (convolutionCLM k (ContinuousMap.toLp 2 (haarProb G) 𝕜 f) - f) x
      = ∫ z, k z * (f (z⁻¹ * x) - f x) ∂(haarProb G) := by
    rw [ContinuousMap.sub_apply]
    exact convolutionCLM_toLp_sub_apply k f h.integral_eq_one x
  have hbound : ∀ z : G, ‖k z * (f (z⁻¹ * x) - f x)‖ ≤ ‖k z‖ * ε := by
    intro z
    by_cases hz : z ∈ U
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf z hz x) (norm_nonneg _)
    · simp [h.eq_zero_of_notMem z hz]
  rw [hval]
  calc ‖∫ z, k z * (f (z⁻¹ * x) - f x) ∂(haarProb G)‖
      ≤ ∫ z, ‖k z‖ * ε ∂(haarProb G) :=
        norm_integral_le_of_norm_le ((integrable_continuousMap G k).norm.mul_const ε)
          (Eventually.of_forall hbound)
    _ = ε := by rw [integral_mul_const, h.integral_norm_eq_one, one_mul]

variable (𝕜) in

theorem exists_isMollifier_norm_convolutionCLM_toLp_sub_le (f : C(G, 𝕜)) {ε : ℝ}
    (hε : 0 < ε) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ k : C(G, 𝕜), IsMollifier U k ∧
      ‖convolutionCLM k (ContinuousMap.toLp 2 (haarProb G) 𝕜 f) - f‖ ≤ ε := by
  obtain ⟨V, hV, hfV⟩ := exists_mem_nhds_one_norm_sub_le f hε
  obtain ⟨k, hk⟩ := exists_isMollifier 𝕜 (Filter.inter_mem hU hV)
  exact ⟨k, hk.mono inter_subset_left,
    hk.norm_convolutionCLM_toLp_sub_le f hε.le fun z hz => hfV z hz.2⟩

end CompactGroup

end DedekindZetaZeroFree.TauCeti

end
