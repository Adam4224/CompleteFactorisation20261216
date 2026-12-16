-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import DZ436.P0253
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import DZ436.P0249
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.MeromorphicGermUniqueness
section







noncomputable section
open scoped Topology
namespace DedekindZetaZeroFree.KPMsSameContinuationGreen.ContinuationUniqueness

theorem meromorphic_germ_unique {f g : ℂ → ℂ} {O V : Set ℂ}
    (hf : MeromorphicOn f O) (hg : MeromorphicOn g O)
    (hO : IsPreconnected O) (hV : IsOpen V) (hVO : V ⊆ O)
    (hVne : V.Nonempty) (hfg : Set.EqOn f g V)
    {s : ℂ} (hs : s ∈ O) : f =ᶠ[𝓝[≠] s] g := by
  obtain ⟨a, ha⟩ := hVne
  have hzero : (fun z => f z - g z) =ᶠ[𝓝[≠] a] 0 := by
    filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds ha)] with z hz
    simpa using sub_eq_zero.mpr (hfg hz)
  have hord : meromorphicOrderAt (fun z => f z - g z) a = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr hzero
  have hprop := (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hO
    (hVO ha) hs hord
  have he := meromorphicOrderAt_eq_top_iff.mp hprop
  filter_upwards [he] with z hz
  exact sub_eq_zero.mp hz

end DedekindZetaZeroFree.KPMsSameContinuationGreen.ContinuationUniqueness

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.NormedModules.ContinuousTrace
section








/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/Analysis/Normed/Module/Trace.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace DedekindZetaZeroFree.TauCeti

variable (𝕜 V : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

noncomputable def traceCLM : (V →L[𝕜] V) →L[𝕜] 𝕜 :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace 𝕜 V).comp (ContinuousLinearMap.coeLM 𝕜))

variable {𝕜 V}

@[simp]
theorem traceCLM_apply (T : V →L[𝕜] V) :
    traceCLM 𝕜 V T = LinearMap.trace 𝕜 V (T : V →ₗ[𝕜] V) := by
  rw [traceCLM, LinearMap.coe_toContinuousLinearMap']
  rfl

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Continuous.Characters
section









/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Continuous/Character.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open scoped InnerProductSpace

open DedekindZetaZeroFree.TauCeti DedekindZetaZeroFree.TauCeti.ContRepresentation

namespace ContRepresentation

section Monoid

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

noncomputable def character (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) : C(G, 𝕜) where
  toFun := π.toRepresentation.character
  continuous_toFun := by
    have h : π.toRepresentation.character = fun g ↦ traceCLM 𝕜 V (π g) := by
      funext g
      rw [traceCLM_apply]
      rfl
    rw [h]
    exact (traceCLM 𝕜 V).continuous.comp hπ

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

theorem coe_character : ⇑(character π hπ) = π.toRepresentation.character :=
  (rfl)

@[simp]
theorem character_apply (g : G) :
    character π hπ g = LinearMap.trace 𝕜 V (π g : V →ₗ[𝕜] V) :=
  (rfl)

@[simp]
theorem character_trivial :
    character (ContRepresentation.trivial 𝕜 G V) continuous_const =
      ContinuousMap.const G (Module.finrank 𝕜 V : 𝕜) := by
  ext g
  have hid : ((ContRepresentation.trivial 𝕜 G V g : V →L[𝕜] V) : V →ₗ[𝕜] V) = LinearMap.id :=
    LinearMap.ext fun v ↦ ContRepresentation.trivial_apply (R := 𝕜) (G := G) (V := V) g v

  rw [character_apply (ContRepresentation.trivial 𝕜 G V) continuous_const, hid,
    LinearMap.trace_id, ContinuousMap.const_apply]

@[simp]
theorem character_restrict {H : Type*} [Monoid H] [TopologicalSpace H] (φ : H →* G)
    (hφ : Continuous φ) :
    character (π.restrict φ) (hπ.comp hφ) = (character π hπ).comp ⟨φ, hφ⟩ := by
  ext h
  rw [character_apply, ContinuousMap.comp_apply, character_apply, ContinuousMap.coe_mk,
    ContRepresentation.restrict_apply]

end Monoid

section MonoidInner

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

theorem character_apply_eq_sum_inner {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 V) (g : G) :
    character π hπ g = ∑ i, ⟪e i, π g (e i)⟫_𝕜 :=
  LinearMap.trace_eq_sum_inner _ e

theorem star_character {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 V) :
    star (character π hπ) = ∑ i, matrixCoeff π hπ (e i) (e i) := by
  ext g
  rw [ContinuousMap.star_apply, character_apply_eq_sum_inner π hπ e g]
  simp [inner_conj_symm]

end MonoidInner

section Group

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Group G]
  [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

theorem character_conj (g h : G) :
    character π hπ (h * g * h⁻¹) = character π hπ g :=
  Representation.char_conj π.toRepresentation g h

end Group

end ContRepresentation

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Continuous.HomRepresentation
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Continuous/LinHom.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open DedekindZetaZeroFree.TauCeti DedekindZetaZeroFree.TauCeti.ContRepresentation

namespace ContRepresentation

section Definition

variable {𝕜 G V W : Type*} [NontriviallyNormedField 𝕜] [Group G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

noncomputable def linHom (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W) :
    ContRepresentation 𝕜 G (V →L[𝕜] W) :=
  .ofMonoidHom
    { toFun g := (ContinuousLinearMap.compL 𝕜 V W W (ρ g)).comp
        ((ContinuousLinearMap.compL 𝕜 V V W).flip (π g⁻¹))
      map_one' := by
        ext T v
        simp [ContinuousLinearMap.compL_apply, ContinuousLinearMap.one_def]
      map_mul' g h := by
        ext T v
        simp [ContinuousLinearMap.compL_apply, mul_inv_rev, map_mul π, map_mul ρ,
          mul_apply_eq_comp] }

variable (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W)

@[simp]
theorem linHom_apply (g : G) (T : V →L[𝕜] W) :
    (linHom π ρ) g T = (ρ g).comp (T.comp (π g⁻¹)) :=
  (rfl)

end Definition

section Invariants

variable {𝕜 G V W : Type*} [NontriviallyNormedField 𝕜] [Group G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W)

@[simp]
theorem linHom_apply_eq_self_iff_isIntertwining (T : V →L[𝕜] W) :
    (∀ g : G, (ρ g).comp (T.comp (π g⁻¹)) = T) ↔ ∀ g : G, T.comp (π g) = (ρ g).comp T := by
  have key := Representation.mem_linHom_invariants_iff_isIntertwining (ρ := π.toRepresentation)
    (σ := ρ.toRepresentation) (T : V →ₗ[𝕜] W)
  rw [Representation.isIntertwiningMap_iff] at key
  simp only [LinearMap.ext_iff, LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at key
  simp only [ContinuousLinearMap.ext_iff, ContinuousLinearMap.comp_apply]
  exact key

end Invariants

end ContRepresentation

end

-- Begin source: DedekindZetaZeroFree.Analysis.InnerProductSpaces.OperatorConjugation
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/Analysis/InnerProductSpace/Conjugation.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open scoped InnerProductSpace

namespace DedekindZetaZeroFree.TauCeti

section Conjugation

variable {𝕜 ι V : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

noncomputable def conjugation (e : OrthonormalBasis ι 𝕜 V) (x : V) : V :=
  ∑ i, (starRingEnd 𝕜) ⟪e i, x⟫_𝕜 • e i

variable (e : OrthonormalBasis ι 𝕜 V)

theorem conjugation_apply (x : V) :
    conjugation e x = ∑ i, (starRingEnd 𝕜) ⟪e i, x⟫_𝕜 • e i :=
  (rfl)

@[simp]
theorem inner_conjugation (x : V) (j : ι) :
    ⟪e j, conjugation e x⟫_𝕜 = (starRingEnd 𝕜) ⟪e j, x⟫_𝕜 := by
  classical
  have h : ∀ i, ⟪e j, (starRingEnd 𝕜) ⟪e i, x⟫_𝕜 • e i⟫_𝕜 =
      if i = j then (starRingEnd 𝕜) ⟪e j, x⟫_𝕜 else 0 := fun i ↦ by
    rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [conjugation_apply, inner_sum]
  simp only [h]
  simp

@[simp]
theorem conjugation_zero : conjugation e (0 : V) = 0 := by
  simp [conjugation_apply]

@[simp]
theorem conjugation_add (x y : V) :
    conjugation e (x + y) = conjugation e x + conjugation e y := by
  simp [conjugation_apply, inner_add_right, add_smul, Finset.sum_add_distrib]

@[simp]
theorem conjugation_smul (c : 𝕜) (x : V) :
    conjugation e (c • x) = (starRingEnd 𝕜) c • conjugation e x := by
  simp [conjugation_apply, inner_smul_right, Finset.smul_sum, smul_smul]

@[simp]
theorem conjugation_neg (x : V) : conjugation e (-x) = -conjugation e x := by
  simp [conjugation_apply, inner_neg_right, neg_smul, Finset.sum_neg_distrib]

@[simp]
theorem conjugation_sub (x y : V) :
    conjugation e (x - y) = conjugation e x - conjugation e y := by
  simp [conjugation_apply, inner_sub_right, sub_smul, Finset.sum_sub_distrib]

@[simp]
theorem conjugation_conjugation (x : V) : conjugation e (conjugation e x) = x := by
  have h : ∀ i, (starRingEnd 𝕜) ⟪e i, conjugation e x⟫_𝕜 = ⟪e i, x⟫_𝕜 := fun i ↦ by
    rw [inner_conjugation]; simp
  rw [conjugation_apply (x := conjugation e x)]
  simp only [h]
  exact e.sum_repr' x

@[simp]
theorem conjugation_basis (j : ι) : conjugation e (e j) = e j := by
  classical
  have h : ∀ i, (starRingEnd 𝕜) ⟪e i, e j⟫_𝕜 = ⟪e i, e j⟫_𝕜 := fun i ↦ by
    rw [orthonormal_iff_ite.mp e.orthonormal]
    split <;> simp
  rw [conjugation_apply]
  simp only [h]
  exact e.sum_repr' (e j)

@[simp]
theorem inner_conjugation_conjugation (x y : V) :
    ⟪conjugation e x, conjugation e y⟫_𝕜 = (starRingEnd 𝕜) ⟪x, y⟫_𝕜 := by
  have hxy : ⟪x, y⟫_𝕜 = ∑ i, (starRingEnd 𝕜) ⟪e i, x⟫_𝕜 * ⟪e i, y⟫_𝕜 := by
    conv_lhs => rw [← e.sum_repr' x]
    rw [sum_inner]
    simp [inner_smul_left]
  rw [conjugation_apply e x, sum_inner, hxy, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_conjugation]
  simp [mul_comm]

@[simp]
theorem inner_conjugation_left_basis (x : V) (j : ι) :
    ⟪conjugation e x, e j⟫_𝕜 = ⟪e j, x⟫_𝕜 := by
  conv_lhs => rw [← conjugation_basis e j]
  rw [inner_conjugation_conjugation, inner_conj_symm]

@[simp]
theorem norm_conjugation (x : V) : ‖conjugation e x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜) (conjugation e x), norm_eq_sqrt_re_inner (𝕜 := 𝕜) x,
    inner_conjugation_conjugation]
  simp

end Conjugation

section ConjugateOperator

variable {𝕜 ι V : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (e : OrthonormalBasis ι 𝕜 V)

noncomputable def conjCLM (A : V →L[𝕜] V) : V →L[𝕜] V :=
  LinearMap.mkContinuous
    { toFun x := conjugation e (A (conjugation e x))
      map_add' x y := by simp
      map_smul' c x := by simp } ‖A‖ fun x ↦ by
    simpa using A.le_opNorm (conjugation e x)

@[simp]
theorem conjCLM_apply (A : V →L[𝕜] V) (x : V) :
    conjCLM e A x = conjugation e (A (conjugation e x)) :=
  (rfl)

@[simp]
theorem conjCLM_one : conjCLM e 1 = 1 := by
  ext x
  simp

@[simp]
theorem conjCLM_mul (A B : V →L[𝕜] V) : conjCLM e (A * B) = conjCLM e A * conjCLM e B := by
  ext x
  simp

@[simp]
theorem conjCLM_conjCLM (A : V →L[𝕜] V) : conjCLM e (conjCLM e A) = A := by
  ext x
  simp

@[simp]
theorem conjCLM_zero : conjCLM e (0 : V →L[𝕜] V) = 0 := by
  ext x
  simp

@[simp]
theorem conjCLM_add (A B : V →L[𝕜] V) : conjCLM e (A + B) = conjCLM e A + conjCLM e B := by
  ext x
  simp

@[simp]
theorem conjCLM_neg (A : V →L[𝕜] V) : conjCLM e (-A) = -conjCLM e A := by
  ext x
  simp

@[simp]
theorem conjCLM_sub (A B : V →L[𝕜] V) : conjCLM e (A - B) = conjCLM e A - conjCLM e B := by
  ext x
  simp

@[simp]
theorem conjCLM_smul (c : 𝕜) (A : V →L[𝕜] V) : conjCLM e (c • A) = star c • conjCLM e A := by
  ext x
  simp [RCLike.star_def]

theorem norm_conjCLM_le (A : V →L[𝕜] V) : ‖conjCLM e A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

@[simp]
theorem norm_conjCLM (A : V →L[𝕜] V) : ‖conjCLM e A‖ = ‖A‖ :=
  le_antisymm (norm_conjCLM_le e A) <| by
    simpa using norm_conjCLM_le e (conjCLM e A)

theorem lipschitzWith_one_conjCLM : LipschitzWith 1 (conjCLM e) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← conjCLM_sub, norm_conjCLM]
    simp

end ConjugateOperator

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Continuous.ConjugateRepresentations
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Continuous/Conjugate.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open scoped InnerProductSpace

namespace DedekindZetaZeroFree.TauCeti

namespace ContRepresentation

variable {𝕜 ι G V : Type*} [RCLike 𝕜] [Fintype ι] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (e : OrthonormalBasis ι 𝕜 V)

noncomputable def conjugate (π : ContRepresentation 𝕜 G V) : ContRepresentation 𝕜 G V :=
  .ofMonoidHom
    { toFun g := conjCLM e (π g)
      map_one' := by simp
      map_mul' g h := by rw [map_mul, conjCLM_mul] }

variable (π : ContRepresentation 𝕜 G V)

omit [TopologicalSpace G] in

@[simp]
theorem conjugate_apply (g : G) : conjugate e π g = conjCLM e (π g) :=
  (rfl)

omit [TopologicalSpace G] in

@[simp]
theorem conjugate_conjugate : conjugate e (conjugate e π) = π :=
  DFunLike.ext _ _ fun g ↦ by simp

theorem continuous_conjugate (hπ : Continuous π) : Continuous (conjugate e π) :=
  (lipschitzWith_one_conjCLM e).continuous.comp hπ

theorem star_matrixCoeff_eq_matrixCoeff_conjugate (hπ : Continuous π) (v w : V) :
    star (matrixCoeff π hπ v w) =
      matrixCoeff (conjugate e π) (continuous_conjugate e π hπ)
        (conjugation e v) (conjugation e w) := by
  ext g
  simp [inner_conjugation_conjugation, RCLike.star_def]

end ContRepresentation

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.Analysis.MatrixGroups.UnitaryScalarDecomposition
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/Analysis/Matrix/UnitaryGroup/Basic.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace Matrix

variable {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α] [StarRing α]

@[simp]
theorem diagonal_mem_unitaryGroup_iff {d : n → α} :
    diagonal d ∈ unitaryGroup n α ↔ ∀ i, d i ∈ unitary α := by
  simp only [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one, diagonal_eq_diagonal_iff, Pi.star_apply,
    Unitary.mem_iff_self_mul_star]

end Matrix

namespace DedekindZetaZeroFree.TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem _root_.Circle.coe_mem_unitary (z : Circle) : (z : ℂ) ∈ unitary ℂ :=
  Unitary.mem_iff_star_mul_self.mpr <| by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]

theorem _root_.Matrix.exists_circle_smul_mem_specialUnitaryGroup (U : Matrix.unitaryGroup n ℂ) :
    ∃ c : Circle, ((c : ℂ) • (U : Matrix n n ℂ)) ∈ Matrix.specialUnitaryGroup n ℂ := by

  have hunit : ∀ c : Circle, ((c : ℂ) • (U : Matrix n n ℂ)) ∈ Matrix.unitaryGroup n ℂ := fun c =>
    Unitary.smul_mem_of_mem c.coe_mem_unitary U.2
  rcases isEmpty_or_nonempty n with hn | hn
  ·
    exact ⟨1, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hunit 1, Matrix.det_isEmpty⟩⟩
  · have hcard : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hnorm : ‖(U : Matrix n n ℂ).det‖ = 1 :=
      CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.2)
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective
      (⟨(U : Matrix n n ℂ).det, mem_sphere_zero_iff_norm.mpr hnorm⟩ : Circle)
    have hdetU : (U : Matrix n n ℂ).det = Complex.exp ((θ : ℂ) * Complex.I) := by
      have := congrArg (fun z : Circle => (z : ℂ)) hθ
      rw [Circle.coe_exp] at this
      exact this.symm
    refine ⟨Circle.exp (-(θ / Fintype.card n)), Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨hunit _, ?_⟩⟩
    rw [Matrix.det_smul, Circle.coe_exp, hdetU, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_zero]
    congr 1
    push_cast
    field_simp
    ring

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.Analysis.Jets.EvaluationContinuity
section












namespace DedekindZetaZeroFree.KPCplxPrincipalSeriesEvaluationContinuity
open Set Filter Topology
open scoped ContDiff
section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] [BarrelledSpace ℝ E]
    (A : E →ₗ[ℝ] (ℂ → ℂ)) (hA : ∀ f, ContDiff ℝ (⊤ : ℕ∞) (A f))

noncomputable def derivativeEvaluationLinearMap (n : ℕ) (x : ℂ) : E →ₗ[ℝ] (ℂ [×n]→L[ℝ] ℂ) where
  toFun f := iteratedFDeriv ℝ n (A f) x
  map_add' f g := by
    rw [A.map_add]
    exact congrFun (iteratedFDeriv_add ((hA f).of_le (by simp)) ((hA g).of_le (by simp))) x
  map_smul' c f := by
    rw [A.map_smul]
    exact iteratedFDeriv_const_smul_apply ((hA f).contDiffAt.of_le (by simp))

lemma derivativeEvaluation_continuous (hA : ∀ f, ContDiff ℝ (⊤ : ℕ∞) (A f))
    (hcont : ∀ x : ℂ, Continuous (fun f => A f x)) :
    ∀ n : ℕ, ∀ x : ℂ, Continuous (fun f => iteratedFDeriv ℝ n (A f) x) := by
  intro n
  induction n with
  | zero =>
    intro x
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ ℂ ℂ).symm.continuous.comp (hcont x)
  | succ n ih =>
    intro x
    have hc : Continuous (fun f => fderiv ℝ (iteratedFDeriv ℝ n (A f)) x) := by
      apply continuous_clm_apply.mpr
      intro v
      let D (t : ℝ) : E →L[ℝ] (ℂ [×n]→L[ℝ] ℂ) :=
        t⁻¹ • ((⟨derivativeEvaluationLinearMap A hA n (x + t • v), ih _⟩ : E →L[ℝ] _) -
          (⟨derivativeEvaluationLinearMap A hA n x, ih _⟩ : E →L[ℝ] _))
      have ht : Tendsto (fun t f => D t f) (𝓝[≠] (0 : ℝ))
          (𝓝 (fun f => fderiv ℝ (iteratedFDeriv ℝ n (A f)) x v)) := by
        rw [tendsto_pi_nhds]
        intro f
        have hd : Differentiable ℝ (iteratedFDeriv ℝ n (A f)) :=
          ContDiff.differentiable_iteratedFDeriv (m := n)
            (by exact_mod_cast (ENat.coe_lt_top n)) (hA f)
        have hinner := ((hasFDerivAt_const (𝕜 := ℝ) x (0 : ℝ)).add
          ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const v))
        have hh := (hd _).hasFDerivAt.comp (0 : ℝ) hinner
        have hder : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ n (A f) (x + t • v))
            (fderiv ℝ (iteratedFDeriv ℝ n (A f)) x v) 0 := by
          convert hh.hasDerivAt using 1 <;> simp [Function.comp_def]
        change Tendsto (fun t : ℝ => t⁻¹ •
          (iteratedFDeriv ℝ n (A f) (x + t • v) - iteratedFDeriv ℝ n (A f) x)) _ _
        simpa only [zero_add, zero_smul, add_zero] using hder.tendsto_slope_zero
      exact (continuousLinearMapOfTendsto D ht).continuous
    simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def] using
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => ℂ) ℂ).symm.continuous.comp hc

end

lemma closedDiscSup_lowerSemicontinuous {E : Type*} [TopologicalSpace E]
    (F : E → ℂ → ℝ) (hF : ∀ x : ℂ, Continuous (fun f => F f x))
    (hcont : ∀ f, Continuous (F f)) :
    LowerSemicontinuous (fun f => sSup (F f '' Metric.closedBall (0 : ℂ) 1)) := by
  let B := Metric.closedBall (0 : ℂ) 1
  letI : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  have he : (fun f => sSup (F f '' B)) = fun f => ⨆ x : B, F f x := by
    funext f
    rw [iSup]
    congr 1
    ext r
    simp [Set.mem_range]
  rw [he]
  apply lowerSemicontinuous_ciSup
  · intro f
    have hb := ((isCompact_closedBall (0 : ℂ) 1).image (hcont f)).bddAbove
    exact hb.mono (by rintro r ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩)
  · intro x
    exact (hF x).lowerSemicontinuous

end DedekindZetaZeroFree.KPCplxPrincipalSeriesEvaluationContinuity

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.JointActionContinuity
section






namespace DedekindZetaZeroFree.KPCplxPrincipalSeriesJointBS
open Set Filter Topology
variable {P V : Type*} [TopologicalSpace P] [WeaklyLocallyCompactSpace P]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [BarrelledSpace ℂ V]

lemma joint_continuous {ι : Type*} (p : SeminormFamily ℂ V ι) (hp : WithSeminorms p)
    (T : P → V →ₗ[ℂ] V) (hT : ∀ g, Continuous (T g))
    (horbit : ∀ v, Continuous (fun g => T g v)) :
    Continuous (fun z : P × V => T z.1 z.2) := by
  letI := hp.isTopologicalAddGroup
  have hbound : ∀ g i, ∃ q : Seminorm ℂ V, Continuous q ∧
      ∀ᶠ h in 𝓝 g, ∀ v, p i (T h v) ≤ q v := by
    intro g i
    obtain ⟨K, hK, hKg⟩ := exists_compact_mem_nhds g
    have hb : BddAbove (range (fun k : K => (p i).comp (T k))) := by
      rw [Seminorm.bddAbove_range_iff]
      intro v
      obtain ⟨C, hC⟩ := hK.bddAbove_image ((hp.continuous_seminorm i).comp (horbit v)).continuousOn
      refine ⟨C, ?_⟩
      rintro _ ⟨k,rfl⟩
      exact hC ⟨k,k.property,rfl⟩
    let qs : K → Seminorm ℂ V := fun k => (p i).comp (T k)
    let q : Seminorm ℂ V := iSup qs
    have hc (k : K) : Continuous ((p i).comp (T k)) :=
      (hp.continuous_seminorm i).comp (hT k)
    have hq : Continuous q := by
      rw [show (q : V → ℝ) = ⨆ k, (qs k : V → ℝ) from Seminorm.coe_iSup_eq hb]
      exact Seminorm.continuous_iSup qs hc hb
    refine ⟨q, hq, ?_⟩
    filter_upwards [hKg] with h hh
    intro v
    exact (Seminorm.le_def.mp (le_ciSup hb ⟨h,hh⟩)) v
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g, v⟩
  apply (hp.tendsto_nhds _ _).mpr
  intro i ε hε
  obtain ⟨q, hq, hb⟩ := hbound g i
  have hqzero : ContinuousAt (fun z : P × V => q (z.2 - v)) (g, v) :=
    (hq.comp (continuous_snd.sub continuous_const)).continuousAt
  have hsmall : ∀ᶠ z : P × V in 𝓝 (g, v), q (z.2 - v) < ε / 2 := by
    simpa using hqzero.eventually (Iio_mem_nhds (show q (v - v) < ε / 2 by
      simpa using half_pos hε))
  have ho : ∀ᶠ h in 𝓝 g, p i (T h v - T g v) < ε / 2 :=
    (hp.tendsto_nhds _ _).mp (horbit v).continuousAt i (ε / 2) (half_pos hε)
  have hb' : ∀ᶠ z : P × V in 𝓝 (g, v), ∀ w, p i (T z.1 w) ≤ q w :=
    (continuous_fst.continuousAt (x := (g, v))).tendsto.eventually hb
  have ho' : ∀ᶠ z : P × V in 𝓝 (g, v), p i (T z.1 v - T g v) < ε / 2 :=
    (continuous_fst.continuousAt (x := (g, v))).tendsto.eventually ho
  filter_upwards [hsmall, hb', ho'] with z hz hzb hzo
  have heq : T z.1 z.2 - T g v = T z.1 (z.2 - v) + (T z.1 v - T g v) := by
    rw [map_sub]
    abel
  rw [heq]
  exact map_add_le_add (p i) _ _ |>.trans_lt (by linarith [hzb (z.2 - v)])
end DedekindZetaZeroFree.KPCplxPrincipalSeriesJointBS

end

-- Begin source: DedekindZetaZeroFree.Analysis.Jets.LocallyUniformLimits
section







namespace DedekindZetaZeroFree.KPCplxPrincipalSeriesJetLimits
open Filter Topology
variable {ι E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
lemma taylorSeries_locallyUniform_limit (l : Filter ι) [l.NeBot]
    (U : Set E) (hU : IsOpen U) (F : ι → E → V)
    (P : ι → E → FormalMultilinearSeries ℝ E V)
    (G : E → V) (Q : E → FormalMultilinearSeries ℝ E V)
    (hP : ∀ i, HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (F i) (P i) U)
    (hF : ∀ x ∈ U, Tendsto (fun i => F i x) l (𝓝 (G x)))
    (hQ : ∀ n : ℕ, TendstoLocallyUniformlyOn (fun i x => P i x n) (fun x => Q x n) l U) :
    HasFTaylorSeriesUpToOn (⊤ : ℕ∞) G Q U := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hzero : Tendsto (fun i => (P i x 0).curry0) l (𝓝 ((Q x 0).curry0)) :=
      (continuousMultilinearCurryFin0 ℝ E V).continuous.tendsto _ |>.comp ((hQ 0).tendsto_at hx)
    have he : (fun i => (P i x 0).curry0) = fun i => F i x := by
      funext i
      exact (hP i).zero_eq x hx
    rw [he] at hzero
    exact tendsto_nhds_unique hzero (hF x hx)
  · intro n hn x hx
    have hp : ∀ i x, x ∈ U → HasFDerivAt (fun y => P i y n) (P i x (n+1)).curryLeft x := by
      intro i x hx
      exact ((hP i).fderivWithin n hn x hx).hasFDerivAt (hU.mem_nhds hx)
    have hconv : TendstoLocallyUniformlyOn (fun i x => (P i x (n+1)).curryLeft)
        (fun x => (Q x (n+1)).curryLeft) l U := by
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) V).toContinuousLinearEquiv.toContinuousLinearMap.uniformContinuous.comp_tendstoLocallyUniformlyOn (hQ (n+1))
    exact (hasFDerivAt_of_tendstoLocallyUniformlyOn hU hconv hp
      (fun x hx => (hQ n).tendsto_at hx) hx).hasFDerivWithinAt
  · intro n hn
    exact (hQ n).continuousOn (Filter.Eventually.of_forall (fun i => (hP i).cont n hn)).frequently

end DedekindZetaZeroFree.KPCplxPrincipalSeriesJetLimits

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.GlobalSmoothJetLimits
section







namespace DedekindZetaZeroFree.KPCplxPrincipalSeriesGlobalLimits
open Filter Topology Set
open scoped ContDiff
lemma global_smooth_jet_limit (F : ℕ → ℂ → ℂ)
    (hF : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (F i))
    (hC : ∀ (n : ℕ) (R : ℝ), UniformCauchySeqOn
      (fun i => iteratedFDeriv ℝ n (F i)) atTop (Metric.closedBall (0 : ℂ) R)) :
    ∃ G : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ (n : ℕ) (R : ℝ),
      TendstoUniformlyOn (fun i => iteratedFDeriv ℝ n (F i))
        (iteratedFDeriv ℝ n G) atTop (Metric.closedBall (0 : ℂ) R) := by
  classical
  have hex (n : ℕ) (x : ℂ) : ∃ q : (ℂ [×n]→L[ℝ] ℂ),
      Tendsto (fun i => iteratedFDeriv ℝ n (F i) x) atTop (𝓝 q) := by
    exact cauchySeq_tendsto_of_complete ((hC n (‖x‖+1)).cauchySeq (by
      simp only [Metric.mem_closedBall, dist_zero_right]; linarith))
  choose Q hQ using hex
  have hu (n : ℕ) (R : ℝ) : TendstoUniformlyOn
      (fun i => iteratedFDeriv ℝ n (F i)) (Q n) atTop (Metric.closedBall (0 : ℂ) R) :=
    (hC n R).tendstoUniformlyOn_of_tendsto (fun x _ => hQ n x)
  have hl (n : ℕ) : TendstoLocallyUniformlyOn
      (fun i => iteratedFDeriv ℝ n (F i)) (Q n) atTop univ := by
    intro u hu' x hx
    refine ⟨Metric.ball 0 (‖x‖+1), ?_, ?_⟩
    · rw [nhdsWithin_univ]
      exact Metric.isOpen_ball.mem_nhds (by
        simp only [Metric.mem_ball, dist_zero_right]; linarith)
    · exact ((hu n (‖x‖+1)) u hu').mono (fun i hi y hy =>
        hi y (Metric.ball_subset_closedBall hy))
  let G : ℂ → ℂ := fun x => (Q 0 x).curry0
  have hp : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) G (fun x n => Q n x) univ := by
    apply KPCplxPrincipalSeriesJetLimits.taylorSeries_locallyUniform_limit atTop univ isOpen_univ
      F (fun i => ftaylorSeries ℝ (F i)) G (fun x n => Q n x)
      (fun i => (hF i).ftaylorSeries.hasFTaylorSeriesUpToOn univ) _ hl
    intro x hx
    have ht := (continuousMultilinearCurryFin0 ℝ ℂ ℂ).continuous.tendsto (Q 0 x) |>.comp (hQ 0 x)
    simpa only [G, ContinuousMultilinearMap.curry0, continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.apply_symm_apply]
      using ht
  have hg : ContDiff ℝ (⊤ : ℕ∞) G := contDiffOn_univ.mp hp.contDiffOn
  have hqeq : ∀ n x, Q n x = iteratedFDeriv ℝ n G x := by
    intro n x
    exact hp.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) uniqueDiffOn_univ (mem_univ x) |>.trans
      (congrFun iteratedFDerivWithin_univ x)
  refine ⟨G, hg, ?_⟩
  intro n R
  have he : Q n = iteratedFDeriv ℝ n G := funext (hqeq n)
  rw [← he]
  exact hu n R
end DedekindZetaZeroFree.KPCplxPrincipalSeriesGlobalLimits

end

-- Begin source: DedekindZetaZeroFree.Analysis.InnerProductSpaces.PositiveDefiniteForms
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/Analysis/InnerProductSpace/PositiveDefinite.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open RCLike
open scoped InnerProductSpace

namespace DedekindZetaZeroFree.TauCeti

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

theorem exists_continuousLinearEquiv_inner_map_map (S : V →L[𝕜] V)
    (hsymm : (S : V →ₗ[𝕜] V).IsSymmetric) (hpos : ∀ v : V, v ≠ 0 → 0 < re ⟪S v, v⟫_𝕜) :
    ∃ e : V ≃L[𝕜] V, ∀ x y : V, ⟪S (e x), e y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  classical
  set n := Module.finrank 𝕜 V with hn
  set b := hsymm.eigenvectorBasis hn.symm
  set lam := hsymm.eigenvalues hn.symm
  have hSb : ∀ i, S (b i) = (lam i : 𝕜) • b i := fun i ↦
    hsymm.apply_eigenvectorBasis hn.symm i
  have hbb : ∀ i j, ⟪b i, b j⟫_𝕜 = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal

  have hlam : ∀ i, 0 < lam i := fun i ↦ by
    have h := hpos (b i) (b.orthonormal.ne_zero i)
    rw [hSb i, inner_smul_left, hbb i i] at h
    simpa using h

  set w : Fin n → 𝕜 := fun i ↦ ((Real.sqrt (lam i))⁻¹ : ℝ) with hwdef
  have hw : ∀ i, IsUnit (w i) := fun i ↦ by
    refine isUnit_iff_ne_zero.mpr ?_
    simp [hwdef, Real.sqrt_eq_zero', (hlam i).not_ge]
  set el : V ≃ₗ[𝕜] V := b.toBasis.equiv (b.toBasis.isUnitSMul hw) (Equiv.refl (Fin n)) with heldef
  set e : V ≃L[𝕜] V := el.toContinuousLinearEquiv with hedef
  have he' : ∀ i, e (b.toBasis i) = w i • b.toBasis i := fun i ↦ by
    simp only [hedef, heldef, LinearEquiv.coe_toContinuousLinearEquiv',
      Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.isUnitSMul_apply]
  have he : ∀ i, e (b i) = w i • b i := by simpa only [b.coe_toBasis] using he'
  have hkey : ∀ i j, ⟪S (e (b i)), e (b j)⟫_𝕜 = if i = j then 1 else 0 := fun i j ↦ by
    rw [he i, he j, map_smul, hSb i, smul_smul, inner_smul_left, inner_smul_right, hbb i j]
    rcases eq_or_ne i j with rfl | hij
    · have hr : ((Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ : ℝ) = 1 := by
        have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam i)).ne'
        field_simp
        exact (Real.sq_sqrt (hlam i).le).symm
      rw [ite_eq_left rfl, mul_one, hwdef, ← RCLike.ofReal_mul, conj_ofReal, ← RCLike.ofReal_mul,
        hr, RCLike.ofReal_one]
    · simp [hij]

  refine ⟨e, fun x y ↦ ?_⟩
  rw [← b.sum_inner_mul_inner x y]
  conv_lhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hkey]
  simp [inner_conj_symm, mul_comm]

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.Analysis.MultilinearMaps.FiniteDimensionalContinuity
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/Topology/Algebra/Module/FiniteDimension.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace MultilinearMap

variable {𝕜 ι : Type*} {M : ι → Type*} {N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [Finite ι] [∀ i, AddCommGroup (M i)] [∀ i, Module 𝕜 (M i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, IsTopologicalAddGroup (M i)] [∀ i, ContinuousSMul 𝕜 (M i)] [∀ i, T2Space (M i)]
  [∀ i, FiniteDimensional 𝕜 (M i)] [AddCommMonoid N] [Module 𝕜 N] [TopologicalSpace N]
  [ContinuousAdd N] [ContinuousSMul 𝕜 N]

theorem continuous_of_finiteDimensional (f : MultilinearMap (RingHom.id 𝕜) M N) : Continuous f := by
  classical
  cases nonempty_fintype ι
  set b : ∀ i, Module.Basis (Fin (Module.finrank 𝕜 (M i))) 𝕜 (M i) :=
    fun i ↦ Module.finBasis 𝕜 (M i) with hb
  have key : ⇑f = fun m : ∀ i, M i ↦ ∑ r : ∀ i, Fin (Module.finrank 𝕜 (M i)),
      (∏ i, (b i).repr (m i) (r i)) • f fun i ↦ b i (r i) := by
    funext m
    have hm : f m = f fun i ↦ ∑ j, (b i).repr (m i) j • b i j := by
      congr 1 with i
      exact ((b i).sum_repr (m i)).symm
    rw [hm, f.map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ f.map_smul_univ _ _
  rw [key]
  refine continuous_finsetSum _ fun r _ ↦ Continuous.smul ?_ continuous_const
  refine continuous_finsetProd _ fun i _ ↦ ?_
  exact (((b i).coord (r i)).continuous_of_finiteDimensional.comp
    (continuous_apply i)).congr fun m ↦ Module.Basis.coord_apply _ _ _

end MultilinearMap

end

-- Begin source: DedekindZetaZeroFree.Analysis.GeometricDenominator
section







noncomputable section

namespace DedekindZetaZeroFree.KPTameTransposeBaseChart.AugmentationSteps.CubeShell

theorem geometric_denominator_tsum (z c : ℂ) (hz : ‖z‖ < 1) :
    (1 - z) * (∑' k : ℕ, c * z ^ k) = c := by
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz]
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, norm_one] at hz
    exact absurd hz (by norm_num)
  field_simp

end DedekindZetaZeroFree.KPTameTransposeBaseChart.AugmentationSteps.CubeShell

end

end
