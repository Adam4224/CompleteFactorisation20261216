-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Analysis.InnerProductSpace.StarOrder

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.InnerProductSpaces.OrthogonalComplexification
section







noncomputable section

namespace DedekindZetaZeroFree
namespace KPContCotangentRealOrthogonalComplexification

open scoped BigOperators

variable (I : Type*) [Fintype I] [DecidableEq I]

 lemma operatorComplexification_aux_add
    (A B : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :
    (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
        (Matrix.of fun i j => ((((A + B) (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) :
      EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) =
    (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
        (Matrix.of fun i j => (((A (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) :
      EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) +
    (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
        (Matrix.of fun i j => (((B (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) :
      EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) := by
  have hM : (Matrix.of fun i j => ((((A + B) (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ))
      = Matrix.of (fun i j => (((A (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ))
        + Matrix.of (fun i j => (((B (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) := by
    ext i j
    simp [ContinuousLinearMap.add_apply]
  rw [hM, map_add]

 lemma operatorComplexification_aux_smul
    (c : ℝ) (A : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :
    (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
        (Matrix.of fun i j => ((((c • A) (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) :
      EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) =
    c • (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
        (Matrix.of fun i j => (((A (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) :
      EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) := by
  have hM : (Matrix.of fun i j => ((((c • A) (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ))
      = (c : ℂ) • Matrix.of (fun i j => (((A (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) := by
    ext i j
    simp [ContinuousLinearMap.smul_apply, Complex.ofReal_mul]
  rw [hM, map_smul]
  ext v i
  simp [ContinuousLinearMap.smul_apply, RCLike.real_smul_eq_coe_smul]

def operatorComplexification :
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) →L[ℝ]
      (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) where
  toFun A := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
    (fun i j => (((A (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ))
  map_add' := operatorComplexification_aux_add I
  map_smul' := operatorComplexification_aux_smul I
  cont := by
    let f : (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) →ₗ[ℝ]
        (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :=
      { toFun := fun A => Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
          (fun i j => (((A (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ))
        map_add' := operatorComplexification_aux_add I
        map_smul' := operatorComplexification_aux_smul I }
    exact f.continuous_of_finiteDimensional

theorem operatorComplexification_apply
    (A : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (v : EuclideanSpace ℂ I) (i : I) :
    operatorComplexification I A v i =
      ∑ j, (((A (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ) * v j := by
  rw [show operatorComplexification I A = Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
      (Matrix.of fun i j => (((A (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) from rfl]
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct]

@[simp] theorem operatorComplexification_id :
    operatorComplexification I (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ I)) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ I) := by
  ext v i
  rw [operatorComplexification_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem operatorComplexification_comp
    (A B : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :
    operatorComplexification I (B.comp A) =
      (operatorComplexification I B).comp (operatorComplexification I A) := by
  rw [show operatorComplexification I (B.comp A) = Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
      (Matrix.of fun i j => ((((B.comp A) (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) from rfl]
  rw [show operatorComplexification I B = Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
      (Matrix.of fun i j => (((B (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) from rfl]
  rw [show operatorComplexification I A = Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
      (Matrix.of fun i j => (((A (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) from rfl]
  have h1 : ∀ j, (∑ k, (A (EuclideanSpace.basisFun I ℝ j)) k • EuclideanSpace.basisFun I ℝ k)
      = A (EuclideanSpace.basisFun I ℝ j) := by
    intro j
    conv_rhs => rw [← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun I ℝ)
      (A (EuclideanSpace.basisFun I ℝ j))]
    simp only [EuclideanSpace.basisFun_repr]
  have hcoord : ∀ j, B (A (EuclideanSpace.basisFun I ℝ j)) =
      ∑ k, (A (EuclideanSpace.basisFun I ℝ j)) k • B (EuclideanSpace.basisFun I ℝ k) := by
    intro j
    conv_lhs => rw [← h1 j]
    simp only [map_sum, ContinuousLinearMap.map_smul]
  have hM : (Matrix.of fun i j => ((((B.comp A) (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ))
      = Matrix.of (fun i j => (((B (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ))
        * Matrix.of (fun i j => (((A (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [ContinuousLinearMap.comp_apply, hcoord j]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_congr rfl (fun k _ => mul_comm _ _)]
  rw [hM, map_mul]
  ext v
  simp [ContinuousLinearMap.mul_apply]

private lemma conjTranspose_mul_self_orthogonalMatrix
    (q : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) :
    Matrix.conjTranspose (Matrix.of fun i j => (((q (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) *
      (Matrix.of fun i j => (((q (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hsum : (∑ i, (q (EuclideanSpace.basisFun I ℝ j)) i *
      (q (EuclideanSpace.basisFun I ℝ k)) i : ℝ) = if j = k then 1 else 0 := by
    rw [show (∑ i, (q (EuclideanSpace.basisFun I ℝ j)) i *
        (q (EuclideanSpace.basisFun I ℝ k)) i : ℝ) =
        inner ℝ (q (EuclideanSpace.basisFun I ℝ j)) (q (EuclideanSpace.basisFun I ℝ k)) from by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
    rw [q.inner_map_map]
    exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun I ℝ).orthonormal) j k
  rw [hsum]
  by_cases h : j = k <;> simp [h]

private lemma star_mul_self_operatorComplexification_orthogonal
    (q : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) :
    star (operatorComplexification I q.toContinuousLinearEquiv.toContinuousLinearMap) *
      operatorComplexification I q.toContinuousLinearEquiv.toContinuousLinearMap = 1 := by
  rw [show operatorComplexification I q.toContinuousLinearEquiv.toContinuousLinearMap =
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
        (Matrix.of fun i j => (((q (EuclideanSpace.basisFun I ℝ j)) i : ℝ) : ℂ)) from rfl]
  rw [← map_star, Matrix.star_eq_conjTranspose, ← map_mul,
    conjTranspose_mul_self_orthogonalMatrix I q, map_one]

 lemma inner_operatorComplexification_orthogonal
    (q : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) (v w : EuclideanSpace ℂ I) :
    inner ℂ (operatorComplexification I q.toContinuousLinearEquiv.toContinuousLinearMap v)
      (operatorComplexification I q.toContinuousLinearEquiv.toContinuousLinearMap w) =
      inner ℂ v w := by
  have hKK := star_mul_self_operatorComplexification_orthogonal I q
  rw [← ContinuousLinearMap.adjoint_inner_right]
  show inner ℂ v (star (operatorComplexification I q.toContinuousLinearEquiv.toContinuousLinearMap)
      (operatorComplexification I q.toContinuousLinearEquiv.toContinuousLinearMap w)) = inner ℂ v w
  rw [← mul_apply_eq_comp, hKK, one_apply_eq_self]

def orthogonalComplexification
    (q : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) :
    EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I where
  toLinearEquiv :=
    { toLinearMap :=
        (operatorComplexification I
          q.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap
      invFun := operatorComplexification I
        q.symm.toContinuousLinearEquiv.toContinuousLinearMap
      left_inv := by
        intro v
        have hcomp : (q.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
            q.toContinuousLinearEquiv.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ I) := by
          ext w
          simp
        have h := congrArg (fun f : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I => f v)
          (operatorComplexification_comp I q.toContinuousLinearEquiv.toContinuousLinearMap
            q.symm.toContinuousLinearEquiv.toContinuousLinearMap)
        rw [hcomp, operatorComplexification_id, ContinuousLinearMap.id_apply] at h
        exact h.symm
      right_inv := by
        intro v
        have hcomp : (q.toContinuousLinearEquiv.toContinuousLinearMap).comp
            q.symm.toContinuousLinearEquiv.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ I) := by
          ext w
          simp
        have h := congrArg (fun f : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I => f v)
          (operatorComplexification_comp I q.symm.toContinuousLinearEquiv.toContinuousLinearMap
            q.toContinuousLinearEquiv.toContinuousLinearMap)
        rw [hcomp, operatorComplexification_id, ContinuousLinearMap.id_apply] at h
        exact h.symm }
  norm_map' := by
    intro v
    show ‖(operatorComplexification I q.toContinuousLinearEquiv.toContinuousLinearMap) v‖ = ‖v‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_operatorComplexification_orthogonal I q v v,
      ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

theorem orthogonalComplexification_toContinuousLinearMap
    (q : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) :
    (orthogonalComplexification I q).toContinuousLinearEquiv.toContinuousLinearMap =
      operatorComplexification I q.toContinuousLinearEquiv.toContinuousLinearMap := by
  ext v
  rfl

@[simp] theorem orthogonalComplexification_refl :
    orthogonalComplexification I (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ I)) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ I) := by
  apply LinearIsometryEquiv.ext
  intro v
  change operatorComplexification I (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ I)) v = v
  rw [operatorComplexification_id]
  rfl

@[simp] theorem orthogonalComplexification_symm
    (q : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) :
    orthogonalComplexification I q.symm = (orthogonalComplexification I q).symm := by
  ext v
  rfl

theorem contDiffOn_operatorComplexification
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} (hD : IsOpen D)
    {A : X → (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A D) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => operatorComplexification I (A x)) D := by
  exact hA.continuousLinearMap_comp (operatorComplexification I)

end KPContCotangentRealOrthogonalComplexification
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EulerProducts.GeometricProduct
section








namespace DedekindZetaZeroFree.ExteriorEulerGeometricProduct
noncomputable section
open scoped Classical BigOperators Topology
open Filter

set_option maxHeartbeats 1000000

private theorem finite_geom (ι : Type*) [Fintype ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) :
    Summable (fun f : ι → ℕ => ‖∏ i, z i ^ f i‖) ∧
    HasSum (fun f : ι → ℕ => ∏ i, z i ^ f i) (∏ i, (1 - z i)⁻¹) := by
  classical
  revert z hz
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ (z : ι → ℂ), (∀ i, ‖z i‖ < 1) →
    Summable (fun f : ι → ℕ => ‖∏ i, z i ^ f i‖) ∧
    HasSum (fun f : ι → ℕ => ∏ i, z i ^ f i) (∏ i, (1 - z i)⁻¹)) ?_ ?_ ?_ ι
  · intro α β _ e ih z hz
    letI : Fintype α := Fintype.ofEquiv β e.symm
    let E := Equiv.piCongrLeft (fun _ : β => ℕ) e
    have h := ih (z ∘ e) (fun i => hz (e i))
    constructor
    · apply E.summable_iff.mp
      simpa [E, Function.comp_def, ← Equiv.prod_comp e] using h.1
    · apply E.hasSum_iff.mp
      simpa [E, Function.comp_def, ← Equiv.prod_comp e] using h.2
  · intro z hz
    have h : (fun f : PEmpty → ℕ => ∏ i, z i ^ f i) = fun _ => (1 : ℂ) := by ext f; simp
    rw [h]
    exact ⟨(hasSum_fintype _).summable, by simpa using (hasSum_fintype (fun _ : PEmpty → ℕ => (1 : ℂ)))⟩
  · intro α _ ih z hz
    have h := ih (fun i => z (some i)) (fun i => hz (some i))
    have hg := hasSum_geometric_of_norm_lt_one (hz none)
    have hn : Summable (fun n : ℕ => ‖z none ^ n‖) := by
      simpa [norm_pow] using (hasSum_geometric_of_norm_lt_one (by simpa using hz none : ‖‖z none‖‖ < 1)).summable
    have hp : Summable (fun f : ℕ × (α → ℕ) => ‖z none ^ f.1 * ∏ i, z (some i) ^ f.2 i‖) := by
      simp_rw [norm_mul]
      exact hn.mul_of_nonneg h.1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    let E : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd
    constructor
    · simpa [E, Function.comp_def, Fintype.prod_option] using E.summable_iff.mpr hp
    · simpa [E, Function.comp_def, Fintype.prod_option, mul_comm] using
        E.hasSum_iff.mpr (hg.mul h.2 hp.of_norm)

private theorem supported_hasSum {P : Type*} (r : P → ℂ) (hr : ∀ p, ‖r p‖ < 1) (s : Finset P) :
    HasSum (fun e : {e : P →₀ ℕ // (↑e.support : Set P) ⊆ (s : Set P)} =>
      e.val.prod (fun p k => r p ^ k)) (∏ p ∈ s, (1 - r p)⁻¹) := by
  classical
  let E := (Finsupp.restrictSupportEquiv (s : Set P) ℕ).trans Finsupp.equivFunOnFinite
  have he (e : {e : P →₀ ℕ // (↑e.support : Set P) ⊆ (s : Set P)}) :
      e.val.prod (fun p k => r p ^ k) = ∏ p : (s : Set P), r p ^ (E e) p := by
    rw [← Finsupp.prod_subtypeDomain_index (fun p hp => e.property hp), Finsupp.prod_fintype]
    · rfl
    · intro i; simp
  have hh := (finite_geom (s : Set P) (fun p => r p) (fun p => hr p)).2
  have ht : (∏ p : (s : Set P), (1 - r p)⁻¹) = ∏ p ∈ s, (1 - r p)⁻¹ := by
    exact Finset.prod_coe_sort s (fun p : P => (1 - r p)⁻¹)
  rw [← ht]
  simpa only [Function.comp_def, ← he] using E.hasSum_iff.mpr hh

theorem hasProd_geometric {P : Type*} (r : P → ℂ)
    (hr : ∀ p, ‖r p‖ < 1)
    (h : Summable (fun e : P →₀ ℕ => ‖e.prod (fun p k => r p ^ k)‖)) :
    HasProd (fun p => (1 - r p)⁻¹)
      (∑' e : P →₀ ℕ, e.prod (fun p k => r p ^ k)) := by
  classical
  let f : (P →₀ ℕ) → ℂ := fun e => e.prod (fun p k => r p ^ k)
  let g : Finset P → (P →₀ ℕ) → ℂ := fun s e =>
    if e.support ⊆ s then f e else 0
  have ht : Tendsto (fun s : Finset P => ∑' e, g s e) atTop (𝓝 (∑' e, f e)) := by
    apply tendsto_tsum_of_dominated_convergence h
    · intro e
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop e.support] with s hs
      simp [g, hs]
    · exact Filter.Eventually.of_forall (fun s e => by
        dsimp [g]; split_ifs <;> simp [f])
  have he (s : Finset P) : (∑' e, g s e) = ∏ p ∈ s, (1 - r p)⁻¹ := by
    have hsame (e : P →₀ ℕ) : g s e =
        {e : P →₀ ℕ | (↑e.support : Set P) ⊆ (s : Set P)}.indicator f e := by
      simp [g, Set.indicator, Finset.coe_subset]
    simp_rw [hsame]
    rw [← tsum_subtype]
    exact (supported_hasSum r hr s).tsum_eq
  change Tendsto (fun s : Finset P => ∏ p ∈ s, (1 - r p)⁻¹) atTop _
  simpa only [he] using ht

end
end DedekindZetaZeroFree.ExteriorEulerGeometricProduct

end

-- Begin source: DedekindZetaZeroFree.Analysis.Gamma.ReflectionAndReciprocalStripBounds
section






/-
Statements adapted from OpenAI's `openai/math` repository (Apache 2.0).
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/DirichletL/Mellin/VerticalContourShift.lean#L292-L444
-/

/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/Mellin/VerticalContourShift.lean.
-/

namespace DedekindZetaZeroFree.GammaBounds

open scoped BigOperators
open MeasureTheory

theorem norm_Gamma_le_real (z : ℂ) (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz,Real.Gamma_eq_integral hz]
  unfold Complex.GammaIntegral
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos (-x)).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem norm_sin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  calc
    _ ≤ ‖Complex.exp (-z*Complex.I)‖+‖Complex.exp (z*Complex.I)‖ := norm_sub_le _ _
    _ = Real.exp z.im+Real.exp (-z.im) := by simp [Complex.norm_exp]
    _ ≤ Real.exp |z.im|+Real.exp |z.im| :=
      add_le_add (Real.exp_le_exp.mpr (le_abs_self _)) (Real.exp_le_exp.mpr (neg_le_abs _))
    _ = _ := by ring

theorem Gamma_ne_zero_of_im_ne_zero (z : ℂ) (hz : z.im ≠ 0) :
    Complex.Gamma z ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro n he
  apply hz
  have h:=congrArg Complex.im he
  simpa using h

theorem inverse_Gamma_reflection (z : ℂ) (hz : z.im ≠ 0) :
    (Complex.Gamma z)⁻¹ =
      Complex.Gamma (1 - z) * Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) := by
  have hg:=Gamma_ne_zero_of_im_ne_zero z hz
  have hh:=Gamma_ne_zero_of_im_ne_zero (1-z) (by simpa using hz)
  have hp : (Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : Complex.sin (Real.pi*z)≠0 := by
    intro hs
    have he:=Complex.Gamma_mul_Gamma_one_sub z
    rw [hs,div_zero] at he
    exact (mul_ne_zero hg hh) he
  apply mul_left_cancel₀ hg
  rw [mul_inv_cancel₀ hg]
  symm
  calc
    _ = (Complex.Gamma z*Complex.Gamma (1-z))*Complex.sin (Real.pi*z)/Real.pi := by ring
    _ = 1 := by
      rw [Complex.Gamma_mul_Gamma_one_sub,div_mul_cancel₀ _ hs,div_self hp]

theorem inverse_Gamma_norm_of_left (z : ℂ) (hz : z.re < 1) (hi : z.im ≠ 0) :
    ‖(Complex.Gamma z)⁻¹‖ ≤
      (Real.Gamma (1 - z.re) / Real.pi) * Real.exp (Real.pi * |z.im|) := by
  rw [inverse_Gamma_reflection z hi,norm_div,norm_mul,
    Complex.norm_of_nonneg Real.pi_pos.le]
  have hgamma:=norm_Gamma_le_real (1-z) (by simp;linarith)
  have hsin:=norm_sin_le_exp_abs_im (Real.pi*z)
  simp only [Complex.sub_re,Complex.one_re] at hgamma
  have him : |((Real.pi:ℂ)*z).im|=Real.pi*|z.im| := by
    simp [abs_mul]
  rw [him] at hsin
  calc
    _ ≤ (Real.Gamma (1-z.re)*Real.exp (Real.pi*|z.im|))/Real.pi :=
      div_le_div_of_nonneg_right
        (mul_le_mul hgamma hsin (norm_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le)
        Real.pi_pos.le
    _ = _ := by ring

theorem inverse_Gamma_shift (z : ℂ) (n : ℕ) :
    (Complex.Gamma z)⁻¹ =
      (∏ k ∈ Finset.range n, (z + (k : ℂ))) * (Complex.Gamma (z + (n : ℂ)))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    rw [ih, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + (n : ℂ))]
    simp only [add_assoc, mul_assoc]

theorem inverse_Gamma_norm_le_shift_left (z : ℂ) (n : ℕ) (hi : 1 ≤ |z.im|) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ ‖(Complex.Gamma (z - (n : ℂ)))⁻¹‖ := by
  have he:=congrArg norm (inverse_Gamma_shift (z-n) n)
  simp only [sub_add_cancel,norm_mul] at he
  have hprod : 1≤‖∏k∈Finset.range n,(z-(n:ℂ)+k)‖ := by
    rw [norm_prod]
    apply Finset.one_le_prod₀
    intro k hk
    calc
      1 ≤ |z.im| := hi
      _ = |(z-(n:ℂ)+k).im| := by simp
      _ ≤ _ := Complex.abs_im_le_norm _
  rw [he]
  exact le_mul_of_one_le_left (norm_nonneg _) hprod

theorem real_Gamma_compact_bound (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Icc a b, Real.Gamma x ≤ C := by
  have hc : ContinuousOn Real.Gamma (Set.Icc a b) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono (fun x hx=>ha.trans_le hx.1)
  obtain ⟨C,hC⟩:=(isCompact_Icc : IsCompact (Set.Icc a b)).bddAbove_image hc
  refine ⟨|C|+1,by positivity,?_⟩
  intro x hx
  exact (hC (Set.mem_image_of_mem _ hx)).trans (by linarith [le_abs_self C])

theorem inverse_Gamma_compact_strip_bound (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc a b, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖(Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ C := by
  have hc : Continuous (fun p : ℝ×ℝ=>
      ‖(Complex.Gamma ((p.1:ℂ)+p.2*Complex.I))⁻¹‖) :=
    (Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)).norm
  obtain ⟨C,hC⟩:=((isCompact_Icc : IsCompact (Set.Icc a b)).prod
    (isCompact_Icc : IsCompact (Set.Icc (-1:ℝ) 1))).bddAbove_image hc.continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro σ hσ t ht
  exact (hC ⟨(σ,t),⟨hσ,ht⟩,rfl⟩).trans (by linarith [le_abs_self C])

theorem inverse_Gamma_strip_exp_bound (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖(Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤
        C * Real.exp (Real.pi * |t|) := by
  obtain ⟨n,hn⟩:=exists_nat_gt b
  obtain ⟨Cg,hCg,hg⟩:=real_Gamma_compact_bound ((n:ℝ)+1-b) ((n:ℝ)+1-a) (by linarith)
  obtain ⟨Cc,hCc,hc⟩:=inverse_Gamma_compact_strip_bound a b
  refine ⟨Cc+Cg/Real.pi,by positivity,?_⟩
  intro σ hσ t
  have hexp : 1≤Real.exp (Real.pi*|t|) := Real.one_le_exp (by positivity)
  by_cases ht:|t|≤1
  · have hsmall:=hc σ hσ t (abs_le.mp ht)
    calc
      _ ≤ Cc := hsmall
      _ ≤ Cc+Cg/Real.pi := le_add_of_nonneg_right (by positivity)
      _ ≤ (Cc+Cg/Real.pi)*Real.exp (Real.pi*|t|) :=
        le_mul_of_one_le_right (by positivity) hexp
  · have ht1 : 1 < |t| :=lt_of_not_ge ht
    have ht0 : t≠0 := by intro ht0;subst t;norm_num at ht1
    let z : ℂ := (σ:ℂ)+t*Complex.I
    let w : ℂ := z-n
    have hw : w.re<1 := by
      dsimp [w,z]
      simp only [Complex.ofReal_re,Complex.mul_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
        sub_zero,add_zero]
      linarith [hσ.2]
    have hwi : w.im≠0 := by simpa [w,z] using ht0
    have he : 1-w.re=(n:ℝ)+1-σ := by simp [w,z];ring
    have hi : w.im=t := by simp [w,z]
    have hbound:=inverse_Gamma_norm_of_left w hw hwi
    rw [he,hi] at hbound
    have hgbound:=hg ((n:ℝ)+1-σ) ⟨by linarith [hσ.2],by linarith [hσ.1]⟩
    calc
      _ ≤ ‖(Complex.Gamma w)⁻¹‖ :=
        inverse_Gamma_norm_le_shift_left z n (by simpa [z] using ht1.le)
      _ ≤ (Real.Gamma ((n:ℝ)+1-σ)/Real.pi)*Real.exp (Real.pi*|t|) := hbound
      _ ≤ (Cg/Real.pi)*Real.exp (Real.pi*|t|) := by gcongr
      _ ≤ (Cc+Cg/Real.pi)*Real.exp (Real.pi*|t|) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCc.le) (Real.exp_pos _).le

theorem inverse_Gamma_strip_exp_bound_complex (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc a b →
      ‖(Complex.Gamma z)⁻¹‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨C,hC,hb⟩:=inverse_Gamma_strip_exp_bound a b
  refine ⟨C,hC,?_⟩
  intro z hz
  simpa only [Complex.re_add_im] using hb z.re hz z.im

end DedekindZetaZeroFree.GammaBounds

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ReciprocalGammaStripBounds
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/Mellin/VerticalContourShift.lean.
-/

namespace DedekindZetaZeroFree

noncomputable section

def reciprocalGamma (z : ℂ) : ℂ := (Complex.Gamma z)⁻¹

theorem reciprocalGamma_differentiable : Differentiable ℂ reciprocalGamma := by
  exact Complex.differentiable_one_div_Gamma

@[simp] theorem reciprocalGamma_neg_nat (n : ℕ) : reciprocalGamma (-(n : ℂ)) = 0 := by
  simp [reciprocalGamma, Complex.Gamma_neg_nat_eq_zero]

theorem reciprocalGamma_strip_exp_bound (a b : ℝ) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖reciprocalGamma z‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨C, hC, hbound⟩ := GammaBounds.inverse_Gamma_strip_exp_bound_complex a b
  exact ⟨C, hC, fun z ha hb => hbound z ⟨ha, hb⟩⟩

def thetaProfileReciprocalMellinFactor (C₀ A₀ : ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  (C₀ : ℂ)⁻¹ * (A₀ : ℂ) ^ (-s) *
    (reciprocalGamma (s + 5 / 6) * reciprocalGamma (s + 7 / 6)) ^ r

theorem thetaProfileReciprocalMellinFactor_differentiable
    (C₀ A₀ : ℝ) (r : ℕ) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (hr : 1 ≤ r) :
    Differentiable ℂ (thetaProfileReciprocalMellinFactor C₀ A₀ r) := by
  have hp : Differentiable ℂ (fun s : ℂ => (A₀ : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hA₀.ne'))
  have h₁ : Differentiable ℂ (fun s : ℂ => reciprocalGamma (s + 5 / 6)) :=
    reciprocalGamma_differentiable.comp (differentiable_id.add_const _)
  have h₂ : Differentiable ℂ (fun s : ℂ => reciprocalGamma (s + 7 / 6)) :=
    reciprocalGamma_differentiable.comp (differentiable_id.add_const _)
  exact (hp.const_mul _).mul ((h₁.mul h₂).pow r)

theorem thetaProfileReciprocalMellinFactor_strip_exp_bound
    (C₀ A₀ : ℝ) (r : ℕ) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (hr : 1 ≤ r)
    (a b : ℝ) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖thetaProfileReciprocalMellinFactor C₀ A₀ r s‖ ≤
        C * Real.exp (2 * Real.pi * (r : ℝ) * |s.im|) := by
  obtain ⟨C₁, hC₁, h₁⟩ := reciprocalGamma_strip_exp_bound
    (a + 5 / 6) (b + 5 / 6) (by linarith)
  obtain ⟨C₂, hC₂, h₂⟩ := reciprocalGamma_strip_exp_bound
    (a + 7 / 6) (b + 7 / 6) (by linarith)
  let D : ℝ := Real.exp (|Real.log A₀| * max |a| |b|)
  have hD : 0 < D := Real.exp_pos _
  have hnorm : 0 < ‖(C₀ : ℂ)⁻¹‖ :=
    norm_pos_iff.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hC₀.ne'))
  refine ⟨‖(C₀ : ℂ)⁻¹‖ * D * (C₁ * C₂) ^ r, by positivity, ?_⟩
  intro s ha hb
  have hp : ‖(A₀ : ℂ) ^ (-s)‖ ≤ D := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hA₀, Real.rpow_def_of_pos hA₀]
    apply Real.exp_le_exp.mpr
    calc
      Real.log A₀ * (-s).re ≤ |Real.log A₀ * (-s).re| := le_abs_self _
      _ = |Real.log A₀| * |s.re| := by simp [abs_mul]
      _ ≤ |Real.log A₀| * max |a| |b| :=
        mul_le_mul_of_nonneg_left (abs_le_max_abs_abs ha hb) (abs_nonneg _)
  have hb₁ := h₁ (s + 5 / 6) (by norm_num; linarith) (by norm_num; linarith)
  have hb₂ := h₂ (s + 7 / 6) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hb₁ hb₂
  have hpair : ‖reciprocalGamma (s + 5 / 6) * reciprocalGamma (s + 7 / 6)‖ ≤
      (C₁ * C₂) * Real.exp (2 * Real.pi * |s.im|) := by
    rw [norm_mul]
    calc
      _ ≤ (C₁ * Real.exp (Real.pi * |s.im|)) *
          (C₂ * Real.exp (Real.pi * |s.im|)) :=
        mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show 2 * Real.pi * |s.im| = Real.pi * |s.im| + Real.pi * |s.im| by ring,
          Real.exp_add]
        ring
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hpair r
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have he : (r : ℝ) * (2 * Real.pi * |s.im|) =
      2 * Real.pi * (r : ℝ) * |s.im| := by ring
  rw [he] at hpow
  simp only [thetaProfileReciprocalMellinFactor, norm_mul, norm_pow]
  rw [norm_mul] at hpow
  calc
    _ ≤ (‖(C₀ : ℂ)⁻¹‖ * D) *
        ((C₁ * C₂) ^ r * Real.exp (2 * Real.pi * (r : ℝ) * |s.im|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) hpow
        (by positivity) (by positivity)
    _ = _ := by ring

end

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Analysis.LogarithmicPowerBounds
section






namespace DedekindZetaZeroFree.RepresentationTheory.ActualRowTransfer

theorem log_square_le_rpow (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 1 ≤ Z →
      (1 + Real.log Z) ^ 2 ≤ C * Z ^ η := by
  refine ⟨7 * (1 + η⁻¹) ^ 2, by positivity, ?_⟩
  intro Z hZ
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  set t := Real.log Z with ht
  have ht0 : 0 ≤ t := Real.log_nonneg hZ
  set u := η * t with hu
  have hu0 : 0 ≤ u := mul_nonneg hη.le ht0
  have hexppos : 0 < Real.exp u := Real.exp_pos u

  have hule : u ≤ Real.exp u := by
    have := Real.add_one_le_exp u
    linarith
  have h1le : 1 ≤ Real.exp u := Real.one_le_exp hu0

  have hsq : u ^ 2 ≤ 4 * Real.exp u := by
    have hhalf : u / 2 ≤ Real.exp (u / 2) := by
      have := Real.add_one_le_exp (u / 2); linarith
    have hpow : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have hexp : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
      rw [pow_two, ← Real.exp_add]; ring_nf
    rw [hexp] at hpow
    nlinarith [hpow]
  have hquad : (1 + u) ^ 2 ≤ 7 * Real.exp u := by
    have : (1 + u) ^ 2 = 1 + 2 * u + u ^ 2 := by ring
    rw [this]
    nlinarith [h1le, hule, hsq, hexppos.le]

  have hlin : 1 + t ≤ (1 + η⁻¹) * (1 + u) := by
    have h : (1 + η⁻¹) * (1 + u) - (1 + t) = η * t + η⁻¹ := by
      rw [hu]; field_simp; ring
    nlinarith [h, hη.le, inv_pos.mpr hη, ht0]
  have hstep : (1 + t) ^ 2 ≤ (1 + η⁻¹) ^ 2 * (1 + u) ^ 2 := by
    calc (1 + t) ^ 2 ≤ ((1 + η⁻¹) * (1 + u)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hlin 2
      _ = (1 + η⁻¹) ^ 2 * (1 + u) ^ 2 := by ring
  have hmain : (1 + t) ^ 2 ≤ 7 * (1 + η⁻¹) ^ 2 * Real.exp u := by
    have hfac : (1 + η⁻¹) ^ 2 * (1 + u) ^ 2 ≤ (1 + η⁻¹) ^ 2 * (7 * Real.exp u) :=
      mul_le_mul_of_nonneg_left hquad (by positivity)
    nlinarith [hstep, hfac]
  have hZeta : Real.exp u = Z ^ η := by
    rw [hu, ht, Real.rpow_def_of_pos hZpos]; ring_nf
  rw [hZeta] at hmain
  calc (1 + Real.log Z) ^ 2 = (1 + t) ^ 2 := by rw [ht]
    _ ≤ 7 * (1 + η⁻¹) ^ 2 * Z ^ η := hmain

end DedekindZetaZeroFree.RepresentationTheory.ActualRowTransfer

end

-- Begin source: DedekindZetaZeroFree.Analysis.ContinuousLinearMaps.DenseBoundedExtension
section






noncomputable section

namespace DedekindZetaZeroFree.KPLocalizedFormGraph

theorem dense_bounded_extension
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E V W H : Type*} [AddCommGroup E] [Module 𝕜 E]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (e : E →ₗ[𝕜] V) (he : DenseRange e)
    (S : E →ₗ[𝕜] W) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ u, ‖S u‖ ≤ C * ‖e u‖)
    (J : W →L[𝕜] H) (T : V →L[𝕜] H)
    (hprojection : ∀ u, J (S u) = T (e u)) :
    ∃ L : V →L[𝕜] W, ‖L‖ ≤ C ∧ (∀ u, L (e u) = S u) ∧ J.comp L = T := by
  set L : V →L[𝕜] W := LinearMap.extendOfNorm (σ₁₂ := RingHom.id 𝕜) S e with hL
  refine ⟨L, ?_, ?_, ?_⟩
  · rw [hL]
    exact LinearMap.opNorm_extendOfNorm_le he hC hbound
  · intro u
    rw [hL]
    exact LinearMap.extendOfNorm_eq he ⟨C, hbound⟩ u
  · apply DFunLike.coe_injective
    refine DenseRange.equalizer he (J.comp L).continuous T.continuous ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, hL,
      LinearMap.extendOfNorm_eq he ⟨C, hbound⟩ u, hprojection u]

end DedekindZetaZeroFree.KPLocalizedFormGraph

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.ClosedOperators.ClosedGraphLimits
section






noncomputable section
open Filter
namespace DedekindZetaZeroFree.KPCuspCutoffGraphApproximation

theorem closed_graph_limit
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Δ : H →ₗ.[ℂ] H) (hclosed : Δ.IsClosed)
    (z : ℕ → H × H) (hz : ∀ n, ∃ hn : (z n).1 ∈ Δ.domain,
      Δ ⟨(z n).1, hn⟩ = (z n).2)
    (u v : H) (hlim : Tendsto z atTop (nhds (u,v))) :
    ∃ hu : u ∈ Δ.domain, Δ ⟨u,hu⟩ = v := by
  have hgclosed : IsClosed (Δ.graph : Set (H × H)) := hclosed
  have hmem : (u, v) ∈ Δ.graph := by
    refine hgclosed.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    obtain ⟨hn, hval⟩ := hz n
    show z n ∈ Δ.graph
    rw [LinearPMap.mem_graph_iff]
    exact ⟨⟨(z n).1, hn⟩, rfl, hval⟩
  rw [LinearPMap.mem_graph_iff] at hmem
  obtain ⟨y, hy1, hy2⟩ := hmem
  change (↑y : H) = u at hy1
  have hu : u ∈ Δ.domain := hy1 ▸ y.property
  refine ⟨hu, ?_⟩
  have hsub : (⟨u, hu⟩ : Δ.domain) = y := by
    ext
    exact hy1.symm
  rw [hsub, hy2]

end DedekindZetaZeroFree.KPCuspCutoffGraphApproximation

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.RightFrame.PullbackWords
section









noncomputable section

open scoped BigOperators

namespace DedekindZetaZeroFree.RightFrame.PullbackWords

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {B : Type*}

def directionalWord (fields : B → E → E) : List B → (E → ℂ) → E → ℂ
  | [], u => u
  | b :: r, u => fun x => fderiv ℝ (directionalWord fields r u) x (fields b x)

def constantDirectionWord (w : List P) (u : P → ℂ) : P → ℂ :=
  directionalWord (fun (v : P) (_ : P) => v) w u

section TransportProof
open Topology
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [Fintype B]

private lemma inverse_coefficients (U : Set E) (O : Set P) (hU : IsOpen U) (hO : IsOpen O)
    (fields : B → E → E) (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (ψ : P → E) (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ O) (hψU : Set.MapsTo ψ O U)
    (v : P) :
    ∃ a : B → P → ℝ, (∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (a b) O) ∧
      ∀ x ∈ O, fderiv ℝ ψ x v = ∑ b, a b x • fields b (ψ x) := by
  let A : E → (B → ℝ) →L[ℝ] E := fun x =>
    ∑ b, (ContinuousLinearMap.proj b).smulRight (fields b x)
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) A U := by
    apply ContDiffOn.sum
    intro b _
    exact contDiffOn_const.smulRight (hfields b)
  have hAe (x : E) (hx : x ∈ U) : ∃ e : (B → ℝ) ≃L[ℝ] E, A x = e := by
    obtain ⟨e, he⟩ := hframe x hx
    refine ⟨e.equivFunL.symm, ?_⟩
    ext y
    simp only [A, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, ← he]
    change ∑ i, y i • e i = e.equivFunL.symm y
    have hrepr : ∀ i, e.repr (e.equivFunL.symm y) i = y i := by
      intro i
      change e.equivFunL (e.equivFunL.symm y) i = y i
      rw [ContinuousLinearEquiv.apply_symm_apply]
    simpa only [hrepr] using e.sum_repr (e.equivFunL.symm y)
  have hi : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ContinuousLinearMap.inverse (A x)) U := by
    intro x hx
    obtain ⟨e, he⟩ := hAe x hx
    have hInv : ContDiffAt ℝ (⊤ : ℕ∞) ContinuousLinearMap.inverse (A x) := by
      rw [he]
      exact contDiffAt_map_inverse e
    exact hInv.comp_contDiffWithinAt x (hA x hx)
  let a : B → P → ℝ := fun b x => ContinuousLinearMap.inverse (A (ψ x)) (fderiv ℝ ψ x v) b
  refine ⟨a, ?_, ?_⟩
  · intro b
    exact (contDiff_apply ℝ (fun _ : B => ℝ) b).comp_contDiffOn
      ((hi.comp hψ hψU).clm_apply ((hψ.fderiv_of_isOpen hO (by simp)).clm_apply (contDiffOn_const (c := v))))
  · intro x hx
    obtain ⟨e, he⟩ := hAe (ψ x) (hψU hx)
    have hh : A (ψ x) (ContinuousLinearMap.inverse (A (ψ x)) (fderiv ℝ ψ x v)) = fderiv ℝ ψ x v := by
      exact (show (A (ψ x)).IsInvertible from ⟨e, he.symm⟩).self_apply_inverse _
    simpa only [A, a, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply] using hh.symm
 lemma word_smooth (U : Set E) (hU : IsOpen U)
    (fields : B → E → E) (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (r : List B) (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (directionalWord fields r u) U := by
  induction r with
  | nil => exact hu
  | cons b r ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply (hfields b)

private lemma term_derivative (U : Set E) (O : Set P) (hU : IsOpen U) (hO : IsOpen O)
    (fields : B → E → E) (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (ψ : P → E) (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ O) (hψU : Set.MapsTo ψ O U)
    (v : P) (a : B → P → ℝ)
    (ha : ∀ x ∈ O, fderiv ℝ ψ x v = ∑ b, a b x • fields b (ψ x))
    (c : P → ℝ) (hc : ContDiffOn ℝ (⊤ : ℕ∞) c O) (r : List B)
    (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (x : P) (hx : x ∈ O) :
    fderiv ℝ (fun y => c y • directionalWord fields r u (ψ y)) x v =
      fderiv ℝ c x v • directionalWord fields r u (ψ x) +
        ∑ b, (c x * a b x) • directionalWord fields (b :: r) u (ψ x) := by
  have hdq := ((word_smooth U hU fields hfields r u hu).contDiffAt (hU.mem_nhds (hψU hx))).differentiableAt (by simp)
  have hdψ := (hψ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hdc := (hc.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hh := hdc.hasFDerivAt.smul (hdq.hasFDerivAt.comp x hdψ.hasFDerivAt)
  change (fderiv ℝ (c • (directionalWord fields r u ∘ ψ)) x) v = _
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  rw [ha x hx, map_sum]
  simp only [map_smul, Finset.smul_sum, smul_smul, directionalWord, Function.comp_apply]
  exact add_comm _ _

private lemma list_derivative {α : Type*} (ts : List α) (f : α → P → ℂ) (x : P)
    (hf : ∀ t ∈ ts, DifferentiableAt ℝ (f t) x) :
    HasFDerivAt (fun y => (ts.map (fun t => f t y)).sum)
      (ts.map (fun t => fderiv ℝ (f t) x)).sum x := by
  induction ts with
  | nil => simpa using hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x
  | cons t ts ih =>
    exact (hf t (by simp)).hasFDerivAt.fun_add (ih (fun r hr => hf r (by simp [hr])))
private lemma list_transport (U : Set E) (O : Set P) (hU : IsOpen U) (hO : IsOpen O)
    (fields : B → E → E) (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (ψ : P → E) (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ O) (hψU : Set.MapsTo ψ O U) (w : List P) :
    ∃ ts : List ((P → ℝ) × List B),
      (∀ t ∈ ts, ContDiffOn ℝ (⊤ : ℕ∞) t.1 O ∧ t.2.length ≤ w.length) ∧
      ∀ u : E → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u U → ∀ x ∈ O,
        constantDirectionWord w (u ∘ ψ) x =
          (ts.map (fun t => t.1 x • directionalWord fields t.2 u (ψ x))).sum := by
  classical
  induction w with
  | nil =>
    refine ⟨[(fun _ => 1, [])], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst t
      exact ⟨contDiffOn_const, by simp⟩
    · intro u hu x hx
      simp [constantDirectionWord, directionalWord]
  | cons v w ih =>
    obtain ⟨ts,hts,heq⟩ := ih
    obtain ⟨a,has,ha⟩ := inverse_coefficients U O hU hO fields hfields hframe ψ hψ hψU v
    let expand : ((P → ℝ) × List B) → List ((P → ℝ) × List B) := fun t =>
      (fun x => fderiv ℝ t.1 x v, t.2) ::
        (Finset.univ.toList.map (fun b => (fun x => t.1 x * a b x, b :: t.2)))
    refine ⟨ts.flatMap expand, ?_, ?_⟩
    · intro t ht
      obtain ⟨q,hq,ht⟩ := List.mem_flatMap.mp ht
      have hq' := hts q hq
      simp only [expand, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨b,hb,rfl⟩
      · exact ⟨(hq'.1.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const,
          hq'.2.trans (Nat.le_succ _)⟩
      · exact ⟨hq'.1.mul (has b), Nat.succ_le_succ hq'.2⟩
    · intro u hu x hx
      have he : constantDirectionWord w (u ∘ ψ) =ᶠ[𝓝 x]
          (fun y => (ts.map (fun t => t.1 y • directionalWord fields t.2 u (ψ y))).sum) :=
        Filter.Eventually.mono (hO.mem_nhds hx) (fun y hy => heq u hu y hy)
      change fderiv ℝ (constantDirectionWord w (u ∘ ψ)) x v = _
      rw [he.fderiv_eq]
      have ht (t : (P → ℝ) × List B) (hm : t ∈ ts) :
          DifferentiableAt ℝ (fun y => t.1 y • directionalWord fields t.2 u (ψ y)) x :=
        (((hts t hm).1.smul ((word_smooth U hU fields hfields t.2 u hu).comp hψ hψU)).contDiffAt
          (hO.mem_nhds hx)).differentiableAt (by simp)
      rw [(list_derivative ts (fun t y => t.1 y • directionalWord fields t.2 u (ψ y)) x ht).fderiv]
      rw [show (ts.flatMap expand).map (fun t => t.1 x • directionalWord fields t.2 u (ψ x)) =
          (ts.map (fun t => (expand t).map (fun q => q.1 x • directionalWord fields q.2 u (ψ x)))).flatten by
        simp [List.flatMap, List.map_flatten, List.map_map, Function.comp_def]]
      rw [List.sum_flatten, List.map_map]
      rw [show ((ts.map (fun t => fderiv ℝ
          (fun y => t.1 y • directionalWord fields t.2 u (ψ y)) x)).sum) v =
          (ts.map (fun t => fderiv ℝ (fun y => t.1 y • directionalWord fields t.2 u (ψ y)) x v)).sum by
        simpa only [List.map_map, Function.comp_def, ContinuousLinearMap.apply_apply] using
          map_list_sum (ContinuousLinearMap.apply ℝ ℂ v)
            (ts.map (fun t => fderiv ℝ (fun y => t.1 y • directionalWord fields t.2 u (ψ y)) x))]
      congr 1
      apply List.map_congr_left
      intro t htmem
      rw [term_derivative U O hU hO fields hfields ψ hψ hψU v a ha t.1 (hts t htmem).1 t.2 u hu x hx]
      simp only [expand, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        Finset.sum_toList]
      congr 1
      exact (Finset.sum_map_toList _ _).symm

end TransportProof

theorem transport [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [Fintype B]
    (U : Set E) (O : Set P) (hU : IsOpen U) (hO : IsOpen O)
    (fields : B → E → E)
    (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (ψ : P → E) (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ O)
    (hψU : Set.MapsTo ψ O U) (w : List P) :
    ∃ N : ℕ, ∃ c : Fin N → P → ℝ, ∃ r : Fin N → List B,
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (c i) O) ∧
      (∀ i, (r i).length ≤ w.length) ∧
      ∀ u : E → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u U → ∀ x ∈ O,
        constantDirectionWord w (u ∘ ψ) x =
          ∑ i : Fin N, c i x • directionalWord fields (r i) u (ψ x) := by
  obtain ⟨ts, hts, heq⟩ := list_transport U O hU hO fields hfields hframe ψ hψ hψU w
  refine ⟨ts.length, (fun i => (ts.get i).1), (fun i => (ts.get i).2), ?_, ?_, ?_⟩
  · intro i
    exact (hts _ (List.get_mem _ _)).1
  · intro i
    exact (hts _ (List.get_mem _ _)).2
  · intro u hu x hx
    rw [heq u hu x hx]
    conv_lhs => rw [← List.ofFn_get ts, List.map_ofFn, List.sum_ofFn]
    rfl

end DedekindZetaZeroFree.RightFrame.PullbackWords

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.RightFrame.CauchyCoefficient
section








noncomputable section

namespace DedekindZetaZeroFree.RightFrame.CauchyCoefficient

open PullbackWords

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Type*}

def cauchyCoefficient (h : ℂ → E → ℂ) (s₀ : ℂ) (r : ℝ) (k : ℕ) : E → ℂ :=
  fun x => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    circleIntegral (fun z => (z - s₀) ^ (-((k : ℤ) + 1)) * h z x) s₀ r

section

open Filter MeasureTheory
open scoped Topology ContDiff BigOperators

variable [FiniteDimensional ℝ E]

private theorem cm_cont {X : Type*} [TopologicalSpace X] (n : ℕ)
    (F : X → E [×n]→L[ℝ] ℂ) (S : Set X)
    (h : ∀ m, ContinuousOn (fun x => F x m) S) : ContinuousOn F S := by
  induction n with
  | zero =>
    have hh := (continuousMultilinearCurryFin0 ℝ E ℂ).symm.continuous.comp_continuousOn
      (h 0)
    simpa only [Function.comp_def, ← continuousMultilinearCurryFin0_apply,
      LinearIsometryEquiv.symm_apply_apply] using hh
  | succ n ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℂ
    have hh : ContinuousOn (fun x => L (F x)) S := by
      apply continuousOn_clm_apply.mpr
      intro v
      apply ih
      intro m
      exact h (Fin.cons v m)
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      L.symm.continuous.comp_continuousOn hh

private theorem jet_word (n : ℕ) (u : E → ℂ) (U : Set E) (hU : IsOpen U)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (x : E) (hx : x ∈ U) (m : Fin n → E) :
    iteratedFDeriv ℝ n u x m = constantDirectionWord (List.ofFn m) u x := by
  induction n generalizing x with
  | zero => simp [constantDirectionWord, directionalWord, iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [((hu x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) |>.iteratedFDeriv_succ_apply_left']
    have heq : (fun y => iteratedFDeriv ℝ n u y (Fin.tail m)) =ᶠ[𝓝 x]
        constantDirectionWord (List.ofFn (Fin.tail m)) u :=
      eventually_of_mem (hU.mem_nhds hx) fun y hy => ih y hy _
    rw [heq.fderiv_eq]
    simp only [List.ofFn_succ, constantDirectionWord, directionalWord]
    rfl

private theorem jet_joint {B : Type*} [Fintype B]
    (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (D : Set ℂ) (h : ℂ → E → ℂ)
    (hsp : ∀ z ∈ D, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
    (hj : ∀ w K, IsCompact K → K ⊆ U →
      ContinuousOn (fun p : ℂ × E => directionalWord fields w (h p.1) p.2) (D ×ˢ K))
    (n : ℕ) (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
    ContinuousOn (fun p : ℂ × E => iteratedFDeriv ℝ n (h p.1) p.2) (D ×ˢ K) := by
  apply cm_cont
  intro m
  obtain ⟨N,c,w,hc,_,heq⟩ := transport U U hU hU fields hfields hframe
    id contDiffOn_id (fun _ hx => hx) (List.ofFn m)
  have hsum : ContinuousOn (fun p : ℂ × E =>
      ∑ i : Fin N, c i p.2 • directionalWord fields (w i) (h p.1) p.2) (D ×ˢ K) := by
    apply continuousOn_finsetSum
    intro i _
    exact ((hc i).continuousOn.comp continuous_snd.continuousOn
      (fun p (hp : p ∈ D ×ˢ K) => hKU hp.2)).smul (hj (w i) K hK hKU)
  apply hsum.congr
  intro p hp
  dsimp only
  rw [jet_word n (h p.1) U hU (hsp p.1 hp.1) p.2 (hKU hp.2) m]
  simpa [Function.comp_def] using (heq (h p.1) (hsp p.1 hp.1) p.2 (hKU hp.2))

private theorem word_smooth {B : Type*} (U : Set E) (hU : IsOpen U)
    (fields : B → E → E) (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (w : List B) :
    ContDiffOn ℝ (⊤ : ℕ∞) (directionalWord fields w u) U := by
  induction w with
  | nil => exact hu
  | cons b w ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply (hf b)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem dominated_jets
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (F : E → X → ℂ) (S : Set E) (hS : IsOpen S)
    (hsmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => F u x) S)
    (hmeas : ∀ n : ℕ, ∀ u ∈ S,
      AEStronglyMeasurable (fun x => iteratedFDerivWithin ℝ n (fun v => F v x) S u) μ)
    (hbound : ∀ n : ℕ, ∀ u ∈ S, ∃ (s : Set E) (b : X → ℝ),
      s ∈ nhds u ∧ s ⊆ S ∧ Integrable b μ ∧
        ∀ᵐ x ∂μ, ∀ v ∈ s, ‖iteratedFDerivWithin ℝ n (fun w => F w x) S v‖ ≤ b x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ∫ x, F u x ∂μ) S ∧
      ∀ n : ℕ, ∀ u ∈ S,
        iteratedFDerivWithin ℝ n (fun v => ∫ x, F v x ∂μ) S u =
          ∫ x, iteratedFDerivWithin ℝ n (fun v => F v x) S u ∂μ := by
  have hint (n : ℕ) (u : E) (hu : u ∈ S) :
      Integrable (fun x => iteratedFDerivWithin ℝ n (fun v => F v x) S u) μ := by
    obtain ⟨s, b, hs, _, hb, h⟩ := hbound n u hu
    exact hb.mono' (hmeas n u hu) (h.mono fun x hx => hx u (mem_of_mem_nhds hs))
  let A (n : ℕ) (u : E) := ∫ x, iteratedFDerivWithin ℝ n (fun v => F v x) S u ∂μ
  have hd (n : ℕ) (u : E) (hu : u ∈ S) : HasFDerivAt (A n)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ) (A (n + 1) u)) u := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ
    obtain ⟨s, b, hs, hsS, hb, h⟩ := hbound (n + 1) u hu
    have hf'm : AEStronglyMeasurable (fun x =>
        fderivWithin ℝ (iteratedFDerivWithin ℝ n (fun v => F v x) S) S u) μ := by
      exact L.continuous.comp_aestronglyMeasurable (hmeas (n + 1) u hu)
    have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun v x => iteratedFDerivWithin ℝ n (fun w => F w x) S v)
      (F' := fun v x => fderivWithin ℝ (iteratedFDerivWithin ℝ n (fun w => F w x) S) S v)
      hs (Filter.eventually_of_mem (hS.mem_nhds hu) (fun v hv => hmeas n v hv)) (hint n u hu) hf'm
      (h.mono fun x hx v hv => by
        change ‖L (iteratedFDerivWithin ℝ (n + 1) (fun w => F w x) S v)‖ ≤ b x
        rw [L.norm_map]
        exact hx v hv) hb
      (Eventually.of_forall fun x v hv =>
        (((hsmooth x).differentiableOn_iteratedFDerivWithin (m := n)
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) hS.uniqueDiffOn v (hsS hv)).hasFDerivWithinAt
          |>.hasFDerivAt (hS.mem_nhds (hsS hv))))
    have heq : (∫ x, fderivWithin ℝ (iteratedFDerivWithin ℝ n (fun v => F v x) S) S u ∂μ) =
        L (A (n + 1) u) := by
      letI : TopologicalSpace (E [×(n + 1)]→L[ℝ] ℂ) :=
        (inferInstance : NormedAddCommGroup (E [×(n + 1)]→L[ℝ] ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      letI : TopologicalSpace (E →L[ℝ] E [×n]→L[ℝ] ℂ) :=
        (inferInstance : NormedAddCommGroup (E →L[ℝ] E [×n]→L[ℝ] ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      let Lc : (E [×(n + 1)]→L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] E [×n]→L[ℝ] ℂ) :=
        { toLinearMap := L.toLinearEquiv.toLinearMap
          cont := by convert L.continuous using 1 }
      exact @ContinuousLinearMap.integral_comp_comm X (E [×(n + 1)]→L[ℝ] ℂ)
        (E →L[ℝ] E [×n]→L[ℝ] ℂ) _ μ ℝ _ _ _ _ _ _ _ _ _ Lc _ (hint (n + 1) u hu)
    rw [heq] at hh
    exact hh
  have heq (n : ℕ) : Set.EqOn (iteratedFDerivWithin ℝ n (fun u => ∫ x, F u x ∂μ) S) (A n) S := by
    induction n with
    | zero =>
      intro u hu
      simpa [A, iteratedFDerivWithin_zero_eq_comp, Function.comp_apply] using
        ((continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearEquiv.integral_comp_comm (μ := μ) (F u)).symm
    | succ n ih =>
      intro u hu
      rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply,
        fderivWithin_congr ih (ih hu), (hd n u hu).hasFDerivWithinAt.fderivWithin (hS.uniqueDiffOn u hu)]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ).symm_apply_apply _
  refine ⟨?_, fun n u hu => heq n hu⟩
  apply (contDiffOn_iff_continuousOn_differentiableOn hS.uniqueDiffOn).mpr
  constructor
  · intro n hn
    have hA : ContinuousOn (A n) S := fun u hu => (hd n u hu).continuousAt.continuousWithinAt
    exact hA.congr (heq n)
  · intro n hn
    have hA : DifferentiableOn ℝ (A n) S := fun u hu => (hd n u hu).differentiableAt.differentiableWithinAt
    exact hA.congr (heq n)

private theorem integral_core {B : Type*} [Fintype B]
    (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (D : Set ℂ) (h : ℂ → E → ℂ)
    (hsp : ∀ z ∈ D, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
    (hj : ∀ w K, IsCompact K → K ⊆ U →
      ContinuousOn (fun p : ℂ × E => directionalWord fields w (h p.1) p.2) (D ×ˢ K))
    (q : ℝ → ℂ) (hq : Continuous q) (hqD : ∀ t, q t ∈ D)
    (a : ℝ → ℂ) (ha : Continuous a) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ∫ t, a t * h (q t) x ∂volume.restrict (Set.Ioc 0 (2*Real.pi))) U ∧
    ∀ x ∈ U, ∀ v : E,
      fderiv ℝ (fun y => ∫ t, a t * h (q t) y ∂volume.restrict (Set.Ioc 0 (2*Real.pi))) x v =
        ∫ t, a t * fderiv ℝ (h (q t)) x v ∂volume.restrict (Set.Ioc 0 (2*Real.pi)) := by
  let μ := volume.restrict (Set.Ioc 0 (2*Real.pi))
  let F : E → ℝ → ℂ := fun x t => a t * h (q t) x
  let J (n : ℕ) (p : ℝ × E) := iteratedFDerivWithin ℝ n (fun x => F x p.1) U p.2
  have hsm (t : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => F x t) U :=
    contDiffOn_const.mul (hsp _ (hqD t))
  have hJ (n : ℕ) (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
      ContinuousOn (J n) (Set.univ ×ˢ K) := by
    have hbase := jet_joint U hU fields hfields hframe D h hsp hj n K hK hKU
    have hcomp : ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ n (h (q p.1)) p.2)
        (Set.univ ×ˢ K) := hbase.comp ((hq.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨hqD _, hp.2⟩)
    have hprod := ((ha.comp continuous_fst).continuousOn).smul hcomp
    apply hprod.congr
    intro p hp
    dsimp [J, F]
    change iteratedFDerivWithin ℝ n (a p.1 • h (q p.1)) U p.2 = _
    rw [iteratedFDerivWithin_const_smul_apply
      (((hsp _ (hqD p.1)) p.2 (hKU hp.2)).of_le (by simp)) hU.uniqueDiffOn (hKU hp.2),
      iteratedFDerivWithin_of_isOpen n hU (hKU hp.2)]

  have hm (n : ℕ) (x : E) (hx : x ∈ U) : AEStronglyMeasurable (fun t => J n (t,x)) μ := by
    have hc : ContinuousOn (fun t => J n (t,x)) Set.univ := (hJ n {x} (isCompact_singleton : IsCompact {x}) (Set.singleton_subset_iff.mpr hx)).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun t _ => ⟨Set.mem_univ t, Set.mem_singleton x⟩)
    exact (hc.mono (Set.subset_univ _)).aestronglyMeasurable measurableSet_Ioc
  have hb (n : ℕ) (x : E) (hx : x ∈ U) : ∃ s b,
      s ∈ nhds x ∧ s ⊆ U ∧ Integrable b μ ∧
      ∀ᵐ t ∂μ, ∀ v ∈ s, ‖J n (t,v)‖ ≤ b t := by
    obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hU x hx
    let K := Metric.closedBall x (ε/2)
    have hKU : K ⊆ U := fun v hv => hεU (lt_of_le_of_lt (show dist v x ≤ ε/2 from hv) (by linarith))
    obtain ⟨C,hC⟩ := ((isCompact_Icc : IsCompact (Set.Icc 0 (2*Real.pi))).prod
      (isCompact_closedBall x (ε/2))).exists_bound_of_continuousOn
      ((hJ n K (isCompact_closedBall _ _) hKU).mono
        (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl K)))
    refine ⟨K, (fun _ => C), Metric.closedBall_mem_nhds _ (by linarith), hKU,
      integrable_const C, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro v hv
    exact hC (t,v) ⟨⟨ht.1.le, ht.2⟩, hv⟩
  have result := dominated_jets
    μ F U hU hsm hm hb
  refine ⟨result.1, ?_⟩
  intro x hx v
  have hint : Integrable (fun t => J 1 (t,x)) μ := by
    obtain ⟨s,b,hs,_,hib,hbd⟩ := hb 1 x hx
    exact hib.mono' (hm 1 x hx) (hbd.mono fun t ht => ht x (mem_of_mem_nhds hs))
  have heq := congrArg (fun L : E [×1]→L[ℝ] ℂ => L (fun _ => v)) (result.2 1 x hx)
  rw [ContinuousMultilinearMap.integral_apply hint] at heq
  change (iteratedFDerivWithin ℝ 1 (fun y => ∫ t, F y t ∂μ) U x) (fun _ => v) =
    ∫ t, (iteratedFDerivWithin ℝ 1 (fun y => F y t) U x) (fun _ => v) ∂μ at heq
  simp only [iteratedFDerivWithin_one_apply (hU.uniqueDiffOn (𝕜 := ℝ) x hx)] at heq
  rw [fderivWithin_of_isOpen hU hx] at heq
  refine heq.trans ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [fderivWithin_of_isOpen hU hx]
  dsimp [F]
  rw [fderiv_const_mul (((hsp _ (hqD t)) x hx).contDiffAt (hU.mem_nhds hx)
    |>.differentiableAt (by simp))]
  rfl

private theorem coeff_integral (h : ℂ → E → ℂ) (s₀ : ℂ) (r : ℝ) (k : ℕ) :
    cauchyCoefficient h s₀ r k = fun x =>
      ∫ t, ((2*(Real.pi:ℂ)*Complex.I)⁻¹ * deriv (circleMap s₀ r) t *
        (circleMap s₀ r t - s₀)^(-((k:ℤ)+1))) * h (circleMap s₀ r t) x
        ∂volume.restrict (Set.Ioc 0 (2*Real.pi)) := by
  funext x
  rw [cauchyCoefficient, circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← integral_const_mul]
  congr 1
  funext t
  simp only [smul_eq_mul]
  ring

private theorem coeff_core {B : Type*} [Fintype B]
    (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (s₀ : ℂ) (r : ℝ) (hr : 0 < r) (h : ℂ → E → ℂ)
    (hsp : ∀ z ∈ Metric.closedBall s₀ r, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
    (hj : ∀ w K, IsCompact K → K ⊆ U →
      ContinuousOn (fun p : ℂ × E => directionalWord fields w (h p.1) p.2)
        (Metric.closedBall s₀ r ×ˢ K)) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (cauchyCoefficient h s₀ r k) U ∧
    ∀ x ∈ U, ∀ b, fderiv ℝ (cauchyCoefficient h s₀ r k) x (fields b x) =
      cauchyCoefficient (fun z => directionalWord fields [b] (h z)) s₀ r k x := by
  have hd : Continuous (deriv (circleMap s₀ r)) := by
    change Continuous (fun t => deriv (circleMap s₀ r) t)
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 r).mul continuous_const
  have hn (t : ℝ) : circleMap s₀ r t - s₀ ≠ 0 := by
    exact sub_ne_zero.mpr (circleMap_ne_mem_ball (Metric.mem_ball_self hr) t)
  have ha : Continuous (fun t : ℝ =>
      (2*(Real.pi:ℂ)*Complex.I)⁻¹ * deriv (circleMap s₀ r) t *
        (circleMap s₀ r t - s₀)^(-((k:ℤ)+1))) :=
    (continuous_const.mul hd).mul
      (((continuous_circleMap s₀ r).sub continuous_const).zpow₀ _ (fun t => Or.inl (hn t)))
  have hc := integral_core U hU fields hfields hframe (Metric.closedBall s₀ r) h hsp hj
    (circleMap s₀ r) (continuous_circleMap s₀ r) (circleMap_mem_closedBall s₀ hr.le)
    _ ha
  rw [coeff_integral]
  refine ⟨hc.1, ?_⟩
  intro x hx b
  rw [hc.2 x hx (fields b x), coeff_integral]
  rfl

private theorem word_append {B : Type*} (fields : B → E → E) (v w : List B) (u : E → ℂ) :
    directionalWord fields v (directionalWord fields w u) = directionalWord fields (v++w) u := by
  induction v with
  | nil => rfl
  | cons b v ih => simp only [List.cons_append, directionalWord, ih]

private theorem commute_core {B : Type*} [Fintype B]
    (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (s₀ : ℂ) (r : ℝ) (hr : 0 < r) (h : ℂ → E → ℂ)
    (hsp : ∀ z ∈ Metric.closedBall s₀ r, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
    (hj : ∀ w K, IsCompact K → K ⊆ U →
      ContinuousOn (fun p : ℂ × E => directionalWord fields w (h p.1) p.2)
        (Metric.closedBall s₀ r ×ˢ K)) (k : ℕ) (w : List B) :
    ∀ x ∈ U, directionalWord fields w (cauchyCoefficient h s₀ r k) x =
      cauchyCoefficient (fun z => directionalWord fields w (h z)) s₀ r k x := by
  induction w with
  | nil => intro x hx; rfl
  | cons b w ih =>
    intro x hx
    have heq : directionalWord fields w (cauchyCoefficient h s₀ r k) =ᶠ[𝓝 x]
        cauchyCoefficient (fun z => directionalWord fields w (h z)) s₀ r k :=
      eventually_of_mem (hU.mem_nhds hx) fun y hy => ih y hy
    have hh := coeff_core U hU fields hfields hframe s₀ r hr
      (fun z => directionalWord fields w (h z))
      (fun z hz => word_smooth U hU fields hfields (h z) (hsp z hz) w)
      (fun v K hK hKU => by simpa only [word_append] using hj (v++w) K hK hKU) k
    dsimp only [directionalWord]
    rw [heq.fderiv_eq, hh.2 x hx b]
    rfl

end

theorem coefficient_smooth [FiniteDimensional ℝ E] [Fintype B]
    (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (h : ℂ → E → ℂ)
    (s₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hdisk : Metric.closedBall s₀ r ⊆ Ω)
    (hspatial : ∀ z ∈ Ω, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
    (hjoint : ∀ (w : List B) (K : Set E), IsCompact K → K ⊆ U →
      ContinuousOn (fun p : ℂ × E => directionalWord fields w (h p.1) p.2)
        (Metric.closedBall s₀ r ×ˢ K))
    (hholomorphic : ∀ x ∈ U, DifferentiableOn ℂ (fun z => h z x) Ω)
    (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (cauchyCoefficient h s₀ r k) U := by
  exact (coeff_core U hU fields hfields hframe s₀ r hr h
    (fun z hz => hspatial z (hdisk hz)) hjoint k).1

theorem word_commute [FiniteDimensional ℝ E] [Fintype B]
    (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (h : ℂ → E → ℂ)
    (s₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hdisk : Metric.closedBall s₀ r ⊆ Ω)
    (hspatial : ∀ z ∈ Ω, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
    (hjoint : ∀ (v : List B) (K : Set E), IsCompact K → K ⊆ U →
      ContinuousOn (fun p : ℂ × E => directionalWord fields v (h p.1) p.2)
        (Metric.closedBall s₀ r ×ˢ K))
    (hholomorphic : ∀ x ∈ U, DifferentiableOn ℂ (fun z => h z x) Ω)
    (k : ℕ) (w : List B) :
    ∀ x ∈ U, directionalWord fields w (cauchyCoefficient h s₀ r k) x =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        circleIntegral
          (fun z => (z - s₀) ^ (-((k : ℤ) + 1)) * directionalWord fields w (h z) x)
          s₀ r := by
  exact commute_core U hU fields hfields hframe s₀ r hr h
    (fun z hz => hspatial z (hdisk hz)) hjoint k w

end DedekindZetaZeroFree.RightFrame.CauchyCoefficient

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.SpectralTheory.ResolventPencils.FiniteWindowEigenvectors
section









namespace DedekindZetaZeroFree.KPFiniteWindowPencil

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma eigenvector_spectral_parameter (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
 (μ : ℝ) (hμ : ¬ IsUnit (1 - (μ + 1) • B)) :
 μ + 1 ≠ 0 ∧ 1 / (1 + μ) ∈ spectrum ℝ B := by
 have hn : μ + 1 ≠ 0 := by
  intro he
  apply hμ
  simp [he]
 refine ⟨hn, ?_⟩
 rw [spectrum.mem_iff]
 intro hu
 apply hμ
 have he : (1 - (μ + 1) • B) = (μ + 1) • (algebraMap ℝ (H →L[ℂ] H) (1 / (1 + μ)) - B) := by
  have hh : (μ + 1) * (1 / (1 + μ)) = 1 := by rw [add_comm 1 μ]; field_simp
  rw [smul_sub, Algebra.smul_def (μ + 1) (algebraMap ℝ (H →L[ℂ] H) (1 / (1 + μ))), ← map_mul, hh, map_one]
 rw [he, Algebra.smul_def]
 exact ((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℝ (H →L[ℂ] H))).mul hu

private lemma eigenvector_local_radius (μ : ℝ) (hn : μ + 1 ≠ 0) (J : Set ℝ) (hμJ : μ ∈ interior J) :
 ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x - 1 / (1 + μ)| < ε → x ≠ 0 ∧ x⁻¹ - 1 ∈ J := by
 let t := 1 / (1 + μ)
 have ht : t ≠ 0 := by simpa [t, add_comm] using inv_ne_zero hn
 have he : t⁻¹ - 1 = μ := by simp [t, add_comm, hn]
 have hc : ContinuousAt (fun x : ℝ => x⁻¹ - 1) t :=
  (continuousAt_id.inv₀ ht).sub continuousAt_const
 have hj : (fun x : ℝ => x⁻¹ - 1) ⁻¹' J ∈ nhds t :=
  hc.preimage_mem_nhds (he.symm ▸ mem_interior_iff_mem_nhds.mp hμJ)
 have hz : ({0}ᶜ : Set ℝ) ∈ nhds t := isClosed_singleton.isOpen_compl.mem_nhds ht
 obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hz hj)
 refine ⟨ε, hε, fun x hx => ?_⟩
 have hh := hs (show x ∈ Metric.ball t ε by simpa [Real.dist_eq, t] using hx)
 exact hh

private lemma eigenvector_bump_identity (ε y : ℝ) (hε : ε ≠ 0) :
 (1 - max 0 (1 - y ^ 2 / ε ^ 2)) * max (ε ^ 2) (y ^ 2) = y ^ 2 := by
 have hp : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
 by_cases h : y ^ 2 ≤ ε ^ 2
 · rw [max_eq_left h, max_eq_right (by apply sub_nonneg.mpr; exact (div_le_one hp).mpr h)]
   field_simp
   ring
 · rw [max_eq_right (le_of_not_ge h), max_eq_left (by apply sub_nonpos.mpr; exact (one_le_div hp).mpr (le_of_not_ge h))]
   simp

lemma pencil_eigenvector_of_finite_window
    (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (μ : ℝ) (hμ : ¬ IsUnit (1 - (μ + 1) • B))
    (J : Set ℝ) (hμJ : μ ∈ interior J)
    (hfinite : Module.Finite ℂ
      (⨅ (f : ℝ → ℝ) (_ : Continuous f)
        (_ : ∀ ν ∈ J, f (1 / (1 + ν)) = 0),
        (cfc f B).toLinearMap.ker : Submodule ℂ H)) :
    ∃ u : H, u ≠ 0 ∧ u = (μ + 1) • B u := by
 obtain ⟨hn, hspec⟩ := eigenvector_spectral_parameter B hB μ hμ
 obtain ⟨ε, hε, hlocal⟩ := eigenvector_local_radius μ hn J hμJ
 let t : ℝ := 1 / (1 + μ)
 let g : ℝ → ℝ := fun x => max 0 (1 - (x - t) ^ 2 / ε ^ 2)
 have hg : Continuous g := by fun_prop
 let W : Submodule ℂ H := ⨅ (f : ℝ → ℝ) (_ : Continuous f)
     (_ : ∀ ν ∈ J, f (1 / (1 + ν)) = 0), (cfc f B).toLinearMap.ker
 letI : Module.Finite ℂ W := hfinite
 have hrange : ∀ u : H, (cfc g B) u ∈ W := by
  intro u
  simp only [W, Submodule.mem_iInf]
  intro f hf hfJ
  change (cfc f B) ((cfc g B) u) = 0
  have hfg : (fun x => f x * g x) = (fun _ => 0) := by
   funext x
   by_cases hx : |x - t| < ε
   · obtain ⟨hx0, hxJ⟩ := hlocal x hx
     have he : 1 / (1 + (x⁻¹ - 1)) = x := by simp
     rw [← he, hfJ _ hxJ, zero_mul]
   · have he : g x = 0 := by
      apply max_eq_left
      apply sub_nonpos.mpr
      apply (one_le_div (sq_pos_of_pos hε)).mpr
      have h := le_of_not_gt hx
      nlinarith [sq_abs (x - t)]
     rw [he, mul_zero]
  have hop : cfc f B * cfc g B = 0 := by
   rw [← cfc_mul f g B hf.continuousOn hg.continuousOn, hfg, cfc_const_zero]
  simpa only [← ContinuousLinearMap.mul_apply, hop, ContinuousLinearMap.zero_apply]
 let G := cfc g B
 have hcompact : IsCompactOperator G := by
  let G' : H →L[ℂ] W := G.codRestrict W hrange
  have hc : IsCompactOperator G' := isCompactOperator_of_locallyCompactSpace_dom G'
  exact hc.clm_comp W.subtypeL
 have hGspec : (1 : ℂ) ∈ spectrum ℂ G := by
  apply (IsSelfAdjoint.coe_mem_spectrum_complex (cfc_predicate g B)).mpr
  rw [cfc_map_spectrum (a := B) (f := g) hB hg.continuousOn]
  refine ⟨t, hspec, ?_⟩
  simp [g]
 obtain ⟨u, hu⟩ := (hcompact.hasEigenvalue_iff_mem_spectrum one_ne_zero).mpr hGspec |>.exists_hasEigenvector
 have hGu : G u = u := by simpa using hu.apply_eq_smul
 have hu0 : u ≠ 0 := hu.2
 let k : ℝ → ℝ := fun x => max (ε ^ 2) ((x - t) ^ 2)
 have hk : Continuous k := by fun_prop
 have hform : (fun x => (1 - g x) * k x) = (fun x => (x - t) ^ 2) := by
  funext x
  exact eigenvector_bump_identity ε (x - t) hε.ne'
 let A : H →L[ℂ] H := B - algebraMap ℝ (H →L[ℂ] H) t
 have hA : IsSelfAdjoint A := hB.sub (cfc_predicate_algebraMap t)
 have hsq : A * A = (1 - G) * cfc k B := by
  have hv : Continuous (fun x : ℝ => x - t) := by fun_prop
  have ha : cfc (fun x : ℝ => x - t) B = A := by
   rw [cfc_sub (fun x : ℝ => x) (fun _ => t) B continuous_id.continuousOn continuous_const.continuousOn, cfc_id' ℝ B hB, cfc_const t B hB]
  rw [← ha, ← cfc_mul (fun x : ℝ => x - t) (fun x : ℝ => x - t) B hv.continuousOn hv.continuousOn]
  have hc : cfc (fun x : ℝ => 1 - g x) B = 1 - G := by
   rw [cfc_sub (fun _ : ℝ => 1) g B continuous_const.continuousOn hg.continuousOn, cfc_const_one (R := ℝ) (a := B) hB]
  rw [← hc, ← cfc_mul (fun x : ℝ => 1 - g x) k B (continuous_const.sub hg).continuousOn hk.continuousOn, hform]
  congr 1
  funext x
  ring
 have hsqzero : (A * A) u = 0 := by
  rw [hsq]
  have hcomm : Commute (1 - G) (cfc k B) := by
   have hgg := cfc_commute_cfc g k B
   exact (Commute.one_left _).sub_left hgg
  rw [hcomm.eq, ContinuousLinearMap.mul_apply]
  have he : (1 - G) u = 0 := by simpa using sub_eq_zero.mpr hGu.symm
  rw [he, map_zero]
 have hAu : A u = 0 := by
  have hm : u ∈ (ContinuousLinearMap.adjoint A ∘L A).toLinearMap.ker := by
   change (ContinuousLinearMap.adjoint A) (A u) = 0
   rw [hA.adjoint_eq]
   exact hsqzero
  rwa [ContinuousLinearMap.ker_adjoint_comp_self] at hm
 refine ⟨u, hu0, ?_⟩
 have he : B u = t • u := by
  have : B u - t • u = 0 := by simpa [A, Algebra.algebraMap_eq_smul_one] using hAu
  exact sub_eq_zero.mp this
 rw [he, smul_smul]
 have hh : (μ + 1) * t = 1 := by simp [t, add_comm 1 μ, hn]
 rw [hh, one_smul]

end DedekindZetaZeroFree.KPFiniteWindowPencil

end

-- Begin source: DedekindZetaZeroFree.Analysis.SpectralTheory.ResolventPencils.FiniteWindowIsolation
section








open scoped ContinuousFunctionalCalculus
open Topology

namespace DedekindZetaZeroFree.KPFiniteWindowPencil

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma cfc_eigen (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (r : ℝ)
    (u : H) (hu : u ≠ 0) (he : B u = r • u) (f : ℝ → ℝ) (hf : Continuous f) :
    (cfc f B) u = f r • u := by
  have hr : r ∈ spectrum ℝ B := by
    rw [spectrum.mem_iff]
    intro h
    have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp h).1
    apply hu
    apply hi
    simpa [he, Algebra.algebraMap_eq_smul_one] using (show (r • (1 : H →L[ℂ] H) - B) u = 0 by simp [he])
  let x : spectrum ℝ B := ⟨r, hr⟩
  have hh : ∀ g : C(spectrum ℝ B, ℝ), (cfcHom hB g) u = g x • u := by
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      change ((cfcHom hB) (algebraMap ℝ _ r)) u = r • u
      rw [AlgHomClass.commutes]
      simp [Algebra.algebraMap_eq_smul_one]
    | id => simpa [x, cfcHom_id] using he
    | star_id => simpa [x, cfcHom_id] using he
    | add g k hg hk => simp [hg, hk, add_smul]
    | mul g k hg hk =>
      simp only [map_mul, ContinuousLinearMap.mul_apply, ContinuousMap.mul_apply]
      rw [hk, ContinuousLinearMap.map_smul_of_tower, hg, mul_smul, smul_comm]
    | frequently g hg =>
      have hc : IsClosed {g : C(spectrum ℝ B, ℝ) | (cfcHom hB g) u = g x • u} :=
        isClosed_eq ((cfcHom_continuous hB).clm_apply continuous_const) (by fun_prop)
      have hm : g ∈ closure {g : C(spectrum ℝ B, ℝ) | (cfcHom hB g) u = g x • u} :=
        mem_closure_iff_frequently.mpr hg
      rw [hc.closure_eq] at hm
      exact hm
  rw [cfc_apply f B hB hf.continuousOn]
  exact hh _

 noncomputable def W (B : H →L[ℂ] H) (J : Set ℝ) : Submodule ℂ H :=
  ⨅ (f : ℝ → ℝ) (_ : Continuous f)
          (_ : ∀ ν ∈ J, f (1 / (1 + ν)) = 0),
          (cfc f B).toLinearMap.ker

private lemma W_mem (B : H →L[ℂ] H) (J : Set ℝ) (u : H) :
    u ∈ W B J ↔ ∀ (f : ℝ → ℝ) (hf : Continuous f)
      (hzero : ∀ ν ∈ J, f (1 / (1 + ν)) = 0), (cfc f B) u = 0 := by
  simp [W]

private lemma W_invariant (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (J : Set ℝ)
    (u : H) (hu : u ∈ W B J) : B u ∈ W B J := by
  rw [W_mem] at hu ⊢
  intro f hf hf0
  have hc : Commute B (cfc f B) := by
    simpa only [cfc_id ℝ B hB] using cfc_commute_cfc (id : ℝ → ℝ) f B
  have hc' : B ((cfc f B) u) = (cfc f B) (B u) := by
    exact congr($(hc.eq).toLinearMap u)
  rw [← hc', hu f hf hf0, map_zero]

lemma pencil_isolated_of_finite_window
    (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (μ : ℝ) (hμ : ¬ IsUnit (1 - (μ + 1) • B))
    (J : Set ℝ) (hμJ : μ ∈ interior J)
    (hfinite : Module.Finite ℂ
      (⨅ (f : ℝ → ℝ) (_ : Continuous f)
        (_ : ∀ ν ∈ J, f (1 / (1 + ν)) = 0),
        (cfc f B).toLinearMap.ker : Submodule ℂ H)) :
    ∃ η : ℝ, 0 < η ∧
      ∀ ν : ℝ, ¬ IsUnit (1 - (ν + 1) • B) → |ν - μ| < η → ν = μ := by
  let p := W B J
  let T : Module.End ℂ p := LinearMap.restrict B.toLinearMap (W_invariant B hB J)
  have hTf : {z : ℂ | T.HasEigenvalue z}.Finite := by
    letI : Module.Finite ℂ p := hfinite
    exact T.finite_hasEigenvalue
  let F : Set ℝ := {ν | ν ∈ interior J ∧ ¬ IsUnit (1 - (ν + 1) • B)}
  have hinj : Function.Injective (fun ν : ℝ => ((1 / (1 + ν) : ℝ) : ℂ)) := by
    intro a b hab
    have hab' : (1 + a)⁻¹ = (1 + b)⁻¹ := by
      change ((1 / (1 + a) : ℝ) : ℂ) = ((1 / (1 + b) : ℝ) : ℂ) at hab
      have h : (1 / (1 + a) : ℝ) = 1 / (1 + b) := Complex.ofReal_injective hab
      simpa only [one_div] using h
    have := inv_injective hab'
    linarith
  have hF : F.Finite := by
    apply (hTf.preimage hinj.injOn).subset
    intro ν hν
    rcases DedekindZetaZeroFree.KPFiniteWindowPencil.pencil_eigenvector_of_finite_window
      B hB ν hν.2 J hν.1 hfinite with ⟨u, hu, he⟩
    have hn : ν + 1 ≠ 0 := by
      intro hn
      apply hν.2
      simp [hn]
    have he' : B u = (1 / (1 + ν) : ℝ) • u := by
      calc
        B u = (1 / (1 + ν) : ℝ) • ((ν + 1) • B u) := by
          rw [smul_smul, show (1 / (1 + ν)) * (ν + 1) = 1 by
            rw [add_comm 1 ν, one_div, inv_mul_cancel₀ hn], one_smul]
        _ = (1 / (1 + ν) : ℝ) • u := by rw [← he]
    have huW : u ∈ p := by
      rw [W_mem]
      intro f hf hf0
      rw [cfc_eigen B hB _ u hu he' f hf, hf0 ν (interior_subset hν.1), zero_smul]
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := (⟨u, huW⟩ : p))
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    constructor
    · apply Subtype.ext
      change B u = ((1 / (1 + ν) : ℝ) : ℂ) • u
      change B u = (algebraMap ℝ ℂ (1 / (1 + ν))) • u
      rw [algebraMap_smul]
      exact he'
    · simpa only [ne_eq, Subtype.ext_iff, ZeroMemClass.coe_zero] using hu
  have hnear : (interior J) ∩ (F \ {μ})ᶜ ∈ nhds μ := by
    have ho : IsOpen ((interior J) ∩ (F \ {μ})ᶜ) :=
      isOpen_interior.inter hF.diff.isClosed.isOpen_compl
    exact ho.mem_nhds ⟨hμJ, by simp⟩
  rcases Metric.mem_nhds_iff.mp hnear with ⟨η, hη, hηball⟩
  refine ⟨η, hη, fun ν hv hν => ?_⟩
  have hball : ν ∈ Metric.ball μ η := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hν
  have hgood := hηball hball
  have hνF : ν ∈ F := ⟨hgood.1, hv⟩
  by_contra hne
  exact hgood.2 ⟨hνF, by simpa only [Set.mem_singleton_iff] using hne⟩

end DedekindZetaZeroFree.KPFiniteWindowPencil

end

-- Begin source: DedekindZetaZeroFree.Analysis.SpectralTheory.ExteriorCoercivity.BelowThresholdDiscreteness
section








namespace DedekindZetaZeroFree

namespace KPBelowThreshold

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def realSpectrum (B : H →L[ℂ] H) : Set ℝ :=
  {μ | ¬ IsUnit (1 - (μ + 1) • B)}

def eigenspace (Δ : H →ₗ.[ℂ] H) (μ : ℝ) : Submodule ℂ H :=
  (Δ.toFun - (μ : ℂ) • Δ.domain.subtype).ker.map Δ.domain.subtype

noncomputable def spectralSubspace (B : H →L[ℂ] H) (J : Set ℝ) : Submodule ℂ H :=
  ⨅ (f : ℝ → ℝ) (_ : Continuous f)
    (_ : ∀ μ ∈ J, f (1 / (1 + μ)) = 0),
    (cfc f B).toLinearMap.ker

def IsIsolatedFiniteEigenvalue (Δ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (μ : ℝ) : Prop :=
  eigenspace Δ μ ≠ ⊥ ∧ Module.Finite ℂ (eigenspace Δ μ) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ ν ∈ realSpectrum B, |ν - μ| < η → ν = μ

def essentialSpectrum (Δ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) : Set ℝ :=
  {μ | μ ∈ realSpectrum B ∧ ¬ IsIsolatedFiniteEigenvalue Δ B μ}

lemma sub_apply_eq {Δ : H →ₗ.[ℂ] H} {B : H →L[ℂ] H}
    (hBdom : ∀ u : H, B u ∈ Δ.domain)
    (hleft : ∀ u : H, Δ ⟨B u, hBdom u⟩ + B u = u) (u : H) :
    u - B u = (Δ ⟨B u, hBdom u⟩ : H) :=
  sub_eq_iff_eq_add.mpr (hleft u).symm

lemma re_inner_apply_eq {Δ : H →ₗ.[ℂ] H} {B : H →L[ℂ] H}
    (hBdom : ∀ u : H, B u ∈ Δ.domain)
    (hleft : ∀ u : H, Δ ⟨B u, hBdom u⟩ + B u = u) (u : H) :
    (inner ℂ (B u) u).re =
      ‖B u‖ ^ 2 + (inner ℂ (B u) (Δ ⟨B u, hBdom u⟩)).re := by
  have key : inner ℂ (B u) u =
      inner ℂ (B u) ((Δ ⟨B u, hBdom u⟩ : H) + B u) := by
    conv_rhs => rw [hleft u]
  rw [key, inner_add_right, Complex.add_re]
  rw [show (inner ℂ (B u) (B u)).re = ‖B u‖ ^ 2 from by
    change RCLike.re (inner ℂ (B u) (B u)) = ‖B u‖ ^ 2
    rw [inner_self_eq_norm_sq]]
  ring

lemma form_nonneg {Δ : H →ₗ.[ℂ] H} {B : H →L[ℂ] H}
    (hpos : ∀ v : Δ.domain, 0 ≤ (inner ℂ (v : H) (Δ v)).re)
    (hBdom : ∀ u : H, B u ∈ Δ.domain)
    (hleft : ∀ u : H, Δ ⟨B u, hBdom u⟩ + B u = u) (u : H) :
    0 ≤ (inner ℂ (B u) u).re := by
  have h := re_inner_apply_eq hBdom hleft u
  have hq := hpos ⟨B u, hBdom u⟩
  nlinarith [h, hq, sq_nonneg ‖B u‖]

lemma norm_apply_le {Δ : H →ₗ.[ℂ] H} {B : H →L[ℂ] H}
    (hpos : ∀ v : Δ.domain, 0 ≤ (inner ℂ (v : H) (Δ v)).re)
    (hBdom : ∀ u : H, B u ∈ Δ.domain)
    (hleft : ∀ u : H, Δ ⟨B u, hBdom u⟩ + B u = u) (u : H) :
    ‖B u‖ ≤ ‖u‖ := by
  have h := re_inner_apply_eq hBdom hleft u
  have hq := hpos ⟨B u, hBdom u⟩
  have hlow : ‖B u‖ ^ 2 ≤ (inner ℂ (B u) u).re := by nlinarith [h, hq]
  have hup : (inner ℂ (B u) u).re ≤ ‖B u‖ * ‖u‖ :=
    le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (B u)) with h0 | h0
  · rw [← h0]; exact norm_nonneg u
  · have hmul : ‖B u‖ * ‖B u‖ ≤ ‖B u‖ * ‖u‖ := by
      calc ‖B u‖ * ‖B u‖ = ‖B u‖ ^ 2 := (sq ‖B u‖).symm
        _ ≤ (inner ℂ (B u) u).re := hlow
        _ ≤ ‖B u‖ * ‖u‖ := hup
    exact le_of_mul_le_mul_left hmul h0

lemma norm_le_one {Δ : H →ₗ.[ℂ] H} {B : H →L[ℂ] H}
    (hpos : ∀ v : Δ.domain, 0 ≤ (inner ℂ (v : H) (Δ v)).re)
    (hBdom : ∀ u : H, B u ∈ Δ.domain)
    (hleft : ∀ u : H, Δ ⟨B u, hBdom u⟩ + B u = u) :
    ‖B‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by
    simpa using norm_apply_le hpos hBdom hleft u)

lemma coercive_bound {Δ : H →ₗ.[ℂ] H} {B : H →L[ℂ] H} (d : ℝ)
    (hBdom : ∀ u : H, B u ∈ Δ.domain)
    (hleft : ∀ u : H, Δ ⟨B u, hBdom u⟩ + B u = u)
    (hcoercivity : ∀ ε : ℝ, 0 < ε →
      ∃ K : H →L[ℂ] H, IsCompactOperator K ∧
        ∀ u : H, (d - ε) * ‖B u‖ ^ 2 ≤
          (inner ℂ (B u) (u - B u)).re + ‖K u‖ ^ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, IsCompactOperator K ∧
      ∀ u : H, (1 + d - ε) * ‖B u‖ ^ 2 ≤ ‖B u‖ * ‖u‖ + ‖K u‖ ^ 2 := by
  obtain ⟨K, hK, hKc⟩ := hcoercivity ε hε
  refine ⟨K, hK, fun u => ?_⟩
  have hsplit : (inner ℂ (B u) (u - B u)).re = (inner ℂ (B u) u).re - ‖B u‖ ^ 2 := by
    rw [sub_apply_eq hBdom hleft u, re_inner_apply_eq hBdom hleft u]
    ring
  have hup : (inner ℂ (B u) u).re ≤ ‖B u‖ * ‖u‖ :=
    le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
  calc (1 + d - ε) * ‖B u‖ ^ 2
      = (d - ε) * ‖B u‖ ^ 2 + ‖B u‖ ^ 2 := by ring
    _ ≤ ((inner ℂ (B u) (u - B u)).re + ‖K u‖ ^ 2) + ‖B u‖ ^ 2 := by linarith [hKc u]
    _ = (inner ℂ (B u) u).re + ‖K u‖ ^ 2 := by rw [hsplit]; ring
    _ ≤ ‖B u‖ * ‖u‖ + ‖K u‖ ^ 2 := by linarith [hup]

lemma finite_of_compact_lower_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (K : E →L[ℂ] F) (hK : IsCompactOperator K)
    (c : ℝ) (hc : 0 < c) (hlow : ∀ v, c * ‖v‖ ≤ ‖K v‖) :
    Module.Finite ℂ E := by
  have ha : AntilipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ K := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    change ‖x - y‖ ≤ c⁻¹ * ‖K (x - y)‖
    exact (le_inv_mul_iff₀ hc).mpr (hlow (x-y))
  obtain ⟨S, hS, hsub⟩ := hK.image_closedBall_subset_compact 1
  have ht : TotallyBounded (Metric.closedBall (0 : E) 1) := by
    apply (totallyBounded_image_iff (ha.isUniformInducing K.uniformContinuous)).mp
    exact hS.totallyBounded.subset hsub
  exact FiniteDimensional.of_totallyBounded_nhds_zero ℂ (Metric.closedBall_mem_nhds 0 zero_lt_one) ht

lemma finite_of_compact_sq_lower_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (K : E →L[ℂ] F) (hK : IsCompactOperator K)
    (c : ℝ) (hc : 0 < c) (hlow : ∀ v, c * ‖v‖ ^ 2 ≤ ‖K v‖ ^ 2) :
    Module.Finite ℂ E := by
  apply finite_of_compact_lower_bound K hK (Real.sqrt c) (Real.sqrt_pos.mpr hc)
  intro v
  have h := hlow v
  have hs := Real.sq_sqrt hc.le
  have hsn := Real.sqrt_nonneg c
  nlinarith [norm_nonneg v, norm_nonneg (K v)]

lemma mem_eigenspace_iff (Δ : H →ₗ.[ℂ] H) (μ : ℝ) (v : H) :
    v ∈ eigenspace Δ μ ↔ ∃ hv : v ∈ Δ.domain,
      Δ ⟨v, hv⟩ = (μ : ℂ) • v := by
  change v ∈ (Δ.toFun - (μ : ℂ) • Δ.domain.subtype).ker.map Δ.domain.subtype ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.property, ?_⟩
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Submodule.subtype_apply, sub_eq_zero, LinearPMap.toFun_eq_coe] using hw
  · rintro ⟨hv, he⟩
    refine ⟨⟨v, hv⟩, ?_, rfl⟩
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Submodule.subtype_apply, sub_eq_zero, LinearPMap.toFun_eq_coe] using he

lemma finite_eigenspace_below_threshold
    (Δ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (d : ℝ)
    (hBdom : ∀ u : H, B u ∈ Δ.domain)
    (hleft : ∀ u : H, Δ ⟨B u, hBdom u⟩ + B u = u)
    (hright : ∀ v : Δ.domain, B (Δ v + (v : H)) = (v : H))
    (hcoercivity : ∀ ε : ℝ, 0 < ε →
      ∃ K : H →L[ℂ] H, IsCompactOperator K ∧
        ∀ u : H, (d - ε) * ‖B u‖ ^ 2 ≤
          (inner ℂ (B u) (u - B u)).re + ‖K u‖ ^ 2)
    (μ : ℝ) (hμ : μ < d) : Module.Finite ℂ (eigenspace Δ μ) := by
  let ε := (d - μ) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨K, hK, hest⟩ := hcoercivity ε hε
  let T : eigenspace Δ μ →L[ℂ] H :=
    ((μ + 1 : ℝ) • (eigenspace Δ μ).subtypeL)
  apply finite_of_compact_sq_lower_bound (K.comp T) (hK.comp_clm T) ε hε
  intro v
  obtain ⟨hv, he⟩ := (mem_eigenspace_iff Δ μ v).mp v.property
  have hTv : T v = Δ ⟨(v : H), hv⟩ + (v : H) := by
    simp only [T, ContinuousLinearMap.smul_apply, Submodule.subtypeL_apply, he]
    rw [add_smul, one_smul, ← Complex.coe_smul]
  have hBT : B (T v) = (v : H) := by rw [hTv]; exact hright ⟨v, hv⟩
  have hinner : (inner ℂ (v : H) (T v - (v : H))).re = μ * ‖(v : H)‖ ^ 2 := by
    rw [hTv, add_sub_cancel_right, he, inner_smul_right, Complex.mul_re]
    simp [inner_self_eq_norm_sq, ← Complex.ofReal_pow]
  have h := hest (T v)
  rw [hBT, hinner] at h
  change ε * ‖(v : H)‖ ^ 2 ≤ ‖K (T v)‖ ^ 2
  dsimp [ε] at *
  nlinarith [sq_nonneg ‖(v : H)‖]

lemma isClosed_realSpectrum (B : H →L[ℂ] H) : IsClosed (realSpectrum B) := by
  change IsClosed {μ : ℝ | ¬ IsUnit (1 - (μ + 1) • B)}
  exact (Units.isOpen.preimage (by fun_prop : Continuous (fun μ : ℝ => (1 : H →L[ℂ] H) - (μ + 1) • B))).isClosed_compl

lemma essential_empty_of_isolated_below (Δ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (d : ℝ)
    (hiso : ∀ μ ∈ realSpectrum B, μ < d → IsIsolatedFiniteEigenvalue Δ B μ) :
    essentialSpectrum Δ B ∩ Set.Iio d = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro μ ⟨⟨hs, hn⟩, hμ⟩
  exact hn (hiso μ hs hμ)

lemma no_accPt_of_isolated_below (Δ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (d : ℝ)
    (hiso : ∀ μ ∈ realSpectrum B, μ < d → IsIsolatedFiniteEigenvalue Δ B μ)
    (a : ℝ) (ha : a < d) :
    ¬ AccPt a (Filter.principal (realSpectrum B ∩ Set.Iio d)) := by
  intro hacc
  have hacc' : AccPt a (Filter.principal (realSpectrum B)) :=
    hacc.mono (Filter.principal_mono.mpr Set.inter_subset_left)
  have has : a ∈ realSpectrum B := (isClosed_iff_accPt.mp (isClosed_realSpectrum B)) a hacc'
  obtain ⟨_, _, η, hη, hloc⟩ := hiso a has ha
  obtain ⟨ν, ⟨hνball, hνspec⟩, hνne⟩ := (accPt_iff_nhds.mp hacc')
    (Metric.ball a η) (Metric.ball_mem_nhds a hη)
  exact hνne (hloc ν hνspec (by simpa [Real.dist_eq] using hνball))

lemma window_norm_bound (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (hBp : 0 ≤ B)
    (hinj : Function.Injective B) (J : Set ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hJ : ∀ μ ∈ J, μ ≤ m) (v : spectralSubspace B J) :
    ‖(v : H)‖ ≤ (1 + m) * ‖B v‖ := by
  let a : ℝ := 1 / (1 + m)
  have ha : 0 < a := by dsimp [a]; positivity
  let f : ℝ → ℝ := fun x => max 0 x * max 0 (a - x)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hfJ : ∀ μ ∈ J, f (1 / (1 + μ)) = 0 := by
    intro μ hμ
    by_cases hμ0 : 0 < 1 + μ
    · have ht : a ≤ 1 / (1 + μ) := by
        dsimp [a]; exact one_div_le_one_div_of_le hμ0 (by linarith [hJ μ hμ])
      simp only [f, max_eq_left (sub_nonpos.mpr ht), mul_zero]
    · have ht : 1 / (1 + μ) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (le_of_not_gt hμ0)
      simp only [f, max_eq_left ht, zero_mul]
  have hvf : cfc f B (v : H) = 0 := by
    have hv := v.property
    change (v : H) ∈ ⨅ (f : ℝ → ℝ) (_ : Continuous f)
      (_ : ∀ μ ∈ J, f (1 / (1 + μ)) = 0), (cfc f B).toLinearMap.ker at hv
    exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv f) hf) hfJ
  let g : ℝ → ℝ := fun x => max 0 (a - x)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hfg : cfc f B = B * cfc g B := by
    have hh := cfc_mul (fun x : ℝ => x) g B continuousOn_id hg.continuousOn
    rw [cfc_id' ℝ B hB] at hh
    rw [← hh]
    apply cfc_congr
    intro x hx
    simp [f, g, max_eq_right (spectrum_nonneg_of_nonneg hBp hx)]
  have hgv : cfc g B (v : H) = 0 := by
    apply hinj
    simpa only [map_zero, ← ContinuousLinearMap.mul_apply, ← hfg] using hvf
  let k : ℝ → ℝ := fun x => max a x
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hkB : cfc k B = B + cfc g B := by
    have hh := cfc_add B (fun x : ℝ => x) g continuousOn_id hg.continuousOn
    rw [cfc_id' ℝ B hB] at hh
    rw [← hh]
    apply cfc_congr
    intro x hx
    dsimp [k, g]
    rcases le_total a x with h | h
    · rw [max_eq_right h, max_eq_left (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]; ring
  have hkval : cfc k B (v : H) = B v := by rw [hkB, ContinuousLinearMap.add_apply, hgv, add_zero]
  let r : ℝ → ℝ := fun x => 1 / k x
  have hkr : ∀ x, 0 < k x := fun x => ha.trans_le (le_max_left _ _)
  have hr : Continuous r := by exact continuous_const.div hk (fun x => ne_of_gt (hkr x))
  have hinv : cfc r B * cfc k B = 1 := by
    rw [← cfc_mul r k B hr.continuousOn hk.continuousOn, ← cfc_const_one ℝ B hB]
    apply cfc_congr
    intro x hx
    exact div_mul_cancel₀ 1 (ne_of_gt (hkr x))
  have hv : cfc r B (B v) = (v : H) := by
    rw [← hkval, ← ContinuousLinearMap.mul_apply, hinv, ContinuousLinearMap.one_apply]
  have hnorm : ‖cfc r B‖ ≤ 1 + m := by
    apply norm_cfc_le (by linarith)
    intro x hx
    change ‖1 / k x‖ ≤ 1 + m
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 1 / k x ≤ 1 / a := one_div_le_one_div_of_le ha (le_max_left _ _)
      _ = 1 + m := by dsimp [a]; field_simp
  calc ‖(v : H)‖ = ‖cfc r B (B v)‖ := congrArg norm hv.symm
    _ ≤ ‖cfc r B‖ * ‖B v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 + m) * ‖B v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

lemma finite_spectralSubspace_below_threshold
    (Δ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (d : ℝ) (hd : 0 < d)
    (hB : IsSelfAdjoint B)
    (hpos : ∀ v : Δ.domain, 0 ≤ (inner ℂ (v : H) (Δ v)).re)
    (hBdom : ∀ u : H, B u ∈ Δ.domain)
    (hleft : ∀ u : H, Δ ⟨B u, hBdom u⟩ + B u = u)
    (hcoercivity : ∀ ε : ℝ, 0 < ε →
      ∃ K : H →L[ℂ] H, IsCompactOperator K ∧
        ∀ u : H, (d - ε) * ‖B u‖ ^ 2 ≤
          (inner ℂ (B u) (u - B u)).re + ‖K u‖ ^ 2)
    (J : Set ℝ) (hJc : IsCompact J) (hJd : J ⊆ Set.Iio d) :
    Module.Finite ℂ (spectralSubspace B J) := by
  have hBp : 0 ≤ B := by
    rw [ContinuousLinearMap.le_def, sub_zero]
    apply ContinuousLinearMap.isPositive_def'.mpr
    exact ⟨hB, form_nonneg hpos hBdom hleft⟩
  have hinj : Function.Injective B := by
    intro x y hxy
    have hx := hleft x
    have hy := hleft y
    have hΔxy : Δ ⟨B x, hBdom x⟩ = Δ ⟨B y, hBdom y⟩ := by
      congr 1
      exact Subtype.ext hxy
    rw [hΔxy, hxy, hy] at hx
    exact hx.symm
  obtain ⟨m, hm, hmd, hJm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m < d ∧ ∀ μ ∈ J, μ ≤ m := by
    rcases J.eq_empty_or_nonempty with hJe | hJe
    · exact ⟨0, le_rfl, hd, by simp [hJe]⟩
    · obtain ⟨j, hj⟩ := hJc.exists_isGreatest hJe
      refine ⟨max 0 j, le_max_left _ _, max_lt hd (hJd hj.1), ?_⟩
      intro μ hμ
      exact (hj.2 hμ).trans (le_max_right _ _)
  let ε := (d - m) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨K, hK, hest⟩ := coercive_bound d hBdom hleft hcoercivity ε hε
  let a : ℝ := 1 / (1 + m)
  have ha : 0 < a := by dsimp [a]; positivity
  apply finite_of_compact_sq_lower_bound (K.comp (spectralSubspace B J).subtypeL)
    (hK.comp_clm _) (ε * a ^ 2) (by positivity)
  intro v
  have hn := window_norm_bound B hB hBp hinj J m hm hJm v
  have hn' : a * ‖(v : H)‖ ≤ ‖B v‖ := by
    dsimp [a]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + m)]
    simpa [mul_comm] using hn
  have hh := hest (v : H)
  have hmultip : ‖B v‖ * ‖(v : H)‖ ≤ (1 + m) * ‖B v‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hn (norm_nonneg (B v))]
  have hsq : a ^ 2 * ‖(v : H)‖ ^ 2 ≤ ‖B v‖ ^ 2 := by
    have h := mul_self_le_mul_self (by positivity : 0 ≤ a * ‖(v : H)‖) hn'
    nlinarith only [h]
  change ε * a ^ 2 * ‖(v : H)‖ ^ 2 ≤ ‖K v‖ ^ 2
  have hk : ε * ‖B v‖ ^ 2 ≤ ‖K v‖ ^ 2 := by dsimp [ε] at *; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hε.le]

lemma eigenspace_ne_bot_of_pencil_eigenvector
    (Δ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (hBdom : ∀ u : H, B u ∈ Δ.domain)
    (hleft : ∀ u : H, Δ ⟨B u, hBdom u⟩ + B u = u)
    (μ : ℝ) (u : H) (hu : u ≠ 0) (he : u = (μ + 1) • B u) :
    eigenspace Δ μ ≠ ⊥ := by
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨B u, (mem_eigenspace_iff Δ μ (B u)).mpr ⟨hBdom u, ?_⟩, ?_⟩
  · have h := hleft u
    conv at h => rhs; rw [he, add_smul, one_smul]
    have he' : Δ ⟨B u, hBdom u⟩ = μ • B u := add_right_cancel h
    simpa only [Complex.coe_smul] using he'
  · intro hzero
    apply hu
    rw [he, hzero, smul_zero]

lemma isolated_below_of_finite_windows
    (Δ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (d : ℝ)
    (hB : IsSelfAdjoint B)
    (hBdom : ∀ u : H, B u ∈ Δ.domain)
    (hleft : ∀ u : H, Δ ⟨B u, hBdom u⟩ + B u = u)
    (hright : ∀ v : Δ.domain, B (Δ v + (v : H)) = (v : H))
    (hcoercivity : ∀ ε : ℝ, 0 < ε →
      ∃ K : H →L[ℂ] H, IsCompactOperator K ∧
        ∀ u : H, (d - ε) * ‖B u‖ ^ 2 ≤
          (inner ℂ (B u) (u - B u)).re + ‖K u‖ ^ 2)
    (hfinite : ∀ J : Set ℝ, IsCompact J → J ⊆ Set.Iio d →
      Module.Finite ℂ (spectralSubspace B J)) :
    ∀ μ ∈ realSpectrum B, μ < d → IsIsolatedFiniteEigenvalue Δ B μ := by
  intro μ hμ hμd
  let J : Set ℝ := Set.Icc (μ - 1) ((μ + d) / 2)
  have hJd : J ⊆ Set.Iio d := by
    intro ν hν
    have hν' : ν ≤ (μ + d) / 2 := hν.2
    change ν < d
    linarith
  have hμJ : μ ∈ interior J := by
    rw [show J = Set.Icc (μ - 1) ((μ + d) / 2) from rfl, interior_Icc]
    constructor <;> linarith
  have hfin := hfinite J isCompact_Icc hJd
  obtain ⟨u, hu, he⟩ := KPFiniteWindowPencil.pencil_eigenvector_of_finite_window
    B hB μ hμ J hμJ hfin
  refine ⟨eigenspace_ne_bot_of_pencil_eigenvector Δ B hBdom hleft μ u hu he,
    finite_eigenspace_below_threshold Δ B d hBdom hleft hright hcoercivity μ hμd, ?_⟩
  exact KPFiniteWindowPencil.pencil_isolated_of_finite_window B hB μ hμ J hμJ hfin

end KPBelowThreshold

open KPBelowThreshold

theorem kp_cont_below_threshold_discreteness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Δ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (d : ℝ) (hd : 0 < d)
    (hΔ : IsSelfAdjoint Δ) (hB : IsSelfAdjoint B)
    (hpos : ∀ v : Δ.domain, 0 ≤ (inner ℂ (v : H) (Δ v)).re)
    (hBdom : ∀ u : H, B u ∈ Δ.domain)
    (hleft : ∀ u : H, Δ ⟨B u, hBdom u⟩ + B u = u)
    (hright : ∀ v : Δ.domain, B (Δ v + (v : H)) = (v : H))
    (hcoercivity : ∀ ε : ℝ, 0 < ε →
      ∃ K : H →L[ℂ] H, IsCompactOperator K ∧
        ∀ u : H, (d - ε) * ‖B u‖ ^ 2 ≤
          (inner ℂ (B u) (u - B u)).re + ‖K u‖ ^ 2) :
    (essentialSpectrum Δ B ∩ Set.Iio d = ∅) ∧
    (∀ J : Set ℝ, IsCompact J → J ⊆ Set.Iio d →
      Module.Finite ℂ (spectralSubspace B J)) ∧
    (∀ μ ∈ realSpectrum B, μ < d → IsIsolatedFiniteEigenvalue Δ B μ) ∧
    (∀ a : ℝ, a < d →
      ¬ AccPt a (Filter.principal (realSpectrum B ∩ Set.Iio d))) := by
  have hfinite : ∀ J : Set ℝ, IsCompact J → J ⊆ Set.Iio d →
      Module.Finite ℂ (spectralSubspace B J) :=
    finite_spectralSubspace_below_threshold Δ B d hd hB hpos hBdom hleft hcoercivity
  have hiso : ∀ μ ∈ realSpectrum B, μ < d → IsIsolatedFiniteEigenvalue Δ B μ :=
    isolated_below_of_finite_windows Δ B d hB hBdom hleft hright hcoercivity hfinite
  exact ⟨essential_empty_of_isolated_below Δ B d hiso, hfinite, hiso,
    no_accPt_of_isolated_below Δ B d hiso⟩

end DedekindZetaZeroFree

end
