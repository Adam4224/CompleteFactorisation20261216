-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Span.Basic
public import DZ436.P0234
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Algebra.DualTestsForIndependentVectors
section






namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.TameWhittakerSteps.Uniqueness.ReverseMinor
noncomputable section
set_option autoImplicit false
open Module

theorem exists_dual_diagonal_pairings_of_independent
    {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (x₁ x₂ : X) (h : LinearIndependent K ![x₁, x₂]) (c₁ c₂ : K) :
    ∃ (ell₁ ell₂ : Module.Dual K X),
      ell₁ x₁ = c₁ ∧ ell₁ x₂ = 0 ∧ ell₂ x₁ = 0 ∧ ell₂ x₂ = c₂ := by
  classical

  have hli : LinearIndepOn K id (![x₁, x₂] '' (Set.univ : Set (Fin 2))) :=
    LinearIndepOn.id_image (h.linearIndepOn (Set.univ : Set (Fin 2)))
  let t : Set X := hli.extend (Set.subset_univ _)
  let b : Basis t K X := .mk (hli.linearIndepOn_extend (Set.subset_univ _)) <| by
    simpa using hli.span_extend_eq_span (Set.subset_univ _)
  have mem1 : x₁ ∈ t :=
    hli.subset_extend _ (Set.mem_image_of_mem ![x₁, x₂] (Set.mem_univ 0))
  have mem2 : x₂ ∈ t :=
    hli.subset_extend _ (Set.mem_image_of_mem ![x₁, x₂] (Set.mem_univ 1))
  have hb1 : b ⟨x₁, mem1⟩ = x₁ := by simp [b]
  have hb2 : b ⟨x₂, mem2⟩ = x₂ := by simp [b]
  have hne : x₁ ≠ x₂ := by
    have h' := h.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    simpa using h'

  let f1 : t → K := fun i => if (i : X) = x₁ then c₁ else 0
  let f2 : t → K := fun i => if (i : X) = x₂ then c₂ else 0
  refine ⟨b.constr K f1, b.constr K f2, ?_, ?_, ?_, ?_⟩
  · rw [← hb1, Basis.constr_basis]; simp [f1]
  · rw [← hb2, Basis.constr_basis]; simp [f1, hne.symm]
  · rw [← hb1, Basis.constr_basis]; simp [f2, hne]
  · rw [← hb2, Basis.constr_basis]; simp [f2]

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.TameWhittakerSteps.Uniqueness.ReverseMinor

end

-- Begin source: DedekindZetaZeroFree.Algebra.QuotientRankBounds
section






namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.TameWhittakerSteps.Uniqueness
noncomputable section
set_option autoImplicit false

theorem rank_le_of_surjective_zero_composition
    {k U V W : Type*} [DivisionRing k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (i : U →ₗ[k] V) (p : V →ₗ[k] W) (hp : Function.Surjective p)
    (hzero : p.comp i = 0) (a b : ℕ)
    (hV : Module.rank k V ≤ (a + b : ℕ))
    (hi : (b : Cardinal) ≤ Module.rank k (LinearMap.range i)) :
    Module.rank k W ≤ (a : Cardinal) := by
  have hVlt : Module.rank k V < Cardinal.aleph0 :=
    hV.trans_lt Cardinal.natCast_lt_aleph0
  haveI : Module.Finite k V := Module.rank_lt_aleph0_iff.mp hVlt
  haveI : Module.Finite k W := Module.Finite.of_surjective p hp
  have hrank_i_lt : Module.rank k (LinearMap.range i) < Cardinal.aleph0 :=
    (Submodule.rank_le (LinearMap.range i)).trans_lt hVlt
  have hb : b ≤ Module.finrank k (LinearMap.range i) := by
    haveI : Module.Finite k ↥(LinearMap.range i) := Module.rank_lt_aleph0_iff.mp hrank_i_lt
    have h := hi.trans_eq (Module.finrank_eq_rank k ↥(LinearMap.range i)).symm
    exact_mod_cast h
  have hker : Module.finrank k (LinearMap.range i) ≤ Module.finrank k (LinearMap.ker p) :=
    Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr hzero)
  have hrange : Module.finrank k (LinearMap.range p) = Module.finrank k W := by
    rw [LinearMap.range_eq_top.mpr hp]
    exact finrank_top k W
  have hrn := LinearMap.finrank_range_add_finrank_ker p
  have hfinV : Module.finrank k V ≤ a + b := Module.finrank_le_of_rank_le hV
  have hW : Module.finrank k W ≤ a := by
    have h1 : Module.finrank k W + Module.finrank k (LinearMap.ker p) = Module.finrank k V := by
      rw [← hrange]; exact hrn
    have h2 : b ≤ Module.finrank k (LinearMap.ker p) := hb.trans hker
    omega
  have hcast : (Module.finrank k W : Cardinal) ≤ (a : Cardinal) := by exact_mod_cast hW
  rwa [Module.finrank_eq_rank k W] at hcast

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.TameWhittakerSteps.Uniqueness

end

-- Begin source: DedekindZetaZeroFree.Algebra.RangeRankFromDiagonalPairings
section






namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.TameWhittakerSteps.Uniqueness.ReverseMinor

noncomputable section
set_option autoImplicit false

theorem rank_map_range_ge_two_of_diagonal_pairings
    {K V W X : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup X] [Module K X]
    (f : V →ₗ[K] W) (g : W →ₗ[K] X) (v₀ v₁ : V) (ell₀ ell₁ : Module.Dual K X)
    (c₀ c₁ : K) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (h₀₀ : ell₀ (g (f v₀)) = c₀) (h₀₁ : ell₀ (g (f v₁)) = 0)
    (h₁₀ : ell₁ (g (f v₀)) = 0) (h₁₁ : ell₁ (g (f v₁)) = c₁) :
    (2 : Cardinal) ≤ Module.rank K ((LinearMap.range f).map g) := by
  have hli : LinearIndependent K ![g (f v₀), g (f v₁)] := by
    rw [linearIndependent_fin2]
    refine ⟨?_, ?_⟩
    · intro h
      have hz : g (f v₁) = 0 := by simpa using h
      exact hc₁ (by rw [← h₁₁, hz, map_zero])
    · intro a h
      have h' : a • g (f v₁) = g (f v₀) := by simpa using h
      have h1 : ell₀ (a • g (f v₁)) = ell₀ (g (f v₀)) := by rw [h']
      simp only [map_smul, h₀₁, h₀₀, smul_zero] at h1
      exact hc₀ h1.symm
  haveI : Module.Finite K (Submodule.span K (Set.range ![g (f v₀), g (f v₁)])) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have hrank : Module.rank K (Submodule.span K (Set.range ![g (f v₀), g (f v₁)])) =
      (2 : Cardinal) := by
    rw [← Module.finrank_eq_rank, finrank_span_eq_card hli]
    simp
  have hle : Submodule.span K (Set.range ![g (f v₀), g (f v₁)]) ≤
      (LinearMap.range f).map g := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.mem_map_of_mem (LinearMap.mem_range_self f v₀)
    · exact Submodule.mem_map_of_mem (LinearMap.mem_range_self f v₁)
  exact le_trans (le_of_eq hrank.symm) (Submodule.rank_mono hle)

end

end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.TameWhittakerSteps.Uniqueness.ReverseMinor

end

-- Begin source: DedekindZetaZeroFree.Algebra.RankOneModules.GeneratorTorsor
section






namespace DedekindZetaZeroFree.Hecke

noncomputable section

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

def rankOneGenerators : Set M :=
  {w | Function.Bijective (fun k : R => k • w)}

variable {R M}

theorem smul_mem_rankOneGenerators_iff (z : M)
    (hz : Function.Bijective (fun k : R => k • z)) (k : R) :
    k • z ∈ rankOneGenerators R M ↔ IsUnit k := by
  constructor
  · intro hw
    obtain ⟨l, hl⟩ := hw.2 z
    have h : l * k = 1 := hz.1 (by simpa only [smul_smul, one_smul] using hl)
    exact ⟨⟨k, l, by simpa only [mul_comm] using h, h⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    constructor
    · intro a b hab
      have h : a * (u : R) = b * (u : R) := hz.1 (by
        simpa only [smul_smul] using hab)
      have := congrArg (fun x : R => x * (↑(u⁻¹) : R)) h
      simpa [mul_assoc] using this
    · intro w
      obtain ⟨k, hk⟩ := hz.2 w
      refine ⟨k * (↑(u⁻¹) : R), ?_⟩
      simpa [smul_smul, mul_assoc] using hk

end

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Algebra.FiniteGroupCharacters.UnitNorm
section






namespace DedekindZetaZeroFree.RayClassBridge.FiniteOrder

theorem norm_eq_one {G : Type*} [Group G] [Finite G]
    (χ : G →* ℂˣ) (g : G) : ‖(χ g : ℂ)‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := Nat.card G)
  · have h : χ g ^ Nat.card G = 1 := by
      rw [← map_pow, pow_card_eq_one', map_one]
    exact congrArg (fun z : ℂˣ => (z : ℂ)) h
  · exact Nat.ne_of_gt Nat.card_pos

end DedekindZetaZeroFree.RayClassBridge.FiniteOrder

end

-- Begin source: DedekindZetaZeroFree.Algebra.LinearAlgebra.FiniteEvaluationReconstruction
section







noncomputable section
open scoped Classical BigOperators
namespace DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.FiniteScalarEvaluation
 def pointEvaluation {X : Type*} (S : Submodule ℂ (X → ℂ)) (x : X) :
    Module.Dual ℂ S := (LinearMap.proj x).comp S.subtype

private theorem finite_evaluation_dual_span {X : Type*}
    (S : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ S] :
    ∃ (m : ℕ) (x : Fin m → X),
      Submodule.span ℂ (Set.range (fun i => pointEvaluation S (x i))) = ⊤ := by
  have htop : Submodule.span ℂ (Set.range (pointEvaluation S)) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro h hh
    have hx : ∃ x, h.val x ≠ 0 := by
      by_contra! hn
      apply hh
      apply Subtype.ext
      funext x
      exact hn x
    obtain ⟨x, hx⟩ := hx
    exact ⟨pointEvaluation S x, ⟨x, rfl⟩, hx⟩
  have hfg : (Submodule.span ℂ (Set.range (pointEvaluation S))).FG := by
    rw [htop]
    exact Module.Finite.fg_top
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  have hx : ∀ e : s, ∃ x, pointEvaluation S x = e.val := by
    intro e
    exact hs e.property
  choose x hx using hx
  let E := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i => x (E.symm i), ?_⟩
  have hr : Set.range (fun i => pointEvaluation S (x (E.symm i))) = (s : Set (Module.Dual ℂ S)) := by
    ext e
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only
      rw [hx]
      exact (E.symm i).property
    · intro he
      refine ⟨E ⟨e, he⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact hx ⟨e, he⟩
  rw [hr, ← he, htop]

 theorem finite_evaluation_reconstruction {X : Type*}
    (S : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ S] :
    ∃ (n m : ℕ) (x : Fin m → X) (A : Fin n → Fin m → ℂ)
      (b : Fin n → S),
      ∀ (h : S) (y : X), h.val y = ∑ j, (∑ i, A j i * h.val (x i)) * (b j).val y := by
  obtain ⟨m, x, hx⟩ := finite_evaluation_dual_span S
  let b := Module.finBasis ℂ S
  have hc : ∀ j, ∃ A : Fin m → ℂ,
      ∑ i, A i • pointEvaluation S (x i) = b.coord j := by
    intro j
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    rw [hx]
    exact Submodule.mem_top
  choose A hA using hc
  refine ⟨Module.finrank ℂ S, m, x, A, b, ?_⟩
  intro h y
  have hr := congrArg (fun z : S => z.val y) (b.sum_repr h)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hr
  rw [← hr]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have he := congrArg (fun e : Module.Dual ℂ S => e h) (hA j)
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    pointEvaluation, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply, Module.Basis.coord_apply] using he.symm

end DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.FiniteScalarEvaluation

end

end

-- Begin source: DedekindZetaZeroFree.Algebra.LinearAlgebra.FactorizationThroughSurjections
section






noncomputable section
namespace DedekindZetaZeroFree.KPLiteralResidueDescent

theorem factor_through_surjection
    {𝕜 U V W : Type*} [Field 𝕜]
    [AddCommGroup U] [Module 𝕜 U]
    [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W]
    (q : U →ₗ[𝕜] V) (hq : Function.Surjective q)
    (A : U →ₗ[𝕜] W) (hker : ∀ x, q x = 0 → A x = 0) :
    ∃ B : V →ₗ[𝕜] W, ∀ x, B (q x) = A x := by
  have hle : LinearMap.ker q ≤ LinearMap.ker A := fun x hx => hker x hx
  refine ⟨((LinearMap.ker q).liftQ A hle).comp
    (q.quotKerEquivOfSurjective hq).symm.toLinearMap, ?_⟩
  intro x
  simp [LinearMap.comp_apply, LinearMap.quotKerEquivOfSurjective_symm_apply q hq x]

end DedekindZetaZeroFree.KPLiteralResidueDescent

end

end

-- Begin source: DedekindZetaZeroFree.Algebra.TensorProducts.SurjectiveMapKernels
section








noncomputable section
namespace DedekindZetaZeroFree.KPLiteralResidueKernelTests

 theorem tensor_kernel_le_span
    {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι]
    {V W : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module 𝕜 (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module 𝕜 (W i)]
    (f : ∀ i, V i →ₗ[𝕜] W i) (hf : ∀ i, Function.Surjective (f i)) :
    LinearMap.ker (PiTensorProduct.map f) ≤
      Submodule.span 𝕜 {t | ∃ a : ∀ i, V i,
        (∃ i, f i (a i) = 0) ∧ PiTensorProduct.tprod 𝕜 a = t} := by
  classical
  let S := Submodule.span 𝕜 {t | ∃ a : ∀ i, V i,
    (∃ i, f i (a i) = 0) ∧ PiTensorProduct.tprod 𝕜 a = t}
  let T := S.mkQ.compMultilinearMap (PiTensorProduct.tprod 𝕜)
  have hzero (a : ∀ i, V i) (i : ι) (ha : f i (a i) = 0) : T a = 0 := by
    exact (Submodule.Quotient.mk_eq_zero S).mpr
      (Submodule.subset_span ⟨a, ⟨i, ha⟩, rfl⟩)
  have hupdate (a : ∀ i, V i) (i : ι) (b : V i) (hab : f i (a i) = f i b) :
      T (Function.update a i b) = T a := by
    have hz : T (Function.update a i (a i - b)) = 0 := by
      apply hzero _ i
      simp [map_sub, hab]
    rw [MultilinearMap.map_update, hz, sub_zero]
  have hfib (a b : ∀ i, V i) (hab : ∀ i, f i (a i) = f i (b i)) : T a = T b := by
    have haux (s : Finset ι) : T (s.piecewise b a) = T a := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.piecewise_insert]
        rw [hupdate, ih]
        simpa [Finset.piecewise_eq_of_notMem, hi] using hab i
    simpa using (haux Finset.univ).symm
  have hr : ∀ i, ∃ g : W i →ₗ[𝕜] V i, (f i).comp g = LinearMap.id := by
    intro i
    exact (f i).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hf i))
  choose g hg using hr
  have hg' (i : ι) (w : W i) : f i (g i w) = w := by
    simpa using LinearMap.congr_fun (hg i) w
  have heq : S.mkQ = (S.mkQ.comp (PiTensorProduct.map g)).comp
      (PiTensorProduct.map f) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro a
    change T a = S.mkQ (PiTensorProduct.map g
      (PiTensorProduct.map f (PiTensorProduct.tprod 𝕜 a)))
    simp only [PiTensorProduct.map_tprod]
    exact hfib a (fun i => g i (f i (a i))) (fun i => (hg' i _).symm)
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ x = 0
  rw [heq, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]

end DedekindZetaZeroFree.KPLiteralResidueKernelTests

end

end

-- Begin source: DedekindZetaZeroFree.Algebra.TensorProducts.SeparatingEvaluations
section








noncomputable section
open scoped TensorProduct
namespace DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.PointwiseKernel

variable {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι]
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module 𝕜 (V i)]

def tensorEvaluation (f : ∀ i, V i →ₗ[𝕜] 𝕜) :
    (⨂[𝕜] i, V i) →ₗ[𝕜] 𝕜 :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra 𝕜 ι 𝕜).compLinearMap f)

run_cmd Lean.Elab.Command.liftTermElabM do
  let some _ ← Lean.Meta.getEqnsFor? ``tensorEvaluation
    | throwError "failed to realize tensorEvaluation equations at their origin"

 lemma tensorEvaluation_map
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module 𝕜 (W i)]
    (φ : ∀ i, W i →ₗ[𝕜] 𝕜) (ψ : ∀ i, V i →ₗ[𝕜] W i) (y : ⨂[𝕜] i, V i) :
    tensorEvaluation φ (PiTensorProduct.map ψ y) =
      tensorEvaluation (fun i => φ i ∘ₗ ψ i) y := by
  have h : (tensorEvaluation φ).comp (PiTensorProduct.map ψ) =
      tensorEvaluation (fun i => φ i ∘ₗ ψ i) := by
    apply PiTensorProduct.ext
    ext x
    simp [tensorEvaluation, PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod,
      MultilinearMap.mkPiAlgebra_apply, MultilinearMap.compLinearMap_apply]
  exact LinearMap.congr_fun h y

private lemma dualDistrib_tprod_eq_tensorEvaluation
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module 𝕜 (W i)]
    (φ : ∀ i, W i →ₗ[𝕜] 𝕜) :
    PiTensorProduct.dualDistrib (PiTensorProduct.tprod 𝕜 φ) =
      tensorEvaluation (𝕜 := 𝕜) φ := by
  apply PiTensorProduct.ext
  ext x
  simp [PiTensorProduct.dualDistrib_apply, tensorEvaluation, PiTensorProduct.lift.tprod,
    MultilinearMap.mkPiAlgebra_apply]

private theorem tensor_evaluations_separate_finite
    [∀ i, Module.Finite 𝕜 (V i)]
    {A : ι → Type*} (f : ∀ i, A i → V i →ₗ[𝕜] 𝕜)
    (hsep : ∀ i (v : V i), (∀ a, f i a v = 0) → v = 0)
    (y : ⨂[𝕜] i, V i)
    (hy : ∀ a : ∀ i, A i, tensorEvaluation (fun i => f i (a i)) y = 0) :
    y = 0 := by
  classical
  have hspan : ∀ i, Submodule.span 𝕜 (Set.range (f i)) = ⊤ := by
    intro i
    apply Submodule.eq_top_iff'.mpr
    intro φ
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro v hv
    have hv0 : v = 0 := hsep i v fun a => by
      exact (Submodule.mem_iInf _).mp hv a
    simp [hv0]
  let L : (⨂[𝕜] i, Module.Dual 𝕜 (V i)) →ₗ[𝕜] 𝕜 :=
    (LinearMap.applyₗ y).comp PiTensorProduct.dualDistrib
  have hgen :
      Submodule.span 𝕜 (Set.range (fun a : ∀ i, A i =>
        PiTensorProduct.tprod 𝕜 (fun i => f i (a i)))) = ⊤ := by
    rw [eq_top_iff, ← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
    simp only [Submodule.eq_top_iff', Finsupp.mem_span_range_iff_exists_finsupp] at hspan
    rintro _ ⟨m, rfl⟩
    choose c hc using fun i => hspan i (m i)
    simp_rw [← funext hc, Finsupp.sum, MultilinearMap.map_sum_finset,
      MultilinearMap.map_smul_univ]
    exact sum_mem fun a _ =>
      Submodule.smul_mem _ _ (Submodule.mem_span_of_mem (Set.mem_range_self a))
  have hL : L = 0 := by
    apply LinearMap.ext_on_range hgen
    intro a
    change PiTensorProduct.dualDistrib (PiTensorProduct.tprod 𝕜 (fun i => f i (a i))) y = 0
    rw [dualDistrib_tprod_eq_tensorEvaluation]
    exact hy a
  apply (Module.forall_dual_apply_eq_zero_iff 𝕜 y).mp
  intro φ
  let w := (PiTensorProduct.dualDistribEquiv (R := 𝕜) (M := V)).symm φ
  have hw : PiTensorProduct.dualDistrib w = φ := by
    exact (PiTensorProduct.dualDistribEquiv (R := 𝕜) (M := V)).apply_symm_apply φ
  rw [← hw]
  exact LinearMap.congr_fun hL w

private theorem tensor_evaluations_separate_functionSpace
    {A : ι → Type*} (z : ⨂[𝕜] i, (A i → 𝕜))
    (hz : ∀ a : ∀ i, A i,
      tensorEvaluation (fun i => (LinearMap.proj (a i) : (A i → 𝕜) →ₗ[𝕜] 𝕜)) z = 0) :
    z = 0 := by
  classical

  obtain ⟨T, hT, hzT⟩ := Submodule.mem_span_finite_of_mem_span
    (show z ∈ Submodule.span 𝕜 (Set.range (PiTensorProduct.tprod 𝕜)) from by
      rw [PiTensorProduct.span_tprod_eq_top]
      trivial)
  have hrep : ∀ t : T, ∃ x : ∀ i, A i → 𝕜,
      PiTensorProduct.tprod 𝕜 x = t.val := fun t => hT t.property
  choose x hx using hrep
  let P : ∀ i, Submodule 𝕜 (A i → 𝕜) := fun i =>
    Submodule.span 𝕜 (Set.range (fun t : T => x t i))
  have : ∀ i, Module.Finite 𝕜 (P i) := fun i =>
    Module.Finite.span_of_finite 𝕜 (Set.finite_range (fun t : T => x t i))
  let η : (⨂[𝕜] i, P i) →ₗ[𝕜] (⨂[𝕜] i, (A i → 𝕜)) :=
    PiTensorProduct.map (fun i => (P i).subtype)
  have hTrange : (T : Set (⨂[𝕜] i, (A i → 𝕜))) ⊆ LinearMap.range η := by
    intro t ht
    let xt : ∀ i, P i := fun i =>
      ⟨x ⟨t, ht⟩ i, Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩⟩
    refine ⟨PiTensorProduct.tprod 𝕜 xt, ?_⟩
    change PiTensorProduct.map (fun i => (P i).subtype)
      (PiTensorProduct.tprod 𝕜 xt) = t
    rw [PiTensorProduct.map_tprod]
    exact hx ⟨t, ht⟩
  have hzrange : z ∈ LinearMap.range η :=
    (Submodule.span_le.mpr hTrange) hzT
  obtain ⟨w, hw⟩ := hzrange
  have hw0 : w = 0 := by
    apply tensor_evaluations_separate_finite
      (fun i a => (LinearMap.proj a : (A i → 𝕜) →ₗ[𝕜] 𝕜) ∘ₗ (P i).subtype)
    · intro i v hv
      apply Subtype.ext
      funext a
      exact hv a
    · intro a
      rw [← tensorEvaluation_map]
      change tensorEvaluation (fun i => LinearMap.proj (a i)) (η w) = 0
      rw [hw]
      exact hz a
  rw [← hw, hw0, map_zero]

theorem tensor_evaluations_separate
    {A : ι → Type*} (f : ∀ i, A i → V i →ₗ[𝕜] 𝕜)
    (hsep : ∀ i (y : V i), (∀ a, f i a y = 0) → y = 0)
    (y : ⨂[𝕜] i, V i)
    (hy : ∀ a : ∀ i, A i, tensorEvaluation (fun i => f i (a i)) y = 0) :
    y = 0 := by
  classical

  let fhat : ∀ i, V i →ₗ[𝕜] (A i → 𝕜) := fun i =>
    { toFun := fun v => fun a => f i a v
      map_add' := by intro v w; funext a; simp
      map_smul' := by intro c v; funext a; simp }
  have hker : ∀ i, LinearMap.ker (fhat i) = ⊥ := by
    intro i
    rw [Submodule.eq_bot_iff]
    intro v hv
    refine hsep i v (fun a => ?_)
    have h1 : (fhat i) v = 0 := hv
    have h2 := congrFun h1 a
    simpa [fhat] using h2

  let g : ∀ i, (A i → 𝕜) →ₗ[𝕜] V i := fun i => (fhat i).leftInverse
  have hg : ∀ i, (g i).comp (fhat i) = LinearMap.id := fun i =>
    LinearMap.leftInverse_comp_of_inj (hker i)
  have hleft : (PiTensorProduct.map g).comp (PiTensorProduct.map fhat) = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    have hfun : (fun i => g i ∘ₗ fhat i) = fun i => (LinearMap.id : V i →ₗ[𝕜] V i) :=
      funext fun i => hg i
    rw [hfun, PiTensorProduct.map_id]
  have hinj : Function.Injective (PiTensorProduct.map fhat) := by
    intro a b hab
    have h2 : ∀ x, PiTensorProduct.map g (PiTensorProduct.map fhat x) = x :=
      fun x => LinearMap.congr_fun hleft x
    rw [← h2 a, hab, h2 b]
  have hzero : PiTensorProduct.map fhat y = 0 := by
    apply tensor_evaluations_separate_functionSpace
    intro a
    have hfun : (fun i => (LinearMap.proj (a i) : (A i → 𝕜) →ₗ[𝕜] 𝕜) ∘ₗ fhat i) =
        fun i => f i (a i) := by
      funext i
      ext v
      simp [fhat]
    rw [tensorEvaluation_map, hfun, hy a]
  exact hinj (by rw [hzero, map_zero])

end DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.PointwiseKernel

end

end

-- Begin source: DedekindZetaZeroFree.Algebra.Fields.NaturalInverseNonvanishing
section






namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector

theorem one_add_nat_inv_ne_zero (n : ℕ) : (1 + (n : ℂ)⁻¹) ≠ 0 := by
  have hcast : (1 + (n : ℂ)⁻¹) = ((1 + (n : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast
    simp
  rw [hcast, Complex.ofReal_ne_zero]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    norm_num
  · have hpos : (0 : ℝ) < n := by exact_mod_cast h
    have hinv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hpos
    linarith

end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector

end
