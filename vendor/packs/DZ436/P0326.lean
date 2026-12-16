-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0309
public import DZ436.P0314
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import DZ436.P0283
public import Mathlib.RingTheory.Complex
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Geometry.ZonalHarmonicLegendreEquation
section







namespace DedekindZetaZeroFree.ComplexFractionalInverse.FunkHecke.CircleAverage
open MeasureTheory KPCplxIntertwinerEigenvalues MvPolynomial
open scoped BigOperators

noncomputable def rot (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :=
  X (i + 1) * pderiv (i + 2) p - X (i + 2) * pderiv (i + 1) p
noncomputable def euler (p : MvPolynomial (Fin 3) ℂ) :=
  ∑ i : Fin 3, X i * pderiv i p
noncomputable def casOp (p : MvPolynomial (Fin 3) ℂ) :=
  -(∑ i : Fin 3, rot i (rot i p))
private theorem casimir (p : MvPolynomial (Fin 3) ℂ) :
    casOp p = euler (euler p) + euler p -
      (∑ i : Fin 3, X i ^ 2) * polynomialLaplacian p := by
  simp only [casOp, rot, euler, polynomialLaplacian, Fin.sum_univ_three,
    LinearMap.add_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    map_add, map_sub, pderiv_mul, Fin.reduceAdd, pderiv_X, Pi.single_apply]
  norm_num
  ring
private theorem casOp_eigen (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) :
    casOp p = ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) • p := by
  have he : euler p = ℓ • p :=
    (MvPolynomial.mem_homogeneousSubmodule ℓ p).mp hp.1 |>.sum_X_mul_pderiv
  have hee : euler (euler p) = ℓ • (ℓ • p) := by
    calc
      euler (euler p) = euler (ℓ • p) := by rw [he]
      _ = ℓ • euler p := by
        simp only [euler, Fin.sum_univ_three, map_nsmul]
        simp only [nsmul_eq_mul]
        ring
      _ = ℓ • (ℓ • p) := by rw [he]
  have hl : polynomialLaplacian p = 0 := hp.2
  rw [casimir, hee, he, hl, mul_zero, sub_zero]
  simp only [nsmul_eq_mul, smul_eq_C_mul, map_mul, map_add, map_natCast, map_one]
  ring
private theorem rot_X (i j : Fin 3) (x : Ambient) :
    eval (fun k => (x k : ℂ)) (rot i (X j)) = ((rotationVector i x) j : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [rot, pderiv_X, Pi.single_apply, rotationVector, Fin.reduceAdd]
private theorem rot_eval_flow (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ)
    (x : Ambient) (t : ℝ) :
    HasDerivAt (fun t => eval (fun j => ((rotationFlow i t x) j : ℂ)) p)
      (eval (fun j => ((rotationFlow i t x) j : ℂ)) (rot i p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [rot] using (hasDerivAt_const t a)
  | add p q hp hq =>
    have hd := hp.add hq
    change HasDerivAt (fun t => eval _ p + eval _ q) _ t at hd
    convert hd using 1
    · simp only [map_add]
    · simp only [rot, map_add, map_sub, map_mul, eval_X]
      ring
  | mul_X p j hp =>
    have hj := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
        (rotationFlow_hasDerivAt i x t))
    change HasDerivAt (fun t => ((rotationFlow i t x) j : ℂ))
      ((rotationVector i (rotationFlow i t x)) j : ℂ) t at hj
    have hd := hp.mul hj
    change HasDerivAt (fun t => eval _ p * ((rotationFlow i t x) j : ℂ)) _ t at hd
    convert hd using 1
    · simp only [map_mul, eval_X]
    · rw [← rot_X i j (rotationFlow i t x)]
      simp only [rot, pderiv_mul, map_sub, map_add, map_mul, eval_X]
      ring
private theorem rot_zero (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ)
    (h : ∀ x : Sphere, polynomialSphere p x = 0) :
    ∀ x : Sphere, polynomialSphere (rot i p) x = 0 := by
  intro x
  have hd := rot_eval_flow i p (x : Ambient) 0
  have he : (fun t => eval (fun j => ((rotationFlow i t (x : Ambient)) j : ℂ)) p) =
      (fun _ : ℝ => (0 : ℂ)) := by
    funext t
    exact h (sphereOrthogonal (rotationFlow i t) x)
  rw [he] at hd
  simpa only [rotationFlow_zero, polynomialSphere] using hd.unique (hasDerivAt_const 0 (0 : ℂ))
private theorem casOp_zero (p : MvPolynomial (Fin 3) ℂ)
    (h : ∀ x : Sphere, polynomialSphere p x = 0) :
    ∀ x : Sphere, polynomialSphere (casOp p) x = 0 := by
  intro x
  simp only [polynomialSphere, casOp, map_neg, map_sum]
  rw [Finset.sum_eq_zero]
  · simp
  · intro i hi
    exact rot_zero i (rot i p) (rot_zero i p h) x
noncomputable def heightLift : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  Polynomial.aeval ((1 - X 0) * C (1 / 2))
private theorem pderiv_heightLift (i : Fin 3) (Q : Polynomial ℂ) :
    pderiv i (heightLift Q) = (if i = 0 then C (-1 / 2) else 0) *
      heightLift Q.derivative := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.derivative_add, hp, hq, mul_add]
  | monomial n a =>
    simp only [heightLift, Polynomial.aeval_monomial, Polynomial.derivative_monomial,
      Polynomial.aeval_C, Polynomial.aeval_mul, map_pow, Polynomial.aeval_X, algebraMap_eq]
    rw [pderiv_C_mul, pderiv_pow]
    have hx : pderiv i ((1 - X 0) * C (1 / 2 : ℂ)) = if i = 0 then C (-1 / 2 : ℂ) else 0 := by
      by_cases hi : i = 0
      · subst i; simp [div_eq_mul_inv]
      · simp [pderiv_mul, pderiv_X, Pi.single_apply, hi, Ne.symm hi]
    simp only [hx, map_mul, map_natCast]
    by_cases hi : i = 0 <;> simp [hi] <;> ring
private theorem casOp_heightLift (Q : Polynomial ℂ) :
    casOp (heightLift Q) =
      -(X 1 ^ 2 + X 2 ^ 2) * C (1 / 4) * heightLift Q.derivative.derivative -
        X 0 * heightLift Q.derivative := by
  simp only [casOp, rot, Fin.sum_univ_three, Fin.reduceAdd, pderiv_heightLift,
    pderiv_mul, map_sub, pderiv_X, Pi.single_apply, pderiv_C]
  norm_num
  have hc : C (1 / 2 : ℂ) ^ 2 = (C (1 / 4 : ℂ) : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_pow]; congr 1; norm_num
  have ht : C (1 / 2 : ℂ) * 2 = (1 : MvPolynomial (Fin 3) ℂ) := by
    rw [show (2 : MvPolynomial (Fin 3) ℂ) = C (2 : ℂ) by exact (map_ofNat C 2).symm, ← map_mul]; norm_num
  linear_combination -(X 0 * heightLift Q.derivative) * ht -
    ((X 1 ^ 2 + X 2 ^ 2) * heightLift Q.derivative.derivative) * hc
private theorem casOp_sub (p q : MvPolynomial (Fin 3) ℂ) :
    casOp (p - q) = casOp p - casOp q := by
  simp only [casOp, rot, map_sub, mul_sub, Fin.sum_univ_three]
  ring
private theorem eval_heightLift (Q : Polynomial ℂ) (x : Fin 3 → ℂ) :
    eval x (heightLift Q) = Q.eval ((1 - x 0) / 2) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a => simp [heightLift, Polynomial.aeval_monomial, div_eq_mul_inv]
private theorem sphere_radius (x : Sphere) :
    ((x : Ambient) 0 : ℂ) ^ 2 + ((x : Ambient) 1 : ℂ) ^ 2 +
      ((x : Ambient) 2 : ℂ) ^ 2 = 1 := by
  have hn := mem_sphere_zero_iff_norm.mp x.property
  have h := congrArg (fun t : ℝ => t ^ 2) hn
  rw [EuclideanSpace.real_norm_sq_eq] at h
  norm_num [Fin.sum_univ_three] at h
  exact_mod_cast h

theorem zonal_harmonic_legendre_ode (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) (Q : Polynomial ℂ)
    (hQ : ∀ x : Sphere, polynomialSphere p x =
      Q.eval ((1 - ((x : Ambient) 0 : ℂ)) / 2)) :
    Polynomial.X * (1 - Polynomial.X) * Q.derivative.derivative +
      (1 - 2 * Polynomial.X) * Q.derivative +
      Polynomial.C ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * Q = 0 := by
  have hz : ∀ x : Sphere, polynomialSphere (casOp (p - heightLift Q)) x = 0 :=
    casOp_zero _ (by
      intro x
      simp only [polynomialSphere, map_sub, eval_heightLift]
      exact sub_eq_zero.mpr (hQ x))
  have he (x : Sphere) :
      let u : ℂ := (1 - ((x : Ambient) 0 : ℂ)) / 2
      u * (1 - u) * Q.derivative.derivative.eval u +
        (1 - 2 * u) * Q.derivative.eval u +
        ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * Q.eval u = 0 := by
    have hx := hz x
    rw [casOp_sub, casOp_eigen ℓ p hp, casOp_heightLift] at hx
    simp only [polynomialSphere, map_sub, map_mul, map_add, map_neg, map_pow,
      eval_C, eval_X, smul_eq_C_mul, eval_heightLift] at hx
    rw [show eval (fun i => ((x : Ambient) i : ℂ)) p = _ from hQ x] at hx
    have hr := sphere_radius x
    dsimp
    linear_combination hx - (Q.derivative.derivative.eval
      ((1 - ((x : Ambient) 0 : ℂ)) / 2) / 4) * hr
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono (s := Complex.ofReal '' Set.Icc (0 : ℝ) 1)
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := hz
    have hh := he (latitudePoint (.refl ℝ Ambient) u 0)
    have hc : ((latitudePoint (.refl ℝ Ambient) u 0 : Ambient) 0 : ℂ) = 1 - 2 * (u : ℂ) := by
      rw [latitudePoint_val _ _ _ hu]
      simp [latitudeAmbient, Complex.ofReal_sub, Complex.ofReal_mul]
    dsimp at hh
    rw [hc, show (1 - (1 - 2 * (u : ℂ))) / 2 = (u : ℂ) by ring] at hh
    simpa [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul] using hh
  · exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image
      Complex.ofReal_injective.injOn

noncomputable def spinSubst (A : Matrix (Fin 3) (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j)

private theorem pderiv_spinSubst (A : Matrix (Fin 3) (Fin 3) ℂ)
    (p : MvPolynomial (Fin 3) ℂ) (j : Fin 3) :
    MvPolynomial.pderiv j (spinSubst A p) =
      ∑ i, MvPolynomial.C (A i j) * spinSubst A (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [spinSubst]
  | add p q ihp ihq =>
      simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]
  | mul_X p i ih =>
      simp only [map_mul, spinSubst, MvPolynomial.aeval_X]
      rw [MvPolynomial.pderiv_mul]
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        map_add, map_mul, map_sum, MvPolynomial.pderiv_C, zero_mul, zero_add]
      unfold spinSubst at ih
      rw [ih]
      simp [Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib,
        Pi.single_apply, mul_add, mul_ite, mul_assoc, mul_comm, mul_left_comm]

private theorem polynomialLaplacian_spinSubst (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i k, ∑ j, A i j * A k j = if i = k then 1 else 0)
    (p : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (spinSubst A p) = spinSubst A (polynomialLaplacian p) := by
  classical
  simp only [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum]
  change (∑ j, MvPolynomial.pderiv j (MvPolynomial.pderiv j (spinSubst A p))) =
    ∑ j, spinSubst A (MvPolynomial.pderiv j (MvPolynomial.pderiv j p))
  simp only [pderiv_spinSubst, map_sum, MvPolynomial.pderiv_C_mul]
  simp only [pderiv_spinSubst, Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum]
  simp_rw [hA]
  simp

private theorem spinSubst_homogeneous (A : Matrix (Fin 3) (Fin 3) ℂ)
    (p : MvPolynomial (Fin 3) ℂ) (ℓ : ℕ) (hp : p.IsHomogeneous ℓ) :
    (spinSubst A p).IsHomogeneous ℓ := by
  unfold spinSubst
  simpa using hp.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j)
    (fun i => MvPolynomial.IsHomogeneous.sum _ _ 1 (fun j _ =>
      MvPolynomial.isHomogeneous_C_mul_X _ _))

private theorem spinSubst_harmonic (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i k, ∑ j, A i j * A k j = if i = k then 1 else 0)
    (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ) (hp : p ∈ harmonicPolynomials ℓ) :
    spinSubst A p ∈ harmonicPolynomials ℓ := by
  refine ⟨spinSubst_homogeneous A p ℓ hp.1, ?_⟩
  change polynomialLaplacian (spinSubst A p) = 0
  rw [polynomialLaplacian_spinSubst A hA]
  have hh : polynomialLaplacian p = 0 := hp.2
  rw [hh, map_zero]

noncomputable def spinMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![1,0,0], ![0,(Real.cos t : ℂ),-(Real.sin t : ℂ)],
    ![0,(Real.sin t : ℂ),(Real.cos t : ℂ)]]
private theorem spinMatrix_orthogonal (t : ℝ) (i k : Fin 3) :
    ∑ j, spinMatrix t i j * spinMatrix t k j = if i = k then 1 else 0 := by
  have h : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  simp only [Complex.ofReal_cos, Complex.ofReal_sin] at h
  fin_cases i <;> fin_cases k <;> simp [spinMatrix, Fin.sum_univ_three] <;>
    (first | (solve | ring) | (linear_combination h))
private theorem spinSubst_eval (t : ℝ) (p : MvPolynomial (Fin 3) ℂ) (x : Ambient) :
    eval (fun j => (x j : ℂ)) (spinSubst (spinMatrix t) p) =
      eval (fun j => ((rotationFlow 0 t x) j : ℂ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [spinSubst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, spinSubst, aeval_X, map_sum, eval_C, eval_X]
    congr 1
    fin_cases i <;> simp [spinMatrix, Fin.sum_univ_three, rotationFlowMap,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] <;> ring
instance sphere_compact : CompactSpace Sphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Ambient) 1)
noncomputable def polyCM : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] C(Sphere, ℂ) where
  toFun p := ⟨polynomialSphere p, (MvPolynomial.continuous_eval p).comp (by fun_prop)⟩
  map_add' p q := by ext x; change polynomialSphere (p + q) x = polynomialSphere p x + polynomialSphere q x; simp [polynomialSphere]
  map_smul' c p := by ext x; change polynomialSphere (c • p) x = c • polynomialSphere p x; simp [polynomialSphere]
noncomputable def spinCM (p : MvPolynomial (Fin 3) ℂ) (t : ℝ) : C(Sphere, ℂ) :=
  ⟨fun x => polynomialSphere p (sphereOrthogonal (rotationFlow 0 t) x),
    (polyCM p).continuous.comp (sphereOrthogonal (rotationFlow 0 t)).continuous⟩
private theorem spinCM_continuous (p : MvPolynomial (Fin 3) ℂ) : Continuous (spinCM p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun tx : ℝ × Sphere => eval
    (fun j => ((rotationFlow 0 tx.1 (tx.2 : Ambient)) j : ℂ)) p)
  apply (MvPolynomial.continuous_eval p).comp
  apply continuous_pi
  intro j
  fin_cases j <;> simp [rotationFlowMap] <;> fun_prop
private theorem spinCM_integrable (p : MvPolynomial (Fin 3) ℂ) :
    Integrable (spinCM p) angleMeasure :=
  (spinCM_continuous p).integrableOn_Icc.smul_measure (by
    simp [ENNReal.inv_ne_top]; positivity)
private theorem average_harmonic (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) :
    ∃ q ∈ harmonicPolynomials ℓ, ∀ x : Sphere,
      polynomialSphere q x = ∫ t, polynomialSphere p
        (sphereOrthogonal (rotationFlow 0 t) x) ∂angleMeasure := by
  classical
  let H := (harmonicPolynomials ℓ).map polyCM
  haveI : Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) ℂ ℓ)
  haveI : FiniteDimensional ℂ (harmonicPolynomials ℓ) :=
    Submodule.finiteDimensional_of_le (show harmonicPolynomials ℓ ≤
      MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ from inf_le_left)
  haveI : FiniteDimensional ℂ H := inferInstance
  have hm (t : ℝ) : spinCM p t ∈ H := by
    refine ⟨spinSubst (spinMatrix t) p,
      spinSubst_harmonic _ (spinMatrix_orthogonal t) ℓ p hp, ?_⟩
    ext x
    exact spinSubst_eval t p x
  have hmass : angleMeasure Set.univ = 1 := by
    rw [angleMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
    simp only [sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  letI : IsProbabilityMeasure angleMeasure := ⟨hmass⟩
  have hmem : (∫ t, spinCM p t ∂angleMeasure) ∈ H :=
    (H.restrictScalars ℝ).convex.integral_mem H.closed_of_finiteDimensional
      (Filter.Eventually.of_forall hm) (spinCM_integrable p)
  obtain ⟨q, hq, he⟩ := hmem
  refine ⟨q, hq, fun x => ?_⟩
  have hex := congrArg (fun f : C(Sphere, ℂ) => f x) he
  exact hex.trans (ContinuousMap.integral_apply (spinCM_integrable p) x)

private lemma latitude_surjective_aux (y : Sphere) :
    ∃ θ : ℝ, latitudePoint (.refl ℝ Ambient)
      ((1 - (y : Ambient) 0) / 2) θ = y := by
  let u := (1 - (y : Ambient) 0) / 2
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hlo, hhi⟩ := RawSphereProjection.coordinate_bound y 0
    constructor <;> dsimp [u] <;> linarith
  let z : ℂ := ⟨(y : Ambient) 1, (y : Ambient) 2⟩
  have hn : ‖z‖ = Real.sqrt (4*u*(1-u)) := by
    have hy := mem_sphere_zero_iff_norm.mp y.property
    have hs : (y : Ambient) 0 ^ 2 + ((y : Ambient) 1 ^ 2 + (y : Ambient) 2 ^ 2) = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) hy
      rw [EuclideanSpace.real_norm_sq_eq] at h
      simpa [Fin.sum_univ_succ] using h
    rw [Complex.norm_def]
    congr 1
    simp only [Complex.normSq, z]
    dsimp [u]
    ring_nf at hs ⊢
    nlinarith
  refine ⟨z.arg, ?_⟩
  apply Subtype.ext
  rw [latitudePoint_val _ _ _ hu]
  ext i
  fin_cases i
  · simp [latitudeAmbient, u]
    ring
  · simpa [latitudeAmbient, ← hn, z] using Complex.norm_mul_cos_arg z
  · simpa [latitudeAmbient, ← hn, z] using Complex.norm_mul_sin_arg z

private lemma angle_shift_aux (f : ℝ → ℂ) (hf : Function.Periodic f (2 * Real.pi))
    (θ : ℝ) :
    (∫ t, f (θ + t) ∂angleMeasure) = ∫ t, f t ∂angleMeasure := by
  rw [angleMeasure, integral_smul_measure, integral_smul_measure]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_of_le (by positivity)]
  simp_rw [add_comm θ]
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm θ] using hf.intervalIntegral_add_eq θ 0

private theorem latitude_flow (u θ t : ℝ) :
    sphereOrthogonal (rotationFlow 0 t) (latitudePoint (.refl ℝ Ambient) u θ) =
      latitudePoint (.refl ℝ Ambient) u (θ + t) := by
  apply Subtype.ext
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · simp only [sphereOrthogonal_coe, latitudePoint_val _ _ _ hu,
      latitudeAmbient, rotationFlow_apply, rotationFlowMap]
    ext i
    fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring
  · simp only [sphereOrthogonal_coe, latitudePoint, dif_neg hu]
    ext i
    fin_cases i <;> simp [rotationFlowMap, north, PiLp.single_apply]
private theorem latitude_periodic_aux (u : ℝ) :
    Function.Periodic (latitudePoint (.refl ℝ Ambient) u) (2 * Real.pi) := by
  intro θ
  apply Subtype.ext
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · simp [latitudePoint_val _ _ _ hu, latitudeAmbient, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  · simp [latitudePoint, hu]

theorem latitude_average_legendre_ode (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) (Q : Polynomial ℂ)
    (hQ : ∀ (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      (∫ θ : ℝ, polynomialSphere p
        (latitudePoint (.refl ℝ Ambient) u θ) ∂angleMeasure) = Q.eval (u : ℂ)) :
    Polynomial.X * (1 - Polynomial.X) * Q.derivative.derivative +
      (1 - 2 * Polynomial.X) * Q.derivative +
      Polynomial.C ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * Q = 0 := by
  obtain ⟨q, hq, havg⟩ := average_harmonic ℓ p hp
  apply zonal_harmonic_legendre_ode ℓ q hq Q
  intro x
  obtain ⟨θ, hθ⟩ := latitude_surjective_aux x
  let u : ℝ := (1 - (x : Ambient) 0) / 2
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hlo, hhi⟩ := RawSphereProjection.coordinate_bound x 0
    constructor <;> dsimp [u] <;> linarith
  rw [havg x]
  have hflow (t : ℝ) : sphereOrthogonal (rotationFlow 0 t) x =
      latitudePoint (.refl ℝ Ambient) u (θ + t) := by
    rw [← hθ, latitude_flow]
  simp_rw [hflow]
  have hshift := angle_shift_aux _
    ((latitude_periodic_aux u).comp (polynomialSphere p)) θ
  simp only [Function.comp_apply] at hshift
  rw [hshift, hQ u hu]
  congr 1
  simp [u, Complex.ofReal_div, Complex.ofReal_sub]

end DedekindZetaZeroFree.ComplexFractionalInverse.FunkHecke.CircleAverage

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.SphericalHarmonics.FunkHecke.CircleAverage
section







namespace DedekindZetaZeroFree.ComplexFractionalInverse.FunkHecke
open MeasureTheory KPCplxIntertwinerEigenvalues
open scoped RealInnerProductSpace

instance angleMeasure_isProbabilityMeasure : IsProbabilityMeasure angleMeasure := by
  constructor
  change angleMeasure Set.univ = 1
  rw [angleMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
  simp only [sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr
    (mul_pos (by norm_num) Real.pi_pos))) ENNReal.ofReal_ne_top

@[simp] theorem shiftedLegendre_eval_zero (ℓ : ℕ) :
    (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) 0 = 1 := by
  simp [Polynomial.shiftedLegendre, Polynomial.eval₂_finsetSum, Finset.sum_range_succ']

@[simp] theorem latitudePoint_zero_val (g : Ambient ≃ₗᵢ[ℝ] Ambient) (θ : ℝ) :
    (latitudePoint g 0 θ : Ambient) = g north := by
  rw [latitudePoint_val _ _ _ (by constructor <;> norm_num)]
  apply congrArg g
  rw [WithLp.ext_iff]
  funext i
  fin_cases i <;> simp [latitudeAmbient, north, PiLp.single_apply]

@[simp] theorem latitudePoint_one_val (g : Ambient ≃ₗᵢ[ℝ] Ambient) (θ : ℝ) :
    (latitudePoint g 1 θ : Ambient) = -g north := by
  rw [latitudePoint_val _ _ _ (by constructor <;> norm_num), latitudeAmbient, ← map_neg]
  apply congrArg g
  rw [WithLp.ext_iff]
  funext i
  fin_cases i <;> norm_num [north, PiLp.single_apply]

@[simp] theorem shiftedLegendre_eval_one (ℓ : ℕ) :
    (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) 1 = (-1 : ℝ) ^ ℓ := by
  have h := Polynomial.shiftedLegendre_eval_symm ℓ (1 : ℝ)
  simpa [Polynomial.aeval_def, Polynomial.coeff_shiftedLegendre] using h

theorem harmonic_latitude_average_north (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (g : Ambient ≃ₗᵢ[ℝ] Ambient) :
    (∫ θ : ℝ, polynomialSphere p (latitudePoint g 0 θ) ∂angleMeasure) =
      ((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) 0 : ℝ) *
        polynomialSphere p ⟨g north,
          mem_sphere_zero_iff_norm.mpr (by rw [g.norm_map, north_norm])⟩ := by
  simp [polynomialSphere, integral_const, Polynomial.coeff_shiftedLegendre]

noncomputable def linearSubstitution (A : Matrix (Fin 3) (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j)

theorem pderiv_linearSubstitution (A : Matrix (Fin 3) (Fin 3) ℂ)
    (p : MvPolynomial (Fin 3) ℂ) (j : Fin 3) :
    MvPolynomial.pderiv j (linearSubstitution A p) =
      ∑ i, MvPolynomial.C (A i j) * linearSubstitution A (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [linearSubstitution]
  | add p q ihp ihq =>
      simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]
  | mul_X p i ih =>
      simp only [map_mul, linearSubstitution, MvPolynomial.aeval_X]
      rw [MvPolynomial.pderiv_mul]
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        map_add, map_mul, map_sum, MvPolynomial.pderiv_C, zero_mul, zero_add]
      unfold linearSubstitution at ih
      rw [ih]
      simp [Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib,
        Pi.single_apply, mul_add, mul_ite, mul_assoc, mul_comm, mul_left_comm]

theorem polynomialLaplacian_linearSubstitution (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i k, ∑ j, A i j * A k j = if i = k then 1 else 0)
    (p : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (linearSubstitution A p) = linearSubstitution A (polynomialLaplacian p) := by
  classical
  simp only [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum]
  change (∑ j, MvPolynomial.pderiv j (MvPolynomial.pderiv j (linearSubstitution A p))) =
    ∑ j, linearSubstitution A (MvPolynomial.pderiv j (MvPolynomial.pderiv j p))
  simp only [pderiv_linearSubstitution, map_sum, MvPolynomial.pderiv_C_mul]
  simp only [pderiv_linearSubstitution, Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum]
  simp_rw [hA]
  simp

theorem linearSubstitution_homogeneous (A : Matrix (Fin 3) (Fin 3) ℂ)
    (p : MvPolynomial (Fin 3) ℂ) (ℓ : ℕ) (hp : p.IsHomogeneous ℓ) :
    (linearSubstitution A p).IsHomogeneous ℓ := by
  unfold linearSubstitution
  simpa using hp.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j)
    (fun i => MvPolynomial.IsHomogeneous.sum _ _ 1 (fun j _ =>
      MvPolynomial.isHomogeneous_C_mul_X _ _))

theorem linearSubstitution_harmonic (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i k, ∑ j, A i j * A k j = if i = k then 1 else 0)
    (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ) (hp : p ∈ harmonicPolynomials ℓ) :
    linearSubstitution A p ∈ harmonicPolynomials ℓ := by
  refine ⟨linearSubstitution_homogeneous A p ℓ hp.1, ?_⟩
  change polynomialLaplacian (linearSubstitution A p) = 0
  rw [polynomialLaplacian_linearSubstitution A hA]
  have hh : polynomialLaplacian p = 0 := hp.2
  rw [hh, map_zero]

noncomputable def orthogonalSubstitutionMatrix (g : Ambient ≃ₗᵢ[ℝ] Ambient) :
    Matrix (Fin 3) (Fin 3) ℂ := fun i j => (g.symm (EuclideanSpace.single i 1)) j

theorem orthogonalSubstitutionMatrix_orthogonal (g : Ambient ≃ₗᵢ[ℝ] Ambient) (i k : Fin 3) :
    ∑ j, orthogonalSubstitutionMatrix g i j * orthogonalSubstitutionMatrix g k j =
      if i = k then 1 else 0 := by
  simp only [orthogonalSubstitutionMatrix, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hh := g.symm.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
  rw [PiLp.inner_apply] at hh
  simp only [RCLike.inner_apply, conj_trivial] at hh
  rw [show (∑ j, (g.symm (EuclideanSpace.single i 1)) j * (g.symm (EuclideanSpace.single k 1)) j) =
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single k 1) by
      simpa [mul_comm] using hh]
  by_cases h : i = k
  · subst k
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  · simp [EuclideanSpace.inner_single_left, PiLp.single_apply, h, Ne.symm h]

theorem orthogonalSubstitutionMatrix_eval (g : Ambient ≃ₗᵢ[ℝ] Ambient) (v : Ambient) (i : Fin 3) :
    ∑ j, orthogonalSubstitutionMatrix g i j * (v j : ℂ) = ((g v) i : ℂ) := by
  simp only [orthogonalSubstitutionMatrix, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  have hh := g.symm.inner_map_map (EuclideanSpace.single i 1) (g v)
  simp only [g.symm_apply_apply, EuclideanSpace.inner_single_left, mul_one] at hh
  rw [PiLp.inner_apply] at hh
  simp only [RCLike.inner_apply, conj_trivial] at hh
  simpa [mul_comm] using hh

theorem orthogonalSubstitution_eval (g : Ambient ≃ₗᵢ[ℝ] Ambient)
    (p : MvPolynomial (Fin 3) ℂ) (v : Ambient) :
    MvPolynomial.eval (fun j => (v j : ℂ)) (linearSubstitution (orthogonalSubstitutionMatrix g) p) =
      MvPolynomial.eval (fun i => ((g v) i : ℂ)) p := by
  unfold linearSubstitution
  change MvPolynomial.aeval (fun j => (v j : ℂ))
    (MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (orthogonalSubstitutionMatrix g i j) * MvPolynomial.X j) p) =
    MvPolynomial.aeval (fun i => ((g v) i : ℂ)) p
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self]
  exact orthogonalSubstitutionMatrix_eval g v i

theorem orthogonalSubstitution_latitude (g : Ambient ≃ₗᵢ[ℝ] Ambient)
    (p : MvPolynomial (Fin 3) ℂ) (u θ : ℝ) :
    polynomialSphere (linearSubstitution (orthogonalSubstitutionMatrix g) p)
      (latitudePoint (.refl ℝ Ambient) u θ) = polynomialSphere p (latitudePoint g u θ) := by
  simp only [polynomialSphere, orthogonalSubstitution_eval]
  apply congrArg (fun v : Ambient => MvPolynomial.eval (fun i => (v i : ℂ)) p)
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · simp [latitudePoint_val _ _ _ hu, latitudeAmbient]
  · simp [latitudePoint, hu]

theorem harmonic_latitude_average_of_standardFrame (ℓ : ℕ)
    (hstandard : ∀ q : MvPolynomial (Fin 3) ℂ, q ∈ harmonicPolynomials ℓ →
      ∀ (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      (∫ θ : ℝ, polynomialSphere q (latitudePoint (.refl ℝ Ambient) u θ) ∂angleMeasure) =
        ((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u : ℝ) *
          polynomialSphere q ⟨north, mem_sphere_zero_iff_norm.mpr north_norm⟩)
    (p : MvPolynomial (Fin 3) ℂ) (hp : p ∈ harmonicPolynomials ℓ)
    (g : Ambient ≃ₗᵢ[ℝ] Ambient) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (∫ θ : ℝ, polynomialSphere p (latitudePoint g u θ) ∂angleMeasure) =
        ((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u : ℝ) *
          polynomialSphere p ⟨g north,
            mem_sphere_zero_iff_norm.mpr (by rw [g.norm_map, north_norm])⟩ := by
  have hh := hstandard (linearSubstitution (orthogonalSubstitutionMatrix g) p)
    (linearSubstitution_harmonic _ (orthogonalSubstitutionMatrix_orthogonal g) ℓ p hp) u hu
  simp_rw [orthogonalSubstitution_latitude] at hh
  simpa only [polynomialSphere, orthogonalSubstitution_eval] using hh

theorem harmonic_latitude_average (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) (g : Ambient ≃ₗᵢ[ℝ] Ambient)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (∫ θ : ℝ, polynomialSphere p (latitudePoint g u θ) ∂angleMeasure) =
      ((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u : ℝ) *
        polynomialSphere p ⟨g north,
          mem_sphere_zero_iff_norm.mpr (by rw [g.norm_map, north_norm])⟩ := by
  apply harmonic_latitude_average_of_standardFrame ℓ _ p hp g u hu
  intro q hq v hv
  obtain ⟨Q, hprofile, hnorth⟩ := CircleAverage.latitude_average_polynomial q
  have hode := CircleAverage.latitude_average_legendre_ode ℓ q hq Q hprofile
  have hunique := CircleAverage.polynomial_shiftedLegendre_ode_unique ℓ Q hode
  rw [hprofile v hv, hunique, Polynomial.eval_mul, Polynomial.eval_C, hnorth]
  rw [Polynomial.eval_map]
  have hcast := Polynomial.hom_eval₂ (Polynomial.shiftedLegendre ℓ)
    (Int.castRingHom ℝ) Complex.ofRealHom v
  have hcomp : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by
    ext n
    simp
  rw [hcomp] at hcast
  change (((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) v : ℝ) : ℂ) =
    (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℂ) (v : ℂ) at hcast
  rw [hcast, mul_comm]

end DedekindZetaZeroFree.ComplexFractionalInverse.FunkHecke

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.SphericalHarmonics.PolynomialFunkHecke
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse.HarmonicIdentity
open MeasureTheory KPCplxIntertwinerEigenvalues
open scoped RealInnerProductSpace

theorem polynomial_latitude_integrable (p : MvPolynomial (Fin 3) ℂ) (k : ℝ → ℝ)
    (hk : Integrable k (volume.restrict (Set.Icc (0 : ℝ) 1))) (x : Sphere) :
    Integrable (fun y : Sphere =>
      (k ((1 - inner ℝ (x : Ambient) (y : Ambient)) / 2) : ℂ) *
        polynomialSphere p y) sphereArea := by
  let φ : Sphere → ℝ := fun y => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  have hkm : Integrable k (Measure.map φ sphereArea) := by
    rw [sphereArea_uniform_projection x]
    exact hk
  have hi : Integrable (fun y => (k (φ y) : ℂ)) sphereArea :=
    ((integrable_map_measure hkm.aestronglyMeasurable hφ.aemeasurable).mp hkm).ofReal
  have hp : Continuous (polynomialSphere p) := by
    unfold polynomialSphere
    induction p using MvPolynomial.induction_on with
    | C c => simpa using (continuous_const : Continuous (fun _ : Sphere => c))
    | add p q hp hq =>
      convert hp.add hq using 1 <;> ext y <;> simp
    | mul_X p i hp =>
      convert hp.mul (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)) using 1
      ext y
      simp
  have h := (show IntegrableOn (fun y => (k (φ y) : ℂ)) Set.univ sphereArea by
    simpa using hi).mul_continuousOn hp.continuousOn isCompact_univ
  simpa [φ] using h

theorem polynomial_funkHecke_zero (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials 0) (k : ℝ → ℝ)
    (hk : Integrable k (volume.restrict (Set.Icc (0 : ℝ) 1))) (x : Sphere) :
    (∫ y : Sphere,
      (k ((1 - inner ℝ (x : Ambient) (y : Ambient)) / 2) : ℂ) *
        polynomialSphere p y ∂sphereArea) =
      ((∫ u : ℝ in Set.Icc 0 1,
        k u * (Polynomial.shiftedLegendre 0).eval₂ (Int.castRingHom ℝ) u : ℝ) : ℂ) *
        polynomialSphere p x := by
  have hp' : p = MvPolynomial.C (p.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hp.1)
  conv_lhs => rw [hp']
  conv_rhs => rw [hp']
  simp only [polynomialSphere, MvPolynomial.eval_C]
  have hleg (u : ℝ) : (Polynomial.shiftedLegendre 0).eval₂ (Int.castRingHom ℝ) u = 1 := by
    simp [Polynomial.shiftedLegendre]
  simp_rw [hleg, mul_one]
  rw [integral_mul_const, integral_complex_ofReal]
  congr 1
  congr 1
  let φ : Sphere → ℝ := fun y => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  have hkm : Integrable k (Measure.map φ sphereArea) := by
    rw [sphereArea_uniform_projection x]
    exact hk
  have h := integral_map hφ.aemeasurable hkm.aestronglyMeasurable
  rw [sphereArea_uniform_projection x] at h
  exact h.symm

theorem polynomial_funkHecke (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) (k : ℝ → ℝ)
    (hk : Integrable k (volume.restrict (Set.Icc (0 : ℝ) 1))) (x : Sphere) :
    Integrable (fun y : Sphere =>
      (k ((1 - inner ℝ (x : Ambient) (y : Ambient)) / 2) : ℂ) *
        polynomialSphere p y) sphereArea ∧
    (∫ y : Sphere,
      (k ((1 - inner ℝ (x : Ambient) (y : Ambient)) / 2) : ℂ) *
        polynomialSphere p y ∂sphereArea) =
      ((∫ u : ℝ in Set.Icc 0 1,
        k u * (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u : ℝ) : ℂ) *
          polynomialSphere p x := by
  refine ⟨polynomial_latitude_integrable p k hk x, ?_⟩
  by_cases hp0 : p = 0
  · simp [hp0, polynomialSphere]
  by_cases hℓ : ℓ = 0
  · subst ℓ
    exact polynomial_funkHecke_zero p hp k hk x
  obtain ⟨g, hg⟩ := FunkHecke.exists_north_rotation x
  let F : Sphere → ℂ := fun y =>
    (k ((1 - inner ℝ (x : Ambient) (y : Ambient)) / 2) : ℂ) * polynomialSphere p y
  have hF : Integrable F sphereArea := polynomial_latitude_integrable p k hk x
  have hμ := FunkHecke.latitude_disintegration g
  have hprod := hμ.integrable_comp_of_integrable hF
  have hmap := integral_map hμ.measurable.aemeasurable
    (show AEStronglyMeasurable F (Measure.map
      (fun z : ℝ × ℝ => FunkHecke.latitudePoint g z.1 z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod FunkHecke.angleMeasure)) by
        rw [hμ.map_eq]
        exact hF.aestronglyMeasurable)
  rw [hμ.map_eq] at hmap
  change (∫ y, F y ∂sphereArea) = _
  rw [hmap]
  have hprod' : Integrable (fun z : ℝ × ℝ => F (FunkHecke.latitudePoint g z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod FunkHecke.angleMeasure) := hprod
  rw [integral_prod _ hprod']
  have hx : (⟨g FunkHecke.north,
      mem_sphere_zero_iff_norm.mpr (by rw [g.norm_map, FunkHecke.north_norm])⟩ : Sphere) = x :=
    Subtype.ext hg
  calc
    _ = ∫ u : ℝ in Set.Icc 0 1,
        (k u : ℂ) *
          ((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u : ℝ) *
            polynomialSphere p x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      change (∫ θ : ℝ, F (FunkHecke.latitudePoint g u θ) ∂FunkHecke.angleMeasure) = _
      have hpoint (θ : ℝ) : F (FunkHecke.latitudePoint g u θ) =
          (k u : ℂ) * polynomialSphere p (FunkHecke.latitudePoint g u θ) := by
        dsimp [F]
        rw [FunkHecke.latitudePoint_projection x g hg u θ hu]
      simp_rw [hpoint]
      rw [integral_const_mul, FunkHecke.harmonic_latitude_average ℓ p hp g u hu, hx]
      ring
    _ = _ := by
      rw [integral_mul_const]
      congr 1
      simp_rw [← Complex.ofReal_mul]
      exact integral_complex_ofReal

end DedekindZetaZeroFree.ComplexFractionalInverse.HarmonicIdentity

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Sphere.FractionalIntegrals.HarmonicIdentity
section







namespace DedekindZetaZeroFree.ComplexFractionalInverse
open KPCplxIntertwinerEigenvalues
open scoped BigOperators

noncomputable def fractionalEigenvalue (α : ℝ) (ℓ : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 ℓ, (((j : ℝ) - α) / ((j : ℝ) + α))

theorem fractionalIntegral_harmonic (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) :
    (∀ α : ℝ, 0 < α → α < 1 →
      fractionalIntegral α (polynomialSphere p) =
        fun x => (fractionalEigenvalue α ℓ : ℂ) * polynomialSphere p x) ∧
    (positiveLaplacian (polynomialSphere p) =
      fun x => ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * polynomialSphere p x) := by
  constructor
  · intro α hα hα1
    funext x
    have h := (HarmonicIdentity.polynomial_funkHecke ℓ p hp
      (fun u => α * u ^ (α - 1))
      (HarmonicIdentity.powerWeight_integrable α hα) x).2
    change fractionalIntegral α (polynomialSphere p) x = _
    simpa only [fractionalIntegral, fractionalKernel,
      HarmonicIdentity.shiftedLegendre_beta ℓ α hα hα1,
      fractionalEigenvalue, Real.rpow_eq_pow] using h
  · have hp' : p ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ ∧
        polynomialLaplacian p = 0 := hp
    rw [HarmonicIdentity.homogeneous_positiveLaplacian ℓ p hp'.1]
    funext x
    simp [hp'.2, polynomialSphere]

theorem fractionalEigenvalue_product (ℓ : ℕ) :
    fractionalEigenvalue (1 / 3) ℓ * fractionalEigenvalue (2 / 3) ℓ =
      2 / (((3 : ℝ) * ℓ + 1) * (3 * ℓ + 2)) := by
  induction ℓ with
  | zero => norm_num [fractionalEigenvalue]
  | succ n ih =>
    simp only [fractionalEigenvalue] at ih ⊢
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rw [show (∏ j ∈ Finset.Icc 1 n, ((j : ℝ) - 1 / 3) / ((j : ℝ) + 1 / 3)) *
        ((((n + 1 : ℕ) : ℝ) - 1 / 3) / (((n + 1 : ℕ) : ℝ) + 1 / 3)) *
        ((∏ j ∈ Finset.Icc 1 n, ((j : ℝ) - 2 / 3) / ((j : ℝ) + 2 / 3)) *
          ((((n + 1 : ℕ) : ℝ) - 2 / 3) / (((n + 1 : ℕ) : ℝ) + 2 / 3))) =
        ((∏ j ∈ Finset.Icc 1 n, ((j : ℝ) - 1 / 3) / ((j : ℝ) + 1 / 3)) *
          (∏ j ∈ Finset.Icc 1 n, ((j : ℝ) - 2 / 3) / ((j : ℝ) + 2 / 3))) *
          (((((n + 1 : ℕ) : ℝ) - 1 / 3) / (((n + 1 : ℕ) : ℝ) + 1 / 3)) *
            ((((n + 1 : ℕ) : ℝ) - 2 / 3) / (((n + 1 : ℕ) : ℝ) + 2 / 3))) by ring]
    rw [ih]
    push_cast
    field_simp
    <;> ring

private lemma sphere_ne_zero (x : Sphere) : (x : Ambient) ≠ 0 := by
  have h : ‖(x : Ambient)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.property
  intro h0
  simp [h0] at h

private lemma smooth_diff (F : Sphere → ℂ) (hF : IsSphereSmooth F) (x : Sphere) :
    DifferentiableAt ℝ (radialExtension F) (x : Ambient) := by
  exact (hF.differentiableOn (by simp)).differentiableAt
    (isOpen_ne.mem_nhds (sphere_ne_zero x))

private lemma harmonic_rotationVector_smooth (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (rotationVector i) := by
  unfold rotationVector
  change ContDiff ℝ (⊤ : ℕ∞) (WithLp.toLp 2 ∘
    (fun x : Ambient => fun j : Fin 3 => if j = i + 1 then -x (i + 2) else if j = i + 2 then x (i + 1) else 0))
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro j
  split_ifs
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i + 2)).contDiff.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i + 1)).contDiff
  · exact contDiff_const

private lemma normalize_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Ambient => ‖x‖⁻¹ • x) {x | x ≠ 0} := by
  exact ((contDiff_id.contDiffOn.norm ℝ (by intro x hx; exact hx)).inv
    (by intro x hx; exact norm_ne_zero_iff.mpr hx)).smul contDiff_id.contDiffOn

private lemma rotation_smooth (i : Fin 3) (F : Sphere → ℂ) (hF : IsSphereSmooth F) :
    IsSphereSmooth (rotationDeriv i F) := by
  have hd := hF.fderiv_of_isOpen isOpen_ne (m := (⊤ : ℕ∞)) (by simp)
  have hg := hd.clm_apply (harmonic_rotationVector_smooth i).contDiffOn
  have hn : Set.MapsTo (fun x : Ambient => ‖x‖⁻¹ • x) {x | x ≠ 0} {x | x ≠ 0} := by
    intro x hx
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx
  apply (hg.comp normalize_smooth hn).congr
  intro x hx
  change x ≠ 0 at hx
  simp only [Function.comp_apply, radialExtension, dif_pos hx, rotationDeriv]

private lemma radial_sum {ι : Type*} (I : Finset ι) (F : ι → Sphere → ℂ) :
    radialExtension (fun x => ∑ i ∈ I, F i x) = ∑ i ∈ I, radialExtension (F i) := by
  classical
  funext x
  by_cases hx : x = 0
  · simp [radialExtension, hx]
  · simp [radialExtension, hx]

private lemma radial_mul (c : ℂ) (F : Sphere → ℂ) :
    radialExtension (fun x => c * F x) = c • radialExtension F := by
  funext x
  by_cases hx : x = 0 <;> simp [radialExtension, hx]

private lemma mul_smooth (c : ℂ) (F : Sphere → ℂ) (hF : IsSphereSmooth F) :
    IsSphereSmooth (fun x => c * F x) := by
  unfold IsSphereSmooth
  rw [radial_mul]
  exact contDiffOn_const.smul hF

private lemma rotation_sum {ι : Type*} (I : Finset ι) (F : ι → Sphere → ℂ)
    (hF : ∀ i ∈ I, IsSphereSmooth (F i)) (j : Fin 3) :
    rotationDeriv j (fun x => ∑ i ∈ I, F i x) = fun x => ∑ i ∈ I, rotationDeriv j (F i) x := by
  classical
  funext x
  simp only [rotationDeriv, radial_sum]
  rw [fderiv_sum (by intro i hi; exact smooth_diff _ (hF i hi) x)]
  simp

private lemma rotation_mul (c : ℂ) (F : Sphere → ℂ) (hF : IsSphereSmooth F) (j : Fin 3) :
    rotationDeriv j (fun x => c * F x) = fun x => c * rotationDeriv j F x := by
  funext x
  simp only [rotationDeriv, radial_mul]
  rw [fderiv_const_smul (smooth_diff _ hF x)]
  simp

private lemma lap_sum {ι : Type*} (I : Finset ι) (F : ι → Sphere → ℂ)
    (hF : ∀ i ∈ I, IsSphereSmooth (F i)) :
    positiveLaplacian (fun x => ∑ i ∈ I, F i x) = fun x => ∑ i ∈ I, positiveLaplacian (F i) x := by
  classical
  funext x
  simp only [positiveLaplacian, rotation_sum I F hF]
  have hh (j : Fin 3) := rotation_sum I (fun k => rotationDeriv j (F k))
    (by intro k hk; exact rotation_smooth _ _ (hF k hk)) j
  simp only [hh]
  rw [Finset.sum_comm]
  simp

private lemma lap_mul (c : ℂ) (F : Sphere → ℂ) (hF : IsSphereSmooth F) :
    positiveLaplacian (fun x => c * F x) = fun x => c * positiveLaplacian F x := by
  funext x
  simp only [positiveLaplacian, rotation_mul c F hF]
  simp only [rotation_mul c (rotationDeriv _ F) (rotation_smooth _ _ hF)]
  simp [Finset.mul_sum]

private lemma integral_sum {ι : Type*} (I : Finset ι) (F : ι → Sphere → ℂ)
    (hF : ∀ i ∈ I, IsSphereSmooth (F i)) (α : ℝ) (hα : 0 < α) :
    fractionalIntegral α (fun x => ∑ i ∈ I, F i x) = fun x => ∑ i ∈ I, fractionalIntegral α (F i) x := by
  classical
  funext x
  simp only [fractionalIntegral, Finset.mul_sum]
  exact MeasureTheory.integral_finsetSum I
    (by intro i hi; exact (fractionalIntegral_rotation α hα _ (hF i hi)).1 x)

private lemma integral_mul (c : ℂ) (F : Sphere → ℂ) (α : ℝ) :
    fractionalIntegral α (fun x => c * F x) = fun x => c * fractionalIntegral α F x := by
  funext x
  simp only [fractionalIntegral]
  simp_rw [show ∀ y : Sphere, (fractionalKernel α x y : ℂ) * (c * F y) =
    c • ((fractionalKernel α x y : ℂ) * F y) by intro y; simp [mul_left_comm]]
  rw [MeasureTheory.integral_smul]
  rfl

theorem fractional_polynomial_identity (p : MvPolynomial (Fin 3) ℂ) :
    let G := fractionalIntegral (2 / 3) (fractionalIntegral (1 / 3) (polynomialSphere p))
    (fun x => G x + (9 / 2 : ℂ) * positiveLaplacian G x) = polynomialSphere p := by
  classical
  obtain ⟨I, h, hh, he⟩ := finite_fischer_spanning p
  have hp : polynomialSphere p = fun x => ∑ ℓ ∈ I, polynomialSphere (h ℓ) x := funext he
  have hf (ℓ : ℕ) := polynomialSphere_smooth (h ℓ)
  have hi : fractionalIntegral (1 / 3) (polynomialSphere p) =
      fun x => ∑ ℓ ∈ I, (fractionalEigenvalue (1 / 3) ℓ : ℂ) * polynomialSphere (h ℓ) x := by
    rw [hp, integral_sum I _ (by intro ℓ hℓ; exact hf ℓ) _ (by norm_num)]
    funext x
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    rw [(fractionalIntegral_harmonic ℓ _ (hh ℓ hℓ)).1 _ (by norm_num) (by norm_num)]
  have hg : fractionalIntegral (2 / 3) (fractionalIntegral (1 / 3) (polynomialSphere p)) =
      fun x => ∑ ℓ ∈ I, ((fractionalEigenvalue (1 / 3) ℓ : ℂ) *
        (fractionalEigenvalue (2 / 3) ℓ : ℂ)) * polynomialSphere (h ℓ) x := by
    rw [hi, integral_sum I _ (by intro ℓ hℓ; exact mul_smooth _ _ (hf ℓ)) _ (by norm_num)]
    funext x
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    rw [integral_mul, (fractionalIntegral_harmonic ℓ _ (hh ℓ hℓ)).1 _ (by norm_num) (by norm_num)]
    exact (mul_assoc _ _ _).symm
  dsimp only
  rw [hg, lap_sum I _ (by intro ℓ hℓ; exact mul_smooth _ _ (hf ℓ))]
  funext x
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, hp]
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  rw [lap_mul _ _ (hf ℓ), (fractionalIntegral_harmonic ℓ _ (hh ℓ hℓ)).2]
  change _ * polynomialSphere (h ℓ) x + (9 / 2 : ℂ) *
    (_ * (((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * polynomialSphere (h ℓ) x)) = _
  have hs := congrArg (fun r : ℝ => (r : ℂ)) (fractionalEigenvalue_product ℓ)
  push_cast at hs
  rw [hs]
  have h1 : (3 : ℂ) * ℓ + 1 ≠ 0 := by
    exact_mod_cast (show (3 : ℝ) * ℓ + 1 ≠ 0 by positivity)
  have h2 : (3 : ℂ) * ℓ + 2 ≠ 0 := by
    exact_mod_cast (show (3 : ℝ) * ℓ + 2 ≠ 0 by positivity)
  field_simp
  <;> ring

end DedekindZetaZeroFree.ComplexFractionalInverse

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.SmoothHopfDescent
section






section

namespace DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open scoped Matrix Matrix.Norms.Elementwise

private lemma chart_formula (s : ℝ) (f : PrincipalSeries s) (g : ComplexGL2)
    (north : Bool) (h : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1) ≠ 0) :
    f g = (Real.rpow (‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)‖ ^ 2) (1 + 2*s) : ℂ) *
      (if north then openCoordinate f else infinityCoordinate f)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 1 else 0) /
       (g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)) := by
  let d : ℂˣ := Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)) h
  let a : ℂˣ := (if north then -Matrix.GeneralLinearGroup.det g else Matrix.GeneralLinearGroup.det g) / d
  have hg : g = upperTriangular a d
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 (if north then 0 else 1)) *
      (if north then weyl * upperUnipotent
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
       else lowerUnipotent
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 / (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    cases north <;> fin_cases i <;> fin_cases j <;>
      simp [upperTriangular_coe_matrix, weyl, upperUnipotent, lowerUnipotent,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        a, d, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    all_goals simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true] at h
    all_goals field_simp [h]
    all_goals ring
  conv_lhs => rw [hg, f.property.1]
  have hw : inductionWeight s a d =
      Real.rpow (‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)‖ ^ 2) (1 + 2*s) := by
    unfold inductionWeight complexAbs
    have he : ‖(a : ℂ) / (d : ℂ)‖ = ‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)‖ ^ 2 := by
      cases north <;> simp [a, d, norm_div, norm_neg, div_div, sq]
    rw [he]
    calc
      _ = Real.rpow (‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
          ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)‖ ^ 2)
          ((2 : ℕ) * (1/2+s)) :=
        (Real.rpow_natCast_mul (show 0 ≤ ‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
          ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)‖ ^ 2 by positivity) 2 (1/2+s)).symm
      _ = _ := by congr 1; norm_num; ring
  rw [hw]
  cases north <;> rfl

private lemma matrix_chart_smooth (s : ℝ) (f : PrincipalSeries s)
    (m : Matrix (Fin 2) (Fin 2) ℂ) (hm : m.det ≠ 0)
    (north : Bool) (hc : m 1 (if north then 0 else 1) ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (matrixFunction f) m := by
  let c : Fin 2 := if north then 0 else 1
  let d : Fin 2 := if north then 1 else 0
  have hdet : ContDiff ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ => g.det) := by
    simp only [Matrix.det_fin_two]
    fun_prop
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ => g 1 c) := by fun_prop
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ =>
      ‖g.det‖ / ‖g 1 c‖ ^ 2) m :=
    ((contDiffAt_norm ℝ hm).comp m hdet.contDiffAt).div
      (((contDiffAt_norm ℝ hc).comp m he.contDiffAt).pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
  have hp : ‖m.det‖ / ‖m 1 c‖ ^ 2 ≠ 0 :=
    div_ne_zero (norm_ne_zero_iff.mpr hm) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
  have hw : ContDiffAt ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ =>
      (Real.rpow (‖g.det‖ / ‖g 1 c‖ ^ 2) (1+2*s) : ℂ)) m :=
    by
      have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ =>
          Real.rpow (‖g.det‖ / ‖g 1 c‖ ^ 2) (1+2*s)) m :=
        by
          have hr0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.rpow t (1+2*s))
              (‖m.det‖ / ‖m 1 c‖ ^ 2) := Real.contDiffAt_rpow_const_of_ne hp
          have hcomp := hr0.comp m hn
          simpa only [Function.comp_def] using hcomp
      have hcomp := Complex.ofRealCLM.contDiff.contDiffAt.comp m hr
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hcomp
  have hratio : ContDiffAt ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ =>
      g 1 d / g 1 c) m := by
    simp only [div_eq_mul_inv]
    exact (show ContDiffAt ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ => g 1 d) m by
      fun_prop).mul (he.contDiffAt.inv hc)
  have hf : ContDiff ℝ (⊤ : ℕ∞)
      (if north then openCoordinate f else infinityCoordinate f) := by
    cases north
    · exact f.property.2.2
    · exact f.property.2.1
  apply (hw.mul (hf.contDiffAt.comp m hratio)).congr_of_eventuallyEq
  have hmd : ∀ᶠ g : Matrix (Fin 2) (Fin 2) ℂ in nhds m, g.det ≠ 0 :=
    hdet.continuous.continuousAt (isOpen_ne.mem_nhds hm)
  have hmc : ∀ᶠ g : Matrix (Fin 2) (Fin 2) ℂ in nhds m, g 1 c ≠ 0 :=
    he.continuous.continuousAt (isOpen_ne.mem_nhds hc)
  filter_upwards [hmd, hmc] with g hg hg'
  rw [matrixFunction, dif_pos hg]
  exact chart_formula s f (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg) north hg'

theorem principalSeries_matrix_smooth (s : ℝ) (f : PrincipalSeries s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (matrixFunction f)
      {g : Matrix (Fin 2) (Fin 2) ℂ | g.det ≠ 0} := by
  intro m hm
  by_cases h : m 1 0 = 0
  · have h' : m 1 1 ≠ 0 := by
      intro hz
      apply hm
      simp [Matrix.det_fin_two, h, hz]
    exact (matrix_chart_smooth s f m hm false h').contDiffWithinAt
  · exact (matrix_chart_smooth s f m hm true h).contDiffWithinAt

end DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts

end

section

namespace DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped Matrix Matrix.Norms.Elementwise

def rowMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star b, -star a; a, b]

def hopfChartSU2OfUnitBottomRow (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : ComplexSU2 :=
  ⟨rowMatrix a b, by
    have h' : ‖b‖ ^ 2 + ‖a‖ ^ 2 = 1 := by linarith
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rowMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_add, h, h', mul_comm]
    · simp [rowMatrix, Matrix.det_fin_two, Complex.star_def, Complex.mul_conj',
        mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_add, h, h']⟩

private lemma sphere_equation (x : Sphere) :
    (x : Ambient) 0 ^ 2 + (x : Ambient) 1 ^ 2 + (x : Ambient) 2 ^ 2 = 1 := by
  have hx : ‖(x : Ambient)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  have := congrArg (fun r : ℝ => r ^ 2) hx
  simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
    sq_abs, one_pow] using this

noncomputable def southA (x : Ambient) : ℂ :=
  ⟨x 0 / (2 * Real.sqrt ((1 - x 2) / 2)), x 1 / (2 * Real.sqrt ((1 - x 2) / 2))⟩
noncomputable def southB (x : Ambient) : ℂ := Real.sqrt ((1 - x 2) / 2)
noncomputable def northA (x : Ambient) : ℂ := Real.sqrt ((1 + x 2) / 2)
noncomputable def northB (x : Ambient) : ℂ :=
  ⟨x 0 / (2 * Real.sqrt ((1 + x 2) / 2)), -x 1 / (2 * Real.sqrt ((1 + x 2) / 2))⟩

private lemma south_lift (H : ComplexSU2 → Sphere) (hH : HasHopfCoordinates H)
    (x : Sphere) (hx : (x : Ambient) 2 < 1) :
    ∃ k : ComplexSU2, H k = x ∧ (k : Matrix (Fin 2) (Fin 2) ℂ) =
      rowMatrix (southA x) (southB x) := by
  let r : ℝ := Real.sqrt ((1 - (x : Ambient) 2) / 2)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = (1 - (x : Ambient) 2) / 2 := Real.sq_sqrt (by linarith)
  have hs := sphere_equation x
  have ha : ‖southA x‖ ^ 2 = (1 + (x : Ambient) 2) / 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, ← sq]
    change ((x : Ambient) 0 / (2*r)) ^ 2 + ((x : Ambient) 1 / (2*r)) ^ 2 = _
    field_simp [ne_of_gt hr]
    nlinarith [hr2]
  have hb : ‖southB x‖ ^ 2 = (1 - (x : Ambient) 2) / 2 := by
    change ‖(r : ℂ)‖ ^ 2 = _
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hr2
  refine ⟨hopfChartSU2OfUnitBottomRow (southA x) (southB x) (by rw [ha, hb]; ring), ?_, rfl⟩
  apply Subtype.ext
  rw [hH]
  apply PiLp.ext
  intro i
  fin_cases i
  · change 2 * ((southA x) * star (southB x)).re = (x : Ambient) 0
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, southA, southB, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    change 2 * ((x : Ambient) 0 / (2*r) * r) = _
    field_simp [ne_of_gt hr]
  · change 2 * ((southA x) * star (southB x)).im = (x : Ambient) 1
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, southA, southB, Complex.star_def, Complex.conj_ofReal, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    change 2 * ((x : Ambient) 1 / (2*r) * r) = _
    field_simp [ne_of_gt hr]
  · change ‖southA x‖ ^ 2 - ‖southB x‖ ^ 2 = (x : Ambient) 2
    rw [ha, hb]; ring

private lemma north_lift (H : ComplexSU2 → Sphere) (hH : HasHopfCoordinates H)
    (x : Sphere) (hx : -1 < (x : Ambient) 2) :
    ∃ k : ComplexSU2, H k = x ∧ (k : Matrix (Fin 2) (Fin 2) ℂ) =
      rowMatrix (northA x) (northB x) := by
  let r : ℝ := Real.sqrt ((1 + (x : Ambient) 2) / 2)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = (1 + (x : Ambient) 2) / 2 := Real.sq_sqrt (by linarith)
  have hs := sphere_equation x
  have ha : ‖northA x‖ ^ 2 = (1 + (x : Ambient) 2) / 2 := by
    change ‖(r : ℂ)‖ ^ 2 = _
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hr2
  have hb : ‖northB x‖ ^ 2 = (1 - (x : Ambient) 2) / 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, ← sq]
    change ((x : Ambient) 0 / (2*r)) ^ 2 + (-(x : Ambient) 1 / (2*r)) ^ 2 = _
    field_simp [ne_of_gt hr]
    nlinarith [hr2]
  refine ⟨hopfChartSU2OfUnitBottomRow (northA x) (northB x) (by rw [ha, hb]; ring), ?_, rfl⟩
  apply Subtype.ext
  rw [hH]
  apply PiLp.ext
  intro i
  fin_cases i
  · change 2 * ((northA x) * star (northB x)).re = (x : Ambient) 0
    simp only [northA, northB, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change 2 * (r * ((x : Ambient) 0 / (2*r))) = _
    field_simp [ne_of_gt hr]
  · change 2 * ((northA x) * star (northB x)).im = (x : Ambient) 1
    simp only [northA, northB, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, neg_div, neg_neg]
    change 2 * (r * ((x : Ambient) 1 / (2*r))) = _
    field_simp [ne_of_gt hr]
  · change ‖northA x‖ ^ 2 - ‖northB x‖ ^ 2 = (x : Ambient) 2
    rw [ha, hb]; ring

private lemma rowMatrix_smooth {a b : Ambient → ℂ} {x : Ambient}
    (ha : ContDiffAt ℝ (⊤ : ℕ∞) a x) (hb : ContDiffAt ℝ (⊤ : ℕ∞) b x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => rowMatrix (a y) (b y)) x := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact hc.contDiffAt.comp x hb
  · exact (hc.contDiffAt.comp x ha).neg
  · exact ha
  · exact hb

private lemma south_smooth (x : Ambient) (hx : x 2 < 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => rowMatrix (southA y) (southB y)) x := by
  have hp : 0 < (1 - x 2) / 2 := by linarith
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Ambient => Real.sqrt ((1 - y 2) / 2)) x := by
    have ht : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Ambient => (1 - y 2) / 2) x := by fun_prop
    exact ht.sqrt (ne_of_gt hp)
  have hn : Real.sqrt ((1 - x 2) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Ambient => y 0 / (2 * Real.sqrt ((1 - y 2) / 2))) x := by
    apply ContDiffAt.div
    · fun_prop
    · exact contDiffAt_const.mul hr
    · exact mul_ne_zero (by norm_num) hn
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Ambient => y 1 / (2 * Real.sqrt ((1 - y 2) / 2))) x := by
    apply ContDiffAt.div
    · fun_prop
    · exact contDiffAt_const.mul hr
    · exact mul_ne_zero (by norm_num) hn
  apply rowMatrix_smooth
  · convert (Complex.ofRealCLM.contDiff.contDiffAt.comp x h0).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x h1).mul (contDiffAt_const (c := Complex.I))) using 1
    funext y
    apply Complex.ext <;> simp only [Function.comp_apply, Complex.ofRealCLM_apply, southA, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x hr

private lemma north_smooth (x : Ambient) (hx : -1 < x 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => rowMatrix (northA y) (northB y)) x := by
  have hp : 0 < (1 + x 2) / 2 := by linarith
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Ambient => Real.sqrt ((1 + y 2) / 2)) x := by
    have ht : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Ambient => (1 + y 2) / 2) x := by fun_prop
    exact ht.sqrt (ne_of_gt hp)
  have hn : Real.sqrt ((1 + x 2) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Ambient => y 0 / (2 * Real.sqrt ((1 + y 2) / 2))) x := by
    apply ContDiffAt.div
    · fun_prop
    · exact contDiffAt_const.mul hr
    · exact mul_ne_zero (by norm_num) hn
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Ambient => -y 1 / (2 * Real.sqrt ((1 + y 2) / 2))) x := by
    apply ContDiffAt.div
    · fun_prop
    · exact contDiffAt_const.mul hr
    · exact mul_ne_zero (by norm_num) hn
  apply rowMatrix_smooth
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x hr
  · convert (Complex.ofRealCLM.contDiff.contDiffAt.comp x h0).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x h1).mul (contDiffAt_const (c := Complex.I))) using 1
    funext y
    apply Complex.ext <;> simp only [Function.comp_apply, Complex.ofRealCLM_apply, northB, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]

private lemma local_lifts (H : ComplexSU2 → Sphere) (hH : HasHopfCoordinates H)
    (p : Sphere) :
    ∃ (M : Ambient → Matrix (Fin 2) (Fin 2) ℂ) (V : Set Ambient),
      IsOpen V ∧ (p : Ambient) ∈ V ∧ ContDiffAt ℝ (⊤ : ℕ∞) M p ∧
      ∀ q : Sphere, (q : Ambient) ∈ V →
        ∃ k : ComplexSU2, H k = q ∧ (k : Matrix (Fin 2) (Fin 2) ℂ) = M q := by
  by_cases hp : (p : Ambient) 2 < 1
  · refine ⟨fun y => rowMatrix (southA y) (southB y), {y | y 2 < 1}, ?_, hp,
      south_smooth p hp, fun q hq => south_lift H hH q hq⟩
    exact isOpen_lt (by fun_prop) continuous_const
  · have hp' : -1 < (p : Ambient) 2 := by linarith
    refine ⟨fun y => rowMatrix (northA y) (northB y), {y | -1 < y 2}, ?_, hp',
      north_smooth p hp', fun q hq => north_lift H hH q hq⟩
    exact isOpen_lt continuous_const (by fun_prop)

private lemma matrixFunction_compact (f : ComplexGL2 → ℂ) (k : ComplexSU2) :
    matrixFunction f (k : Matrix (Fin 2) (Fin 2) ℂ) = f (complexSU2Embedding k) := by
  have hd : (k : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    rw [(Matrix.mem_specialUnitaryGroup_iff.mp k.property).2]
    exact one_ne_zero
  rw [matrixFunction, dif_pos hd]
  congr 1

theorem smooth_hopf_descent (H : ComplexSU2 → Sphere) (hH : HasHopfCoordinates H)
    (s : ℝ) (f : PrincipalSeries s)
    (hf : ∀ k l : ComplexSU2, H k = H l →
      compactRestriction s f k = compactRestriction s f l) :
    ∃ F : Sphere → ℂ, IsSphereSmooth F ∧
      ∀ k : ComplexSU2, compactRestriction s f k = F (H k) := by
  classical
  have hsurj : Function.Surjective H := by
    intro p
    obtain ⟨M, V, hV, hp, hM, hl⟩ := local_lifts H hH p
    obtain ⟨k, hk, _⟩ := hl p hp
    exact ⟨k, hk⟩
  let F : Sphere → ℂ := fun p => compactRestriction s f (Classical.choose (hsurj p))
  have hF : ∀ k : ComplexSU2, compactRestriction s f k = F (H k) := by
    intro k
    exact hf k _ (Classical.choose_spec (hsurj (H k))).symm
  refine ⟨F, ?_, hF⟩
  have hmat := principalSeries_matrix_smooth s f
  have hopen : IsOpen {g : Matrix (Fin 2) (Fin 2) ℂ | g.det ≠ 0} := by
    exact isOpen_ne.preimage (show Continuous (fun g : Matrix (Fin 2) (Fin 2) ℂ => g.det) by
      simp only [Matrix.det_fin_two]; fun_prop)
  intro x hx
  let N : Ambient → Ambient := fun y => ‖y‖⁻¹ • y
  have hN : ContDiffAt ℝ (⊤ : ℕ∞) N x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have hnorm : ∀ (y : Ambient), y ≠ 0 → ‖N y‖ = 1 := by
    intro y hy
    simp only [N, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  let p : Sphere := ⟨N x, by simpa only [Metric.mem_sphere, dist_zero_right] using hnorm x hx⟩
  obtain ⟨M, V, hV, hp, hM, hl⟩ := local_lifts H hH p
  obtain ⟨k, hk, hMk⟩ := hl p hp
  have hd : (M (N x)).det ≠ 0 := by
    change (M (p : Ambient)).det ≠ 0
    rw [← hMk, (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2]
    exact one_ne_zero
  have hmAt : ContDiffAt ℝ (⊤ : ℕ∞) (matrixFunction f) (M (N x)) :=
    hmat.contDiffAt (hopen.mem_nhds hd)
  have hMN : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => M (N y)) x := by
    exact hM.comp x hN
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => matrixFunction f (M (N y))) x :=
    by simpa only [Function.comp_def] using hmAt.comp x hMN
  apply (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
  have heV : ∀ᶠ y in nhds x, N y ∈ V := hN.continuousAt (hV.mem_nhds hp)
  have hne : ∀ᶠ y in nhds x, y ≠ 0 := isOpen_ne.mem_nhds hx
  filter_upwards [heV, hne] with y hyV hy
  let q : Sphere := ⟨N y, by simpa only [Metric.mem_sphere, dist_zero_right] using hnorm y hy⟩
  obtain ⟨l, hlq, hMl⟩ := hl q hyV
  change radialExtension F y = matrixFunction f (M (N y))
  rw [radialExtension, dif_pos hy]
  change F q = matrixFunction f (M (q : Ambient))
  rw [← hMl, matrixFunction_compact]
  exact (hlq ▸ hF l).symm

end DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.SphericalSectionCovariance
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open scoped Matrix Matrix.Norms.Elementwise
private lemma row_norm_upper (a d : ℂˣ) (b : ℂ) (g : ComplexGL2) :
    bottomRowNormSq (upperTriangular a d b * g) = ‖(d : ℂ)‖ ^ 2 * bottomRowNormSq g := by
  simp [bottomRowNormSq, Matrix.GeneralLinearGroup.coe_mul, upperTriangular_coe_matrix,
    Matrix.mul_apply, Fin.sum_univ_two, norm_mul, mul_pow]
  ring
private lemma det_norm_upper (a d : ℂˣ) (b : ℂ) (g : ComplexGL2) :
    ‖(Matrix.GeneralLinearGroup.det (upperTriangular a d b * g) : ℂ)‖ =
      ‖(a : ℂ)‖ * ‖(d : ℂ)‖ * ‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ := by
  rw [map_mul, Units.val_mul, norm_mul]
  congr 1
  change ‖(↑(upperTriangular a d b) : Matrix (Fin 2) (Fin 2) ℂ).det‖ = _
  simp [upperTriangular_coe_matrix, Matrix.det_fin_two, norm_mul]
theorem sphericalFunction_covariance (s : ℝ) : HasCovariance s (sphericalFunction s) := by
  intro a d b g
  have hd : ‖(d : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr d.ne_zero
  have hw : inductionWeight s a d = Real.rpow (‖(a : ℂ)‖ / ‖(d : ℂ)‖) (1 + 2*s) := by
    simp only [inductionWeight, complexAbs, norm_div]
    calc
      _ = Real.rpow (‖(a : ℂ)‖ / ‖(d : ℂ)‖) ((2 : ℕ) * (1/2+s)) :=
        (Real.rpow_natCast_mul (by positivity) 2 (1/2+s)).symm
      _ = _ := by congr 1; norm_num; ring
  unfold sphericalFunction
  rw [row_norm_upper, det_norm_upper, hw]
  have he : ‖(a : ℂ)‖ * ‖(d : ℂ)‖ * ‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
      (‖(d : ℂ)‖ ^ 2 * bottomRowNormSq g) =
      (‖(a : ℂ)‖ / ‖(d : ℂ)‖) *
      (‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ / bottomRowNormSq g) := by
    simp only [div_mul_eq_div_div, sq]
    field_simp
    <;> ring
  rw [he, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  exact Real.mul_rpow (by positivity) (by unfold bottomRowNormSq; positivity)
theorem sphericalFunction_charts (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (openCoordinate (sphericalFunction s)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (infinityCoordinate (sphericalFunction s)) := by
  have h0 (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => (Real.rpow (1 / (1 + ‖z‖ ^ 2)) (1+2*s) : ℂ)) := by
    apply Complex.ofRealCLM.contDiff.comp
    apply ContDiff.rpow_const_of_ne
    · exact contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) (fun z => ne_of_gt (h0 z))
    · exact fun z => ne_of_gt (one_div_pos.mpr (h0 z))
  have ho : openCoordinate (sphericalFunction s) = fun z : ℂ =>
      (Real.rpow (1 / (1 + ‖z‖ ^ 2)) (1+2*s) : ℂ) := by
    funext z
    simp [openCoordinate, sphericalFunction, bottomRowNormSq,
      Matrix.GeneralLinearGroup.val_det_apply, weyl, upperUnipotent,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hi : infinityCoordinate (sphericalFunction s) = fun z : ℂ =>
      (Real.rpow (1 / (1 + ‖z‖ ^ 2)) (1+2*s) : ℂ) := by
    funext z
    simp [infinityCoordinate, sphericalFunction, bottomRowNormSq,
      Matrix.GeneralLinearGroup.val_det_apply, lowerUnipotent, Matrix.det_fin_two, add_comm]
  exact ⟨ho ▸ hc, hi ▸ hc⟩
end DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ComplexCompactSphericalCharts
section










namespace DedekindZetaZeroFree.ComplexFractionalInverse
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped NNReal BigOperators Matrix Matrix.Norms.Elementwise

noncomputable def hopfVector (k : ComplexSU2) : Ambient :=
  WithLp.toLp 2 (fun i => (compactSphereCoordinate k i).re)

theorem hopfVector_norm (k : ComplexSU2) : ‖hopfVector k‖ = 1 := by
  let m : Matrix (Fin 2) (Fin 2) ℂ := k
  have hu : m * star m = 1 := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup k.property)
  have hr := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 1 1).re) hu
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.one_apply_eq] at hr
  simp only [Complex.star_def, Complex.mul_conj', Complex.add_re, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.one_re] at hr
  have hprod : (m 1 0 * star (m 1 1)).re ^ 2 +
      (m 1 0 * star (m 1 1)).im ^ 2 = ‖m 1 0‖ ^ 2 * ‖m 1 1‖ ^ 2 := by
    calc
      _ = Complex.normSq (m 1 0 * star (m 1 1)) := by
        simp only [Complex.normSq_apply, sq]
      _ = _ := by rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, norm_star]
  have hs : ‖hopfVector k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hopfVector, compactSphereCoordinate, Fin.sum_univ_three,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Complex.ofReal_re, Real.norm_eq_abs, sq_abs,
      ← Complex.ofReal_pow, Complex.sub_re]
    change (2 * (m 1 0 * star (m 1 1)).re) ^ 2 +
      (2 * (m 1 0 * star (m 1 1)).im) ^ 2 +
      (‖m 1 0‖ ^ 2 - ‖m 1 1‖ ^ 2) ^ 2 = 1
    nlinarith [hprod, sq_nonneg (‖m 1 0‖ ^ 2 + ‖m 1 1‖ ^ 2 - 1)]
  nlinarith [norm_nonneg (hopfVector k)]

noncomputable def hopf (k : ComplexSU2) : Sphere :=
  ⟨hopfVector k, by simpa only [Metric.mem_sphere, dist_zero_right] using hopfVector_norm k⟩

private theorem hopf_coordinates : CompactCharts.HasHopfCoordinates hopf := by
  intro k
  rfl

def rowSU2 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : ComplexSU2 :=
  ⟨!![star b, -star a; a, b], by
    have h' : ‖b‖ ^ 2 + ‖a‖ ^ 2 = 1 := by linarith
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_add, h, h', mul_comm]
    · simp [Matrix.det_fin_two, Complex.star_def, Complex.mul_conj',
        mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_add, h, h']⟩

theorem hopf_surjective : Function.Surjective hopf := by
  intro x
  have hs : (x : Ambient) 0 ^ 2 + (x : Ambient) 1 ^ 2 + (x : Ambient) 2 ^ 2 = 1 := by
    have hx : ‖(x : Ambient)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    have := congrArg (fun r : ℝ => r ^ 2) hx
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
      sq_abs, one_pow] using this
  have hz : (x : Ambient) 2 ≤ 1 := by
    nlinarith [sq_nonneg ((x : Ambient) 0), sq_nonneg ((x : Ambient) 1)]
  by_cases he : (x : Ambient) 2 = 1
  · have h0 : (x : Ambient) 0 = 0 := by nlinarith [sq_nonneg ((x : Ambient) 1)]
    have h1 : (x : Ambient) 1 = 0 := by nlinarith [sq_nonneg ((x : Ambient) 0)]
    refine ⟨rowSU2 1 0 (by simp), ?_⟩
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [hopf, hopfVector, compactSphereCoordinate, rowSU2, h0, h1, he]
  · let r : ℝ := Real.sqrt ((1 - (x : Ambient) 2) / 2)
    have hr : 0 < r := Real.sqrt_pos.2 (by have hz' : (x : Ambient) 2 < 1 := lt_of_le_of_ne hz he; linarith)
    have hr2 : r ^ 2 = (1 - (x : Ambient) 2) / 2 :=
      Real.sq_sqrt (by linarith)
    let a : ℂ := ⟨(x : Ambient) 0 / (2*r), (x : Ambient) 1 / (2*r)⟩
    let b : ℂ := r
    have ha : ‖a‖ ^ 2 = (1 + (x : Ambient) 2) / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [a]
      field_simp
      nlinarith [hr2]
    have hb : ‖b‖ ^ 2 = (1 - (x : Ambient) 2) / 2 := by
      simpa [b, Complex.norm_real, sq_abs] using hr2
    refine ⟨rowSU2 a b (by rw [ha, hb]; ring), ?_⟩
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [hopf, hopfVector, compactSphereCoordinate, rowSU2,
      ha, hb, a, b, Complex.mul_re, Complex.mul_im, ne_of_gt hr,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div, hr2]
    all_goals field_simp
    all_goals ring

theorem principalSeries_open_bruhat (s : ℝ) (f : PrincipalSeries s) (g : ComplexGL2)
    (ha : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0) :
    f g = (Real.rpow (‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ / ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2) (1 + 2*s) : ℂ) *
      openCoordinate f ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  let d : ℂˣ := Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) ha
  let a : ℂˣ := -(Matrix.GeneralLinearGroup.det g) / d
  have hg : g = upperTriangular a d ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
      (weyl * upperUnipotent ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [CompactCharts.upperTriangular_coe_matrix, weyl, upperUnipotent, Matrix.GeneralLinearGroup.coe_mul,
        Matrix.mul_apply, Fin.sum_univ_two, a, d, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.det_fin_two]
    all_goals field_simp
    all_goals ring
  conv_lhs => rw [hg, f.property.1]
  congr 1
  unfold inductionWeight complexAbs
  have he : ‖(a : ℂ) / (d : ℂ)‖ = ‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 := by
    simp [a, d, norm_div, norm_neg, div_div, sq]
  rw [he]
  apply congrArg Complex.ofReal
  calc
    _ = Real.rpow (‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ / ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2) ((2 : ℕ) * (1/2+s)) :=
      (Real.rpow_natCast_mul (show 0 ≤ ‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ / ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 by positivity) 2 (1/2+s)).symm
    _ = _ := by congr 1; norm_num; ring

theorem su2_bottomRow_norm_sq (k : ComplexSU2) :
    ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
    ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup k.property)
  have hr := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 1 1).re) hu
  simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow] using hr
theorem hopf_fiber_row_data (k l : ComplexSU2) (h : hopf k = hopf l) :
    ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 = ‖(l : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 ∧
    ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = ‖(l : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 ∧
    (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) =
      (l : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * star ((l : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
  have hv := congrArg Subtype.val h
  have h0 := congrArg (fun x : Ambient => x 0) hv
  have h1 := congrArg (fun x : Ambient => x 1) hv
  have h2 := congrArg (fun x : Ambient => x 2) hv
  simp only [hopf, hopfVector, compactSphereCoordinate, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Complex.ofReal_re, Complex.sub_re, ← Complex.ofReal_pow] at h0 h1 h2
  change (‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 - ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 : ℝ) =
    ‖(l : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 - ‖(l : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 at h2
  have hk := su2_bottomRow_norm_sq k
  have hl := su2_bottomRow_norm_sq l
  refine ⟨by linarith, by linarith, ?_⟩
  apply Complex.ext <;> linarith
private lemma ratio_of_product (a b : ℂ) (ha : a ≠ 0) :
    b / a = star (a * star b) / (‖a‖ ^ 2 : ℂ) := by
  have hn : (‖a‖ ^ 2 : ℂ) = a * star a := by
    simp [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hn, star_mul, star_star]
  field_simp [ha, star_ne_zero.mpr ha]
theorem principalSeries_infinity_bruhat (s : ℝ) (f : PrincipalSeries s) (g : ComplexGL2)
    (ha : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0) :
    f g = (Real.rpow (‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ / ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2) (1 + 2*s) : ℂ) *
      infinityCoordinate f ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 / (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
  let d : ℂˣ := Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ha
  let a : ℂˣ := Matrix.GeneralLinearGroup.det g / d
  have hg : g = upperTriangular a d ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
      (lowerUnipotent ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 / (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [CompactCharts.upperTriangular_coe_matrix, lowerUnipotent, Matrix.GeneralLinearGroup.coe_mul,
        Matrix.mul_apply, Fin.sum_univ_two, a, d, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.det_fin_two]
    all_goals field_simp
    all_goals ring
  conv_lhs => rw [hg, f.property.1]
  congr 1
  unfold inductionWeight complexAbs
  have he : ‖(a : ℂ) / (d : ℂ)‖ = ‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 := by
    simp [a, d, norm_div, norm_neg, div_div, sq]
  rw [he]
  apply congrArg Complex.ofReal
  calc
    _ = Real.rpow (‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ / ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2) ((2 : ℕ) * (1/2+s)) :=
      (Real.rpow_natCast_mul (show 0 ≤ ‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ / ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 by positivity) 2 (1/2+s)).symm
    _ = _ := by congr 1; norm_num; ring

theorem compactRestriction_hopf_fiber (s : ℝ) (f : PrincipalSeries s)
    (k l : ComplexSU2) (h : hopf k = hopf l) :
    compactRestriction s f k = compactRestriction s f l := by
  obtain ⟨h0, h1, hp⟩ := hopf_fiber_row_data k l h
  have hdetk : (Matrix.GeneralLinearGroup.det (complexSU2Embedding k) : ℂ) = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  have hdetl : (Matrix.GeneralLinearGroup.det (complexSU2Embedding l) : ℂ) = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp l.property).2
  change f (complexSU2Embedding k) = f (complexSU2Embedding l)
  by_cases ha : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · have hl : (l : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      have hn : ‖(l : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ = 0 := by
        rw [ha, norm_zero, zero_pow (by decide)] at h0
        nlinarith [norm_nonneg ((l : Matrix (Fin 2) (Fin 2) ℂ) 1 0)]
      exact norm_eq_zero.mp hn
    have hbk : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
      have := su2_bottomRow_norm_sq k
      intro hb
      simp [ha, hb] at this
    have hbl : (l : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
      have := su2_bottomRow_norm_sq l
      intro hb
      simp [hl, hb] at this
    rw [principalSeries_infinity_bruhat s f _ hbk, principalSeries_infinity_bruhat s f _ hbl]
    simp only [hdetk, hdetl]
    change (Real.rpow (‖(1:ℂ)‖ / ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2) (1+2*s):ℂ) *
      infinityCoordinate f ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 / (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) =
      (Real.rpow (‖(1:ℂ)‖ / ‖(l : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2) (1+2*s):ℂ) *
      infinityCoordinate f ((l : Matrix (Fin 2) (Fin 2) ℂ) 1 0 / (l : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
    simp only [ha, hl, zero_div]
    rw [h1]
  · have hl : (l : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
      intro hl
      rw [hl, norm_zero, zero_pow (by decide)] at h0
      have hn : ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ = 0 := by
        nlinarith [norm_nonneg ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0)]
      exact ha (norm_eq_zero.mp hn)
    rw [principalSeries_open_bruhat s f _ ha, principalSeries_open_bruhat s f _ hl]
    simp only [hdetk, hdetl]
    change (Real.rpow (‖(1:ℂ)‖ / ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2) (1+2*s):ℂ) *
      openCoordinate f ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
      (Real.rpow (‖(1:ℂ)‖ / ‖(l : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2) (1+2*s):ℂ) *
      openCoordinate f ((l : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (l : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
    rw [ratio_of_product _ _ ha, ratio_of_product _ _ hl, hp, h0]
    simp only [← Complex.ofReal_pow, h0]

 theorem hopf_open_ratio (k : ComplexSU2)
    (ha : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0) :
    (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      ((hopfVector k 0 : ℂ) - Complex.I * (hopfVector k 1 : ℂ)) / (1 + (hopfVector k 2 : ℂ)) := by
  let a := (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let b := (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hn : 1 + (hopfVector k 2 : ℂ) = 2 * (‖a‖ ^ 2 : ℂ) := by
    have hs := su2_bottomRow_norm_sq k
    change 1 + ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) = _
    have hs' : 1 + (‖a‖ ^ 2 - ‖b‖ ^ 2) = 2 * ‖a‖ ^ 2 := by
      change ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 at hs
      linarith
    exact_mod_cast hs'
  have hp : (hopfVector k 0 : ℂ) - Complex.I * (hopfVector k 1 : ℂ) =
      2 * star (a * star b) := by
    change ((2 * (a * star b).re : ℝ) : ℂ) - Complex.I * ((2 * (a * star b).im : ℝ) : ℂ) = _
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring
  rw [hn, hp]
  have hn' : (‖a‖ ^ 2 : ℂ) = a * star a := by
    simp [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hn', star_mul, star_star]
  change b / a = _
  field_simp [show a ≠ 0 from ha, star_ne_zero.mpr (show a ≠ 0 from ha)]

theorem hopf_infinity_ratio (k : ComplexSU2)
    (hb : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0) :
    (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 / (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      ((hopfVector k 0 : ℂ) + Complex.I * (hopfVector k 1 : ℂ)) / (1 - (hopfVector k 2 : ℂ)) := by
  let a := (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let b := (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hn : 1 - (hopfVector k 2 : ℂ) = 2 * (‖b‖ ^ 2 : ℂ) := by
    have hs := su2_bottomRow_norm_sq k
    change 1 - ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) = _
    have hs' : 1 - (‖a‖ ^ 2 - ‖b‖ ^ 2) = 2 * ‖b‖ ^ 2 := by
      change ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 at hs
      linarith
    exact_mod_cast hs'
  have hp : (hopfVector k 0 : ℂ) + Complex.I * (hopfVector k 1 : ℂ) =
      2 * (a * star b) := by
    change ((2 * (a * star b).re : ℝ) : ℂ) + Complex.I * ((2 * (a * star b).im : ℝ) : ℂ) = _
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring
  rw [hn, hp]
  have hn' : (‖b‖ ^ 2 : ℂ) = b * star b := by
    simp [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hn']
  change a / b = _
  field_simp [show b ≠ 0 from hb, star_ne_zero.mpr (show b ≠ 0 from hb)]

theorem hopf_bottomRow_coordinates (k : ComplexSU2) :
    ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 = (1 + hopfVector k 2) / 2 ∧
    ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = (1 - hopfVector k 2) / 2 := by
  have hs := su2_bottomRow_norm_sq k
  change ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 =
    (1 + (‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 - ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2)) / 2 ∧
    ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 =
    (1 - (‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 - ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2)) / 2
  constructor <;> linarith
 theorem compactRestriction_open_hopf (s : ℝ) (f : PrincipalSeries s) (k : ComplexSU2)
    (ha : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0) :
    compactRestriction s f k =
      (Real.rpow (2 / (1 + hopfVector k 2)) (1+2*s) : ℂ) *
      openCoordinate f (((hopfVector k 0 : ℂ) - Complex.I * (hopfVector k 1 : ℂ)) / (1 + (hopfVector k 2 : ℂ))) := by
  have hd : (Matrix.GeneralLinearGroup.det (complexSU2Embedding k) : ℂ) = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  change f (complexSU2Embedding k) = _
  rw [principalSeries_open_bruhat s f _ ha, hd]
  change (Real.rpow (‖(1:ℂ)‖ / ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2) (1+2*s):ℂ) *
      openCoordinate f ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = _
  rw [hopf_open_ratio k ha, (hopf_bottomRow_coordinates k).1, norm_one]
  congr 3
  simp [div_div]
 theorem compactRestriction_infinity_hopf (s : ℝ) (f : PrincipalSeries s) (k : ComplexSU2)
    (hb : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0) :
    compactRestriction s f k =
      (Real.rpow (2 / (1 - hopfVector k 2)) (1+2*s) : ℂ) *
      infinityCoordinate f (((hopfVector k 0 : ℂ) + Complex.I * (hopfVector k 1 : ℂ)) / (1 - (hopfVector k 2 : ℂ))) := by
  have hd : (Matrix.GeneralLinearGroup.det (complexSU2Embedding k) : ℂ) = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  change f (complexSU2Embedding k) = _
  rw [principalSeries_infinity_bruhat s f _ hb, hd]
  change (Real.rpow (‖(1:ℂ)‖ / ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2) (1+2*s):ℂ) *
      infinityCoordinate f ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 / (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = _
  rw [hopf_infinity_ratio k hb, (hopf_bottomRow_coordinates k).2, norm_one]
  congr 3
  simp [div_div]

theorem existsUnique_sphereProfile (s : ℝ) (f : PrincipalSeries s) :
    ∃! F : Sphere → ℂ, IsSphereSmooth F ∧
      ∀ k : ComplexSU2, compactRestriction s f k = F (hopf k) := by
  obtain ⟨F, hF, hf⟩ := CompactCharts.smooth_hopf_descent hopf hopf_coordinates s f
    (compactRestriction_hopf_fiber s f)
  refine ⟨F, ⟨hF, hf⟩, ?_⟩
  intro G hG
  funext x
  obtain ⟨k, rfl⟩ := hopf_surjective x
  exact (hG.2 k).symm.trans (hf k)

noncomputable def sphereProfile (s : ℝ) (f : PrincipalSeries s) : Sphere → ℂ :=
  Classical.choose (existsUnique_sphereProfile s f).exists

theorem sphereProfile_spec (s : ℝ) (f : PrincipalSeries s) :
    IsSphereSmooth (sphereProfile s f) ∧
      ∀ k : ComplexSU2, compactRestriction s f k = sphereProfile s f (hopf k) :=
  Classical.choose_spec (existsUnique_sphereProfile s f).exists

noncomputable def bottomHopf (m : Matrix (Fin 2) (Fin 2) ℂ) : Ambient :=
  WithLp.toLp 2 ![2 * (m 1 0 * star (m 1 1)).re,
    2 * (m 1 0 * star (m 1 1)).im, Complex.normSq (m 1 0) - Complex.normSq (m 1 1)]
private lemma bottomHopf_norm (m : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖bottomHopf m‖ = Complex.normSq (m 1 0) + Complex.normSq (m 1 1) := by
  have hprod : (m 1 0 * star (m 1 1)).re ^ 2 +
      (m 1 0 * star (m 1 1)).im ^ 2 = Complex.normSq (m 1 0) * Complex.normSq (m 1 1) := by
    calc
      _ = Complex.normSq (m 1 0 * star (m 1 1)) := by simp only [Complex.normSq_apply, sq]
      _ = _ := by rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, norm_star, Complex.normSq_eq_norm_sq]
  have hs : ‖bottomHopf m‖ ^ 2 = (Complex.normSq (m 1 0) + Complex.normSq (m 1 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [bottomHopf, Fin.sum_univ_three, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs, sq_abs]
    change (2 * (m 1 0 * star (m 1 1)).re) ^ 2 +
      (2 * (m 1 0 * star (m 1 1)).im) ^ 2 +
      (Complex.normSq (m 1 0) - Complex.normSq (m 1 1)) ^ 2 = _
    nlinarith
  nlinarith [norm_nonneg (bottomHopf m), Complex.normSq_nonneg (m 1 0),
    Complex.normSq_nonneg (m 1 1)]
private lemma bottomHopf_ne_zero (g : ComplexGL2) :
    bottomHopf (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
  intro he
  have h := bottomHopf_norm (g : Matrix (Fin 2) (Fin 2) ℂ)
  rw [he, norm_zero] at h
  have h0 : Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 0 := by
    nlinarith [Complex.normSq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0),
      Complex.normSq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)]
  have h1 : Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = 0 := by
    nlinarith [Complex.normSq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0),
      Complex.normSq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)]
  have hd := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [Complex.normSq_eq_zero] at h0 h1
  apply hd
  simp [Matrix.det_fin_two, h0, h1]
private lemma bottomHopf_smooth : ContDiff ℝ (⊤ : ℕ∞) bottomHopf := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  have hre : ContDiff ℝ (⊤ : ℕ∞) Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ (⊤ : ℕ∞) Complex.im := Complex.imCLM.contDiff
  have hconj : ContDiff ℝ (⊤ : ℕ∞) (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => 2 * (m 1 0 * star (m 1 1)).re)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => 2 * (m 1 0 * star (m 1 1)).im)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => Complex.normSq (m 1 0) - Complex.normSq (m 1 1))
    simp only [Complex.normSq_apply]
    fun_prop
lemma radialExtension_pos_smul (F : Sphere → ℂ) (x : Ambient) (t : ℝ) (ht : 0 < t) :
    radialExtension F (t • x) = radialExtension F x := by
  by_cases hx : x = 0
  · simp [hx, radialExtension]
  · have htx : t • x ≠ 0 := smul_ne_zero (ne_of_gt ht) hx
    simp only [radialExtension, dif_pos hx, dif_pos htx]
    congr 1
    apply Subtype.ext
    change ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_inv, smul_smul]
    rw [mul_assoc, mul_comm (‖x‖⁻¹), ← mul_assoc, inv_mul_cancel₀ (ne_of_gt ht), one_mul]
lemma bottomHopf_upper (a d : ℂˣ) (b : ℂ) (g : ComplexGL2) :
    bottomHopf (↑(upperTriangular a d b * g)) =
      (‖(d : ℂ)‖ ^ 2) • bottomHopf (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [bottomHopf, CompactCharts.upperTriangular_coe_matrix, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.mul_apply,
      Fin.sum_univ_two, PiLp.smul_apply, Complex.normSq_mul, Complex.normSq_eq_norm_sq,
      star_mul, Complex.star_def, mul_assoc, mul_left_comm, mul_comm,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im]
  all_goals simp only [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at *
  all_goals ring
lemma spherePullback_chart_smooth (F : Sphere → ℂ) (hF : IsSphereSmooth F)
    (q : ℂ → ComplexGL2)
    (hq : ContDiff ℝ (⊤ : ℕ∞) (fun z => (q z : Matrix (Fin 2) (Fin 2) ℂ))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => radialExtension F (bottomHopf ↑(q z))) := by
  rw [← contDiffOn_univ]
  exact hF.comp (bottomHopf_smooth.comp hq).contDiffOn
    (fun z _ => bottomHopf_ne_zero (q z))

noncomputable def normalizedSection (s : ℝ) : PrincipalSeries s :=
  ⟨sphericalFunction s, CompactCharts.sphericalFunction_covariance s,
    (CompactCharts.sphericalFunction_charts s).1,
    (CompactCharts.sphericalFunction_charts s).2⟩

noncomputable def rawSphereSection (s : ℝ) (F : Sphere → ℂ) (hF : IsSphereSmooth F) :
    PrincipalSeries s :=
  ⟨fun g => normalizedSection s g * radialExtension F (bottomHopf ↑g), by
    change HasCovariance s _ ∧ ContDiff ℝ (⊤ : ℕ∞) _ ∧ ContDiff ℝ (⊤ : ℕ∞) _
    refine ⟨?_, ?_, ?_⟩
    · intro a d b g
      have hs : HasCovariance s (normalizedSection s) := (normalizedSection s).property.1
      dsimp only
      rw [hs, bottomHopf_upper, radialExtension_pos_smul F _ _ (by
        exact sq_pos_of_pos (norm_pos_iff.mpr d.ne_zero))]
      ring
    · have hs : ContDiff ℝ (⊤ : ℕ∞) (openCoordinate (normalizedSection s)) :=
        (normalizedSection s).property.2.1
      apply hs.mul
      apply spherePullback_chart_smooth F hF
      simp only [weyl, upperUnipotent, Matrix.GeneralLinearGroup.coe_mul]
      apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
    · have hs : ContDiff ℝ (⊤ : ℕ∞) (infinityCoordinate (normalizedSection s)) :=
        (normalizedSection s).property.2.2
      apply hs.mul
      apply spherePullback_chart_smooth F hF
      simp only [lowerUnipotent]
      apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop⟩
private lemma bottomHopf_su2 (k : ComplexSU2) : bottomHopf (k : Matrix (Fin 2) (Fin 2) ℂ) = hopfVector k := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [bottomHopf, hopfVector, compactSphereCoordinate,
    ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
private lemma normalizedSection_su2 (s : ℝ) (k : ComplexSU2) :
    normalizedSection s (complexSU2Embedding k) = 1 := by
  have hdet : (Matrix.GeneralLinearGroup.det (complexSU2Embedding k) : ℂ) = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  have hn : bottomRowNormSq (complexSU2Embedding k) = 1 := by
    rw [bottomRowNormSq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact (bottomHopf_norm (k : Matrix (Fin 2) (Fin 2) ℂ)).symm.trans
      (by rw [bottomHopf_su2, hopfVector_norm])
  change (Real.rpow _ _ : ℂ) = 1
  rw [hdet, hn]
  simp

private lemma rawSphereSection_compact (s : ℝ) (F : Sphere → ℂ) (hF : IsSphereSmooth F) (k : ComplexSU2) :
    compactRestriction s (rawSphereSection s F hF) k = F (hopf k) := by
  change normalizedSection s (complexSU2Embedding k) *
    radialExtension F (bottomHopf (k : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [normalizedSection_su2, one_mul, bottomHopf_su2]
  have hn : hopfVector k ≠ 0 := by intro he; have := hopfVector_norm k; simpa [he] using this
  simp only [radialExtension, dif_pos hn]
  congr 1
  apply Subtype.ext
  change ‖hopfVector k‖⁻¹ • hopfVector k = hopfVector k
  rw [hopfVector_norm, inv_one, one_smul]

theorem sphereProfile_surjective (s : ℝ) (F : Sphere → ℂ) (hF : IsSphereSmooth F) :
    ∃ f : PrincipalSeries s, sphereProfile s f = F := by
  refine ⟨rawSphereSection s F hF, ?_⟩
  funext x
  obtain ⟨k, rfl⟩ := hopf_surjective x
  rw [← (sphereProfile_spec s (rawSphereSection s F hF)).2 k, rawSphereSection_compact]

open CompactCharts.RotationToChartsSteps

private lemma inverse_profile_pointwise (s : ℝ) (f : PrincipalSeries s)
    (north : Bool) (y : Ambient) (hy : y ≠ 0)
    (hd : 0 < ‖y‖ + hemisphereSign north * y 2) :
    radialExtension (sphereProfile s f) y = inverseHopfWeight s north y *
      (if north then openCoordinate f else infinityCoordinate f) (inverseHopfCoordinate north y) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let p : Sphere := ⟨‖y‖⁻¹ • y, by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (ne_of_gt hn)]⟩
  obtain ⟨k, hk⟩ := hopf_surjective p
  have hcoord (i : Fin 3) : hopfVector k i = ‖y‖⁻¹ * y i := by
    have h := congrArg (fun q : Sphere => (q : Ambient) i) hk
    simpa only [hopf, p, PiLp.smul_apply, smul_eq_mul] using h
  have hr : radialExtension (sphereProfile s f) y = compactRestriction s f k := by
    rw [radialExtension, dif_pos hy]
    change sphereProfile s f p = compactRestriction s f k
    rw [← hk, (sphereProfile_spec s f).2]
  rw [hr]
  cases north
  · have hh : 0 < 1 - hopfVector k 2 := by
      rw [hcoord]; simp only [hemisphereSign, Bool.false_eq_true, if_false, neg_one_mul] at hd
      nlinarith [inv_mul_cancel₀ (ne_of_gt hn)]
    have hb : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
      intro hb
      have h := (hopf_bottomRow_coordinates k).2
      rw [hb, norm_zero, zero_pow (by decide)] at h
      linarith
    rw [compactRestriction_infinity_hopf s f k hb]
    simp only [Bool.false_eq_true, if_false, inverseHopfWeight, inverseHopfCoordinate,
      hemisphereSign, neg_one_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_mul,
      one_mul, sub_neg_eq_add]
    rw [hcoord 0, hcoord 1, hcoord 2]
    congr 1
    · congr 2
      simp only [← sub_eq_add_neg]
      field_simp
    · congr 1
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hn)]
      <;> ring
  · have hh : 0 < 1 + hopfVector k 2 := by
      rw [hcoord]; simp only [hemisphereSign, if_true, one_mul] at hd
      nlinarith [inv_mul_cancel₀ (ne_of_gt hn)]
    have ha : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
      intro ha
      have h := (hopf_bottomRow_coordinates k).1
      rw [ha, norm_zero, zero_pow (by decide)] at h
      linarith
    rw [compactRestriction_open_hopf s f k ha]
    simp only [if_true, inverseHopfWeight, inverseHopfCoordinate, hemisphereSign,
      one_mul, Complex.ofReal_one]
    rw [hcoord 0, hcoord 1, hcoord 2]
    congr 1
    · congr 2
      simp only [← sub_eq_add_neg]
      field_simp
    · congr 1
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hn)]
      <;> ring

theorem chart_rotation_comparison (s : ℝ) (n : ℕ) :
    ∃ (C D : ℝ≥0), C ≠ 0 ∧ D ≠ 0 ∧
      (∀ f : PrincipalSeries s,
        chartSeminorm s n f ≤ (C : ℝ) * rotationSup n (sphereProfile s f)) ∧
      (∀ f : PrincipalSeries s,
        rotationSup n (sphereProfile s f) ≤
          (D • (Finset.range (n + 1)).sup (chartSeminorm s)) f) := by
  obtain ⟨C, hC, hc⟩ := CompactCharts.chart_le_rotation_raw hopf hopf_coordinates s n
  obtain ⟨A, hA, ha⟩ := CompactCharts.inverse_hopf_jet_bound s n
  have hrad : ∀ (f : PrincipalSeries s), ∀ j ≤ n, ∀ p : Sphere,
      ‖iteratedFDeriv ℝ j (radialExtension (sphereProfile s f)) p‖ ≤
        A * (((Finset.range (n+1)).sup (chartSeminorm s)) f) := by
    intro f j hj p
    obtain ⟨north, hside, hp, hden, hz⟩ := CompactCharts.inverse_hopf_disc_cover p
    have he : radialExtension (sphereProfile s f) =ᶠ[nhds (p : Ambient)]
        (fun y => inverseHopfWeight s north y *
          (if north then openCoordinate f else infinityCoordinate f) (inverseHopfCoordinate north y)) := by
      have hn : ∀ᶠ y in nhds (p : Ambient), y ≠ 0 := isOpen_ne.mem_nhds hp
      have hd : ∀ᶠ y in nhds (p : Ambient), 0 < ‖y‖ + hemisphereSign north * y 2 :=
        (isOpen_lt continuous_const
          (show Continuous (fun y : Ambient => ‖y‖ + hemisphereSign north * y 2) by fun_prop)).mem_nhds hden
      filter_upwards [hn, hd] with y hy hyden
      exact inverse_profile_pointwise s f north y hy hyden
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    apply ha north (if north then openCoordinate f else infinityCoordinate f) ?_
      (((Finset.range (n+1)).sup (chartSeminorm s)) f) (apply_nonneg _ _) p hside ?_ j hj
    · cases north
      · exact f.property.2.2.of_le (by simp)
      · exact f.property.2.1.of_le (by simp)
    · intro k hk
      have hjet := CompactCharts.actual_chart_jet_le_range_sup s n k hk f
        (inverseHopfCoordinate north p) hz
      cases north
      · exact hjet.2
      · exact hjet.1
  obtain ⟨D, hD, hd⟩ := CompactCharts.rotation_le_charts_of_radial_jet_bounds hopf s n A hA
    (fun f F hF hf j hj p => by
      have he : F = sphereProfile s f := by
        funext x
        obtain ⟨k, rfl⟩ := hopf_surjective x
        exact (hf k).symm.trans ((sphereProfile_spec s f).2 k)
      rw [he]
      exact hrad f j hj p)
  refine ⟨C, D, hC, hD, ?_, ?_⟩
  · intro f
    exact hc f (sphereProfile s f) (sphereProfile_spec s f).1 (sphereProfile_spec s f).2
  · intro f
    exact hd f (sphereProfile s f) (sphereProfile_spec s f).1 (sphereProfile_spec s f).2

theorem standardIntertwiner_sphereProfile (β : ℂˣ)
    (f : PrincipalSeries positiveParameter) :
    sphereProfile negativeParameter (standardIntertwiner β f) =
      fun x => (sphericalScalar β : ℂ) *
        fractionalIntegral (1 / 3) (sphereProfile positiveParameter f) x := by
  funext x
  obtain ⟨k, rfl⟩ := hopf_surjective x
  rw [← (sphereProfile_spec negativeParameter (standardIntertwiner β f)).2 k]
  change standardIntertwiner β f (complexSU2Embedding k) = _
  rw [standardIntertwiner_apply]
  exact CompactCharts.intertwiner_hopf_integral hopf hopf_coordinates β f
    (sphereProfile positiveParameter f) (sphereProfile_spec positiveParameter f).1
    (sphereProfile_spec positiveParameter f).2 k

end DedekindZetaZeroFree.ComplexFractionalInverse

section

namespace DedekindZetaZeroFree.ComplexFractionalInverse
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped NNReal BigOperators Matrix Matrix.Norms.Elementwise

theorem existsUnique_hopf_descent (s : ℝ) (f : PrincipalSeries s) :
    ∃! F : Sphere → ℂ, ∀ k : ComplexSU2, compactRestriction s f k = F (hopf k) := by
  let F : Sphere → ℂ := fun x => compactRestriction s f (Classical.choose (hopf_surjective x))
  have hF : ∀ k : ComplexSU2, compactRestriction s f k = F (hopf k) := by
    intro k
    exact compactRestriction_hopf_fiber s f k _ (Classical.choose_spec (hopf_surjective (hopf k))).symm
  refine ⟨F, hF, ?_⟩
  intro G hG
  funext x
  obtain ⟨k, rfl⟩ := hopf_surjective x
  exact (hG k).symm.trans (hF k)

open CompactCharts.RotationToChartsSteps

end DedekindZetaZeroFree.ComplexFractionalInverse

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.HarmonicExhaustion
section







namespace DedekindZetaZeroFree.KPCplxActualImageProof

open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped BigOperators

open ComplexFractionalInverse

theorem polynomialCompactRestriction_eq_hopf (p : MvPolynomial (Fin 3) ℂ)
    (k : KPCplxCharacterHaar.ComplexSU2) :
    polynomialCompactRestriction p k = polynomialSphere p (hopf k) := by
  change MvPolynomial.eval (compactSphereCoordinate k) p =
    MvPolynomial.eval (fun i => ((compactSphereCoordinate k i).re : ℂ)) p
  have hcoord : compactSphereCoordinate k =
      (fun i => ((compactSphereCoordinate k i).re : ℂ)) := by
    funext i
    fin_cases i <;> simp [compactSphereCoordinate, ← Complex.ofReal_pow]
  rw [← hcoord]

theorem polynomial_profile_mem (s : ℝ) (U : Submodule ℂ (PrincipalSeries s))
    (hall : ∀ ℓ : ℕ, harmonicKType s ℓ ≤ U)
    (f : PrincipalSeries s) (p : MvPolynomial (Fin 3) ℂ)
    (hf : sphereProfile s f = polynomialSphere p) : f ∈ U := by
  classical
  obtain ⟨I, h, hh, heval⟩ := finite_fischer_spanning p
  have hlift : ∀ ℓ, ∃ a : PrincipalSeries s,
      sphereProfile s a = polynomialSphere (h ℓ) := by
    intro ℓ
    exact sphereProfile_surjective s _ (polynomialSphere_smooth _)
  choose a ha using hlift
  have hmem : ∀ ℓ ∈ I, a ℓ ∈ harmonicKType s ℓ := by
    intro ℓ hℓ
    change compactRestriction s (a ℓ) ∈
      (harmonicPolynomials ℓ).map polynomialCompactRestriction
    refine ⟨h ℓ, hh ℓ hℓ, ?_⟩
    funext k
    rw [polynomialCompactRestriction_eq_hopf, (sphereProfile_spec s (a ℓ)).2 k, ha]
  have heq : f = ∑ ℓ ∈ I, a ℓ := by
    apply (harmonicKType_compact_identification s s 0).1
    funext k
    rw [(sphereProfile_spec s f).2 k, hf, heval]
    simp only [map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro ℓ _
    exact ((sphereProfile_spec s (a ℓ)).2 k).trans (congrFun (ha ℓ) (hopf k)) |>.symm
  rw [heq]
  exact U.sum_mem (fun ℓ hℓ => hall ℓ (hmem ℓ hℓ))

theorem sphereProfile_sub (s : ℝ) (f g : PrincipalSeries s) :
    sphereProfile s (f - g) = fun x => sphereProfile s f x - sphereProfile s g x := by
  funext x
  obtain ⟨k, rfl⟩ := hopf_surjective x
  rw [← (sphereProfile_spec s (f - g)).2 k,
    ← (sphereProfile_spec s f).2 k, ← (sphereProfile_spec s g).2 k]
  rfl

theorem polynomial_lifts_tendsto (s : ℝ) (f : PrincipalSeries s)
    (p : ℕ → MvPolynomial (Fin 3) ℂ) (a : ℕ → PrincipalSeries s)
    (ha : ∀ N, sphereProfile s (a N) = polynomialSphere (p N))
    (hlim : ∀ n : ℕ, Filter.Tendsto
      (fun N => rotationSup n (fun x => sphereProfile s f x - polynomialSphere (p N) x))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto a Filter.atTop (nhds f) := by
  have hp : WithSeminorms (chartSeminorm s) := ⟨rfl⟩
  apply (hp.tendsto_nhds_atTop a f).mpr
  intro n ε hε
  obtain ⟨C, D, hC, hD, hc, hd⟩ := chart_rotation_comparison s n
  have hscaled := (hlim n).const_mul (C : ℝ)
  simp only [mul_zero] at hscaled
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hscaled.eventually_lt_const hε)
  refine ⟨N₀, ?_⟩
  intro N hN
  have hrev : chartSeminorm s n (a N - f) = chartSeminorm s n (f - a N) := by
    simpa only [neg_sub] using map_neg_eq_map (chartSeminorm s n) (f - a N)
  rw [hrev]
  have hb := hc (f - a N)
  rw [sphereProfile_sub, ha N] at hb
  exact hb.trans_lt (hN₀ N hN)

theorem closed_harmonic_exhaustion (s : ℝ)
    (U : Submodule ℂ (PrincipalSeries s))
    (hclosed : IsClosed (U : Set (PrincipalSeries s)))
    (hall : ∀ ℓ : ℕ, harmonicKType s ℓ ≤ U) : U = ⊤ := by
  classical
  apply top_unique
  intro f _
  obtain ⟨p, hp⟩ := finite_polynomial_smooth_density (sphereProfile s f)
    (sphereProfile_spec s f).1
  have hlift : ∀ N, ∃ a : PrincipalSeries s,
      sphereProfile s a = polynomialSphere (p N) := by
    intro N
    exact sphereProfile_surjective s _ (polynomialSphere_smooth _)
  choose a ha using hlift
  exact hclosed.mem_of_tendsto (polynomial_lifts_tendsto s f p a ha hp)
    (Filter.Eventually.of_forall (fun N => polynomial_profile_mem s U hall (a N) (p N) (ha N)))

end DedekindZetaZeroFree.KPCplxActualImageProof

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Sphere.FractionalIntegrals.InverseBounds
section







namespace DedekindZetaZeroFree.ComplexFractionalInverse
open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped NNReal

noncomputable def fractionalInverse (β : ℂˣ) (F : Sphere → ℂ) (x : Sphere) : ℂ :=
  let G := fractionalIntegral (2 / 3) F
  (sphericalScalar β : ℂ)⁻¹ * (G x + (9 / 2 : ℂ) * positiveLaplacian G x)

private theorem laplacian_add {F G : Sphere → ℂ}
    (hF : IsSphereSmooth F) (hG : IsSphereSmooth G) :
    positiveLaplacian (fun x => F x + G x) =
      fun x => positiveLaplacian F x + positiveLaplacian G x := by
  funext x
  simp only [positiveLaplacian, rotationDeriv_add _ hF hG,
    rotationDeriv_add _ (rotationDeriv_smooth _ hF) (rotationDeriv_smooth _ hG),
    Finset.sum_add_distrib, neg_add]

private theorem laplacian_mul (c : ℂ) {F : Sphere → ℂ}
    (hF : IsSphereSmooth F) :
    positiveLaplacian (fun x => c * F x) =
      fun x => c * positiveLaplacian F x := by
  funext x
  simp only [positiveLaplacian, rotationDeriv_const_mul _ c hF,
    rotationDeriv_const_mul _ c (rotationDeriv_smooth _ hF),
    ← Finset.mul_sum, mul_neg]

noncomputable def inverseCore (F : Sphere → ℂ) : Sphere → ℂ :=
  let G := fractionalIntegral (2 / 3) (fractionalIntegral (1 / 3) F)
  fun x => G x + (9 / 2 : ℂ) * positiveLaplacian G x

private theorem inverseCore_sub {F P : Sphere → ℂ}
    (hF : IsSphereSmooth F) (hP : IsSphereSmooth P) :
    inverseCore (fun x => F x - P x) =
      fun x => inverseCore F x - inverseCore P x := by
  have hs (H : Sphere → ℂ) (hH : IsSphereSmooth H) :=
    (fractionalIntegral_rotation (1 / 3) (by norm_num) H hH).2.1
  have hs' (H : Sphere → ℂ) (hH : IsSphereSmooth H) :=
    (fractionalIntegral_rotation (2 / 3) (by norm_num)
      (fractionalIntegral (1 / 3) H) (hs H hH)).2.1
  unfold inverseCore
  simp only [sub_eq_add_neg, fractionalIntegral_add _ (by norm_num : (0 : ℝ) < 1 / 3)
    hF hP.neg, fractionalIntegral_neg]
  rw [fractionalIntegral_add _ (by norm_num : (0 : ℝ) < 2 / 3)
    (hs F hF) (hs P hP).neg, fractionalIntegral_neg]
  rw [laplacian_add (hs' F hF) (hs' P hP).neg]
  have hn : positiveLaplacian (fun x => -(fractionalIntegral (2 / 3)
      (fractionalIntegral (1 / 3) P) x)) =
      fun x => -(positiveLaplacian (fractionalIntegral (2 / 3)
        (fractionalIntegral (1 / 3) P)) x) := by
    simpa only [neg_one_mul] using laplacian_mul (-1) (hs' P hP)
  rw [hn]
  funext x
  ring

private theorem inverseCore_bound {F : Sphere → ℂ} (hF : IsSphereSmooth F)
    (x : Sphere) : ‖inverseCore F x‖ ≤ (29 / 2 : ℝ) * rotationSup 2 F := by
  have hT := fractionalIntegral_rotation (1 / 3) (by norm_num) F hF
  have hG := fractionalIntegral_rotation (2 / 3) (by norm_num)
    (fractionalIntegral (1 / 3) F) hT.2.1
  have hsum := hG.2.1.add ((positiveLaplacian_smooth hG.2.1).const_mul (9 / 2 : ℂ))
  calc
    _ ≤ rotationSup 0 (inverseCore F) :=
      rotationWord_norm_le_rotationSup hsum [] (by simp) x
    _ ≤ (29 / 2 : ℝ) * rotationSup 2
        (fractionalIntegral (2 / 3) (fractionalIntegral (1 / 3) F)) :=
      (positiveLaplacian_rotation_bound _ hG.2.1).2.2 0
    _ ≤ (29 / 2 : ℝ) * rotationSup 2 (fractionalIntegral (1 / 3) F) :=
      mul_le_mul_of_nonneg_left (hG.2.2.2 2) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hT.2.2.2 2) (by norm_num)

private theorem inverseCore_identity (F : Sphere → ℂ) (hF : IsSphereSmooth F) :
    inverseCore F = F := by
  obtain ⟨p, hp⟩ := finite_polynomial_smooth_density F hF
  funext x
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have hb (N : ℕ) : ‖inverseCore F x - F x‖ ≤
      (29 / 2 : ℝ) * rotationSup 2 (fun y => F y - polynomialSphere (p N) y) +
        rotationSup 0 (fun y => F y - polynomialSphere (p N) y) := by
    have hP := polynomialSphere_smooth (p N)
    have hd := hF.add hP.neg
    have hpoly : inverseCore (polynomialSphere (p N)) = polynomialSphere (p N) :=
      fractional_polynomial_identity (p N)
    have he : inverseCore F x - F x =
        inverseCore (fun y => F y - polynomialSphere (p N) y) x -
          (F x - polynomialSphere (p N) x) := by
      rw [inverseCore_sub hF hP, hpoly]
      ring
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add
      (inverseCore_bound hd x)
      (rotationWord_norm_le_rotationSup hd [] (n := 0) (by simp) x))
  have ht := ((hp 2).const_mul (29 / 2 : ℝ)).add (hp 0)
  simpa only [mul_zero, add_zero] using ge_of_tendsto' ht hb

theorem fractionalInverse_leftIdentity (β : ℂˣ) (F : Sphere → ℂ)
    (hF : IsSphereSmooth F) :
    fractionalInverse β (fun x => (sphericalScalar β : ℂ) *
      fractionalIntegral (1 / 3) F x) = F := by
  have hG := (fractionalIntegral_rotation (1 / 3) (by norm_num) F hF).2.1
  have hH := (fractionalIntegral_rotation (2 / 3) (by norm_num)
    (fractionalIntegral (1 / 3) F) hG).2.1
  have ha : (sphericalScalar β : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (sphericalScalar_pos β))
  unfold fractionalInverse
  rw [fractionalIntegral_const_mul]
  dsimp only
  rw [laplacian_mul _ hH]
  funext x
  change (sphericalScalar β : ℂ)⁻¹ *
    ((sphericalScalar β : ℂ) * _ + (9 / 2 : ℂ) *
      ((sphericalScalar β : ℂ) * _)) = _
  rw [show (sphericalScalar β : ℂ) *
      fractionalIntegral (2 / 3) (fractionalIntegral (1 / 3) F) x +
      (9 / 2 : ℂ) * ((sphericalScalar β : ℂ) *
        positiveLaplacian (fractionalIntegral (2 / 3) (fractionalIntegral (1 / 3) F)) x) =
      (sphericalScalar β : ℂ) * inverseCore F x by
    unfold inverseCore
    ring]
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul, inverseCore_identity F hF]

theorem fractionalInverse_rotation_bound (β : ℂˣ) (F : Sphere → ℂ)
    (hF : IsSphereSmooth F) (n : ℕ) :
    rotationSup n (fractionalInverse β F) ≤
      ((29 / 2 : ℝ) / sphericalScalar β) * rotationSup (n + 2) F := by
  let G := fractionalIntegral (2 / 3) F
  have hG := (fractionalIntegral_rotation (2 / 3) (by norm_num) F hF).2
  have hL := positiveLaplacian_smooth hG.1
  have hsum := hG.1.add (hL.const_mul (9 / 2 : ℂ))
  have ha : ‖(sphericalScalar β : ℂ)⁻¹‖ = (sphericalScalar β)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sphericalScalar_pos β)]
  change rotationSup n (fun x => (sphericalScalar β : ℂ)⁻¹ *
    (G x + (9 / 2 : ℂ) * positiveLaplacian G x)) ≤ _
  calc
    _ ≤ ‖(sphericalScalar β : ℂ)⁻¹‖ *
        rotationSup n (fun x => G x + (9 / 2 : ℂ) * positiveLaplacian G x) :=
      rotationSup_const_mul_le n _ hsum
    _ ≤ (sphericalScalar β)⁻¹ * ((29 / 2 : ℝ) * rotationSup (n + 2) G) := by
      rw [ha]
      exact mul_le_mul_of_nonneg_left
        ((positiveLaplacian_rotation_bound G hG.1).2.2 n) (inv_nonneg.mpr (sphericalScalar_pos β).le)
    _ ≤ (sphericalScalar β)⁻¹ * ((29 / 2 : ℝ) * rotationSup (n + 2) F) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hG.2.2 (n + 2)) (by norm_num)) (inv_nonneg.mpr (sphericalScalar_pos β).le)
    _ = _ := by ring

theorem standardIntertwiner_fractional_leftInverse (β : ℂˣ)
    (f : PrincipalSeries positiveParameter) :
    fractionalInverse β (sphereProfile negativeParameter (standardIntertwiner β f)) =
      sphereProfile positiveParameter f := by
  rw [standardIntertwiner_sphereProfile]
  exact fractionalInverse_leftIdentity β _ (sphereProfile_spec _ f).1

theorem actual_chart_inverse_bound (β : ℂˣ) (n : ℕ) :
    ∃ (orders : Finset ℕ) (C : ℝ≥0), C ≠ 0 ∧
      ∀ f : PrincipalSeries positiveParameter,
        chartSeminorm positiveParameter n f ≤
          (C • orders.sup (chartSeminorm negativeParameter)) (standardIntertwiner β f) := by
  obtain ⟨C, _, hC, _, hc, _⟩ := chart_rotation_comparison positiveParameter n
  obtain ⟨_, D, _, hD, _, hd⟩ := chart_rotation_comparison negativeParameter (n + 2)
  let K : ℝ≥0 := ⟨(29 / 2 : ℝ) / sphericalScalar β,
    (div_pos (by norm_num) (sphericalScalar_pos β)).le⟩
  have hK : K ≠ 0 := by
    apply ne_of_gt
    change 0 < (29 / 2 : ℝ) / sphericalScalar β
    exact div_pos (by norm_num) (sphericalScalar_pos β)
  refine ⟨Finset.range ((n + 2) + 1), C * K * D,
    mul_ne_zero (mul_ne_zero hC hK) hD, ?_⟩
  intro f
  have hB := fractionalInverse_rotation_bound β
    (sphereProfile negativeParameter (standardIntertwiner β f))
    (sphereProfile_spec _ _).1 n
  rw [standardIntertwiner_fractional_leftInverse] at hB
  calc
    chartSeminorm positiveParameter n f ≤
        (C : ℝ) * rotationSup n (sphereProfile positiveParameter f) := hc f
    _ ≤ (C : ℝ) * ((K : ℝ) *
        rotationSup (n + 2) (sphereProfile negativeParameter (standardIntertwiner β f))) :=
      mul_le_mul_of_nonneg_left hB C.coe_nonneg
    _ ≤ (C : ℝ) * ((K : ℝ) *
        (D • (Finset.range ((n + 2) + 1)).sup (chartSeminorm negativeParameter))
          (standardIntertwiner β f)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hd _) K.coe_nonneg) C.coe_nonneg
    _ = ((C * K * D) •
        (Finset.range ((n + 2) + 1)).sup (chartSeminorm negativeParameter))
          (standardIntertwiner β f) := by
      simp only [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_mul]
      ring

end DedekindZetaZeroFree.ComplexFractionalInverse

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Casimir.CompactAugmentedCoercivity
section






noncomputable section
open scoped BigOperators
namespace DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.FullSixCoercivity

 def nativeForm (a : Fin 6 → ℂ) : ℝ :=
  (‖a 0‖ ^ 2 - ‖a 1‖ ^ 2 +
    4 * ((star (a 2) * a 4).re - (star (a 3) * a 5).re)) / 4

 def compactTensor (q : Fin 6 → Fin 6 → ℂ) : ℂ :=
  -(q 1 1 + (q 2 2 - q 2 4 - q 4 2 + q 4 4) +
    (q 3 3 + q 3 5 + q 5 3 + q 5 5))

end DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.FullSixCoercivity

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.CompactOrbitL2
section









noncomputable section
open scoped Classical Topology ENNReal
open MeasureTheory Filter
namespace DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.CompactOrbitL2

variable {X : Type*} [MeasurableSpace X]

 def scalarL2 (μ : Measure X) : Submodule ℂ (X → ℂ) where
  carrier := {f | MemLp f 2 μ}
  zero_mem' := MemLp.zero
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c _ hf => hf.const_smul c

 theorem span_memLp {ι : Type*} (μ : Measure X) (o : ι → X → ℂ)
    (ho : ∀ i, MemLp (o i) 2 μ) :
    ∀ f ∈ Submodule.span ℂ (Set.range o), MemLp f 2 μ := by
  have hs : Submodule.span ℂ (Set.range o) ≤ scalarL2 μ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ho i
  exact fun f hf => hs hf

end DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.CompactOrbitL2

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.BoundaryPairing
section






noncomputable section
open MeasureTheory
open scoped Topology
namespace DedekindZetaZeroFree.CurrentComplexBoundary
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def pairing (β : ℂˣ) (s : ℝ) (f : PrincipalSeries s) (g : PrincipalSeries (-s)) : ℂ :=
  ∫ z, star (openCoordinate f z) * openCoordinate g z ∂characterHaar β

private theorem integral_dilation (β c : ℂˣ) (f : ℂ → ℂ) :
    (∫ x : ℂ, f ((c : ℂ) * x) ∂characterHaar β) =
      ((‖(c : ℂ)‖ ^ 2)⁻¹ : ℝ) • ∫ x : ℂ, f x ∂characterHaar β := by
  letI := characterHaar_isAddHaarMeasure β
  let r : ℝ := ‖(c : ℂ)‖
  have hr : 0 < r := norm_pos_iff.mpr c.ne_zero
  let u : Circle := ⟨(c : ℂ) / (r : ℂ), by
    change (c : ℂ) / (r : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact div_self hr.ne'⟩
  have hrot : MeasurePreserving (rotation u) (characterHaar β) (characterHaar β) := by
    refine ⟨(rotation u).continuous.measurable, ?_⟩
    unfold characterHaar euclideanArea
    rw [Measure.map_smul _ (rotation u).continuous.measurable.aemeasurable,
      (rotation u).measurePreserving.map_eq]
  have he (x : ℂ) : (c : ℂ) * x = r • (rotation u x) := by
    change (c : ℂ) * x = (r : ℂ) * (((c : ℂ) / (r : ℂ)) * x)
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
    <;> ring
  simp_rw [he]
  calc
    (∫ x : ℂ, f (r • rotation u x) ∂characterHaar β) =
        ∫ x : ℂ, f (r • x) ∂characterHaar β :=
      hrot.integral_comp (rotation u).toHomeomorph.measurableEmbedding (fun x => f (r • x))
    _ = _ := by
      simpa only [Complex.finrank_real_complex] using
        Measure.integral_comp_smul_of_nonneg (characterHaar β) f r (hR := hr.le)

private theorem integral_affine (β c : ℂˣ) (b : ℂ) (f : ℂ → ℂ) :
    (∫ x : ℂ, f (b + (c : ℂ) * x) ∂characterHaar β) =
      ((‖(c : ℂ)‖ ^ 2)⁻¹ : ℝ) • ∫ x : ℂ, f x ∂characterHaar β := by
  letI := characterHaar_isAddHaarMeasure β
  rw [integral_dilation β c (fun x => f (b + x)), integral_add_left_eq_self f b]

private theorem weyl_upper (a d : ℂˣ) (b x : ℂ) :
    weyl * upperUnipotent x * upperTriangular a d b =
      upperTriangular d a 0 * (weyl * upperUnipotent ((b + x * (d : ℂ)) / (a : ℂ))) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change (((!![0, 1; 1, 0] * !![1, x; 0, 1]) *
    !![(a : ℂ), b; 0, (d : ℂ)]) : Matrix (Fin 2) (Fin 2) ℂ) i j =
    ((!![(d : ℂ), 0; 0, (a : ℂ)] *
      (!![0, 1; 1, 0] * !![1, (b + x * (d : ℂ)) / (a : ℂ); 0, 1])) :
      Matrix (Fin 2) (Fin 2) ℂ) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  <;> field_simp
  <;> ring

theorem complementary_weights (s : ℝ) (a d : ℂˣ) :
    inductionWeight s a d * inductionWeight (-s) a d = ‖(a : ℂ) / (d : ℂ)‖ ^ 2 := by
  have hp : 0 < complexAbs ((a : ℂ) / (d : ℂ)) :=
    sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero a.ne_zero d.ne_zero))
  simp only [inductionWeight, Real.rpow_eq_pow]
  rw [← Real.rpow_add hp]
  rw [show (1 / 2 + s) + (1 / 2 + -s) = (1:ℝ) by ring, Real.rpow_one]
  rfl

theorem pairing_upper_invariant (β : ℂˣ) (s : ℝ)
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) (a d : ℂˣ) (b : ℂ) :
    pairing β s (rightTranslate s (upperTriangular a d b) f)
      (rightTranslate (-s) (upperTriangular a d b) g) = pairing β s f g := by
  have hp (z : ℂ) :
      star (f (weyl * upperUnipotent z * upperTriangular a d b)) *
        g (weyl * upperUnipotent z * upperTriangular a d b) =
      ((‖(d : ℂ) / (a : ℂ)‖ ^ 2 : ℝ) : ℂ) *
        (star (openCoordinate f (b / (a : ℂ) + ((d / a : ℂˣ) : ℂ) * z)) *
          openCoordinate g (b / (a : ℂ) + ((d / a : ℂˣ) : ℂ) * z)) := by
    rw [weyl_upper, f.property.1, g.property.1]
    have hc := complementary_weights s d a
    have he : (b + z * (d : ℂ)) / (a : ℂ) =
        b / (a : ℂ) + ((d / a : ℂˣ) : ℂ) * z := by
      simp only [Units.val_div_eq_div_val]
      ring
    rw [he]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, openCoordinate]
    calc
      _ = ((inductionWeight s d a : ℂ) * (inductionWeight (-s) d a : ℂ)) *
          ((starRingEnd ℂ) (f (weyl * upperUnipotent (b / (a : ℂ) + ((d / a : ℂˣ) : ℂ) * z))) *
            g (weyl * upperUnipotent (b / (a : ℂ) + ((d / a : ℂˣ) : ℂ) * z))) := by ring
      _ = _ := by rw [← Complex.ofReal_mul, hc]
  change (∫ z, star (f (weyl * upperUnipotent z * upperTriangular a d b)) *
    g (weyl * upperUnipotent z * upperTriangular a d b) ∂characterHaar β) = _
  simp_rw [hp]
  rw [integral_const_mul, integral_affine β (d/a) (b/(a:ℂ))
    (fun z => star (openCoordinate f z) * openCoordinate g z)]
  have hn : ‖(d : ℂ) / (a : ℂ)‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (div_ne_zero d.ne_zero a.ne_zero))
  simp only [Complex.real_smul, Complex.ofReal_inv, Units.val_div_eq_div_val]
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn), one_mul]
  rfl
end DedekindZetaZeroFree.CurrentComplexBoundary

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.BoundaryRegularity
section






noncomputable section
open MeasureTheory
open scoped Topology
namespace DedekindZetaZeroFree.CurrentComplexBoundary
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxPrincipalSeriesJets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
private theorem open_le (s : ℝ) (f : PrincipalSeries s) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖openCoordinate f z‖ ≤ chartSeminorm s 0 f := by
  have h := (jetLe 0 _ f.property.2.1 z (by simpa using hz)).trans
    (le_max_left (jetSup 0 (openCoordinate f)) (jetSup 0 (infinityCoordinate f)))
  change ‖iteratedFDeriv ℝ 0 (openCoordinate f) z‖ ≤ chartSeminorm s 0 f at h
  simpa only [norm_iteratedFDeriv_zero] using h
private theorem infinity_le (s : ℝ) (f : PrincipalSeries s) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖infinityCoordinate f z‖ ≤ chartSeminorm s 0 f := by
  have h := (jetLe 0 _ f.property.2.2 z (by simpa using hz)).trans
    (le_max_right (jetSup 0 (openCoordinate f)) (jetSup 0 (infinityCoordinate f)))
  change ‖iteratedFDeriv ℝ 0 (infinityCoordinate f) z‖ ≤ chartSeminorm s 0 f at h
  simpa only [norm_iteratedFDeriv_zero] using h

theorem complementary_transition (s : ℝ) (z : ℂ) (hz : z ≠ 0) :
    transitionWeight s z * transitionWeight (-s) z = ‖z‖ ^ (-4 : ℝ) := by
  simp only [transitionWeight, Real.rpow_eq_pow]
  rw [← Real.rpow_add (norm_pos_iff.mpr hz)]
  congr 1
  ring

theorem product_transition (s : ℝ) (f : PrincipalSeries s) (g : PrincipalSeries (-s))
    (z : ℂ) (hz : z ≠ 0) :
    star (infinityCoordinate f z) * infinityCoordinate g z =
      ((‖z‖ ^ (-4 : ℝ) : ℝ) : ℂ) * (star (openCoordinate f z⁻¹) * openCoordinate g z⁻¹) := by
  rw [coordinate_transition s f z hz, coordinate_transition (-s) g z hz]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  calc
    _ = ((transitionWeight s z : ℂ) * (transitionWeight (-s) z : ℂ)) *
        ((starRingEnd ℂ) (openCoordinate f z⁻¹) * openCoordinate g z⁻¹) := by ring
    _ = _ := by rw [← Complex.ofReal_mul, complementary_transition s z hz]

theorem boundary_product_bound (s : ℝ) (f : PrincipalSeries s) (g : PrincipalSeries (-s))
    (z : ℂ) :
    ‖star (openCoordinate f z) * openCoordinate g z‖ ≤
      (4 * chartSeminorm s 0 f * chartSeminorm (-s) 0 g) *
        (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) := by
  let p := chartSeminorm s 0 f
  let q := chartSeminorm (-s) 0 g
  have hp : 0 ≤ p := (norm_nonneg _).trans (open_le s f 0 (by simp))
  have hq : 0 ≤ q := (norm_nonneg _).trans (open_le (-s) g 0 (by simp))
  have hd : 0 < (1 + ‖z‖ ^ 2)^2 := by positivity
  have hbd : ‖star (openCoordinate f z) * openCoordinate g z‖ * (1 + ‖z‖^2)^2 ≤ 4*p*q := by
    by_cases hz : ‖z‖ ≤ 1
    · have hb : ‖star (openCoordinate f z) * openCoordinate g z‖ ≤ p*q := by
        rw [norm_mul, norm_star]
        exact mul_le_mul (open_le s f z hz) (open_le (-s) g z hz) (norm_nonneg _) hp
      have hr : (1 + ‖z‖^2)^2 ≤ (4:ℝ) := by
        have hsq : ‖z‖^2 ≤ (1:ℝ) := by nlinarith [norm_nonneg z]
        nlinarith [sq_nonneg (1-‖z‖^2)]
      calc
        _ ≤ p*q*4 := mul_le_mul hb hr (sq_nonneg _) (mul_nonneg hp hq)
        _ = _ := by ring
    · have hr : 1 < ‖z‖ := lt_of_not_ge hz
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hr))
      have hz' : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hr.le
      have hi : ‖star (infinityCoordinate f z⁻¹) * infinityCoordinate g z⁻¹‖ ≤ p*q := by
        rw [norm_mul, norm_star]
        exact mul_le_mul (infinity_le s f _ hz') (infinity_le (-s) g _ hz') (norm_nonneg _) hp
      have he := congrArg norm (product_transition s f g z⁻¹ (inv_ne_zero hz0))
      simp only [inv_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_inv,
        Real.inv_rpow (norm_nonneg z), Real.rpow_neg (norm_nonneg z),
        inv_inv, Real.rpow_natCast] at he
      have hfour : ‖star (openCoordinate f z) * openCoordinate g z‖ * ‖z‖^4 ≤ p*q := by
        simp only [norm_mul] at hi ⊢
        rw [he] at hi
        convert hi using 1 <;> norm_num [mul_comm]
      have hs : (1 + ‖z‖^2)^2 ≤ 4*‖z‖^4 := by nlinarith [sq_nonneg (‖z‖^2-1)]
      calc
        _ ≤ ‖star (openCoordinate f z) * openCoordinate g z‖ * (4*‖z‖^4) :=
          mul_le_mul_of_nonneg_left hs (norm_nonneg _)
        _ = 4*(‖star (openCoordinate f z) * openCoordinate g z‖ * ‖z‖^4) := by ring
        _ ≤ 4*(p*q) := mul_le_mul_of_nonneg_left hfour (by norm_num)
        _ = _ := by ring
  rw [Real.rpow_neg (by positivity), Real.rpow_two]
  change _ ≤ (4*p*q) * ((1+‖z‖^2)^2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hd]
  exact hbd

theorem pairing_integrable (β : ℂˣ) (s : ℝ)
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    Integrable (fun z => star (openCoordinate f z) * openCoordinate g z) (characterHaar β) := by
  letI := characterHaar_isAddHaarMeasure β
  have hi : Integrable (fun z : ℂ => (1 + ‖z‖^2)^(-2:ℝ)) (characterHaar β) := by
    convert integrable_rpow_neg_one_add_norm_sq (μ := characterHaar β) (r := 4)
      (by norm_num [Complex.finrank_real_complex]) using 1 <;> norm_num
  exact (hi.const_mul (4 * chartSeminorm s 0 f * chartSeminorm (-s) 0 g)).mono'
    ((f.property.2.1.continuous.star.mul g.property.2.1.continuous).aestronglyMeasurable)
    (Filter.Eventually.of_forall (boundary_product_bound s f g))
end DedekindZetaZeroFree.CurrentComplexBoundary

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.BoundaryGroupInvariance
section









noncomputable section
open MeasureTheory
open scoped Topology
namespace DedekindZetaZeroFree.CurrentComplexBoundary
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem integral_inversion (β : ℂˣ) (f : ℂ → ℂ) :
    (∫ z, ((‖z‖ ^ (-4 : ℝ) : ℝ) : ℂ) * f z⁻¹ ∂characterHaar β) =
      ∫ z, f z ∂characterHaar β := by
  letI := characterHaar_isAddHaarMeasure β
  let D (z : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (-(z^2)⁻¹)).restrictScalars ℝ
  have hd (z : ℂ) (hz : z ≠ 0) : HasFDerivAt (fun z : ℂ => z⁻¹) (D z) z :=
    (hasFDerivAt_inv hz).restrictScalars ℝ
  have hdet (z : ℂ) : |(D z).det| = ‖z‖ ^ (-4 : ℝ) := by
    simp [D, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
      Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq, norm_neg, norm_inv,
      norm_pow, ← pow_mul, Real.rpow_neg (norm_nonneg z)]
  have he := integral_image_eq_integral_abs_det_fderiv_smul (characterHaar β)
    (s := {0}ᶜ) (isClosed_singleton.isOpen_compl.measurableSet)
    (fun z hz => (hd z (by simpa using hz)).hasFDerivWithinAt)
    (inv_injective.injOn) f
  have him : (fun z : ℂ => z⁻¹) '' ({0}ᶜ : Set ℂ) = {0}ᶜ := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using inv_ne_zero (show x ≠ 0 by simpa using hx)
    · intro hz
      exact ⟨z⁻¹,by simpa using inv_ne_zero (show z ≠ 0 by simpa using hz),inv_inv z⟩
  rw [him] at he
  simp only [hdet,Complex.real_smul] at he
  simpa only [restrict_compl_singleton] using he.symm

theorem pairing_weyl_invariant (β : ℂˣ) (s : ℝ)
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    pairing β s (rightTranslate s weyl f) (rightTranslate (-s) weyl g) = pairing β s f g := by
  have he (z : ℂ) : weyl * upperUnipotent z * weyl = lowerUnipotent z := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [weyl, upperUnipotent, lowerUnipotent, Matrix.mul_apply, Fin.sum_univ_two]
  change (∫ z, star (f (weyl * upperUnipotent z * weyl)) *
    g (weyl * upperUnipotent z * weyl) ∂characterHaar β) = _
  simp_rw [he]
  have hae : ∀ᵐ z ∂characterHaar β, z ≠ 0 := by
    letI := characterHaar_isAddHaarMeasure β
    exact ae_iff.mpr (by simp)
  change (∫ z, star (infinityCoordinate f z) * infinityCoordinate g z ∂characterHaar β) = _
  rw [integral_congr_ae (hae.mono fun z hz => product_transition s f g z hz)]
  exact integral_inversion β (fun z => star (openCoordinate f z) * openCoordinate g z)
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming open_bruhat → open_bruhat
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming infinity_bruhat → infinity_bruhat
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming row_nonzero → row_nonzero

private theorem translated_mul (s : ℝ) (a b : ComplexGL2) (f : PrincipalSeries s) :
    rightTranslate s (a*b) f = rightTranslate s a (rightTranslate s b f) := by
  apply Subtype.ext
  funext x
  exact congrArg f (mul_assoc x a b).symm

theorem pairing_group_invariant (β : ℂˣ) (s : ℝ) (h : ComplexGL2)
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    pairing β s (rightTranslate s h f) (rightTranslate (-s) h g) = pairing β s f g := by
  let Q := fun h : ComplexGL2 => ∀ (f : PrincipalSeries s) (g : PrincipalSeries (-s)),
    pairing β s (rightTranslate s h f) (rightTranslate (-s) h g) = pairing β s f g
  have hmul (a b : ComplexGL2) (ha : Q a) (hb : Q b) : Q (a*b) := by
    intro f g
    rw [translated_mul,translated_mul,ha,hb]
  have hu (a d : ℂˣ) (b : ℂ) : Q (upperTriangular a d b) :=
    fun f g => pairing_upper_invariant β s f g a d b
  have hw : Q weyl := fun f g => pairing_weyl_invariant β s f g
  have hn (x : ℂ) : Q (upperUnipotent x) := hu 1 1 x
  have hl (x : ℂ) : Q (lowerUnipotent x) := by
    have he : lowerUnipotent x = weyl*upperUnipotent x*weyl := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [weyl,upperUnipotent,lowerUnipotent,Matrix.mul_apply,Fin.sum_univ_two]
    rw [he]
    exact hmul _ _ (hmul _ _ hw (hn x)) hw
  have hh : Q h := by
    rcases row_nonzero h with h0 | h1
    · obtain ⟨a,d,b,x,rfl⟩ := open_bruhat h h0
      exact hmul _ _ (hu a d b) (hmul _ _ hw (hn x))
    · obtain ⟨a,d,b,x,rfl⟩ := infinity_bruhat h h1
      exact hmul _ _ (hu a d b) (hl x)
  exact hh f g
end DedekindZetaZeroFree.CurrentComplexBoundary

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ProjectiveWeights.CompactAveraging
section










section
open MeasureTheory
open scoped NNReal
open scoped BigOperators ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option autoImplicit false

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.GramCoefficients
abbrev LocalGL := Matrix.GeneralLinearGroup (Fin 2) ℂ

def normalizedGram (B : LocalGL) (p q : Fin 2) : ℂ :=
  (∑ j : Fin 2, B p j * conj (B q j)) / (‖((Matrix.GeneralLinearGroup.det B : ℂˣ) : ℂ)‖ : ℂ)

lemma normalizedGram_scalar (c : ℂˣ) (B : LocalGL) (p q : Fin 2) :
    normalizedGram (Matrix.GeneralLinearGroup.scalar (Fin 2) c * B) p q =
      normalizedGram B p q := by
  have hentry (i j : Fin 2) :
      (Matrix.GeneralLinearGroup.scalar (Fin 2) c * B) i j = (c : ℂ) * B i j := by
    fin_cases i <;> fin_cases j <;>
      simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : ((Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.scalar (Fin 2) c) : ℂˣ) : ℂ) = (c : ℂ) ^ 2 := by
    change (Matrix.GeneralLinearGroup.scalar (Fin 2) c : Matrix (Fin 2) (Fin 2) ℂ).det = _
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar]
  unfold normalizedGram
  simp only [hentry, map_mul, Units.val_mul, hdet, norm_mul, norm_pow,
    Complex.ofReal_mul, Complex.ofReal_pow]
  have hn : (‖(c : ℂ)‖ : ℂ) ^ 2 = (c : ℂ) * conj (c : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hn]
  have hsum : (∑ j : Fin 2, (c : ℂ) * B p j * (conj (c : ℂ) * conj (B q j))) =
      ((c : ℂ) * conj (c : ℂ)) * ∑ j : Fin 2, B p j * conj (B q j) := by
    simp only [Fin.sum_univ_two]
    ring
  rw [hsum]
  field_simp

lemma gram_tensor_average_smooth {X ι : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ]
    (Q : X → ι → Fin 2 → Fin 2 → ℂ) (h : X → ℂ)
    (hQ : ∀ (w : ι) (p q : Fin 2), Continuous (fun x => Q x w p q))
    (hh : Continuous h) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun A : ι → Fin 2 → ℂ =>
        ∫ x, h x * ∏ w : ι, ∑ r : Fin 2 × Fin 2,
          (A w r.1 * conj (A w r.2)) * Q x w r.1 r.2 ∂μ) := by
  classical
  have hc : ∀ r : ι → Fin 2 × Fin 2, Integrable
      (fun x => h x * ∏ w : ι, Q x w (r w).1 (r w).2) μ := by
    intro r
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact hh.mul (continuous_finsetProd _ (fun w _ => hQ w (r w).1 (r w).2))
  have he (A : ι → Fin 2 → ℂ) :
      (∫ x, h x * ∏ w : ι, ∑ r : Fin 2 × Fin 2,
        (A w r.1 * conj (A w r.2)) * Q x w r.1 r.2 ∂μ) =
      ∑ r : ι → Fin 2 × Fin 2, (∏ w : ι, A w (r w).1 * conj (A w (r w).2)) *
        (∫ x, h x * ∏ w : ι, Q x w (r w).1 (r w).2 ∂μ) := by
    calc
      _ = ∫ x, ∑ r : ι → Fin 2 × Fin 2,
          (∏ w : ι, A w (r w).1 * conj (A w (r w).2)) *
          (h x * ∏ w : ι, Q x w (r w).1 (r w).2) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [Fintype.prod_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.prod_mul_distrib]
        ring
      _ = _ := by
        rw [integral_finsetSum _ (fun r _ => (hc r).const_mul _)]
        simp_rw [integral_const_mul]
  simp_rw [he]
  apply ContDiff.sum
  intro r _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  intro w _
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun A : ι → Fin 2 → ℂ => A w (r w).1) :=
    contDiff_apply_apply ℝ w (r w).1
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun A : ι → Fin 2 → ℂ => A w (r w).2) :=
    contDiff_apply_apply ℝ w (r w).2
  exact hp.mul (Complex.conjCLE.contDiff.comp hq)

lemma gram_tensor_real_average_smooth {X ι : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ]
    (Q : X → ι → Fin 2 → Fin 2 → ℂ) (h : X → ℝ)
    (hQ : ∀ (w : ι) (p q : Fin 2), Continuous (fun x => Q x w p q))
    (hh : Continuous h) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun A : ι → Fin 2 → ℂ =>
        ∫ x, h x * (∏ w : ι, ∑ r : Fin 2 × Fin 2,
          (A w r.1 * conj (A w r.2)) * Q x w r.1 r.2).re ∂μ) := by
  have hi (A : ι → Fin 2 → ℂ) : Integrable
      (fun x => (h x : ℂ) * ∏ w : ι, ∑ r : Fin 2 × Fin 2,
        (A w r.1 * conj (A w r.2)) * Q x w r.1 r.2) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply (Complex.continuous_ofReal.comp hh).mul
    exact continuous_finsetProd _ (fun w _ => continuous_finsetSum _ (fun r _ =>
      continuous_const.mul (hQ w r.1 r.2)))
  have he (A : ι → Fin 2 → ℂ) :
      (∫ x, h x * (∏ w : ι, ∑ r : Fin 2 × Fin 2,
        (A w r.1 * conj (A w r.2)) * Q x w r.1 r.2).re ∂μ) =
      Complex.reCLM (∫ x, (h x : ℂ) * ∏ w : ι, ∑ r : Fin 2 × Fin 2,
        (A w r.1 * conj (A w r.2)) * Q x w r.1 r.2 ∂μ) := by
    rw [← Complex.reCLM.integral_comp_comm (hi A)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp [Complex.reCLM_apply]
  simp_rw [he]
  exact Complex.reCLM.contDiff.comp (gram_tensor_average_smooth μ Q
    (fun x => (h x : ℂ)) hQ (Complex.continuous_ofReal.comp hh))

lemma normalized_average_log_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (q H : E → ℝ) (c : ℝ) (hc : 0 < c)
    (hq : ∀ z ∈ U, 0 < q z)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H U)
    (he : ∀ z ∈ U, H z = (q z).rpow (-(1 : ℝ) / 2) * c) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Real.log (q z)) U := by
  have hpos : ∀ z ∈ U, 0 < H z := by
    intro z hz
    rw [he z hz]
    exact mul_pos (Real.rpow_pos_of_pos (hq z hz) _) hc
  have hl : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (-2 : ℝ) * (Real.log (H z) - Real.log c)) U :=
    contDiffOn_const.mul ((hH.log (fun z hz => ne_of_gt (hpos z hz))).sub contDiffOn_const)
  apply hl.congr
  intro z hz
  rw [he z hz]
  change Real.log (q z) = -2 * (Real.log ((q z) ^ (-(1 : ℝ) / 2) * c) - Real.log c)
  rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (hq z hz) _))
    (ne_of_gt hc), Real.log_rpow (hq z hz)]
  ring

lemma gram_divided_tensor_average_smooth
    {X ι E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasure μ]
    (Q : X → ι → Fin 2 → Fin 2 → ℂ) (h : X → ℝ)
    (hQ : ∀ (w : ι) (p q : Fin 2), Continuous (fun x => Q x w p q))
    (hh : Continuous h) (U : Set E) (A : E → ι → Fin 2 → ℂ)
    (d : E → ℝ) (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hd : ContDiffOn ℝ (⊤ : ℕ∞) d U) (hd0 : ∀ z ∈ U, d z ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (∫ x, h x * (∏ w : ι, ∑ r : Fin 2 × Fin 2,
        (A z w r.1 * conj (A z w r.2)) * Q x w r.1 r.2).re ∂μ) / d z) U := by
  exact ((gram_tensor_real_average_smooth μ Q h hQ hh).comp_contDiffOn hA).div hd hd0

lemma normalizedGram_continuous (p q : Fin 2) :
    Continuous (fun B : LocalGL => normalizedGram B p q) := by
  have hent (i j : Fin 2) : Continuous (fun B : LocalGL => B i j) := by
    exact (continuous_apply j).comp ((continuous_apply i).comp
      (show Continuous (fun B : LocalGL => (B : Matrix (Fin 2) (Fin 2) ℂ)) from Units.continuous_val))
  have hd : Continuous (fun B : LocalGL =>
      (‖((Matrix.GeneralLinearGroup.det B : ℂˣ) : ℂ)‖ : ℂ)) := by
    change Continuous (fun B : LocalGL => (‖(B : Matrix (Fin 2) (Fin 2) ℂ).det‖ : ℂ))
    simp only [Matrix.det_fin_two]
    exact Complex.continuous_ofReal.comp
      ((((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))).norm)
  exact (continuous_finsetSum _ (fun j _ => (hent p j).mul
    (Complex.continuous_conj.comp (hent q j)))).div hd (fun B => by
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero B)))

lemma normalizedGram_eq_of_pgl_eq (A B : LocalGL)
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B) (p q : Fin 2) :
    normalizedGram A p q = normalizedGram B p q := by
  obtain ⟨c, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  have hcomm : A * Matrix.GeneralLinearGroup.scalar (Fin 2) c =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c * A := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar,
        Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [hcomm, normalizedGram_scalar]

noncomputable def projectiveGram (p q : Fin 2) (g : Matrix.ProjGenLinGroup (Fin 2) ℂ) : ℂ :=
  normalizedGram (Classical.choose (Matrix.ProjGenLinGroup.mk_surjective g)) p q

lemma projectiveGram_mk (p q : Fin 2) (B : LocalGL) :
    projectiveGram p q (Matrix.ProjGenLinGroup.mk B) = normalizedGram B p q := by
  apply normalizedGram_eq_of_pgl_eq
  exact Classical.choose_spec (Matrix.ProjGenLinGroup.mk_surjective _)

lemma projectiveGram_continuous (p q : Fin 2) :
    letI : TopologicalSpace (Matrix.ProjGenLinGroup (Fin 2) ℂ) :=
      inferInstanceAs (TopologicalSpace (LocalGL ⧸ Subgroup.center LocalGL))
    Continuous (projectiveGram p q) := by
  letI : TopologicalSpace (Matrix.ProjGenLinGroup (Fin 2) ℂ) :=
    inferInstanceAs (TopologicalSpace (LocalGL ⧸ Subgroup.center LocalGL))
  apply (QuotientGroup.isQuotientMap_mk (Subgroup.center LocalGL)).continuous_iff.mpr
  change Continuous (fun B : LocalGL => projectiveGram p q (Matrix.ProjGenLinGroup.mk B))
  simp_rw [projectiveGram_mk]
  exact normalizedGram_continuous p q

end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.GramCoefficients

end

end

section

open MeasureTheory
open scoped BigOperators ComplexConjugate ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ProjectiveAverage

open GramCoefficients

lemma normalizedGram_mul (A B : LocalGL) (p q : Fin 2) :
    normalizedGram (A * B) p q =
      (∑ r : Fin 2 × Fin 2,
        (A p r.1 * conj (A q r.2)) * normalizedGram B r.1 r.2) /
          (‖((Matrix.GeneralLinearGroup.det A : ℂˣ) : ℂ)‖ : ℂ) := by
  simp only [normalizedGram, map_mul, Units.val_mul, norm_mul, Complex.ofReal_mul,
    Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type, map_add, map_mul]
  field_simp
  <;> ring

def projectiveRowWeight (g : Matrix.ProjGenLinGroup (Fin 2) ℂ) : ℝ :=
  (projectiveGram 1 1 g).re

lemma projectiveRowWeight_mk (B : LocalGL) :
    projectiveRowWeight (Matrix.ProjGenLinGroup.mk B) =
      (‖B 1 0‖ ^ 2 + ‖B 1 1‖ ^ 2) /
        ‖((Matrix.GeneralLinearGroup.det B : ℂˣ) : ℂ)‖ := by
  simp only [projectiveRowWeight, projectiveGram_mk, normalizedGram, Fin.sum_univ_two,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
    ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]

@[simp] lemma projectiveRowWeight_one :
    projectiveRowWeight (1 : Matrix.ProjGenLinGroup (Fin 2) ℂ) = 1 := by
  rw [← map_one (Matrix.ProjGenLinGroup.mk : LocalGL →* _), projectiveRowWeight_mk]
  norm_num

lemma projectiveRowWeight_coe (g : Matrix.ProjGenLinGroup (Fin 2) ℂ) :
    (projectiveRowWeight g : ℂ) = projectiveGram 1 1 g := by
  obtain ⟨B, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  simp only [projectiveRowWeight_mk, projectiveGram_mk, normalizedGram, Fin.sum_univ_two,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add,
    ← Complex.ofReal_div]

lemma projective_row_sum (A : LocalGL) (g : Matrix.ProjGenLinGroup (Fin 2) ℂ) :
    (∑ r : Fin 2 × Fin 2,
      (A 1 r.1 * conj (A 1 r.2)) * projectiveGram r.1 r.2 g) =
        (projectiveRowWeight (Matrix.ProjGenLinGroup.mk A * g) *
          ‖((Matrix.GeneralLinearGroup.det A : ℂˣ) : ℂ)‖ : ℝ) := by
  obtain ⟨B, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  have hd : (‖((Matrix.GeneralLinearGroup.det A : ℂˣ) : ℂ)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero A))
  have he := projectiveRowWeight_coe (Matrix.ProjGenLinGroup.mk (A * B))
  rw [projectiveGram_mk, normalizedGram_mul] at he
  rw [← map_mul]
  simp only [projectiveGram_mk, Complex.ofReal_mul]
  exact ((eq_div_iff hd).mp he).symm

lemma projective_tensor_formula {ι : Type*} [Fintype ι]
    (A : ι → LocalGL) (B : ι → Matrix.ProjGenLinGroup (Fin 2) ℂ) :
    (∏ w : ι, projectiveRowWeight (Matrix.ProjGenLinGroup.mk (A w) * B w)) =
      (∏ w : ι, ∑ r : Fin 2 × Fin 2,
        (A w 1 r.1 * conj (A w 1 r.2)) * projectiveGram r.1 r.2 (B w)).re /
        (∏ w : ι, ‖((Matrix.GeneralLinearGroup.det (A w) : ℂˣ) : ℂ)‖) := by
  simp_rw [projective_row_sum]
  rw [← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_mul_distrib]
  exact (mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr (fun w _ =>
    norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero (A w))))).symm

lemma projective_compact_average_smooth
    {X ι E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasure μ]
    (B : X → ι → Matrix.ProjGenLinGroup (Fin 2) ℂ) (h : X → ℝ)
    (hB : letI : TopologicalSpace (Matrix.ProjGenLinGroup (Fin 2) ℂ) :=
        inferInstanceAs (TopologicalSpace (LocalGL ⧸ Subgroup.center LocalGL))
      ∀ w, Continuous (fun x => B x w)) (hh : Continuous h)
    (U : Set E) (A : E → ι → LocalGL)
    (hA : ∀ w p q, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A z w p q) U) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => ∫ x, h x * ∏ w : ι,
        projectiveRowWeight (Matrix.ProjGenLinGroup.mk (A z w) * B x w) ∂μ) U := by
  letI : TopologicalSpace (Matrix.ProjGenLinGroup (Fin 2) ℂ) :=
    inferInstanceAs (TopologicalSpace (LocalGL ⧸ Subgroup.center LocalGL))
  have hd (w : ι) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => ‖((Matrix.GeneralLinearGroup.det (A z w) : ℂˣ) : ℂ)‖) U := by
    have he : (fun z => ((Matrix.GeneralLinearGroup.det (A z w) : ℂˣ) : ℂ)) =
        (fun z => A z w 0 0 * A z w 1 1 - A z w 0 1 * A z w 1 0) := by
      funext z
      exact Matrix.det_fin_two _
    apply ContDiffOn.norm (𝕜 := ℂ) _ (fun z _ => Matrix.GeneralLinearGroup.det_ne_zero (A z w))
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => ((Matrix.GeneralLinearGroup.det (A z w) : ℂˣ) : ℂ)) U
    rw [he]
    exact ((hA w 0 0).mul (hA w 1 1)).sub ((hA w 0 1).mul (hA w 1 0))
  have hb : ContDiffOn ℝ (⊤ : ℕ∞) (fun z w q => A z w 1 q) U :=
    contDiffOn_pi.mpr (fun w => contDiffOn_pi.mpr (fun q => hA w 1 q))
  have hp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => ∏ w : ι, ‖((Matrix.GeneralLinearGroup.det (A z w) : ℂˣ) : ℂ)‖) U :=
    contDiffOn_prod (fun w _ => hd w)
  have hp0 : ∀ z ∈ U,
      (∏ w : ι, ‖((Matrix.GeneralLinearGroup.det (A z w) : ℂˣ) : ℂ)‖) ≠ 0 := by
    intro z _
    exact Finset.prod_ne_zero_iff.mpr (fun w _ =>
      norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero (A z w)))
  have hs := gram_divided_tensor_average_smooth μ
    (fun x w p q => projectiveGram p q (B x w)) h
    (fun w p q => (projectiveGram_continuous p q).comp (hB w)) hh
    U (fun z w q => A z w 1 q)
    (fun z => ∏ w : ι, ‖((Matrix.GeneralLinearGroup.det (A z w) : ℂˣ) : ℂ)‖)
    hb hp hp0
  apply hs.congr
  intro z _
  simp_rw [projective_tensor_formula]
  simp_rw [← mul_div_assoc]
  exact integral_div _ _

end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ProjectiveAverage

end

end

end
