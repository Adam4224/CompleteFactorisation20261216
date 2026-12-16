-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0321
public import DZ436.P0380
public import DZ436.P0394
public import DZ436.P0362
public import DZ436.P0252
public import DZ436.P0370
public import DZ436.P0454
public import DZ436.P0388

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspDivergence.CodifferentialInvariance
section







noncomputable section
open MeasureTheory
open scoped Classical Topology

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration
open KPMeanZeroWeightedEnergy HyperbolicChart

private theorem smooth_arch (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (arch d) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).contDiff.prodMk
       (EuclideanSpace.proj (𝕜 := ℝ) (i, (1 : Fin 3))).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff

private theorem smooth_mean (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (KPCuspLogShape.meanHeight d) := by
  unfold KPCuspLogShape.meanHeight
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i hi
  exact contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)

private theorem arch_real (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  ext i <;> simp [arch, real]

theorem codifferential_star_mul (d : ℕ) (f : Space d → ℂ)
    (W : Space d → Cotangent d) (x : Space d)
    (hf : DifferentiableAt ℝ f x)
    (hW : ∀ i k, DifferentiableAt ℝ (fun q => W q i k) x) :
    codifferential d (fun q i k => star (f q) * W q i k) x =
      star (f x) * codifferential d W x - pairing d (differential d f x) (W x) := by
  have hm (i : Fin d) (j k : Fin 3) :
      coordinateDerivative d i j (fun q => star (f q) * W q i k) x =
        star (coordinateDerivative d i j f x) * W x i k +
          star (f x) * coordinateDerivative d i j (fun q => W q i k) x := by
    simpa [coordinateDerivative, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, Pi.mul_def, mul_comm, mul_left_comm, add_comm] using
      congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i j))
        ((hf.hasFDerivAt.star).mul (hW i k).hasFDerivAt).fderiv
  simp only [codifferential, pairing, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [hm, differential, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_def, Fin.succ_zero_eq_one, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

private theorem derivative_smoothAt (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coordinateDerivative d i k g) x := by
  exact (hg.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem exp_mul_derivative (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : DifferentiableAt ℝ g x) (i : Fin d) (k : Fin 3) (hk : k ≠ 2) :
    coordinateDerivative d i k (fun q => (Real.exp (q (i,2)) : ℂ) * g q) x =
      (Real.exp (x (i,2)) : ℂ) * coordinateDerivative d i k g x := by
  have he := Complex.ofRealCLM.hasFDerivAt.comp x
    ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).hasFDerivAt.exp)
  have hh := congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k))
    (he.mul hg.hasFDerivAt).fderiv
  simpa [coordinateDerivative, coordinateVector, hk, Ne.symm hk, Pi.mul_def] using hh

theorem codifferential_differential_at (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) :
    codifferential d (differential d g) x = laplacian d g x := by
  unfold codifferential laplacian
  apply Finset.sum_congr rfl
  intro i hi
  simp only [differential, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_def,
    Fin.succ_zero_eq_one]
  rw [exp_mul_derivative d _ x ((derivative_smoothAt d g x hg i 0).differentiableAt (by simp)) i 0 (by decide),
      exp_mul_derivative d _ x ((derivative_smoothAt d g x hg i 1).differentiableAt (by simp)) i 1 (by decide)]
  rw [show (Real.exp (2 * x (i, 2)) : ℂ) =
      (Real.exp (x (i, 2)) : ℂ) * (Real.exp (x (i, 2)) : ℂ) by
    rw [two_mul, Real.exp_add, Complex.ofReal_mul]]
  ring

private theorem differential_smoothAt (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q => differential d g q i k) x := by
  have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Space d => (Real.exp (q (i,2)) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.contDiffAt.exp)
  fin_cases k
  · simpa [differential] using derivative_smoothAt d g x hg i 2
  · simpa [differential] using he.mul (derivative_smoothAt d g x hg i 0)
  · simpa [differential] using he.mul (derivative_smoothAt d g x hg i 1)

open HyperbolicChart
 def second (d : ℕ) (h : Space d → ℂ) (x v w : Space d) : ℂ :=
  fderiv ℝ (fderiv ℝ h) x v w
private theorem cd_second (d : ℕ) (h : Space d → ℂ) (x : Space d)
    (hh : ContDiffAt ℝ (⊤ : ℕ∞) h x) (i : Fin d) (k : Fin 3) :
    coordinateDerivative d i k (coordinateDerivative d i k h) x =
      second d h x (coordinateVector d i k) (coordinateVector d i k) := by
  unfold coordinateDerivative second
  simpa using congrArg (fun L : Space d →L[ℝ] ℂ => L (coordinateVector d i k))
    (((hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (coordinateVector d i k) x)).fderiv
private theorem affine_first (d : ℕ) (L : Space d →L[ℝ] Space d) (b : Space d)
    (h : Space d → ℂ) (x : Space d) (v : Space d)
    (hh : DifferentiableAt ℝ h (L x + b)) :
    fderiv ℝ (fun y => h (L y + b)) x v = fderiv ℝ h (L x + b) (L v) := by
  simpa [Function.comp_def] using congrArg (fun A : Space d →L[ℝ] ℂ => A v)
    (hh.hasFDerivAt.comp x (L.hasFDerivAt.add_const b)).fderiv
private theorem affine_second (d : ℕ) (L : Space d →L[ℝ] Space d) (b : Space d)
    (h : Space d → ℂ) (x : Space d) (i : Fin d) (k : Fin 3)
    (hh : ContDiffAt ℝ (⊤ : ℕ∞) h (L x + b)) :
    coordinateDerivative d i k (coordinateDerivative d i k (fun y => h (L y + b))) x =
      second d h (L x + b) (L (coordinateVector d i k)) (L (coordinateVector d i k)) := by
  have hs : ∀ᶠ y in nhds x, DifferentiableAt ℝ h (L y + b) := by
    have ht := ((hh.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)).mono
      (fun y hy => hy.differentiableAt (by simp))
    exact (L.continuous.add continuous_const).continuousAt.eventually ht
  have he : coordinateDerivative d i k (fun y => h (L y + b)) =ᶠ[nhds x]
      (fun y => fderiv ℝ h (L y + b) (L (coordinateVector d i k))) :=
    hs.mono fun y hy => affine_first d L b h y _ hy
  change fderiv ℝ (coordinateDerivative d i k (fun y => h (L y + b))) x _ = _
  rw [he.fderiv_eq]
  have hd := ((hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := (hd.comp x (L.hasFDerivAt.add_const b)).clm_apply
    (hasFDerivAt_const (c := L (coordinateVector d i k)) x)
  simpa [second] using congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k))
    hcomp.fderiv
 def lin (d : ℕ) (u : Fin d → ℂ) : Space d →L[ℝ] Space d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d × Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j =>
      ![(u j.1).re • EuclideanSpace.proj (j.1, (0 : Fin 3)) -
          (u j.1).im • EuclideanSpace.proj (j.1, (1 : Fin 3)),
        (u j.1).im • EuclideanSpace.proj (j.1, (0 : Fin 3)) +
          (u j.1).re • EuclideanSpace.proj (j.1, (1 : Fin 3)),
        EuclideanSpace.proj (j.1, (2 : Fin 3))] j.2))
private theorem lin_apply (d : ℕ) (u : Fin d → ℂ) (x : Space d) (i : Fin d) (k : Fin 3) :
    lin d u x (i,k) =
      ![(u i).re * x (i,0) - (u i).im * x (i,1),
        (u i).im * x (i,0) + (u i).re * x (i,1), x (i,2)] k := by
  fin_cases k <;> rfl
private theorem lin_zero (d : ℕ) (u : Fin d → ℂ) (i : Fin d) :
    lin d u (coordinateVector d i 0) =
      (u i).re • coordinateVector d i 0 + (u i).im • coordinateVector d i 1 := by
  ext ⟨j,k⟩
  fin_cases k <;> simp [lin_apply, coordinateVector]
  all_goals split_ifs <;> simp_all
private theorem lin_one (d : ℕ) (u : Fin d → ℂ) (i : Fin d) :
    lin d u (coordinateVector d i 1) =
      -(u i).im • coordinateVector d i 0 + (u i).re • coordinateVector d i 1 := by
  ext ⟨j,k⟩
  fin_cases k <;> simp [lin_apply, coordinateVector]
  all_goals split_ifs <;> simp_all
private theorem lin_two (d : ℕ) (u : Fin d → ℂ) (i : Fin d) :
    lin d u (coordinateVector d i 2) = coordinateVector d i 2 := by
  ext ⟨j,k⟩
  fin_cases k <;> simp [lin_apply, coordinateVector]
private theorem second_horizontal (d : ℕ) (u : Fin d → ℂ) (h : Space d → ℂ)
    (x : Space d) (i : Fin d) :
    second d h x (lin d u (coordinateVector d i 0)) (lin d u (coordinateVector d i 0)) +
      second d h x (lin d u (coordinateVector d i 1)) (lin d u (coordinateVector d i 1)) =
      (‖u i‖ ^ 2 : ℝ) •
        (second d h x (coordinateVector d i 0) (coordinateVector d i 0) +
         second d h x (coordinateVector d i 1) (coordinateVector d i 1)) := by
  rw [lin_zero, lin_one]
  simp only [second, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_add, smul_smul, Complex.real_smul]
  rw [Complex.sq_norm, Complex.normSq_apply]
  push_cast
  ring
private theorem affine_laplacian (d : ℕ) (u : Fin d → ℂ) (b : Space d)
    (hb : ∀ i, b (i,2) = Real.log ‖u i‖) (hu : ∀ i, u i ≠ 0)
    (h : Space d → ℂ) (x : Space d)
    (hh : ContDiffAt ℝ (⊤ : ℕ∞) h (lin d u x + b)) :
    laplacian d (fun y => h (lin d u y + b)) x = laplacian d h (lin d u x + b) := by
  unfold laplacian
  apply Finset.sum_congr rfl
  intro i hi
  rw [affine_second d _ _ _ _ _ _ hh, affine_second d _ _ _ _ _ _ hh,
    affine_second d _ _ _ _ _ _ hh]
  have hfirst := affine_first d (lin d u) b h x (coordinateVector d i 2)
    (hh.differentiableAt (by simp))
  change _ = _ at hfirst
  rw [show coordinateDerivative d i 2 (fun y => h (lin d u y + b)) x =
    coordinateDerivative d i 2 h (lin d u x + b) by
      simpa only [coordinateDerivative, lin_two] using hfirst]
  rw [lin_two, second_horizontal, ← cd_second d h _ hh i 2,
    ← cd_second d h _ hh i 0, ← cd_second d h _ hh i 1]
  have ht : (lin d u x + b) (i,2) = x (i,2) + Real.log ‖u i‖ := by
    simp [PiLp.add_apply, lin_apply, hb]
  have he : Real.exp (2 * (x (i,2) + Real.log ‖u i‖)) =
      Real.exp (2 * x (i,2)) * ‖u i‖ ^ 2 := by
    rw [mul_add, Real.exp_add]
    congr 1
    simpa using Real.exp_nat_mul (Real.log ‖u i‖) 2 |>.trans
      (congrArg (fun t : ℝ => t ^ 2) (Real.exp_log (norm_pos_iff.mpr (hu i))))
  rw [ht, he]
  simp only [Complex.real_smul]
  push_cast
  ring
private theorem laplacian_congr (d : ℕ) (h f : Space d → ℂ) (x : Space d)
    (he : h =ᶠ[nhds x] f) : laplacian d h x = laplacian d f x := by
  have hd (i : Fin d) (k : Fin 3) : coordinateDerivative d i k h =ᶠ[nhds x]
      coordinateDerivative d i k f := (he.fderiv (𝕜 := ℝ)).mono fun y hy => congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k)) hy
  have hdd (i : Fin d) (k : Fin 3) := congrArg (fun A => A (coordinateVector d i k))
    ((hd i k).fderiv_eq (𝕜 := ℝ))
  have hd0 (i : Fin d) (k : Fin 3) := (hd i k).eq_of_nhds
  unfold laplacian
  apply Finset.sum_congr rfl
  intro i hi
  simp only [coordinateDerivative] at hd0 hdd ⊢
  rw [hdd, hdd, hdd, hd0]
private theorem laplacian_mul (d : ℕ) (h : Space d → ℂ) (x : Space d) (c : ℂ)
    (hh : ContDiffAt ℝ (⊤ : ℕ∞) h x) :
    laplacian d (fun y => c * h y) x = c * laplacian d h x := by
  have ht : ∀ᶠ y in nhds x, DifferentiableAt ℝ h y :=
    ((hh.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)).mono
      (fun y hy => hy.differentiableAt (by simp))
  have he (i : Fin d) (k : Fin 3) : coordinateDerivative d i k (fun y => c * h y) =ᶠ[nhds x]
      (fun y => c * coordinateDerivative d i k h y) := by
    filter_upwards [ht] with y hy
    simpa [coordinateDerivative] using congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k))
      (hy.hasFDerivAt.const_mul c).fderiv
  have hd (i : Fin d) (k : Fin 3) :
      coordinateDerivative d i k (coordinateDerivative d i k (fun y => c * h y)) x =
      c * coordinateDerivative d i k (coordinateDerivative d i k h) x := by
    change fderiv ℝ (coordinateDerivative d i k (fun y => c * h y)) x _ = _
    rw [(he i k).fderiv_eq]
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (coordinateDerivative d i k h) x :=
      (hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    simpa [coordinateDerivative] using congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k))
      ((hs.differentiableAt (by simp)).hasFDerivAt.const_mul c).fderiv
  unfold laplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hd, hd, hd, (he i 2).eq_of_nhds]
  ring
private theorem upper_fst (A : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (ha : A 1 0 = 0) (u : ℂ) (hr : A 0 0 = u * A 1 1) (z : KPArch.H3) :
    (KPArch.action A z).1 = u * z.1 + A 0 1 / A 1 1 := by
  have hd : A 1 1 ≠ 0 := by
    intro hz
    exact A.det_ne_zero (by simp [Matrix.det_fin_two, ha, hz])
  have hn : (‖A 1 1‖ ^ 2 : ℂ) = A 1 1 * star (A 1 1) := by
    simp [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change _ / _ = _
  simp only [KPArch.actionDenominator, ha, zero_mul, zero_add, norm_zero, zero_pow,
    add_zero, hr, star_zero, mul_zero, zero_mul]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero, Complex.ofReal_pow]
  rw [hn]
  have hs : star (A 1 1) ≠ 0 := star_ne_zero.mpr hd
  field_simp
  <;> ring
 def shift (d : ℕ) (u b : Fin d → ℂ) : Space d :=
  WithLp.toLp 2 (fun j => ![(b j.1).re, (b j.1).im, Real.log ‖u j.1‖] j.2)
private theorem upper_real (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (u : Fin d → ℂ) (hu : ∀ i, u i ≠ 0)
    (hz : ∀ i, g i 1 0 = 0) (hr : ∀ i, g i 0 0 = u i * g i 1 1)
    (x : Space d) : real d (KPArch.productAction d g (arch d x)) =
      lin d u x + shift d u (fun i => g i 0 1 / g i 1 1) := by
  ext ⟨i,k⟩
  fin_cases k
  · simp [real, KPArch.productAction, upper_fst _ (hz i) _ (hr i),
      lin_apply, shift, arch, Complex.mul_re]
  · simp [real, KPArch.productAction, upper_fst _ (hz i) _ (hr i),
      lin_apply, shift, arch, Complex.mul_im, add_comm]
  · simp [real, KPArch.productAction, KPCuspLogShape.upper_action_snd _ (hz i) _ (hu i) (hr i),
      lin_apply, shift, arch]
private theorem upper_equivariant_laplacian (d : ℕ)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) (u : Fin d → ℂ)
    (hu : ∀ i, u i ≠ 0) (hz : ∀ i, g i 1 0 = 0) (hr : ∀ i, g i 0 0 = u i * g i 1 1)
    (h : Space d → ℂ) (x : Space d) (c : ℂ)
    (hc : (fun y => h (real d (KPArch.productAction d g (arch d y)))) =ᶠ[nhds x]
      (fun y => c * h y))
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) h x)
    (hy : ContDiffAt ℝ (⊤ : ℕ∞) h (real d (KPArch.productAction d g (arch d x)))) :
    laplacian d h (real d (KPArch.productAction d g (arch d x))) = c * laplacian d h x := by
  simp only [upper_real d g u hu hz hr] at hc hy ⊢
  rw [← affine_laplacian d u _ (fun i => rfl) hu h x hy,
    laplacian_congr d _ _ x hc, laplacian_mul d h x c hx]

private lemma differential_add (d : ℕ) (f g : Space d → ℂ) (x : Space d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    differential d (fun y => f y + g y) x = differential d f x + differential d g x := by
  have hfd : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    fderiv_add hf hg
  ext i k
  fin_cases k <;>
    (simp [differential, coordinateDerivative, hfd, Pi.add_apply, ContinuousLinearMap.add_apply]
     ; try ring)

private lemma two_mul_re_pairing (d : ℕ) (U W : Cotangent d) :
    2 * (pairing d U W).re =
      (∑ i, ∑ k, ‖(U + W) i k‖ ^ 2) - (∑ i, ∑ k, ‖U i k‖ ^ 2) -
        (∑ i, ∑ k, ‖W i k‖ ^ 2) := by
  have hterm : ∀ (i : Fin d) (k : Fin 3),
      2 * (star (U i k) * W i k).re =
        ‖(U + W) i k‖ ^ 2 - ‖U i k‖ ^ 2 - ‖W i k‖ ^ 2 := by
    intro i k
    have h1 : (star (U i k) * W i k).re =
        (U i k).re * (W i k).re + (U i k).im * (W i k).im := by
      simp [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have h2 : ‖(U + W) i k‖ ^ 2 =
        ‖U i k‖ ^ 2 + ‖W i k‖ ^ 2 +
          2 * ((U i k).re * (W i k).re + (U i k).im * (W i k).im) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Pi.add_apply, Complex.add_re, Complex.add_im]
      ring
    rw [h1, h2]; ring
  have hre : (pairing d U W).re = ∑ i, ∑ k, (star (U i k) * W i k).re := by
    simp only [pairing]
    rw [← Complex.reCLM_apply]
    simp only [map_sum, Complex.reCLM_apply]
  calc 2 * (pairing d U W).re = 2 * (∑ i, ∑ k, (star (U i k) * W i k).re) := by rw [hre]
    _ = ∑ i, ∑ k, 2 * (star (U i k) * W i k).re := by
        simp only [Finset.mul_sum]
    _ = ∑ i, ∑ k, (‖(U + W) i k‖ ^ 2 - ‖U i k‖ ^ 2 - ‖W i k‖ ^ 2) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro k _
        exact hterm i k
    _ = (∑ i, ∑ k, ‖(U + W) i k‖ ^ 2) - (∑ i, ∑ k, ‖U i k‖ ^ 2) -
          (∑ i, ∑ k, ‖W i k‖ ^ 2) := by
        simp only [Finset.sum_sub_distrib]

 def toCoord {F : Type} [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) : KPCuspCharts.Coordinates F :=
  (((fun i => (z i).1),
    ⟨KPCuspLogShape.shapeCoordinates (KPCuspLogShape.dimension F) z,
      KPCuspLogShape.shapeCoordinates_mem_hyperplane _
        (Nat.ne_of_gt hd) z⟩),
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z)

private theorem toArch_toCoord {F : Type} [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPCuspCharts.toArch F (toCoord hd z) = z := by
  funext i
  simp [KPCuspCharts.toArch, toCoord, KPCuspLogShape.shapeCoordinates]

private theorem action_meanHeight
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (s : S) (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
        (KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F) z) =
      KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z := by
  have hd := G.positive_dimension
  obtain ⟨A, hA, hA10⟩ := D.upper (s : KPCuspArithmetic.PGL2 F) s.2
  conv_lhs => rw [← toArch_toCoord hd z]
  rw [G.actual_action s A hA hA10 (toCoord hd z), KPCuspCharts.toArch_meanHeight F hd]
  rfl

private theorem u_action_invariant
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    {T : ℝ} (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q →
      u (KPCuspCharts.toArch F p.val) = u (KPCuspCharts.toArch F q.val))
    (s : S) (z : KPArch.Space (KPCuspLogShape.dimension F))
    (hz : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z) :
    u (KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F) z) = u z := by
  have hd := G.positive_dimension
  set p' : {p : KPCuspCharts.Coordinates F // T < p.2} :=
    ⟨toCoord hd z, by
      change T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z
      exact hz⟩ with hp'def
  have hsz : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F) z) := by
    rw [action_meanHeight G s z]; exact hz
  set q' : {p : KPCuspCharts.Coordinates F // T < p.2} :=
    ⟨toCoord hd (KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F) z), by
      change T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
        (KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F) z)
      exact hsz⟩ with hq'def
  have hrel : KPCuspCharts.highRelation F S T p' q' := by
    refine ⟨s⁻¹, ?_⟩
    show s⁻¹ • KPCuspCharts.toArch F q'.val = KPCuspCharts.toArch F p'.val
    rw [hq'def, hp'def]
    simp only [toArch_toCoord hd]
    change s⁻¹ • (s • z) = z
    rw [← mul_smul, inv_mul_cancel, one_smul]
  have hfin := hinv p' q' hrel
  simp only [hp'def, hq'def, toArch_toCoord hd] at hfin
  exact hfin.symm

private theorem pairing_re_invariant
    (d : ℕ) (g0 : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (Ac U : Space d → ℂ) (x : Space d)
    (hAcX : ContDiffAt ℝ (⊤ : ℕ∞) Ac x)
    (hAcY : ContDiffAt ℝ (⊤ : ℕ∞) Ac (real d (KPArch.productAction d g0 (arch d x))))
    (hUX : ContDiffAt ℝ (⊤ : ℕ∞) U x)
    (hUY : ContDiffAt ℝ (⊤ : ℕ∞) U (real d (KPArch.productAction d g0 (arch d x))))
    (hAceq : (Ac ∘ fun z => real d (KPArch.productAction d g0 (arch d z)))
      =ᶠ[𝓝 x] fun z => (1 : ℂ) * Ac z)
    (hUeq : (U ∘ fun z => real d (KPArch.productAction d g0 (arch d z)))
      =ᶠ[𝓝 x] fun z => (1 : ℂ) * U z) :
    (pairing d (differential d Ac (real d (KPArch.productAction d g0 (arch d x))))
        (differential d U (real d (KPArch.productAction d g0 (arch d x))))).re =
      (pairing d (differential d Ac x) (differential d U x)).re := by
  have hAUeq : ((fun z => Ac z + U z) ∘ fun z => real d (KPArch.productAction d g0 (arch d z)))
      =ᶠ[𝓝 x] fun z => (1 : ℂ) * (Ac z + U z) := by
    filter_upwards [hAceq, hUeq] with z h1 h2
    simp only [Function.comp_apply] at h1 h2 ⊢
    rw [h1, h2]; ring
  have hAUX : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => Ac z + U z) x := hAcX.add hUX
  have hAUY : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => Ac z + U z)
      (real d (KPArch.productAction d g0 (arch d x))) := hAcY.add hUY
  have hSAU := KPLocalizedFormGraph.ChartEnergyGeometry.differential_invariant d g0 (fun z => Ac z + U z) x 1
    (hAUX.differentiableAt (by simp)) (hAUY.differentiableAt (by simp)) hAUeq (by norm_num)
  have hSA := KPLocalizedFormGraph.ChartEnergyGeometry.differential_invariant d g0 Ac x 1
    (hAcX.differentiableAt (by simp)) (hAcY.differentiableAt (by simp)) hAceq (by norm_num)
  have hSU := KPLocalizedFormGraph.ChartEnergyGeometry.differential_invariant d g0 U x 1
    (hUX.differentiableAt (by simp)) (hUY.differentiableAt (by simp)) hUeq (by norm_num)
  have hY := two_mul_re_pairing d
    (differential d Ac (real d (KPArch.productAction d g0 (arch d x))))
    (differential d U (real d (KPArch.productAction d g0 (arch d x))))
  have hXp := two_mul_re_pairing d (differential d Ac x) (differential d U x)
  have eY : differential d Ac (real d (KPArch.productAction d g0 (arch d x))) +
        differential d U (real d (KPArch.productAction d g0 (arch d x))) =
      differential d (fun z => Ac z + U z) (real d (KPArch.productAction d g0 (arch d x))) :=
    (differential_add d Ac U _ (hAcY.differentiableAt (by simp))
      (hUY.differentiableAt (by simp))).symm
  have eX : differential d Ac x + differential d U x =
      differential d (fun z => Ac z + U z) x :=
    (differential_add d Ac U _ (hAcX.differentiableAt (by simp))
      (hUX.differentiableAt (by simp))).symm
  rw [eY] at hY
  rw [eX] at hXp
  have h2 : 2 * (pairing d
        (differential d Ac (real d (KPArch.productAction d g0 (arch d x))))
        (differential d U (real d (KPArch.productAction d g0 (arch d x))))).re =
      2 * (pairing d (differential d Ac x) (differential d U x)).re := by
    have hSAU' : (∑ i, ∑ k, ‖differential d (fun z => Ac z + U z)
          (real d (KPArch.productAction d g0 (arch d x))) i k‖ ^ 2) =
        ∑ i, ∑ k, ‖differential d (fun z => Ac z + U z) x i k‖ ^ 2 := hSAU
    have hSA' : (∑ i, ∑ k, ‖differential d Ac
          (real d (KPArch.productAction d g0 (arch d x))) i k‖ ^ 2) =
        ∑ i, ∑ k, ‖differential d Ac x i k‖ ^ 2 := hSA
    have hSU' : (∑ i, ∑ k, ‖differential d U
          (real d (KPArch.productAction d g0 (arch d x))) i k‖ ^ 2) =
        ∑ i, ∑ k, ‖differential d U x i k‖ ^ 2 := hSU
    rw [hY, hXp, hSAU', hSA', hSU']
  exact mul_left_cancel₀ two_ne_zero h2

theorem cutoff_scalar_codifferential_high_orbit_invariant
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    {T : ℝ} (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q →
      u (KPCuspCharts.toArch F p.val) = u (KPCuspCharts.toArch F q.val))
    (a : ℝ → ℝ) (ha : CompactRadialTest T a)
    (p q : {p : KPCuspCharts.Coordinates F // T < p.2})
    (hrel : KPCuspCharts.highRelation F S T p q) :
    (codifferential (KPCuspLogShape.dimension F)
      (cutoffScalarFlux (KPCuspLogShape.dimension F) u a)
      (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p.val))).re =
    (codifferential (KPCuspLogShape.dimension F)
      (cutoffScalarFlux (KPCuspLogShape.dimension F) u a)
      (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F q.val))).re := by
  have hd : 0 < KPCuspLogShape.dimension F := G.positive_dimension
  obtain ⟨s, hs⟩ := hrel
  obtain ⟨A, hA, hA10⟩ := D.upper (s : KPCuspArithmetic.PGL2 F) s.2
  let gC : Fin (KPCuspLogShape.dimension F) → Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A
  let uvec : Fin (KPCuspLogShape.dimension F) → ℂ :=
    fun i => (KPCusp.complexPlace F i).embedding ((D.ratio s : Fˣ) : F)
  have hgz : ∀ i, gC i 1 0 = 0 := fun i => by
    simp only [gC, Matrix.GeneralLinearGroup.map_apply, hA10, map_zero]
  have hgr : ∀ i, gC i 0 0 = uvec i * gC i 1 1 := fun i => by
    simp only [gC, uvec, Matrix.GeneralLinearGroup.map_apply,
      D.ratioFormula s A hA hA10, map_mul]
  have hgu : ∀ i, uvec i ≠ 0 := fun i =>
    (map_ne_zero (KPCusp.complexPlace F i).embedding).mpr (Units.ne_zero _)
  have hact : ∀ z, KPArch.productAction (KPCuspLogShape.dimension F) gC z =
      KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F) z := by
    intro z
    have h1 : KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F) z =
        KPArch.productAction (KPCuspLogShape.dimension F) gC z := by
      rw [← hA, KPCuspSiegel.action_mk F A z]; rfl
    exact h1.symm
  set X : Space (KPCuspLogShape.dimension F) :=
    real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F q.val) with hXdef
  set Y : Space (KPCuspLogShape.dimension F) :=
    real (KPCuspLogShape.dimension F)
      (KPArch.productAction (KPCuspLogShape.dimension F) gC
        (arch (KPCuspLogShape.dimension F) X)) with hYdef
  have hs' : KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F) (KPCuspCharts.toArch F q.val) =
      KPCuspCharts.toArch F p.val := hs
  have hYX : Y = real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p.val) := by
    rw [hYdef, hXdef, arch_real, hact, hs']
  have harchX : arch (KPCuspLogShape.dimension F) X = KPCuspCharts.toArch F q.val := by
    rw [hXdef, arch_real]
  have harchY : arch (KPCuspLogShape.dimension F) Y = KPCuspCharts.toArch F p.val := by
    rw [hYX, arch_real]
  rw [← hYX]
  let U : Space (KPCuspLogShape.dimension F) → ℂ :=
    fun z => (u (arch (KPCuspLogShape.dimension F) z) : ℂ)
  let Ac : Space (KPCuspLogShape.dimension F) → ℂ :=
    fun z => (a (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) z)) : ℂ)
  have hflux : cutoffScalarFlux (KPCuspLogShape.dimension F) u a =
      fun q i k => star (Ac q) * differential (KPCuspLogShape.dimension F) U q i k := by
    funext q i k
    simp only [cutoffScalarFlux, scalarDifferential, U, Ac, Complex.star_def,
      Complex.conj_ofReal]
  have hXh : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) X) := by
    rw [harchX, KPCuspCharts.toArch_meanHeight F hd]; exact q.2
  have hYh : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) Y) := by
    rw [harchY, KPCuspCharts.toArch_meanHeight F hd]; exact p.2
  have hmeanOpen : IsOpen {z : Space (KPCuspLogShape.dimension F) |
      T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
        (arch (KPCuspLogShape.dimension F) z)} :=
    isOpen_lt continuous_const ((smooth_mean _).continuous.comp (smooth_arch _).continuous)
  have hN : ∀ᶠ z in 𝓝 X, T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) z) := hmeanOpen.mem_nhds hXh
  have hU_at : ∀ z, T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) z) → ContDiffAt ℝ (⊤ : ℕ∞) U z := fun z hz => by
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((hu.contDiffAt ((isOpen_lt continuous_const (smooth_mean _).continuous).mem_nhds
        hz)).comp z (smooth_arch _).contDiffAt)
  have hAc_at : ∀ z, ContDiffAt ℝ (⊤ : ℕ∞) Ac z := fun z =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((ha.1.comp ((smooth_mean _).comp (smooth_arch _))).contDiffAt)
  have hUX := hU_at X hXh
  have hUY := hU_at Y hYh
  have hAcX := hAc_at X
  have hAcY := hAc_at Y
  have hAceq : (Ac ∘ fun z => real (KPCuspLogShape.dimension F)
      (KPArch.productAction (KPCuspLogShape.dimension F) gC
        (arch (KPCuspLogShape.dimension F) z)))
      =ᶠ[𝓝 X] fun z => (1 : ℂ) * Ac z := by
    filter_upwards with z
    dsimp only [Function.comp_apply, Ac]
    rw [one_mul, arch_real, hact, action_meanHeight G s]
  have hUeq : (U ∘ fun z => real (KPCuspLogShape.dimension F)
      (KPArch.productAction (KPCuspLogShape.dimension F) gC
        (arch (KPCuspLogShape.dimension F) z)))
      =ᶠ[𝓝 X] fun z => (1 : ℂ) * U z := by
    filter_upwards [hN] with z hz
    dsimp only [Function.comp_apply, U]
    rw [one_mul, arch_real, hact]
    exact congrArg (fun r : ℝ => (r : ℂ)) (u_action_invariant G u hinv s
      (arch (KPCuspLogShape.dimension F) z) hz)
  have hAcYX : Ac Y = Ac X := by
    rw [hYdef]
    dsimp only [Ac]
    rw [arch_real, hact, action_meanHeight G s]
  have hlap : laplacian (KPCuspLogShape.dimension F) U Y =
      laplacian (KPCuspLogShape.dimension F) U X := by
    have h := upper_equivariant_laplacian (KPCuspLogShape.dimension F) gC uvec hgu hgz hgr
      U X 1 hUeq hUX hUY
    rw [← hYdef] at h
    simpa using h
  have hpair := pairing_re_invariant (KPCuspLogShape.dimension F) gC Ac U X
    hAcX hAcY hUX hUY hAceq hUeq
  have hYc : (codifferential (KPCuspLogShape.dimension F)
      (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) Y).re =
      (star (Ac Y) * laplacian (KPCuspLogShape.dimension F) U Y -
        pairing (KPCuspLogShape.dimension F)
          (differential (KPCuspLogShape.dimension F) Ac Y)
          (differential (KPCuspLogShape.dimension F) U Y)).re := by
    rw [hflux, codifferential_star_mul (KPCuspLogShape.dimension F) Ac
      (differential (KPCuspLogShape.dimension F) U) Y
      (hAcY.differentiableAt (by simp))
      (fun i k => (differential_smoothAt _ U Y hUY i k).differentiableAt (by simp))]
    rw [codifferential_differential_at _ U Y hUY]
  have hXc : (codifferential (KPCuspLogShape.dimension F)
      (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) X).re =
      (star (Ac X) * laplacian (KPCuspLogShape.dimension F) U X -
        pairing (KPCuspLogShape.dimension F)
          (differential (KPCuspLogShape.dimension F) Ac X)
          (differential (KPCuspLogShape.dimension F) U X)).re := by
    rw [hflux, codifferential_star_mul (KPCuspLogShape.dimension F) Ac
      (differential (KPCuspLogShape.dimension F) U) X
      (hAcX.differentiableAt (by simp))
      (fun i k => (differential_smoothAt _ U X hUX i k).differentiableAt (by simp))]
    rw [codifferential_differential_at _ U X hUX]
  rw [hYc, hXc, hAcYX, hlap, Complex.sub_re, Complex.sub_re, hpair]

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.Iwasawa.FullCompactProduct
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalOfKP

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def archimedeanSectionSet (w : InfinitePlace F) :
    Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) :=
  {x | ∃ k : KPCplxCharacterHaar.ComplexSU2,
    x = KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
      (Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom
        (KPCplxCharacterHaar.complexSU2Embedding k))}

def archimedeanLocalCompact (w : InfinitePlace F) :
    Subgroup (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) :=
  Subgroup.closure (archimedeanSectionSet F ζ hζ w)

def localCompactFactor (v : KPHilbert.Place F) :
    Subgroup (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
  match v with
  | Sum.inl w => archimedeanLocalCompact F ζ hζ w
  | Sum.inr q => KPAdelicCoverRestrictedProduct.finiteCompact F ζ hζ q

def fullCompactPreimage :
    Subgroup (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) where
  carrier := {x | ∀ v, x v ∈ localCompactFactor F ζ hζ v}
  mul_mem' := by
    intro x y hx hy v
    rw [RestrictedProduct.mul_apply]
    exact (localCompactFactor F ζ hζ v).mul_mem (hx v) (hy v)
  one_mem' := by
    intro v
    rw [RestrictedProduct.one_apply]
    exact (localCompactFactor F ζ hζ v).one_mem
  inv_mem' := by
    intro x hx v
    rw [RestrictedProduct.inv_apply]
    exact (localCompactFactor F ζ hζ v).inv_mem (hx v)

def iwasawaCompactSubgroupFull : Subgroup (KPLiteralRaw.G F ζ hζ) :=
  (fullCompactPreimage F ζ hζ).map
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

theorem complexCompactLift_mem_iwasawaCompactSubgroupFull (w : InfinitePlace F)
    (k : KPCplxCharacterHaar.ComplexSU2) :
    KPGlobalResidualConstruction.complexCompactLift F ζ hζ w k ∈
      iwasawaCompactSubgroupFull F ζ hζ := by
  refine Subgroup.mem_map.mpr ⟨
    KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ (Sum.inl w)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (Matrix.GeneralLinearGroup.map
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom
          (KPCplxCharacterHaar.complexSU2Embedding k))), ?_, ?_⟩
  · intro v
    rw [KPAdelicCoverRestrictedProduct.localToRestricted,
      RestrictedProduct.mulSingleMonoidHom_apply,
      RestrictedProduct.coe_mulSingle_apply]
    rcases eq_or_ne v (Sum.inl w) with rfl | hne
    · rw [Pi.mulSingle_eq_same]
      exact Subgroup.subset_closure ⟨k, rfl⟩
    · rw [Pi.mulSingle_eq_of_ne hne]
      exact (localCompactFactor F ζ hζ v).one_mem
  · rfl

end DedekindZetaZeroFree.PrincipalOfKP

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.Iwasawa.ComplexDecomposition
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalOfKP

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem complexLocal_borel_compact (w : InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) :
    ∃ (b : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w))
      (k : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)),
      (∃ A : KPLocalCover.LocalGL2 F (Sum.inl w),
        A = KPLocalCover.projection F ζ hζ (Sum.inl w) b ∧ A 1 0 = 0) ∧
      k ∈ archimedeanLocalCompact F ζ hζ w ∧ g = b * k := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)
  let G := Matrix.GeneralLinearGroup.map e.toRingHom g.g
  obtain ⟨a,d,x,hG⟩ := RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives.noncompactNormalizedSU2_factor G
  let u := RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives.noncompactNormalizedSU2 G
  let B := Matrix.GeneralLinearGroup.map e.symm.toRingHom
    (KPCplxPrincipalSeriesCharts.upperTriangular a d x)
  let K := Matrix.GeneralLinearGroup.map e.symm.toRingHom
    (KPCplxCharacterHaar.complexSU2Embedding u)
  have hg : g.g = B * K := by
    have hi : Matrix.GeneralLinearGroup.map e.symm.toRingHom G = g.g := by
      dsimp [G]
      rw [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp]
      simp
    rw [← hi, hG, map_mul]
  refine ⟨⟨B,g.epsilon⟩, KPLocalCover.sectionMap F ζ hζ (Sum.inl w) K, ?_, ?_, ?_⟩
  · refine ⟨B,rfl,?_⟩
    simp [B, Matrix.GeneralLinearGroup.map_apply, KPCplxPrincipalSeriesCharts.upperTriangular]
  · apply Subgroup.subset_closure
    exact ⟨u,rfl⟩
  · change g = KPLocalCover.CubicGL2Raw.mk (B * K)
      (g.epsilon * 1 * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) B K)
    simp only [mul_one, KPLocalChartTopology.complex_sigmaTwo_eq_one]
    cases g
    congr 1

end DedekindZetaZeroFree.PrincipalOfKP

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.Iwasawa.MaximalCompactProduct
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalOfKP

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def localCompactFactorMax (v : KPHilbert.Place F) :
    Subgroup (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
  match v with
  | Sum.inl w => archimedeanLocalCompact F ζ hζ w
  | Sum.inr q => if KPAdelicCoverRestrictedProduct.Bad F q then
      integralRawCompact F ζ hζ q else KPAdelicCoverRestrictedProduct.finiteCompact F ζ hζ q

def fullCompactPreimageMax :
    Subgroup (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) where
  carrier := {x | ∀ v, x v ∈ localCompactFactorMax F ζ hζ v}
  one_mem' v := by
    rw [RestrictedProduct.one_apply]
    exact (localCompactFactorMax F ζ hζ v).one_mem
  mul_mem' hx hy v := by
    rw [RestrictedProduct.mul_apply]
    exact (localCompactFactorMax F ζ hζ v).mul_mem (hx v) (hy v)
  inv_mem' hx v := by
    rw [RestrictedProduct.inv_apply]
    exact (localCompactFactorMax F ζ hζ v).inv_mem (hx v)

def iwasawaCompactSubgroupMax : Subgroup (KPLiteralRaw.G F ζ hζ) :=
  (fullCompactPreimageMax F ζ hζ).map
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

theorem localCompactFactor_le_max (v : KPHilbert.Place F) :
    localCompactFactor F ζ hζ v ≤ localCompactFactorMax F ζ hζ v := by
  cases v with
  | inl w => exact le_rfl
  | inr q =>
    dsimp [localCompactFactorMax, localCompactFactor]
    split_ifs
    · exact finiteCompact_le_integralRawCompact F ζ hζ q
    · exact le_rfl

theorem localCompactFactorMax_eq_compact_eventually :
    ∀ᶠ v in Filter.cofinite, localCompactFactorMax F ζ hζ v =
      KPAdelicCoverRestrictedProduct.compact F ζ hζ v := by
  have hf : {v : KPHilbert.Place F | ∃ w : InfinitePlace F, v = Sum.inl w}.Finite := by
    exact (Set.finite_range Sum.inl).subset (by rintro v ⟨w,rfl⟩; exact ⟨w,rfl⟩)
  have hb := (KPAdelicCoverRestrictedProduct.bad_finite F).image
    (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)
  have hfi : ∀ᶠ v : KPHilbert.Place F in Filter.cofinite,
      ¬ (∃ w : InfinitePlace F, v = Sum.inl w) := by
    exact Filter.eventually_cofinite.mpr (by simpa using hf)
  have hbi : ∀ᶠ v : KPHilbert.Place F in Filter.cofinite,
      v ∉ Sum.inr '' {q | KPAdelicCoverRestrictedProduct.Bad F q} := by
    apply Filter.eventually_cofinite.mpr
    simpa only [not_not, Set.setOf_mem_eq] using hb
  filter_upwards [hfi, hbi] with v hv hvb
  cases v with
  | inl w => exact False.elim (hv ⟨w,rfl⟩)
  | inr q =>
    have hn : ¬ KPAdelicCoverRestrictedProduct.Bad F q := by
      intro h
      exact hvb ⟨q,h,rfl⟩
    simp [localCompactFactorMax, hn, KPAdelicCoverRestrictedProduct.compact]

theorem fullCompactPreimage_le_max :
    fullCompactPreimage F ζ hζ ≤ fullCompactPreimageMax F ζ hζ :=
  fun _ hx v => localCompactFactor_le_max F ζ hζ v (hx v)

theorem iwasawaCompactSubgroupFull_le_max :
    iwasawaCompactSubgroupFull F ζ hζ ≤ iwasawaCompactSubgroupMax F ζ hζ :=
  Subgroup.map_mono (fullCompactPreimage_le_max F ζ hζ)

theorem complexCompactLift_mem_iwasawaCompactSubgroupMax (w : InfinitePlace F)
    (k : KPCplxCharacterHaar.ComplexSU2) :
    KPGlobalResidualConstruction.complexCompactLift F ζ hζ w k ∈
      iwasawaCompactSubgroupMax F ζ hζ :=
  iwasawaCompactSubgroupFull_le_max F ζ hζ
    (complexCompactLift_mem_iwasawaCompactSubgroupFull F ζ hζ w k)

end DedekindZetaZeroFree.PrincipalOfKP

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.Iwasawa.AdelicPGLDecomposition
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalOfKP

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem local_factor (v : KPHilbert.Place F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ v) :
    ∃ k : KPLocalCover.CubicGL2Raw F ζ hζ v,
      k ∈ localCompactFactorMax F ζ hζ v ∧ (g.g * k.g⁻¹) 1 0 = 0 := by
  cases v with
  | inl w =>
    obtain ⟨b,k,⟨A,hA,h10⟩,hk,hg⟩ := complexLocal_borel_compact F ζ hζ w g
    refine ⟨k,hk,?_⟩
    have he : g.g = b.g * k.g := congrArg KPLocalCover.CubicGL2Raw.g hg
    rw [he, mul_assoc, mul_inv_cancel, mul_one]
    change A = b.g at hA
    rw [← hA]
    exact h10
  | inr q =>
    obtain ⟨r,hr⟩ := ActualFiniteBorel.IwasawaProof.triangularize F q g.g
    by_cases hb : KPAdelicCoverRestrictedProduct.Bad F q
    · refine ⟨KPLocalCover.sectionMap F ζ hζ (Sum.inr q) (KPTameCompact.inclusion F q r⁻¹), ?_, ?_⟩
      · simp only [localCompactFactorMax, if_pos hb]
        exact ⟨r⁻¹,rfl⟩
      · simpa only [KPLocalCover.sectionMap_g, map_inv, inv_inv] using hr
    · let k := KPGoodCompactSplitting.kStar F ζ hζ q (fun h3 => hb (Or.inr h3)) r⁻¹
      refine ⟨k,?_,?_⟩
      · simp only [localCompactFactorMax, if_neg hb, KPAdelicCoverRestrictedProduct.finiteCompact]
        rw [dif_neg hb]
        exact ⟨r⁻¹,rfl⟩
      · have he : k.g = KPTameCompact.inclusion F q r⁻¹ := rfl
        rw [he, map_inv, inv_inv]
        exact hr

private theorem adele_ext {a b : KPAdelicCoverRestrictedProduct.Adeles F}
    (h : ∀ v, KPAdelicCoverRestrictedProduct.adeleEval F v a =
      KPAdelicCoverRestrictedProduct.adeleEval F v b) : a = b := by
  apply Prod.ext
  · funext w
    exact h (Sum.inl w)
  · apply RestrictedProduct.ext
    intro q
    exact h (Sum.inr q)

theorem base_pgl_iwasawa_max (g : KPAdelicCoverRestrictedProduct.AdelicPGL2 F) :
    ∃ b : KPGlobalTorusFunctionData.ordinaryBorel F,
      ∃ k : iwasawaCompactSubgroupMax F ζ hζ,
        g = b.val * KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ k.val := by
  obtain ⟨G,rfl⟩ := QuotientGroup.mk'_surjective (KPAdelicCoverRestrictedProduct.scalarSubgroup F) g
  obtain ⟨x,hx⟩ := KPAdelicCoverRestrictedProduct.restrictedProjection_surjective F ζ hζ G
  choose k hk ht using (fun v => local_factor F ζ hζ v (x v))
  let y : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ :=
    ⟨k, by
      filter_upwards [localCompactFactorMax_eq_compact_eventually F ζ hζ] with v hv
      rw [← hv]
      exact hk v⟩
  have hy : y ∈ fullCompactPreimageMax F ζ hζ := hk
  let K := (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ)
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ y)
  have hK : K ∈ iwasawaCompactSubgroupMax F ζ hζ := ⟨y,hy,rfl⟩
  let B := G * (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ y)⁻¹
  have hB : B 1 0 = 0 := by
    apply adele_ext F
    intro v
    change (KPAdelicCoverRestrictedProduct.matrixEval F v B) 1 0 =
      KPAdelicCoverRestrictedProduct.adeleEval F v 0
    dsimp only [B]
    rw [map_mul, map_inv,
      KPAdelicCoverRestrictedProduct.restrictedProjection_eval]
    rw [← hx, KPAdelicCoverRestrictedProduct.restrictedProjection_eval]
    simpa only [KPLocalCover.projection_apply, map_zero, y, RestrictedProduct.mk_apply] using ht v
  refine ⟨⟨QuotientGroup.mk' _ B,⟨B,rfl,hB⟩⟩,⟨K,hK⟩,?_⟩
  change QuotientGroup.mk' _ G = QuotientGroup.mk' _ B *
    QuotientGroup.mk' _ (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ y)
  rw [← map_mul]
  congr 1
  simp only [B, mul_assoc, inv_mul_cancel, mul_one]

end DedekindZetaZeroFree.PrincipalOfKP

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.Iwasawa.ArchimedeanCompactFactor
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalOfKP

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance instCubicRawTopArch (v : KPHilbert.Place F) :
    TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
  KPAdelicCoverRestrictedProduct.localTopology F ζ hζ v

 def archSectionHom (w : InfinitePlace F) :
    KPCplxCharacterHaar.ComplexSU2 →*
      KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) where
  toFun k := KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
    (Matrix.GeneralLinearGroup.map
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom
      (KPCplxCharacterHaar.complexSU2Embedding k))
  map_one' := by simp [KPLocalCover.sectionMap]; rfl
  map_mul' k l := by
    change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ _
    congr 1
    · simp only [map_mul, KPLocalCover.sectionMap_g]
    · simp [KPLocalChartTopology.complex_sigmaTwo_eq_one]

private theorem archSectionHom_continuous (w : InfinitePlace F) :
    Continuous (archSectionHom F ζ hζ w) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  change @Continuous _ _ _ (TopologicalSpace.induced
    (KPLocalChartTopology.complexCoordinates F ζ hζ w) _) _
  apply continuous_induced_rng.mpr
  have he := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)).symm.continuous
  have hc : Continuous (fun k : KPCplxCharacterHaar.ComplexSU2 =>
      Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom
        (KPCplxCharacterHaar.complexSU2Embedding k)) := by
    apply Units.continuous_iff.mpr
    constructor
    · apply continuous_pi; intro i; apply continuous_pi; intro j
      exact he.comp ((continuous_apply j).comp
        ((continuous_apply i).comp continuous_subtype_val))
    · apply continuous_pi; intro i; apply continuous_pi; intro j
      have hi (k : KPCplxCharacterHaar.ComplexSU2) :
          (↑(KPCplxCharacterHaar.complexSU2Embedding k)⁻¹ :
            Matrix (Fin 2) (Fin 2) ℂ) = star k.val := by
        rw [← map_inv]
        rfl
      change Continuous (fun k : KPCplxCharacterHaar.ComplexSU2 =>
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm
          ((↑(KPCplxCharacterHaar.complexSU2Embedding k)⁻¹ :
            Matrix (Fin 2) (Fin 2) ℂ) i j))
      simp_rw [hi]
      change Continuous (fun k : KPCplxCharacterHaar.ComplexSU2 =>
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm (star (k.val j i)))
      have hij : Continuous (fun k : KPCplxCharacterHaar.ComplexSU2 => k.val j i) :=
        (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
      exact he.comp hij.star
  exact hc.prodMk continuous_const

theorem archimedeanLocalCompact_compact (w : InfinitePlace F) :
    IsCompact (archimedeanLocalCompact F ζ hζ w :
      Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w))) := by
  have hset : archimedeanSectionSet F ζ hζ w =
      ((archSectionHom F ζ hζ w).range : Set _) := by
    rw [MonoidHom.coe_range]
    ext x
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  rw [archimedeanLocalCompact, hset, Subgroup.closure_eq, MonoidHom.coe_range]
  letI : CompactSpace KPCplxCharacterHaar.ComplexSU2 := by
    apply isCompact_iff_compactSpace.mp
    convert KPCplxCharacterHaar.complexSU2_isCompact using 1
    exact Subtype.range_coe.symm
  exact isCompact_range (archSectionHom_continuous F ζ hζ w)

end DedekindZetaZeroFree.PrincipalOfKP

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.Iwasawa.BorelSplitting
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalOfKP

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem borel_lift_splitting (b : KPGlobalTorusFunctionData.borel F ζ hζ) :
    ∃ (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F),
      b.val = t.val * KPGlobalTorusFunctionData.N F ζ hζ x := by
  exact KPGlobalTorusBorelNormTwistTransport.actual_borel_factorization F ζ hζ b

end DedekindZetaZeroFree.PrincipalOfKP

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.Iwasawa.MaximalCompactDecomposition
section







noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.PrincipalOfKP

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem iwasawaCompactSubgroupMax_decomposition (g : KPLiteralRaw.G F ζ hζ) :
    ∃ (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F)
      (k : iwasawaCompactSubgroupMax F ζ hζ),
      g = (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val := by
  obtain ⟨b,k,hbk⟩ := base_pgl_iwasawa_max F ζ hζ
    (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ g)
  have hmem : g * k.val⁻¹ ∈ KPGlobalTorusFunctionData.borel F ζ hζ := by
    rw [KPGlobalTorusFunctionData.borel, Subgroup.mem_comap]
    rw [map_mul, map_inv, hbk, mul_assoc, mul_inv_cancel, mul_one]
    exact b.property
  obtain ⟨t,x,htx⟩ := borel_lift_splitting F ζ hζ ⟨g * k.val⁻¹,hmem⟩
  refine ⟨t,x,k,?_⟩
  rw [← htx, mul_assoc, inv_mul_cancel, mul_one]

end DedekindZetaZeroFree.PrincipalOfKP

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.Iwasawa.CompactProductContinuity
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalOfKP

open KPAdelicCoverRestrictedProduct

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem continuous_scalarQuotient_comp_amalgamation :
    Continuous ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ)) :=
  (QuotientGroup.continuous_mk).comp QuotientGroup.continuous_mk

end DedekindZetaZeroFree.PrincipalOfKP

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.Iwasawa.FiniteCompactFactor
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalOfKP

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance instCubicRawTopFinite (v : KPHilbert.Place F) :
    TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
  KPAdelicCoverRestrictedProduct.localTopology F ζ hζ v

theorem localCompactFactor_compact_finite (q : HeightOneSpectrum (𝓞 F)) :
    IsCompact (localCompactFactor F ζ hζ (Sum.inr q) :
      Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))) := by
  simpa [localCompactFactor] using
    (KPAdelicCoverRestrictedProduct.finiteCompact_compact_open F ζ hζ q).1

end DedekindZetaZeroFree.PrincipalOfKP

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.Iwasawa.MaximalCompactness
section









noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalOfKP

set_option backward.isDefEq.respectTransparency false
open KPAdelicCoverRestrictedProduct

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance rawTopologyMax (v : KPHilbert.Place F) :
    TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
  KPAdelicCoverRestrictedProduct.localTopology F ζ hζ v

theorem localCompactFactorMax_isCompact (v : KPHilbert.Place F) :
    IsCompact (localCompactFactorMax F ζ hζ v :
      Set (KPLocalCover.CubicGL2Raw F ζ hζ v)) := by
  cases v with
  | inl w => exact archimedeanLocalCompact_compact F ζ hζ w
  | inr q =>
    dsimp only [localCompactFactorMax]
    split_ifs with hb
    · exact (integralRawCompact_compact_open F ζ hζ q).1
    · exact localCompactFactor_compact_finite F ζ hζ q

theorem fullCompactPreimageMax_isCompact :
    IsCompact (fullCompactPreimageMax F ζ hζ :
      Set (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)) := by
  let A' : (v : KPHilbert.Place F) → Set (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
    fun v => (localCompactFactorMax F ζ hζ v : Set _)
  let A : (v : KPHilbert.Place F) → Set (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
    fun v => (KPAdelicCoverRestrictedProduct.compact F ζ hζ v : Set _)
  have hle : ∀ᶠ v in Filter.cofinite, A' v ⊆ A v := by
    filter_upwards [localCompactFactorMax_eq_compact_eventually F ζ hζ] with v hv
    dsimp only [A', A]
    rw [hv]
  haveI hcp : ∀ v, CompactSpace (A' v) := fun v => isCompact_iff_compactSpace.mp
    (localCompactFactorMax_isCompact F ζ hζ v)
  let inc := RestrictedProduct.mapAlong
      (KPLocalCover.CubicGL2Raw F ζ hζ)
      (KPLocalCover.CubicGL2Raw F ζ hζ) (𝓕₁ := Filter.cofinite) (𝓕₂ := Filter.cofinite)
      id Filter.tendsto_id
      (fun v => (id : KPLocalCover.CubicGL2Raw F ζ hζ v → KPLocalCover.CubicGL2Raw F ζ hζ v)) hle
  have hcont : Continuous inc :=
    RestrictedProduct.mapAlong_continuous _ _ _ _ _ _ (fun v => continuous_id)
  have hstr : IsCompact (Set.range (RestrictedProduct.structureMap
      (KPLocalCover.CubicGL2Raw F ζ hζ) A' Filter.cofinite)) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image
      (RestrictedProduct.isEmbedding_structureMap (R := KPLocalCover.CubicGL2Raw F ζ hζ)
        (A := A') (𝓕 := Filter.cofinite)).continuous
  have himg : inc '' Set.range (RestrictedProduct.structureMap
      (KPLocalCover.CubicGL2Raw F ζ hζ) A' Filter.cofinite) =
      (fullCompactPreimageMax F ζ hζ : Set (RestrictedCover F ζ hζ)) := by
    ext y
    rw [Set.mem_image, RestrictedProduct.range_structureMap]
    constructor
    · rintro ⟨x,hx,rfl⟩ v
      change (inc x) v ∈ localCompactFactorMax F ζ hζ v
      dsimp only [inc]
      rw [RestrictedProduct.mapAlong_apply]
      exact hx v
    · intro hy
      refine ⟨⟨fun v => y v, Filter.Eventually.of_forall hy⟩, hy, ?_⟩
      apply RestrictedProduct.ext
      intro v
      simp only [inc, RestrictedProduct.mapAlong_apply, id_eq, RestrictedProduct.mk_apply]
  rw [← himg]
  exact hstr.image hcont

theorem iwasawaCompactSubgroupMax_compact :
    IsCompact (iwasawaCompactSubgroupMax F ζ hζ : Set (KPLiteralRaw.G F ζ hζ)) := by
  rw [iwasawaCompactSubgroupMax, Subgroup.coe_map]
  exact (fullCompactPreimageMax_isCompact F ζ hζ).image
    (continuous_scalarQuotient_comp_amalgamation F ζ hζ)

end DedekindZetaZeroFree.PrincipalOfKP

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.Iwasawa.CanonicalIwasawaCompact
section







noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.PrincipalOfKP

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem iwasawaCompactSubgroupMax_isIwasawa :
    KPLiteralRaw.IwasawaCompact F ζ hζ (iwasawaCompactSubgroupMax F ζ hζ) :=
  ⟨iwasawaCompactSubgroupMax_compact F ζ hζ,
    iwasawaCompactSubgroupMax_decomposition F ζ hζ,
    complexCompactLift_mem_iwasawaCompactSubgroupMax F ζ hζ⟩

end DedekindZetaZeroFree.PrincipalOfKP

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Height.AdelicBottomRowHeight
section







noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue

variable (F : Type) [Field F] [NumberField F]

theorem height_borel_eq_rationalBorel :
    KPChamberHeight.borel F = KPChamberBruhatTwoCells.rationalBorel F := by
  unfold KPChamberHeight.borel KPChamberBruhatTwoCells.rationalBorel
  have he : {g | ∃ A : KPChamberHeight.RatGL F,
      Matrix.ProjGenLinGroup.mk A = g ∧ A 1 0 = 0} =
      ((KPRationalFlag.borel F).map Matrix.ProjGenLinGroup.mk : Set _) := by
    ext g
    constructor
    · rintro ⟨A, rfl, hA⟩
      exact ⟨A, hA, rfl⟩
    · rintro ⟨A, hA, rfl⟩
      exact ⟨A, rfl, hA⟩
  rw [he, Subgroup.closure_eq]

theorem bottomRow_eq_of_rationalCoset_eq
    (a b : Matrix.ProjGenLinGroup (Fin 2) F)
    (h : KPChamberBruhatTwoCells.rationalCoset F a =
      KPChamberBruhatTwoCells.rationalCoset F b) :
    KPChamberHeight.bottomRow F a = KPChamberHeight.bottomRow F b := by
  obtain ⟨e, he⟩ := KPChamberHeight.rational_bruhat_index F
  rw [← he a, ← he b]
  apply congrArg e
  apply Quotient.sound
  rw [height_borel_eq_rationalBorel]
  exact Quotient.exact h

theorem bottomRow_one_mulHeight :
    Projectivization.mulHeight (KPChamberHeight.bottomRow F 1) = 1 := by
  rw [← Matrix.ProjGenLinGroup.mk_one, KPChamberHeight.bottomRow_mk,
    Projectivization.mulHeight_mk]
  have he : (fun i : Fin 2 => (1 : KPChamberHeight.RatGL F) 1 i) =
      (![0, 1] : Fin 2 → F) := by
    funext i
    fin_cases i <;> simp
  rw [he, Height.mulHeight_swap]
  simp

theorem bottomRow_open_mulHeight (t : F) :
    Projectivization.mulHeight (KPChamberHeight.bottomRow F
      (KPChamberBruhatTwoCells.rationalWeyl F *
        KPChamberBruhatTwoCells.rationalUnipotent F t)) =
      Height.mulHeight (![t, 1] : Fin 2 → F) := by
  unfold KPChamberBruhatTwoCells.rationalWeyl KPChamberBruhatTwoCells.rationalUnipotent
  rw [← map_mul, KPChamberHeight.bottomRow_mk, Projectivization.mulHeight_mk]
  have he : (fun i : Fin 2 =>
      ((Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by
        simp [Matrix.det_fin_two]) *
        Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by
          simp [Matrix.det_fin_two]) : KPChamberHeight.RatGL F) 1 i)) =
      (![1, t] : Fin 2 → F) := by
    funext i
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [he, Height.mulHeight_swap]

theorem fixed_parameter_height_lower_bound (g : KPChamberHeight.AdelPGL F) :
    ∃ m : ℝ, 0 < m ∧ ∀ ℓ : KPChamberHeight.Line F,
      m * Projectivization.mulHeight ℓ ≤ KPChamberHeight.height F ℓ g := by
  obtain ⟨m, M, hm, hmM, hb⟩ := KPChamberHeight.compact_uniform_height F
    {g} (isCompact_singleton)
  obtain ⟨C, hC, hcompare⟩ := KPChamberHeight.height_one_compare F
  refine ⟨m, hm, fun ℓ => ?_⟩
  exact (mul_le_mul_of_nonneg_left (hcompare ℓ).2.1 hm.le).trans
    (hb ℓ g (Set.mem_singleton g)).1

def adelicHeightProjection : KPAdelicCoverRestrictedProduct.AdelicPGL2 F →*
    KPChamberHeight.AdelPGL F :=
  QuotientGroup.map (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
    (Subgroup.center (KPAdelicCoverRestrictedProduct.AdelicGL2 F))
    (MonoidHom.id _) (KPAdelicCoverRestrictedProduct.scalarSubgroup_central F)

theorem adelicHeightProjection_continuous : Continuous (adelicHeightProjection F) := by
  apply (QuotientGroup.isQuotientMap_mk
    (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).continuous_iff.mpr
  exact QuotientGroup.continuous_mk

def coveredHeightProjection (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    KPLiteralRaw.G F ζ hζ →* KPChamberHeight.AdelPGL F :=
  (adelicHeightProjection F).comp (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)

theorem coveredHeightProjection_continuous (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    Continuous (coveredHeightProjection F ζ hζ) :=
  (adelicHeightProjection_continuous F).comp
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous

theorem coveredHeightProjection_rationalLift (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (γ : Matrix.ProjGenLinGroup (Fin 2) F) :
    coveredHeightProjection F ζ hζ (KPLiteralRaw.rationalLift F ζ hζ γ) =
      KPChamberHeight.rationalDiagonal F γ := by
  unfold KPLiteralRaw.rationalLift coveredHeightProjection
  rw [MonoidHom.comp_apply]
  change adelicHeightProjection F
    (QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
      (KPAdelicCoverRestrictedProduct.projection F ζ hζ
        (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ (Quotient.out γ)))) = _
  rw [KPAdelicCoverRestrictedProduct.projection_rationalSection]
  change Matrix.ProjGenLinGroup.mk
    (KPAdelicCoverRestrictedProduct.rationalBase F (Quotient.out γ)) = _
  have he : Matrix.ProjGenLinGroup.mk (Quotient.out γ) = γ := Quotient.out_eq γ
  conv_rhs => rw [← he]
  rfl

end DedekindZetaZeroFree.KPLiteralExceptionalResidue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.IwasawaCompactOverlap
section







noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open KPGlobalTorusFunctionData (AdelicMatrixGroup Ideles ordinaryBorel torusRatio)
open scoped Matrix NNReal

 def upperRatio (A : AdelicMatrixGroup F) (h : A 1 0 = 0) : Ideles F :=
  (KPGlobalTorusMatrixCertificates.diagonal_units A h).1.unit *
    ((KPGlobalTorusMatrixCertificates.diagonal_units A h).2.unit)⁻¹

 lemma upperRatio_mul (A B : AdelicMatrixGroup F) (h : A 1 0 = 0)
    (k : B 1 0 = 0) (hk : (A * B) 1 0 = 0) :
    upperRatio F (A * B) hk = upperRatio F A h * upperRatio F B k := by
  have h0 : (KPGlobalTorusMatrixCertificates.diagonal_units (A * B) hk).1.unit =
      (KPGlobalTorusMatrixCertificates.diagonal_units A h).1.unit *
      (KPGlobalTorusMatrixCertificates.diagonal_units B k).1.unit := by
    apply Units.ext
    simp [Matrix.mul_apply, Fin.sum_univ_two, k]
  have h1 : (KPGlobalTorusMatrixCertificates.diagonal_units (A * B) hk).2.unit =
      (KPGlobalTorusMatrixCertificates.diagonal_units A h).2.unit *
      (KPGlobalTorusMatrixCertificates.diagonal_units B k).2.unit := by
    apply Units.ext
    simp [Matrix.mul_apply, Fin.sum_univ_two, h]
  unfold upperRatio
  rw [h0, h1]
  simp only [mul_inv_rev]
  ac_rfl

 lemma upperRatio_same (A B : AdelicMatrixGroup F) (h : A 1 0 = 0)
    (k : B 1 0 = 0)
    (he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B) :
    upperRatio F A h = upperRatio F B k := by
  obtain ⟨s, hs, rfl⟩ := (QuotientGroup.mk'_eq_mk' _).mp he
  obtain ⟨u, rfl⟩ := hs
  have h0 : (KPGlobalTorusMatrixCertificates.diagonal_units
      (A * Matrix.GeneralLinearGroup.scalar (Fin 2) u) k).1.unit =
      (KPGlobalTorusMatrixCertificates.diagonal_units A h).1.unit * u := by
    apply Units.ext
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar, Matrix.diagonal]
  have h1 : (KPGlobalTorusMatrixCertificates.diagonal_units
      (A * Matrix.GeneralLinearGroup.scalar (Fin 2) u) k).2.unit =
      (KPGlobalTorusMatrixCertificates.diagonal_units A h).2.unit * u := by
    apply Units.ext
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar, Matrix.diagonal]
  unfold upperRatio
  rw [h0, h1]
  simp [mul_inv_rev, mul_assoc]

 def borelRatio : ordinaryBorel F →* Ideles F where
  toFun b := upperRatio F (Classical.choose b.property)
    (Classical.choose_spec b.property).2
  map_one' := by
    let A := Classical.choose (1 : ordinaryBorel F).property
    have h := Classical.choose_spec (1 : ordinaryBorel F).property
    change upperRatio F A h.2 = 1
    have he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
        QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) 1 := by
      exact h.1.trans (map_one _).symm
    rw [upperRatio_same F A 1 h.2 (by simp) he]
    apply Units.ext
    simp [upperRatio]
  map_mul' := by
    intro t u
    let A := Classical.choose t.property
    let B := Classical.choose u.property
    let C := Classical.choose (t * u).property
    have hA := Classical.choose_spec t.property
    have hB := Classical.choose_spec u.property
    have hC := Classical.choose_spec (t * u).property
    change upperRatio F C hC.2 = upperRatio F A hA.2 * upperRatio F B hB.2
    have h10 : (A * B) 1 0 = 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, show A 1 0 = 0 from hA.2,
        show B 1 0 = 0 from hB.2]
    have he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) C =
        QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) (A * B) := by
      rw [map_mul, hA.1, hB.1]; exact hC.1
    rw [upperRatio_same F C (A * B) hC.2 h10 he]
    exact upperRatio_mul F A B hA.2 hB.2 h10

private lemma borelRatio_formula (b : ordinaryBorel F) (A : AdelicMatrixGroup F)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = b.val)
    (h10 : A 1 0 = 0) : borelRatio F b = upperRatio F A h10 := by
  exact upperRatio_same F _ A (Classical.choose_spec b.property).2 h10
    ((Classical.choose_spec b.property).1.trans hA.symm)

private lemma preimage_upper (A : AdelicMatrixGroup F)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A ∈
      ordinaryBorel F) : A 1 0 = 0 := by
  obtain ⟨B, hB, h10⟩ := hA
  rw [QuotientGroup.mk'_eq_mk'] at hB
  obtain ⟨z, hz, he⟩ := hB
  obtain ⟨u, rfl⟩ := hz
  rw [← he]
  simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, h10]

private lemma ordinaryBorel_closed : IsClosed (ordinaryBorel F :
    Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F)) := by
  apply (QuotientGroup.isQuotientMap_mk (N := KPAdelicCoverRestrictedProduct.scalarSubgroup F)).isClosed_preimage.mp
  have he : (QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)) ⁻¹'
      (ordinaryBorel F : Set _) = {A : AdelicMatrixGroup F | A 1 0 = 0} := by
    ext A
    exact ⟨preimage_upper F A, fun h => ⟨A, rfl, h⟩⟩
  change IsClosed ((QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)) ⁻¹'
    (ordinaryBorel F : Set _))
  rw [he]
  exact isClosed_eq ((continuous_apply 0).comp ((continuous_apply 1).comp
    (Units.continuous_val : Continuous (fun A : AdelicMatrixGroup F => A.val)))) continuous_const

private lemma upper_inverse00 (A : AdelicMatrixGroup F) (h10 : A 1 0 = 0) :
    (KPGlobalTorusMatrixCertificates.diagonal_units A h10).1.unit⁻¹.val = A⁻¹ 0 0 := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) (KPGlobalTorusFunctionData.Adeles F) => B 0 0) A.inv_mul
  have hi := KPGlobalTorusMatrixCertificates.inv10 A h10
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, h10, mul_zero, add_zero,
    if_pos rfl] at h
  change A⁻¹ 0 0 * A 0 0 = 1 at h
  let u := (KPGlobalTorusMatrixCertificates.diagonal_units A h10).1.unit
  have hu : (u : KPGlobalTorusFunctionData.Adeles F) = A 0 0 := IsUnit.unit_spec _
  calc
    _ = (u⁻¹ : Ideles F).val * 1 := (mul_one _).symm
    _ = (u⁻¹ : Ideles F).val * (A⁻¹ 0 0 * A 0 0) := by rw [h]
    _ = A⁻¹ 0 0 := by rw [← hu]; simp [← mul_assoc, mul_comm]

private lemma upper_inverse11 (A : AdelicMatrixGroup F) (h10 : A 1 0 = 0) :
    (KPGlobalTorusMatrixCertificates.diagonal_units A h10).2.unit⁻¹.val = A⁻¹ 1 1 := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) (KPGlobalTorusFunctionData.Adeles F) => B 1 1) A.mul_inv
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, h10, zero_mul, zero_add,
    if_pos rfl] at h
  change A 1 1 * A⁻¹ 1 1 = 1 at h
  let u := (KPGlobalTorusMatrixCertificates.diagonal_units A h10).2.unit
  have hu : (u : KPGlobalTorusFunctionData.Adeles F) = A 1 1 := IsUnit.unit_spec _
  calc
    _ = (u⁻¹ : Ideles F).val * 1 := (mul_one _).symm
    _ = (u⁻¹ : Ideles F).val * (A 1 1 * A⁻¹ 1 1) := by rw [h]
    _ = A⁻¹ 1 1 := by rw [← hu]; simp [← mul_assoc]

private lemma borelRatio_continuous : Continuous (borelRatio F) := by
  let q := QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
  let S := (ordinaryBorel F : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F))
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  apply (hq.restrictPreimage S).isQuotientMap.continuous_iff.mpr
  let u (A : q ⁻¹' S) := (KPGlobalTorusMatrixCertificates.diagonal_units A.val
    (preimage_upper F A.val A.property)).1.unit
  let w (A : q ⁻¹' S) := (KPGlobalTorusMatrixCertificates.diagonal_units A.val
    (preimage_upper F A.val A.property)).2.unit
  have hu : Continuous u := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun A : q ⁻¹' S => (u A).val)
      have he : (fun A : q ⁻¹' S => (u A).val) = fun A => A.val 0 0 := by
        funext A; exact IsUnit.unit_spec _
      rw [he]
      exact ((continuous_apply 0).comp ((continuous_apply 0).comp
        (Units.continuous_val : Continuous (fun A : AdelicMatrixGroup F => A.val)))).comp continuous_subtype_val
    · have he : (fun A : q ⁻¹' S => (u A)⁻¹.val) = fun A => A.val⁻¹ 0 0 := by
        funext A; exact upper_inverse00 F A.val (preimage_upper F A.val A.property)
      change Continuous (fun A : q ⁻¹' S => (u A)⁻¹.val)
      rw [he]
      exact ((continuous_apply 0).comp ((continuous_apply 0).comp
        (Units.continuous_coe_inv : Continuous (fun A : AdelicMatrixGroup F => A⁻¹.val)))).comp continuous_subtype_val
  have hw : Continuous w := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun A : q ⁻¹' S => (w A).val)
      have he : (fun A : q ⁻¹' S => (w A).val) = fun A => A.val 1 1 := by
        funext A; exact IsUnit.unit_spec _
      rw [he]
      exact ((continuous_apply 1).comp ((continuous_apply 1).comp
        (Units.continuous_val : Continuous (fun A : AdelicMatrixGroup F => A.val)))).comp continuous_subtype_val
    · have he : (fun A : q ⁻¹' S => (w A)⁻¹.val) = fun A => A.val⁻¹ 1 1 := by
        funext A; exact upper_inverse11 F A.val (preimage_upper F A.val A.property)
      change Continuous (fun A : q ⁻¹' S => (w A)⁻¹.val)
      rw [he]
      exact ((continuous_apply 1).comp ((continuous_apply 1).comp
        (Units.continuous_coe_inv : Continuous (fun A : AdelicMatrixGroup F => A⁻¹.val)))).comp continuous_subtype_val
  have he : (borelRatio F) ∘ S.restrictPreimage q = fun A => u A * (w A)⁻¹ := by
    funext A
    exact borelRatio_formula F _ A.val rfl (preimage_upper F A.val A.property)
  rw [he]
  exact hu.mul hw.inv

private lemma ideleAbs_continuous : Continuous (KPGlobalTorusFunctionData.ideleAbs F) := by
  have hfinite : Continuous (FiniteIdeleGroup.absoluteNorm (K := F)) := by
    apply continuous_of_continuousAt_one
    apply (continuousAt_const (y := (1 : ℝ≥0ˣ))).congr_of_eventuallyEq
    have ho : IsOpen (FiniteIdeleGroup.integralSubgroup (K := F) :
        Set (FiniteIdeleGroup F)) := by
      simpa only [Finset.coe_empty, FiniteIdeleGroup.supportedAt_empty] using
        (FiniteIdeleGroup.isOpen_supportedAt (K := F) ∅)
    filter_upwards [ho.mem_nhds (Subgroup.one_mem _)] with a ha
    exact IdeleGroup.finite_absoluteNorm_eq_one_of_integral a ha
  have hidele : Continuous (IdeleGroup.absoluteNorm (K := F)) :=
    (hfinite.comp continuous_snd).mul
      ((InfiniteIdeleGroup.continuous_archimedeanNorm.comp continuous_fst).inv)
  exact (hidele.comp (IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm.continuous).inv

private lemma compact_positive_hom {H : Type*} [Group H] [TopologicalSpace H]
    [CompactSpace H] (f : H →* (ℝ≥0)ˣ) (hf : Continuous f) (a : H) : f a = 1 := by
  have hb := (isCompact_univ.image (Units.continuous_val.comp hf)).bddAbove
  obtain ⟨M, hM⟩ := hb
  have hle (b : H) : (f b : ℝ≥0) ≤ 1 := by
    by_contra hn
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (lt_of_not_ge hn)
    have hm : ((f b : ℝ≥0) ^ n) ≤ M := by
      have h := hM (Set.mem_image_of_mem (fun b : H => (f b : ℝ≥0)) (Set.mem_univ (b ^ n)))
      simpa only [map_pow, Units.val_pow_eq_pow_val] using h
    exact (not_lt_of_ge hm) hn
  apply Units.ext
  change (f a : ℝ≥0) = 1
  apply le_antisymm (hle a)
  have h := mul_le_mul_of_nonneg_left (hle a⁻¹) (show (0 : ℝ≥0) ≤ (f a : ℝ≥0) from zero_le)
  simpa only [map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] using h

private lemma root_matrix_entries (x : KPGlobalTorusFunctionData.Adeles F) :
    let A := KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ (KPGlobalTorusFunctionData.rootTuple F ζ hζ x)
    A 1 0 = 0 ∧ A 0 0 = 1 ∧ A 1 1 = 1 := by
  constructor
  · apply Prod.ext
    · funext w; rfl
    · apply RestrictedProduct.ext; intro q; rfl
  constructor
  · apply Prod.ext
    · funext w; rfl
    · apply RestrictedProduct.ext; intro q; rfl
  · apply Prod.ext
    · funext w; rfl
    · apply RestrictedProduct.ext; intro q; rfl

 def coveredRatio : KPGlobalTorusFunctionData.borel F ζ hζ →* Ideles F :=
  (borelRatio F).comp ((KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).restrict
    (fun b hb => hb))

private lemma coveredRatio_continuous : Continuous (coveredRatio F ζ hζ) := by
  exact (borelRatio_continuous F).comp
    (((KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous.comp
      continuous_subtype_val).subtype_mk (fun b => b.property))

private lemma torus_mem_borel (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    t.val ∈ KPGlobalTorusFunctionData.borel F ζ hζ := by
  obtain ⟨A, he, h10, h01⟩ := t.property
  exact ⟨A, he, h10⟩

private lemma coveredRatio_torus (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    coveredRatio F ζ hζ ⟨t.val, torus_mem_borel F ζ hζ t⟩ = KPGlobalTorusFunctionData.p F ζ hζ t := by
  obtain ⟨A, he, h10, h01⟩ := t.property
  change borelRatio F _ = KPGlobalTorusFunctionData.torusRatio F _
  rw [borelRatio_formula F _ A he h10]
  apply Units.ext
  exact (KPGlobalTorusFunctionData.ratio_formula F _ A he h10 h01).symm

private lemma root_mem_borel (x : KPGlobalTorusFunctionData.Adeles F) :
    KPGlobalTorusFunctionData.N F ζ hζ x ∈ KPGlobalTorusFunctionData.borel F ζ hζ := by
  exact ⟨KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
    (KPGlobalTorusFunctionData.rootTuple F ζ hζ x), rfl, (root_matrix_entries F ζ hζ x).1⟩

private lemma coveredRatio_root (x : KPGlobalTorusFunctionData.Adeles F) :
    coveredRatio F ζ hζ ⟨KPGlobalTorusFunctionData.N F ζ hζ x, root_mem_borel F ζ hζ x⟩ = 1 := by
  change borelRatio F _ = 1
  rw [borelRatio_formula F _ (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
    (KPGlobalTorusFunctionData.rootTuple F ζ hζ x)) rfl (root_matrix_entries F ζ hζ x).1]
  apply Units.ext
  simp only [upperRatio, Units.val_mul, Units.val_one]
  have h0 : (KPGlobalTorusMatrixCertificates.diagonal_units _ (root_matrix_entries F ζ hζ x).1).1.unit = 1 := by
    apply Units.ext
    exact (IsUnit.unit_spec _).trans (root_matrix_entries F ζ hζ x).2.1
  have h1 : (KPGlobalTorusMatrixCertificates.diagonal_units _ (root_matrix_entries F ζ hζ x).1).2.unit = 1 := by
    apply Units.ext
    exact (IsUnit.unit_spec _).trans (root_matrix_entries F ζ hζ x).2.2
  rw [h0, h1]
  simp

theorem compact_overlap (K : Subgroup (G F ζ hζ))
    (hK : IsCompact (K : Set (G F ζ hζ)))
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F)
    (htx : t.val * KPGlobalTorusFunctionData.N F ζ hζ x ∈ K) :
    KPGlobalTorusFunctionData.delta F ζ hζ t = 1 := by
  let B := KPGlobalTorusFunctionData.borel F ζ hζ
  let L := K ⊓ B
  have hB : IsClosed (B : Set (G F ζ hζ)) :=
    (ordinaryBorel_closed F).preimage
      (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous
  have hL : IsCompact (L : Set (G F ζ hζ)) := hK.inter_right hB
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let r : L →* Ideles F := (coveredRatio F ζ hζ).comp
    (Subgroup.inclusion (show L ≤ B from inf_le_right))
  have hr : Continuous r := (coveredRatio_continuous F ζ hζ).comp
    (continuous_subtype_val.subtype_mk (fun a => a.property.2))
  let d : L →* (ℝ≥0)ˣ := (KPGlobalTorusFunctionData.ideleAbs F).comp r
  have hd : Continuous d := (ideleAbs_continuous F).comp hr
  let tb : B := ⟨t.val, torus_mem_borel F ζ hζ t⟩
  let nb : B := ⟨KPGlobalTorusFunctionData.N F ζ hζ x, root_mem_borel F ζ hζ x⟩
  let a : L := ⟨t.val * KPGlobalTorusFunctionData.N F ζ hζ x, htx, B.mul_mem tb.property nb.property⟩
  have h := compact_positive_hom d hd a
  change KPGlobalTorusFunctionData.ideleAbs F
    (coveredRatio F ζ hζ (tb * nb)) = 1 at h
  rw [map_mul, coveredRatio_torus, coveredRatio_root, mul_one] at h
  exact h

def literalIwasawa (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) :
    KPGlobalTorusBorelTwistCompatibility.IwasawaData F ζ hζ where
  K := K
  compact := hK.1
  decomposition := hK.2.1
  overlap := compact_overlap F ζ hζ K hK.1
end DedekindZetaZeroFree.KPLiteralChamber

end

end
