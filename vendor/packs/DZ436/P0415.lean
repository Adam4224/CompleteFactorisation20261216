-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0407
public import DZ436.P0385
public import DZ436.P0409
public import DZ436.P0247
public import DZ436.P0284

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Complex.SchwartzQuadraticOperatorKernel
section








namespace DedekindZetaZeroFree.ComplexWeil

noncomputable section
open MeasureTheory Filter
open scoped Topology

private theorem psi_add (β t₁ t₂ : ℂ) : psi β (t₁ + t₂) = psi β t₁ * psi β t₂ := by
  have h : ((2 * Real.pi * (β * (t₁ + t₂)).re : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (β * t₁).re : ℝ) : ℂ) * Complex.I +
        ((2 * Real.pi * (β * t₂).re : ℝ) : ℂ) * Complex.I := by
    rw [mul_add, Complex.add_re]
    push_cast
    ring
  unfold psi
  rw [h, Complex.exp_add]

private theorem psi_quadratic_split (β a y z : ℂ) (ha : a ≠ 0) :
    psi β (-(y + z) ^ 2 / (4 * a)) =
      psi β (-y ^ 2 / (4 * a)) * psi β (-z ^ 2 / (4 * a)) *
        psi β (-z * (y / (2 * a))) := by
  have h : -(y + z) ^ 2 / (4 * a) =
      -y ^ 2 / (4 * a) + (-z ^ 2 / (4 * a) + -z * (y / (2 * a))) := by
    field_simp
    ring
  rw [h, psi_add, psi_add]
  ring

theorem FT_M_FT_schwartz (β a : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0)
    (f : SchwartzMap ℂ ℂ) (y : ℂ) :
    FT β (fun x : ℂ => psi β (a * x ^ 2) * FT β (⇑f) x) y =
      (1 / (2 * ‖a‖) : ℝ) * psi β (-y ^ 2 / (4 * a)) *
        FT β (fun z : ℂ => psi β (-z ^ 2 / (4 * a)) * f z) (y / (2 * a)) := by

  have hA : FT β (fun x : ℂ => psi β (a * x ^ 2) * FT β (⇑f) x) y
      = F β (M β a (F β (⇑f))) y := by
    rw [FT_eq_F]
    congr 1
    funext x
    rw [FT_eq_F]
    rfl

  have hC : F β (M β a (F β (⇑f))) y
      = ∫ z : ℂ, f z * ((1 / (2 * ‖a‖) : ℝ) : ℂ) *
          psi β (-(y + z) ^ 2 / (4 * a)) ∂mu β := by
    have h1 : Tendsto (fun ε : ℝ => F β (fun x : ℂ =>
        Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) *
          F β (⇑f) x) y)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (F β (M β a (F β (⇑f))) y)) :=
      tendsto_F_damped_M_F β a hβ ha f y
    have h2 : Tendsto (fun ε : ℝ => F β (fun x : ℂ =>
        Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) *
          F β (⇑f) x) y)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ z : ℂ, f z * ((1 / (2 * ‖a‖) : ℝ) : ℂ) *
          psi β (-(y + z) ^ 2 / (4 * a)) ∂mu β)) := by
      refine (tendsto_integral_schwartz_mul_K β a hβ ha f y).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (F_damped_M_F_eq_integral_K β a hβ ha ε hε f y).symm
    exact tendsto_nhds_unique h1 h2

  have hB : (1 / (2 * ‖a‖) : ℝ) * psi β (-y ^ 2 / (4 * a)) *
        FT β (fun z : ℂ => psi β (-z ^ 2 / (4 * a)) * f z) (y / (2 * a))
      = ∫ z : ℂ, f z * ((1 / (2 * ‖a‖) : ℝ) : ℂ) *
          psi β (-(y + z) ^ 2 / (4 * a)) ∂mu β := by
    have hinner : ∫ z : ℂ, f z * ((1 / (2 * ‖a‖) : ℝ) : ℂ) *
          psi β (-(y + z) ^ 2 / (4 * a)) ∂(volume : Measure ℂ)
        = ((1 / (2 * ‖a‖) : ℝ) : ℂ) * psi β (-y ^ 2 / (4 * a)) *
            ∫ z : ℂ, (psi β (-z ^ 2 / (4 * a)) * f z) *
              psi β (-z * (y / (2 * a))) ∂(volume : Measure ℂ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [psi_quadratic_split β a y z ha]
      ring
    simp only [FT]
    rw [mu, integral_smul_measure, ENNReal.toReal_ofReal (norm_nonneg β), hinner]
    simp only [Complex.real_smul]
    ring
  rw [hA, hC, hB]

end
end DedekindZetaZeroFree.ComplexWeil

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Complex.CompletionTraceOperatorKernel
section







noncomputable section

open scoped NumberField Classical

open NumberField MeasureTheory

namespace DedekindZetaZeroFree.SArithmeticData

variable (F : Type) [Field F] [NumberField F]

instance adapterCompletionMeasurable (v : InfinitePlace F) :
    MeasurableSpace v.Completion := borel _

instance adapterCompletionBorel (v : InfinitePlace F) :
    BorelSpace v.Completion := ⟨rfl⟩

end DedekindZetaZeroFree.SArithmeticData

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Complex.QuadraticKernelAndPhase
section






noncomputable section
open Filter NumberField
open scoped Topology

namespace DedekindZetaZeroFree.ComplexWeil

theorem F_M_F_quadratic_kernel (β a : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0)
    (f : SchwartzMap ℂ ℂ) (y : ℂ) :
    F β (M β a (F β (⇑f))) y =
      ((1 / (2 * ‖a‖) : ℝ) : ℂ) * psi β (-y ^ 2 / (4 * a)) *
        F β (M β (-1 / (4 * a)) (⇑f)) (y / (2 * a)) := by
  have h := FT_M_FT_schwartz β a hβ ha f y
  have hL : F β (M β a (F β (⇑f))) y =
      FT β (fun x : ℂ => psi β (a * x ^ 2) * FT β (⇑f) x) y := by
    rw [FT_eq_F]
    congr 1
    funext x
    rw [M, FT_eq_F]
  have hR : F β (M β (-1 / (4 * a)) (⇑f)) (y / (2 * a)) =
      FT β (fun z : ℂ => psi β (-z ^ 2 / (4 * a)) * f z) (y / (2 * a)) := by
    rw [FT_eq_F]
    congr 1
    funext z
    rw [M, show (-1 / (4 * a)) * z ^ 2 = -z ^ 2 / (4 * a) by ring]
  rw [hL, hR]
  exact h

end DedekindZetaZeroFree.ComplexWeil

namespace DedekindZetaZeroFree.SArithmeticData

theorem complexWeilPhase_eq_one
    {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
    (w : InfinitePlace F) (a : w.Completionˣ) : A.complexWeilPhase w a = 1 := by
  simp [complexWeilPhase, complexGamma]

end DedekindZetaZeroFree.SArithmeticData

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.TensorConvolutionApproximation
section






section

noncomputable section

namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity

open scoped ContDiff Topology
open Filter

private theorem cutoff_derivative_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : SchwartzMap E ℝ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (fun x => u (a • x) - 1) x‖ ≤
      SchwartzMap.seminorm ℝ 0 i u + 1 := by
  have hu : ContDiff ℝ (i : ℕ∞ω) (fun x => u (a • x)) :=
    (u.smooth i).comp (contDiff_id.const_smul a)
  have hc : ‖iteratedFDeriv ℝ i (fun _ : E => (1 : ℝ)) x‖ ≤ 1 := by
    cases i with
    | zero => simp
    | succ i => simp [iteratedFDeriv_succ_const]
  calc
    _ ≤ ‖iteratedFDeriv ℝ i (fun x => u (a • x)) x‖ +
        ‖iteratedFDeriv ℝ i (fun _ : E => (1 : ℝ)) x‖ := by
      change ‖iteratedFDeriv ℝ i ((fun x => u (a • x)) - (fun _ => (1 : ℝ))) x‖ ≤ _
      rw [iteratedFDeriv_sub_apply hu.contDiffAt (contDiffAt_const (c := (1 : ℝ)))]
      exact norm_sub_le _ _
    _ ≤ SchwartzMap.seminorm ℝ 0 i u + 1 := by
      apply add_le_add _ hc
      rw [iteratedFDeriv_comp_const_smul a (u.smooth i), norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha i)]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ ha ha') (norm_nonneg _)).trans
        (by simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ u i (a • x))

private theorem cutoff_error_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : SchwartzMap E ℝ)
    (hu : ∀ x : E, ‖x‖ < 1 → (u : E → ℝ) =ᶠ[𝓝 x] (fun _ => 1))
    (f g : SchwartzMap E F) (R : ℝ) (hR : 1 ≤ R)
    (hg : ∀ x, g x = u (R⁻¹ • x) • f x) (k n : ℕ) :
    SchwartzMap.seminorm ℝ k n (g - f) ≤
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (SchwartzMap.seminorm ℝ 0 i u + 1) *
          SchwartzMap.seminorm ℝ (k + 1) (n - i) f) / R := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hs : ContDiff ℝ (n : ℕ∞ω) (fun x => u (R⁻¹ • x) - 1) :=
    ((u.smooth n).comp (contDiff_id.const_smul _)).sub contDiff_const
  have he : (g - f : SchwartzMap E F) =
      (fun x => (u (R⁻¹ • x) - 1) • f x) := by
    ext x
    simp [hg, sub_smul]
  apply SchwartzMap.seminorm_le_bound ℝ k n (g - f) (by positivity)
  intro x
  rw [he]
  by_cases hx : ‖x‖ < R
  · have hx' : ‖R⁻¹ • x‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRp)]
      rw [← div_eq_inv_mul, div_lt_one hRp]
      exact hx
    have hv := (hu (R⁻¹ • x) hx').comp_tendsto
      ((continuous_id.const_smul (R⁻¹)).tendsto x)
    have hz : (fun y => (u (R⁻¹ • y) - 1) • f y) =ᶠ[𝓝 x] (fun _ => 0) :=
      hv.mono (fun y hy => by
        change u (R⁻¹ • y) = 1 at hy
        simp [hy])
    rw [(hz.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    simp
    positivity
  · have hxR : R ≤ ‖x‖ := le_of_not_gt hx
    have hd (j : ℕ) : ‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖ ≤
        SchwartzMap.seminorm ℝ (k + 1) j f / R := by
      apply (le_div_iff₀ hRp).mpr
      calc
        _ ≤ (‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖) * ‖x‖ := by
          gcongr
        _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ j f x‖ := by ring
        _ ≤ _ := SchwartzMap.le_seminorm ℝ (k + 1) j f x
    calc
      _ ≤ ‖x‖ ^ k * (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => u (R⁻¹ • y) - 1) x‖ *
            ‖iteratedFDeriv ℝ (n - i) f x‖) := by
        gcongr
        exact norm_iteratedFDeriv_smul_le hs (f.smooth n) x le_rfl
      _ ≤ _ := by
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_le_sum
        intro i hi
        have hb := cutoff_derivative_bound u R⁻¹ (inv_nonneg.mpr hRp.le)
          ((inv_le_one₀ hRp).mpr hR) i x
        calc
          _ = (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => u (R⁻¹ • y) - 1) x‖ *
              (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) f x‖) := by ring
          _ ≤ (n.choose i : ℝ) * (SchwartzMap.seminorm ℝ 0 i u + 1) *
              (SchwartzMap.seminorm ℝ (k + 1) (n - i) f / R) := by
            gcongr
            exact hd (n - i)
          _ = _ := by ring

theorem compactSupport_dense (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Dense {f : SchwartzMap E F | HasCompactSupport (f : E → F)} := by
  intro f
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let u : SchwartzMap E ℝ := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hu : ∀ x : E, ‖x‖ < 1 → (u : E → ℝ) =ᶠ[𝓝 x] (fun _ => 1) := by
    intro x hx
    exact b.eventuallyEq_one_of_mem_ball (by simpa [b, dist_zero_right] using hx)
  have hc (m : ℕ) : HasCompactSupport (fun x : E => u (((m : ℝ) + 1)⁻¹ • x)) := by
    have hm : ((m : ℝ) + 1)⁻¹ ≠ 0 := by positivity
    exact b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero _ hm)
  have hs (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
      u (((m : ℝ) + 1)⁻¹ • x) • f x) :=
    ((u.smooth ⊤).comp (contDiff_id.const_smul _)).smul (f.smooth ⊤)
  let g (m : ℕ) : SchwartzMap E F := ((hc m).smul_right).toSchwartzMap (hs m)
  have hg (m : ℕ) (x : E) : g m x = u (((m : ℝ) + 1)⁻¹ • x) • f x := rfl
  have ht : Tendsto g atTop (𝓝 f) := by
    apply (schwartz_withSeminorms ℝ E F).tendsto_nhds g f |>.mpr
    rintro ⟨k, n⟩ ε hε
    let C := ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * (SchwartzMap.seminorm ℝ 0 i u + 1) *
        SchwartzMap.seminorm ℝ (k + 1) (n - i) f
    have hlim : Tendsto (fun m : ℕ => C / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := C)).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with m hm
    exact (cutoff_error_bound u hu f (g m) ((m : ℝ) + 1) (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
      (hg m) k n).trans_lt hm
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun m => (hc m).smul_right)

end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity

theorem mem_closure_of_fixedSupport_derivative_approximation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set (SchwartzMap E F)) (f : SchwartzMap E F)
    (R : ℝ) (hR : 1 ≤ R)
    (hf : Function.support (f : E → F) ⊆ Metric.closedBall 0 R)
    (happrox : ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ t : SchwartzMap E F, t ∈ S ∧
        Function.support (t : E → F) ⊆ Metric.closedBall 0 R ∧
        ∀ n ≤ N, ∀ x : E,
          ‖iteratedFDeriv ℝ n (fun z => t z - f z) x‖ < ε) :
    f ∈ closure S := by
  classical
  refine (mem_closure_iff_nhds_basis
    (schwartz_withSeminorms ℝ E F).hasBasis_ball).2 ?_
  rintro ⟨s, δ⟩ hδ
  let K := s.sup (fun i : ℕ × ℕ => i.1)
  let N := s.sup (fun i : ℕ × ℕ => i.2)
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hC : 0 < R ^ K := pow_pos hRp _
  let ε := δ / (2 * R ^ K)
  have hε : 0 < ε := div_pos hδ (mul_pos (by norm_num) hC)
  obtain ⟨t, ht, htR, htapprox⟩ := happrox N ε hε
  refine ⟨t, ht, ?_⟩
  rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hδ]
  simp only [Set.mem_iInter]
  intro i hi
  rw [Seminorm.mem_ball]
  change SchwartzMap.seminorm ℝ i.1 i.2 (t - f) < δ
  have hiK : i.1 ≤ K := Finset.le_sup hi
  have hiN : i.2 ≤ N := Finset.le_sup hi
  have hsupp : Function.support (fun z => t z - f z) ⊆ Metric.closedBall 0 R := by
    intro x hx
    by_contra hxR
    have htx : t x = 0 := Function.notMem_support.mp (fun h => hxR (htR h))
    have hfx : f x = 0 := Function.notMem_support.mp (fun h => hxR (hf h))
    exact hx (by simp [htx, hfx])
  have hdsupp : Function.support (iteratedFDeriv ℝ i.2 (fun z => t z - f z)) ⊆
      Metric.closedBall 0 R :=
    (support_iteratedFDeriv_subset i.2).trans (closure_minimal hsupp Metric.isClosed_closedBall)
  have hbound : SchwartzMap.seminorm ℝ i.1 i.2 (t - f) ≤ R ^ K * ε := by
    apply SchwartzMap.seminorm_le_bound ℝ _ _ _ (le_of_lt (mul_pos hC hε))
    intro x
    change ‖x‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 (fun z => t z - f z) x‖ ≤ R ^ K * ε
    by_cases hx : x ∈ Metric.closedBall 0 R
    · have hxR : ‖x‖ ≤ R := by simpa using hx
      have hp : ‖x‖ ^ i.1 ≤ R ^ K :=
        (pow_le_pow_left₀ (norm_nonneg _) hxR _).trans (pow_le_pow_right₀ hR hiK)
      exact mul_le_mul hp (le_of_lt (htapprox i.2 hiN x)) (norm_nonneg _) (le_of_lt hC)
    · have hd : iteratedFDeriv ℝ i.2 (fun z => t z - f z) x = 0 :=
        Function.notMem_support.mp (fun h => hx (hdsupp h))
      simp only [hd, norm_zero, mul_zero]
      exact le_of_lt (mul_pos hC hε)
  have hsmall : R ^ K * ε < δ := by
    dsimp [ε]
    field_simp
    linarith
  exact lt_of_le_of_lt hbound hsmall

end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity

end

end

section

noncomputable section
open scoped Classical Convolution
open ContinuousLinearMap
open MeasureTheory

namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity.ProductConvolution.JetQuadrature

set_option maxHeartbeats 1000000 in

theorem convolution_jet_integral
    (ι : Type*) [Fintype ι] (f k s : SchwartzMap (ι → ℂ) ℂ)
    (hf : HasCompactSupport (f : (ι → ℂ) → ℂ))
    (hk : HasCompactSupport (k : (ι → ℂ) → ℂ))
    (hs : ∀ x, s x = ∫ y : ι → ℂ, f y * k (x - y))
    (n : ℕ) (x : ι → ℂ) :
    iteratedFDeriv ℝ n (s : (ι → ℂ) → ℂ) x =
      ∫ y : ι → ℂ, f y • iteratedFDeriv ℝ n (k : (ι → ℂ) → ℂ) (x - y) := by
  induction n generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, hs]
    calc
      _ = ∫ y : ι → ℂ, (continuousMultilinearCurryFin0 ℝ (ι → ℂ) ℂ).symm
          (f y * k (x-y)) :=
        ((continuousMultilinearCurryFin0 ℝ (ι → ℂ) ℂ).symm.toLinearIsometry.integral_comp_comm _).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with y
        ext m
        simp
  | succ n ih =>
    let L : ℂ →L[ℝ] (ContinuousMultilinearMap ℝ (fun _ : Fin n => ι → ℂ) ℂ) →L[ℝ]
        (ContinuousMultilinearMap ℝ (fun _ : Fin n => ι → ℂ) ℂ) := lsmul ℝ ℂ
    have heq : iteratedFDeriv ℝ n (s : (ι → ℂ) → ℂ) =
        ((f : (ι → ℂ) → ℂ) ⋆[L] iteratedFDeriv ℝ n (k : (ι → ℂ) → ℂ)) := by
      funext z
      exact ih z
    have hg : ContDiff ℝ 1 (iteratedFDeriv ℝ n (k : (ι → ℂ) → ℂ)) :=
      (k.smooth (n+1)).iteratedFDeriv_right (by norm_cast; omega)
    have hd := ((hk.iteratedFDeriv n).hasFDerivAt_convolution_right (μ := volume) L
      f.continuous.locallyIntegrable hg x).fderiv
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq, hd]
    rw [convolution]
    calc
      _ = ∫ y : ι → ℂ, (continuousMultilinearCurryLeftEquiv ℝ (n := n)
          (fun _ : Fin (n+1) => ι → ℂ) ℂ).symm
          ((L.precompR (ι → ℂ)) (f y) (fderiv ℝ (iteratedFDeriv ℝ n (k : (ι → ℂ) → ℂ)) (x-y))) :=
        by
          convert ((continuousMultilinearCurryLeftEquiv ℝ (n := n)
            (fun _ : Fin (n+1) => ι → ℂ) ℂ).symm.toLinearIsometry.integral_comp_comm
            (𝕜 := ℝ) (F := ContinuousMultilinearMap ℝ (fun _ : Fin (n+1) => ι → ℂ) ℂ)
            (μ := volume) (fun y : ι → ℂ => (L.precompR (ι → ℂ)) (f y)
              (fderiv ℝ (iteratedFDeriv ℝ n (k : (ι → ℂ) → ℂ)) (x-y)))).symm <;> rfl
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with y
        ext m
        simp [iteratedFDeriv_succ_apply_left, L]

end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity.ProductConvolution.JetQuadrature

end

end

section

noncomputable section
open scoped Classical Topology BoundedContinuousFunction
open MeasureTheory

namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity.ProductConvolution

namespace JetQuadrature

private theorem integral_approx_span {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : E → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f)
    {S : Set E} (hfS : Function.support f ⊆ S)
    {T : E → V} (hT : Continuous T) {ε : ℝ} (hε : 0 < ε)
    [IsFiniteMeasureOnCompacts (volume : Measure E)] :
    ∃ (m : ℕ) (c : Fin m → ℂ) (y : Fin m → S),
      ‖(∑ j, c j • T (y j)) - ∫ z, f z • T z‖ < ε := by
  let P := Submodule.span ℂ (Set.range (fun z : S => T z))
  let Q := P.topologicalClosure
  have hmem : ∀ z, f z • T z ∈ Q := by
    intro z
    by_cases hz : f z = 0
    · simp [hz]
    · exact Q.smul_mem _ (P.le_topologicalClosure
        (Submodule.subset_span ⟨⟨z, hfS hz⟩, rfl⟩))
  let g : E → Q := fun z => ⟨f z • T z, hmem z⟩
  have hgc : Continuous g := (hfc.smul hT).subtype_mk _
  have hgs : HasCompactSupport g := hfs.mono (by
    intro z hz
    by_contra hz'
    apply hz
    apply Subtype.ext
    simp only [g, not_not, Function.mem_support] at hz' ⊢
    simp [hz'])
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hI : (∫ z, f z • T z) ∈ Q := by
    have he := Q.subtypeL.integral_comp_comm hgi
    change (∫ z, Q.subtypeL (g z)) ∈ Q
    rw [he]
    exact (∫ z, g z).property
  have hc : (∫ z, f z • T z) ∈ closure (P : Set V) := hI
  obtain ⟨v, hv, hvε⟩ := Metric.mem_closure_iff.mp hc ε hε
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  let e := (Fintype.equivFin a.support).symm
  refine ⟨Fintype.card a.support, (fun j => a (e j)), (fun j => e j), ?_⟩
  have heq : (∑ j, a (e j) • T (e j)) = v := by
    rw [← ha]
    change (∑ j, a (e j) • T (e j)) = ∑ z ∈ a.support, a z • T z
    calc
      _ = ∑ z : a.support, a z • T z := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := Finset.sum_coe_sort a.support (fun z => a z • T z)
  rw [heq]
  simpa [dist_eq_norm, norm_sub_rev] using hvε

 def translatedJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : SchwartzMap E ℂ) (n : ℕ) (y : E) :
    E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => iteratedFDeriv ℝ n k (x - y))
    ((k.smooth ⊤).continuous_iteratedFDeriv (by simp) |>.comp (continuous_id.sub continuous_const))
    (SchwartzMap.seminorm ℝ 0 n k)
    (fun x => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ k n (x-y))

private theorem translatedJet_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : SchwartzMap E ℂ) (hk : HasCompactSupport (k : E → ℂ)) (n : ℕ) :
    Continuous (translatedJet k n) := by
  have hu := (hk.iteratedFDeriv n).uniformContinuous_of_continuous
    ((k.smooth ⊤).continuous_iteratedFDeriv (by simp))
  apply Metric.continuous_iff.mpr
  intro y ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun z hz => ?_⟩
  apply lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).mpr ?_) (half_lt_self hε)
  intro x
  apply (hd ?_).le
  simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using hz

theorem uniform_translated_jet_quadrature
    (ι : Type*) [Fintype ι] (f k : SchwartzMap (ι → ℂ) ℂ)
    (r : ℝ) (hr : 0 ≤ r)
    (hf : Function.support (f : (ι → ℂ) → ℂ) ⊆ Metric.closedBall 0 r)
    (hk : HasCompactSupport (k : (ι → ℂ) → ℂ))
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (y : Fin m → ι → ℂ),
      (∀ j, y j ∈ Metric.closedBall 0 r) ∧
      ∀ n ≤ N, ∀ x : ι → ℂ,
        ‖(∑ j, c j • iteratedFDeriv ℝ n (k : (ι → ℂ) → ℂ) (x - y j)) -
          ∫ y : ι → ℂ, f y • iteratedFDeriv ℝ n (k : (ι → ℂ) → ℂ) (x - y)‖ < ε := by
  let E := ι → ℂ
  let V := (n : Fin (N+1)) → E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin n.val => E) ℂ
  letI : NormedAddCommGroup V := Pi.normedAddCommGroup
  letI : NormedSpace ℂ V := Pi.normedSpace
  let T : E → V := fun y n => translatedJet k n y
  have hT : Continuous T := continuous_pi (fun n => translatedJet_continuous k hk n)
  have hfs : HasCompactSupport (f : E → ℂ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) hf
  obtain ⟨m, c, y, hq⟩ := integral_approx_span (T := T) f.continuous hfs hf hT hε
  refine ⟨m, c, (fun j => y j), (fun j => (y j).property), ?_⟩
  intro n hn x
  let nn : Fin (N+1) := ⟨n, by omega⟩
  let L : V →L[ℂ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ x).comp (ContinuousLinearMap.proj nn)
  have hi : Integrable (fun z : E => (f z • T z : V)) :=
    (f.continuous.smul hT).integrable_of_hasCompactSupport hfs.smul_right
  have he := L.integral_comp_comm hi
  have hbound := (BoundedContinuousFunction.norm_coe_le_norm
    (((∑ j, c j • T (y j)) - ∫ z, f z • T z) nn) x).trans
    (norm_le_pi_norm ((∑ j, c j • T (y j)) - ∫ z, f z • T z) nn)
  have hs : L (∑ j, c j • T (y j)) =
      ∑ j, c j • iteratedFDeriv ℝ n k (x - (y j : E)) := by
    simp only [map_sum, map_smul]
    rfl
  have hint : L (∫ z, f z • T z) =
      ∫ z, f z • iteratedFDeriv ℝ n k (x-z) := by
    rw [← he]
    congr 1
  change ‖L ((∑ j, c j • T (y j)) - ∫ z, f z • T z)‖ ≤ _ at hbound
  rw [map_sub, hs, hint] at hbound
  exact hbound.trans_lt hq

end JetQuadrature

end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity.ProductConvolution

end

end

section

noncomputable section
open scoped Classical

namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity.ProductConvolution.JetQuadrature

theorem finite_translate_sum_jet
    (ι : Type*) [Fintype ι] (k s t : SchwartzMap (ι → ℂ) ℂ)
    (m : ℕ) (c : Fin m → ℂ) (y : Fin m → ι → ℂ)
    (ht : ∀ x, t x = ∑ j, c j * k (x - y j))
    (n : ℕ) (x : ι → ℂ) :
    iteratedFDeriv ℝ n (fun z => t z - s z) x =
      (∑ j, c j • iteratedFDeriv ℝ n (k : (ι → ℂ) → ℂ) (x - y j)) -
        iteratedFDeriv ℝ n (s : (ι → ℂ) → ℂ) x := by
  have hfun : (fun z => t z - s z) =
      fun z => (∑ j, c j • k (z - y j)) - s z := by
    funext z
    rw [ht z]
    simp [smul_eq_mul]
  rw [hfun]
  change iteratedFDeriv ℝ n ((fun z => ∑ j, c j • (k : (ι → ℂ) → ℂ) (z - y j)) -
      (s : (ι → ℂ) → ℂ)) x = _
  have hsum_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun z => ∑ j, c j • (k : (ι → ℂ) → ℂ) (z - y j)) := by
    apply ContDiff.sum
    intro j _
    exact (contDiff_const_smul (c j)).comp
      ((k.smooth (⊤ : ℕ∞)).comp (contDiff_id.sub contDiff_const))
  rw [iteratedFDeriv_sub_apply (hsum_smooth.of_le (by simp)).contDiffAt
    ((s.smooth (⊤ : ℕ∞)).of_le (by simp)).contDiffAt]
  congr 1
  rw [iteratedFDeriv_fun_sum_apply]
  · apply Finset.sum_congr rfl
    intro j _
    have hkj : ContDiffAt ℝ n (fun z => (k : (ι → ℂ) → ℂ) (z - y j)) x :=
      (((k.smooth (⊤ : ℕ∞)).comp (contDiff_id.sub contDiff_const)).of_le (by simp)).contDiffAt
    change iteratedFDeriv ℝ n (c j • (fun z => (k : (ι → ℂ) → ℂ) (z - y j))) x = _
    rw [iteratedFDeriv_const_smul_apply (a := c j)
      (f := fun z => (k : (ι → ℂ) → ℂ) (z - y j)) hkj]
    rw [iteratedFDeriv_comp_sub]
  · intro j _
    exact ((contDiff_const_smul (c j) |>.comp
      ((k.smooth (⊤ : ℕ∞)).comp (contDiff_id.sub contDiff_const))).of_le (by simp)).contDiffAt

end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity.ProductConvolution.JetQuadrature

end

end

section

noncomputable section
open scoped Classical Convolution
open ContinuousLinearMap
open MeasureTheory

namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity.ProductConvolution

set_option maxHeartbeats 2000000 in

theorem product_mollification_uniform_derivative_approximation
    (ι : Type*) [Fintype ι] (f : SchwartzMap (ι → ℂ) ℂ)
    (r : ℝ) (hr : 1 ≤ r)
    (hf : Function.support (f : (ι → ℂ) → ℂ) ⊆ Metric.closedBall 0 r)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : ι → SchwartzMap ℂ ℂ) (s : SchwartzMap (ι → ℂ) ℂ),
      (∀ i, HasCompactSupport (g i : ℂ → ℂ)) ∧
      (∀ i, Function.support (g i : ℂ → ℂ) ⊆ Metric.closedBall 0 1) ∧
      (∀ i, ∫ z : ℂ, g i z = 1) ∧
      (∀ x, s x = ∫ y : ι → ℂ, f y * ∏ i, g i (x i - y i)) ∧
      Function.support (s : (ι → ℂ) → ℂ) ⊆ Metric.closedBall 0 (r + 1) ∧
      ∀ n ≤ N, ∀ x : ι → ℂ,
        ‖iteratedFDeriv ℝ n (fun z => s z - f z) x‖ < ε := by
  let E := ι → ℂ
  have hfc : HasCompactSupport (f : E → ℂ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) hf
  let V := (n : Fin (N+1)) → ContinuousMultilinearMap ℝ (fun _ : Fin n.val => E) ℂ
  let J : E → V := fun x n => iteratedFDeriv ℝ n.val f x
  have hu : UniformContinuous J := uniformContinuous_pi.mpr (fun n =>
    (hfc.iteratedFDeriv n.val).uniformContinuous_of_continuous
      ((f.smooth ⊤).continuous_iteratedFDeriv (by simp)))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hu (ε/2) (half_pos hε)
  let a := min 1 (δ/2)
  have ha : 0 < a := lt_min zero_lt_one (half_pos hδ)
  let b : ContDiffBump (0 : ℂ) := ⟨a/2, a, half_pos ha, half_lt_self ha⟩
  let q : ℂ → ℝ := b.normed volume
  have hqc : HasCompactSupport q := b.hasCompactSupport_normed
  have hqs : ContDiff ℝ (⊤ : ℕ∞) q := b.contDiff_normed
  let g0 : SchwartzMap ℂ ℂ :=
    (hqc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hqs)
  have hg : ∀ z, g0 z = (q z : ℂ) := fun _ => rfl
  have hgi : ∫ z, g0 z = 1 := by
    change ∫ z, Complex.ofRealCLM (q z) = 1
    rw [Complex.ofRealCLM.integral_comp_comm b.integrable_normed, b.integral_normed]
    rfl
  let K : E → ℝ := fun x => ∏ i, q (x i)
  have hKs : ContDiff ℝ (⊤ : ℕ∞) K :=
    contDiff_prod (fun i _ => hqs.comp (contDiff_apply ℝ (fun _ => ℂ) i))
  have hKR : Function.support K ⊆ Metric.closedBall 0 a := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg ha.le).mpr
    intro i
    have hi : x i ∈ Function.support q :=
      (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i)
    rw [b.support_normed_eq] at hi
    exact (by simpa [Metric.mem_ball, dist_zero_right] using hi : ‖x i‖ < a).le
  have hKc : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 a) hKR
  have hKI : ∫ x, K x = 1 := by
    change (∫ x : ι → ℂ, ∏ i, q (x i)) = 1
    rw [integral_fintype_prod_volume_eq_prod]
    simpa only [q, b.integral_normed, Finset.prod_const_one]
  let k : SchwartzMap E ℂ :=
    (hKc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hKs)
  have hk : ∀ x, k x = (K x : ℂ) := fun _ => rfl
  have hkc : HasCompactSupport (k : E → ℂ) :=
    hKc.comp_left Complex.ofReal_zero
  let S : E → ℂ := (k : E → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ] (f : E → ℂ)
  have hSs : ContDiff ℝ (⊤ : ℕ∞) S :=
    hfc.contDiff_convolution_right _ k.continuous.locallyIntegrable f.smooth'
  have hSR : Function.support S ⊆ Metric.closedBall 0 (r+1) := by
    intro x hx
    obtain ⟨u, hu, v, hv, he⟩ := support_convolution_subset _ hx
    have hu' : ‖u‖ ≤ 1 := by
      have : u ∈ Function.support K := by simpa [Function.mem_support, hk] using hu
      exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hKR this : ‖u‖ ≤ a).trans (min_le_left _ _)
    have hv' : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hf hv
    rw [Metric.mem_closedBall, dist_zero_right, ← he]
    exact (norm_add_le _ _).trans (add_le_add hu' hv') |>.trans_eq (add_comm 1 r)
  let s := (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r+1)) hSR).toSchwartzMap hSs
  have hs : ∀ x, s x = ∫ y : E, k y * f (x-y) := fun _ => rfl
  refine ⟨fun _ => g0, s, ?_, ?_, fun _ => hgi, ?_, hSR, ?_⟩
  · intro i
    exact hqc.comp_left Complex.ofReal_zero
  · intro i z hz
    have hz' : z ∈ Function.support q := by simpa [Function.mem_support, hg] using hz
    rw [b.support_normed_eq] at hz'
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (by simpa [Metric.mem_ball, dist_zero_right] using hz' : ‖z‖ < a).le.trans (min_le_left _ _)
  · intro x
    change S x = _
    rw [show S = (k : E → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ] (f : E → ℂ) from rfl, convolution_eq_swap]
    apply integral_congr_ae
    filter_upwards with y
    change k (x-y) * f y = f y * ∏ i, g0 (x i - y i)
    rw [hk, mul_comm]
    congr 1
    change ((∏ i, q (x i - y i) : ℝ) : ℂ) = ∏ i, g0 (x i - y i)
    simp only [Complex.ofReal_prod, hg]
  · intro n hn x
    change ‖iteratedFDeriv ℝ n ((s : E → ℂ) - (f : E → ℂ)) x‖ < ε
    rw [iteratedFDeriv_sub (s.smooth n) (f.smooth n)]
    change ‖iteratedFDeriv ℝ n (s : E → ℂ) x - iteratedFDeriv ℝ n (f : E → ℂ) x‖ < ε
    rw [JetQuadrature.convolution_jet_integral ι k f s hkc hfc hs n x]
    have hball : Function.support K ⊆ Metric.ball 0 δ := by
      intro z hz
      have hz' : ‖z‖ ≤ a := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hz
      simpa [Metric.mem_ball, dist_zero_right] using hz'.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
    have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ n (f : E → ℂ)) volume :=
      ((f.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    have hclose : ∀ z ∈ Metric.ball x δ,
        dist (iteratedFDeriv ℝ n (f : E → ℂ) z) (iteratedFDeriv ℝ n (f : E → ℂ) x) ≤ ε/2 := by
      intro z hz
      have hdist := (hd (by simpa [Metric.mem_ball] using hz)).le
      let nn : Fin (N+1) := ⟨n, by omega⟩
      have hb := norm_le_pi_norm (J z - J x) nn
      change ‖iteratedFDeriv ℝ n (f : E → ℂ) z - iteratedFDeriv ℝ n (f : E → ℂ) x‖ ≤ ‖J z - J x‖ at hb
      rw [dist_eq_norm] at hdist ⊢
      exact hb.trans hdist
    have hbound := dist_convolution_le (μ := volume) (f := K) (g := iteratedFDeriv ℝ n (f : E → ℂ))
      (x₀ := x) (z₀ := iteratedFDeriv ℝ n (f : E → ℂ) x) (half_pos hε).le hball
      (fun z => Finset.prod_nonneg (fun i _ => b.nonneg_normed (z i))) hKI
      hmeas hclose
    have he : (∫ y : E, k y • iteratedFDeriv ℝ n (f : E → ℂ) (x-y)) =
        (K ⋆[lsmul ℝ ℝ] iteratedFDeriv ℝ n (f : E → ℂ)) x := by
      apply integral_congr_ae
      filter_upwards with y
      simp [hk, Complex.real_smul]
    rw [he]
    exact (by simpa [dist_eq_norm] using hbound : ‖_ - _‖ ≤ ε/2).trans_lt (half_lt_self hε)

end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity.ProductConvolution

end

end

section

noncomputable section
open scoped Classical
open MeasureTheory

namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity.ProductConvolution

theorem translated_product_support (ι : Type*) [Fintype ι] (r : ℝ) (hr : 0 ≤ r)
    (g : ι → SchwartzMap ℂ ℂ)
    (hgR : ∀ i, Function.support (g i : ℂ → ℂ) ⊆ Metric.closedBall 0 1)
    (y : ι → ℂ) (hy : y ∈ Metric.closedBall 0 r) :
    Function.support (fun x : ι → ℂ => ∏ i, g i (x i - y i)) ⊆
      Metric.closedBall 0 (r + 1) := by
  intro x hx
  have hprod : (∏ i, g i (x i - y i)) ≠ 0 := hx
  have hxy : ‖x - y‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    have hi : x i - y i ∈ Function.support (g i : ℂ → ℂ) := by
      exact (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
    simpa [Metric.mem_closedBall, dist_zero_right] using hgR i hi
  have hy' : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have he : x = (x - y) + y := by simp
  rw [Metric.mem_closedBall, dist_zero_right, he]
  exact (norm_add_le _ _).trans (add_le_add hxy hy') |>.trans_eq (add_comm 1 r)

def translatedProduct (ι : Type*) [Fintype ι]
    (g : ι → SchwartzMap ℂ ℂ)
    (hgR : ∀ i, Function.support (g i : ℂ → ℂ) ⊆ Metric.closedBall 0 1)
    (y : ι → ℂ) : SchwartzMap (ι → ℂ) ℂ :=
  (HasCompactSupport.intro (f := fun x : ι → ℂ => ∏ i, g i (x i - y i))
    (isCompact_closedBall y 1) (by
    intro x hx
    by_contra h
    apply hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    have hi : x i - y i ∈ Function.support (g i : ℂ → ℂ) :=
      (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i)
    simpa [Metric.mem_closedBall, dist_zero_right] using hgR i hi)).toSchwartzMap
    (contDiff_prod fun i _ => (g i).smooth'.comp ((contDiff_apply ℝ (fun _ => ℂ) i).sub contDiff_const))

theorem translatedProduct_apply (ι : Type*) [Fintype ι]
    (g : ι → SchwartzMap ℂ ℂ)
    (hgR : ∀ i, Function.support (g i : ℂ → ℂ) ⊆ Metric.closedBall 0 1)
    (y x : ι → ℂ) : translatedProduct ι g hgR y x = ∏ i, g i (x i - y i) := rfl

theorem translatedProduct_mem_span (ι : Type*) [Fintype ι]
    (g : ι → SchwartzMap ℂ ℂ)
    (hgR : ∀ i, Function.support (g i : ℂ → ℂ) ⊆ Metric.closedBall 0 1)
    (y : ι → ℂ) : translatedProduct ι g hgR y ∈ Submodule.span ℂ
      {u : SchwartzMap (ι → ℂ) ℂ | ∃ k : ι → SchwartzMap ℂ ℂ,
        ∀ z, u z = ∏ i, k i (z i)} := by
  apply Submodule.subset_span
  exact ⟨fun i => (g i).compSubConstCLM ℂ (y i), fun z => rfl⟩

theorem quadrature_tensor_support (ι : Type*) [Fintype ι] (r : ℝ) (hr : 0 ≤ r)
    (g : ι → SchwartzMap ℂ ℂ)
    (hgR : ∀ i, Function.support (g i : ℂ → ℂ) ⊆ Metric.closedBall 0 1)
    (m : ℕ) (c : Fin m → ℂ) (y : Fin m → ι → ℂ)
    (hy : ∀ j, y j ∈ Metric.closedBall 0 r) :
    (∑ j, c j • translatedProduct ι g hgR (y j)) ∈ Submodule.span ℂ
      {u : SchwartzMap (ι → ℂ) ℂ | ∃ k : ι → SchwartzMap ℂ ℂ,
        ∀ z, u z = ∏ i, k i (z i)} ∧
    Function.support (fun x => (∑ j, c j • translatedProduct ι g hgR (y j)) x) ⊆
      Metric.closedBall 0 (r + 1) := by
  constructor
  · exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (translatedProduct_mem_span ι g hgR (y j))
  · intro x hx
    by_contra hball
    apply hx
    simp only [SchwartzMap.sum_apply, SchwartzMap.smul_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hz : translatedProduct ι g hgR (y j) x = 0 := by
      by_contra hn
      exact hball (translated_product_support ι r hr g hgR (y j) (hy j) hn)
    simp [hz]

theorem finite_tensor_approximation_of_quadrature
    (ι : Type*) [Fintype ι] (r : ℝ) (hr : 0 ≤ r)
    (g : ι → SchwartzMap ℂ ℂ)
    (hgR : ∀ i, Function.support (g i : ℂ → ℂ) ⊆ Metric.closedBall 0 1)
    (s : SchwartzMap (ι → ℂ) ℂ) (N : ℕ) (ε : ℝ)
    (hq : ∃ (m : ℕ) (c : Fin m → ℂ) (y : Fin m → ι → ℂ),
      (∀ j, y j ∈ Metric.closedBall 0 r) ∧
      ∀ n ≤ N, ∀ x : ι → ℂ,
        ‖iteratedFDeriv ℝ n (fun z =>
          (∑ j, c j • translatedProduct ι g hgR (y j)) z - s z) x‖ < ε) :
    ∃ t : SchwartzMap (ι → ℂ) ℂ,
      t ∈ Submodule.span ℂ
        {u : SchwartzMap (ι → ℂ) ℂ |
          ∃ k : ι → SchwartzMap ℂ ℂ, ∀ z, u z = ∏ i, k i (z i)} ∧
      Function.support (t : (ι → ℂ) → ℂ) ⊆ Metric.closedBall 0 (r + 1) ∧
      ∀ n ≤ N, ∀ x : ι → ℂ,
        ‖iteratedFDeriv ℝ n (fun z => t z - s z) x‖ < ε := by
  obtain ⟨m, c, y, hy, hjet⟩ := hq
  obtain ⟨ht, hsupp⟩ := quadrature_tensor_support ι r hr g hgR m c y hy
  exact ⟨∑ j, c j • translatedProduct ι g hgR (y j), ht, hsupp, hjet⟩
namespace KernelAux

variable {ι : Type*} [Fintype ι]

lemma translated_product_support (g : ι → SchwartzMap ℂ ℂ)
    (hgR : ∀ i, Function.support (g i : ℂ → ℂ) ⊆ Metric.closedBall 0 1)
    (y : ι → ℂ) :
    Function.support (fun x : ι → ℂ => ∏ i, g i (x i - y i)) ⊆
      Metric.closedBall y 1 := by
  intro x hx
  have hx' : ∏ i, g i (x i - y i) ≠ 0 := hx
  have hne : ∀ i, g i (x i - y i) ≠ 0 := by
    simpa using (Finset.prod_ne_zero_iff.mp hx')
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro i
  simpa [Metric.mem_closedBall, dist_eq_norm] using hgR i (hne i)

lemma translated_product_compact (g : ι → SchwartzMap ℂ ℂ)
    (hgR : ∀ i, Function.support (g i : ℂ → ℂ) ⊆ Metric.closedBall 0 1)
    (y : ι → ℂ) : HasCompactSupport (fun x : ι → ℂ => ∏ i, g i (x i - y i)) := by
  apply HasCompactSupport.intro (isCompact_closedBall y 1)
  intro x hx
  by_contra h
  exact hx (translated_product_support g hgR y h)

end KernelAux

theorem product_convolution_finite_tensor_approximation
    (ι : Type*) [Fintype ι] (f : SchwartzMap (ι → ℂ) ℂ)
    (r : ℝ) (hr : 0 ≤ r)
    (hf : Function.support (f : (ι → ℂ) → ℂ) ⊆ Metric.closedBall 0 r)
    (g : ι → SchwartzMap ℂ ℂ)
    (hg : ∀ i, HasCompactSupport (g i : ℂ → ℂ))
    (hgR : ∀ i, Function.support (g i : ℂ → ℂ) ⊆ Metric.closedBall 0 1)
    (s : SchwartzMap (ι → ℂ) ℂ)
    (hs : ∀ x, s x = ∫ y : ι → ℂ, f y * ∏ i, g i (x i - y i))
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : SchwartzMap (ι → ℂ) ℂ,
      t ∈ Submodule.span ℂ
        {u : SchwartzMap (ι → ℂ) ℂ |
          ∃ k : ι → SchwartzMap ℂ ℂ, ∀ z, u z = ∏ i, k i (z i)} ∧
      Function.support (t : (ι → ℂ) → ℂ) ⊆ Metric.closedBall 0 (r + 1) ∧
      ∀ n ≤ N, ∀ x : ι → ℂ,
        ‖iteratedFDeriv ℝ n (fun z => t z - s z) x‖ < ε := by
  apply finite_tensor_approximation_of_quadrature ι r hr g hgR s N ε
  let k := translatedProduct ι g hgR 0
  have hk : HasCompactSupport (k : (ι → ℂ) → ℂ) := by
    exact KernelAux.translated_product_compact g hgR 0
  have hfcompact : HasCompactSupport (f : (ι → ℂ) → ℂ) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ι → ℂ) r)
    intro x hx
    by_contra h
    exact hx (hf h)
  have hs' : ∀ x, s x = ∫ y : ι → ℂ, f y * k (x - y) := by
    intro x
    simpa [k, translatedProduct_apply] using hs x
  obtain ⟨m, c, y, hy, hjet⟩ :=
    JetQuadrature.uniform_translated_jet_quadrature ι f k r hr hf hk N ε hε
  refine ⟨m, c, y, hy, ?_⟩
  intro n hn x
  have ht : ∀ z, (∑ j, c j • translatedProduct ι g hgR (y j)) z =
      ∑ j, c j * k (z - y j) := by
    intro z
    simp [k, SchwartzMap.sum_apply, SchwartzMap.smul_apply, translatedProduct_apply]
  rw [JetQuadrature.finite_translate_sum_jet ι k s
    (∑ j, c j • translatedProduct ι g hgR (y j)) m c y ht n x,
    JetQuadrature.convolution_jet_integral ι f k s hfcompact hk hs' n x]
  exact hjet n hn x

end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity.ProductConvolution

end

end

section

noncomputable section
open scoped Classical

namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity

theorem compactSupport_support_radius (ι : Type*) [Fintype ι]
    (f : SchwartzMap (ι → ℂ) ℂ) (hf : HasCompactSupport (f : (ι → ℂ) → ℂ)) :
    ∃ R : ℝ, 1 ≤ R ∧ Function.support (f : (ι → ℂ) → ℂ) ⊆ Metric.closedBall 0 R := by
  obtain ⟨R, hR, hs⟩ := hf.isCompact.isBounded.subset_closedBall_lt 1 0
  exact ⟨R, hR.le, Set.Subset.trans (subset_closure) hs⟩

theorem compact_tensor_uniform_approximation (ι : Type*) [Fintype ι]
    (f : SchwartzMap (ι → ℂ) ℂ) (hf : HasCompactSupport (f : (ι → ℂ) → ℂ)) :
    ∃ R : ℝ, 1 ≤ R ∧
      Function.support (f : (ι → ℂ) → ℂ) ⊆ Metric.closedBall 0 R ∧
      ∀ (N : ℕ) (ε : ℝ), 0 < ε →
        ∃ t : SchwartzMap (ι → ℂ) ℂ,
          t ∈ Submodule.span ℂ
            {u : SchwartzMap (ι → ℂ) ℂ |
              ∃ g : ι → SchwartzMap ℂ ℂ, ∀ z, u z = ∏ i, g i (z i)} ∧
          Function.support (t : (ι → ℂ) → ℂ) ⊆ Metric.closedBall 0 R ∧
          ∀ n ≤ N, ∀ x : ι → ℂ,
            ‖iteratedFDeriv ℝ n (fun z => t z - f z) x‖ < ε := by
  classical
  obtain ⟨r, hr, hfr⟩ := compactSupport_support_radius ι f hf
  have hrr : r ≤ r + 1 := by linarith
  refine ⟨r + 1, by linarith, hfr.trans
    (Metric.closedBall_subset_closedBall hrr), ?_⟩
  intro N ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨g, s, hg, hgR, hunit, hs, hsR, hsapprox⟩ :=
    ProductConvolution.product_mollification_uniform_derivative_approximation
      ι f r hr hfr N (ε / 2) hhalf
  obtain ⟨t, ht, htR, htapprox⟩ :=
    ProductConvolution.product_convolution_finite_tensor_approximation
      ι f r (by linarith) hfr g hg hgR s hs N (ε / 2) hhalf
  refine ⟨t, ht, htR, ?_⟩
  intro n hn x
  have hsplit :
      iteratedFDeriv ℝ n (fun z => t z - f z) x =
        iteratedFDeriv ℝ n (fun z => t z - s z) x +
          iteratedFDeriv ℝ n (fun z => s z - f z) x := by
    rw [fun_iteratedFDeriv_sub_apply (t.smooth n).contDiffAt (f.smooth n).contDiffAt,
      fun_iteratedFDeriv_sub_apply (t.smooth n).contDiffAt (s.smooth n).contDiffAt,
      fun_iteratedFDeriv_sub_apply (s.smooth n).contDiffAt (f.smooth n).contDiffAt]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt
    (by have h₁ := htapprox n hn x
        have h₂ := hsapprox n hn x
        linarith)

end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps.TensorDensity

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical

namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps

variable {ι : Type*} [Fintype ι]

def productFourier (f : (ι → ℂ) → ℂ) (y : ι → ℂ) : ℂ :=
  ∫ z, f z * ∏ i, ComplexWeil.psi 2 (-z i * y i)
    ∂Measure.pi (fun _ : ι => ComplexWeil.mu 2)

def productChirp (b : ι → ℂ) (f : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ :=
  (∏ i, ComplexWeil.psi 2 (b i * z i ^ 2)) * f z

def productDilation (c : ι → ℂ) (f : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ :=
  f (fun i => c i * z i)

def tensorCore (ι : Type*) [Fintype ι] : Submodule ℂ (SchwartzMap (ι → ℂ) ℂ) :=
  Submodule.span ℂ {f | ∃ g : ι → SchwartzMap ℂ ℂ, ∀ z, f z = ∏ i, g i (z i)}

theorem tensorCore_dense (ι : Type*) [Fintype ι] :
    Dense (tensorCore ι : Set (SchwartzMap (ι → ℂ) ℂ)) := by
  have hcompact :
      {f : SchwartzMap (ι → ℂ) ℂ | HasCompactSupport (f : (ι → ℂ) → ℂ)} ⊆
        closure (tensorCore ι : Set (SchwartzMap (ι → ℂ) ℂ)) := by
    intro f hf
    obtain ⟨R, hR, hsupport, happrox⟩ :=
      TensorDensity.compact_tensor_uniform_approximation ι f hf
    exact TensorDensity.mem_closure_of_fixedSupport_derivative_approximation
      (tensorCore ι : Set (SchwartzMap (ι → ℂ) ℂ)) f R hR hsupport happrox
  exact ((TensorDensity.compactSupport_dense (ι → ℂ) ℂ).mono hcompact).of_closure

end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.GenuineL2.ClosedCentralCharacterSector
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPContSectorClosedLpSubspace

open KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)

abbrev CoveredL2 := Lp ℂ 2 (coveredMeasure F ζ hζ R U)

def T (ε : rootsOfUnity 3 F) :
    CoveredL2 F ζ hζ R U ≃ₗᵢ[ℂ] CoveredL2 F ζ hζ R U where
  __ := Lp.compMeasurePreservingₗᵢ ℂ (z F ζ hζ U ε)
    (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε)
  invFun := Lp.compMeasurePreserving (z F ζ hζ U ε⁻¹)
    (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε⁻¹)
  left_inv := by
    intro u
    change Lp.compMeasurePreserving (z F ζ hζ U ε⁻¹)
        (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε⁻¹)
        (Lp.compMeasurePreserving (z F ζ hζ U ε)
          (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε) u) = u
    rw [← Lp.compMeasurePreserving_comp_apply u
      (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε)
      (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε⁻¹)]
    have hfun : (z F ζ hζ U ε) ∘ (z F ζ hζ U ε⁻¹) = id := by
      funext x
      exact smul_inv_smul (ε : rootsOfUnity 3 F) x
    simp only [hfun]
    exact Lp.compMeasurePreserving_id_apply u
  right_inv := by
    intro u
    change Lp.compMeasurePreserving (z F ζ hζ U ε)
        (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε)
        (Lp.compMeasurePreserving (z F ζ hζ U ε⁻¹)
          (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε⁻¹) u) = u
    rw [← Lp.compMeasurePreserving_comp_apply u
      (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε⁻¹)
      (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε)]
    have hfun : (z F ζ hζ U ε⁻¹) ∘ (z F ζ hζ U ε) = id := by
      funext x
      exact inv_smul_smul (ε : rootsOfUnity 3 F) x
    simp only [hfun]
    exact Lp.compMeasurePreserving_id_apply u

theorem T_coeFn (ε : rootsOfUnity 3 F) (u : CoveredL2 F ζ hζ R U) :
    (T F ζ hζ R U ε u : CoveredSpherical F ζ hζ U → ℂ) =ᵐ[
      coveredMeasure F ζ hζ R U] (u : CoveredSpherical F ζ hζ U → ℂ) ∘ z F ζ hζ U ε :=
  Lp.coeFn_compMeasurePreserving u
    (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε)

def H : Submodule ℂ (CoveredL2 F ζ hζ R U) :=
  ⨅ ε : rootsOfUnity 3 F,
    LinearMap.ker
      (((T F ζ hζ R U ε).toLinearIsometry.toContinuousLinearMap -
        (chi F ζ hζ ε : ℂ) • ContinuousLinearMap.id ℂ (CoveredL2 F ζ hζ R U)).toLinearMap)

theorem H_isClosed : IsClosed (H F ζ hζ R U : Set (CoveredL2 F ζ hζ R U)) := by
  unfold H
  rw [Submodule.coe_iInf]
  exact isClosed_iInter (fun ε => ContinuousLinearMap.isClosed_ker _)

instance instCompleteSpaceH : CompleteSpace (H F ζ hζ R U) := by
  exact (H_isClosed F ζ hζ R U).isComplete.completeSpace_coe

instance instInnerProductSpaceH : InnerProductSpace ℂ (H F ζ hζ R U) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(H F ζ hζ R U))

theorem mem_H_iff (u : CoveredL2 F ζ hζ R U) :
    u ∈ H F ζ hζ R U ↔ ∀ ε : rootsOfUnity 3 F,
      (u : CoveredSpherical F ζ hζ U → ℂ) ∘ z F ζ hζ U ε =ᵐ[
        coveredMeasure F ζ hζ R U]
          (chi F ζ hζ ε : ℂ) • (u : CoveredSpherical F ζ hζ U → ℂ) := by
  simp only [H]
  rw [Submodule.mem_iInf]
  constructor
  · intro h ε
    have hker : (((T F ζ hζ R U ε).toLinearIsometry.toContinuousLinearMap -
        (chi F ζ hζ ε : ℂ) • ContinuousLinearMap.id ℂ (CoveredL2 F ζ hζ R U)) u) = 0 :=
      LinearMap.mem_ker.mp (h ε)
    have heq : T F ζ hζ R U ε u = (chi F ζ hζ ε : ℂ) • u := sub_eq_zero.mp hker
    refine (T_coeFn F ζ hζ R U ε u).symm.trans ?_
    rw [heq]
    exact Lp.coeFn_smul (chi F ζ hζ ε : ℂ) u
  · intro h ε
    rw [LinearMap.mem_ker]
    have heq : T F ζ hζ R U ε u = (chi F ζ hζ ε : ℂ) • u := by
      rw [Lp.ext_iff]
      exact ((T_coeFn F ζ hζ R U ε u).trans (h ε)).trans
        (Lp.coeFn_smul (chi F ζ hζ ε : ℂ) u).symm
    show T F ζ hζ R U ε u - (chi F ζ hζ ε : ℂ) • u = 0
    rw [heq, sub_self]

end DedekindZetaZeroFree.KPContSectorClosedLpSubspace

namespace DedekindZetaZeroFree

open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
open KPContSectorClosedLpSubspace

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.GenuineL2.EquivariantBorelRepresentatives
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPContSectorExactBorelRepresentatives

open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
open KPContSectorClosedLpSubspace

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)

local instance : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _

def average (g : CoveredSpherical F ζ hζ U → ℂ) :
    CoveredSpherical F ζ hζ U → ℂ :=
  fun v => (3 : ℂ)⁻¹ * ∑ ε : rootsOfUnity 3 F,
    (chi F ζ hζ ε : ℂ)⁻¹ * g (z F ζ hζ U ε v)

private lemma z_mul (ε ε' : rootsOfUnity 3 F) (v : CoveredSpherical F ζ hζ U) :
    z F ζ hζ U (ε * ε') v = z F ζ hζ U ε (z F ζ hζ U ε' v) := by
  change (ε * ε') • v = ε • (ε' • v)
  exact mul_smul ε ε' v

theorem average_measurable (g : CoveredSpherical F ζ hζ U → ℂ)
    (hg : Measurable g) : Measurable (average F ζ hζ U g) := by
  letI : BorelSpace (CoveredSpherical F ζ hζ U) := ⟨rfl⟩
  unfold average
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro ε _
  exact measurable_const.mul (hg.comp (z F ζ hζ U ε).continuous.measurable)

theorem average_equivariant (g : CoveredSpherical F ζ hζ U → ℂ)
    (ε : rootsOfUnity 3 F) (v : CoveredSpherical F ζ hζ U) :
    average F ζ hζ U g (z F ζ hζ U ε v) =
      (chi F ζ hζ ε : ℂ) * average F ζ hζ U g v := by
  show (3 : ℂ)⁻¹ * (∑ ε' : rootsOfUnity 3 F,
        (chi F ζ hζ ε')⁻¹ * g (z F ζ hζ U ε' (z F ζ hζ U ε v))) =
      (chi F ζ hζ ε : ℂ) * ((3 : ℂ)⁻¹ * ∑ ε' : rootsOfUnity 3 F,
        (chi F ζ hζ ε')⁻¹ * g (z F ζ hζ U ε' v))
  have hstep : (∑ ε' : rootsOfUnity 3 F,
        (chi F ζ hζ ε')⁻¹ * g (z F ζ hζ U ε' (z F ζ hζ U ε v)))
      = ∑ ε' : rootsOfUnity 3 F, (chi F ζ hζ (ε' * ε⁻¹))⁻¹ * g (z F ζ hζ U ε' v) := by
    rw [show (∑ ε' : rootsOfUnity 3 F,
          (chi F ζ hζ ε')⁻¹ * g (z F ζ hζ U ε' (z F ζ hζ U ε v)))
        = ∑ ε' : rootsOfUnity 3 F, (chi F ζ hζ ε')⁻¹ * g (z F ζ hζ U (ε' * ε) v) from by
      refine Finset.sum_congr rfl (fun ε' _ => ?_)
      rw [z_mul]]
    rw [← Equiv.sum_comp (Equiv.mulRight ε)
      (fun ε' => (chi F ζ hζ (ε' * ε⁻¹))⁻¹ * g (z F ζ hζ U ε' v))]
    refine Finset.sum_congr rfl (fun ε' _ => ?_)
    simp [mul_assoc]
  have h2 : (∑ ε' : rootsOfUnity 3 F, (chi F ζ hζ (ε' * ε⁻¹))⁻¹ * g (z F ζ hζ U ε' v))
      = (chi F ζ hζ ε : ℂ) * ∑ ε' : rootsOfUnity 3 F,
          (chi F ζ hζ ε')⁻¹ * g (z F ζ hζ U ε' v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ε' _ => ?_)
    simp only [map_mul, map_inv, Circle.coe_inv, Circle.coe_mul]
    rw [mul_inv, inv_inv]
    ring
  rw [hstep, h2]
  ring

theorem average_represents (u : H F ζ hζ R U)
    (g : CoveredSpherical F ζ hζ U → ℂ) (hg : Measurable g)
    (hgLp : MemLp g 2 (coveredMeasure F ζ hζ R U))
    (hgu : hgLp.toLp g = (u : CoveredL2 F ζ hζ R U)) :
    average F ζ hζ U g =ᵐ[coveredMeasure F ζ hζ R U] g ∧
    ∃ hf : MemLp (average F ζ hζ U g) 2 (coveredMeasure F ζ hζ R U),
      hf.toLp (average F ζ hζ U g) = (u : CoveredL2 F ζ hζ R U) := by
  set μ : Measure (CoveredSpherical F ζ hζ U) := coveredMeasure F ζ hζ R U
  set v : CoveredL2 F ζ hζ R U := (u : CoveredL2 F ζ hζ R U)
  have hgen : ∀ ε : rootsOfUnity 3 F,
      (v : CoveredSpherical F ζ hζ U → ℂ) ∘ z F ζ hζ U ε =ᵐ[μ]
        (chi F ζ hζ ε : ℂ) • (v : CoveredSpherical F ζ hζ U → ℂ) :=
    (mem_H_iff F ζ hζ R U v).mp u.2
  have hvu : (v : CoveredSpherical F ζ hζ U → ℂ) =ᵐ[μ] g := by
    rw [← hgu]; exact MemLp.coeFn_toLp hgLp
  have hgε : ∀ ε : rootsOfUnity 3 F,
      g ∘ z F ζ hζ U ε =ᵐ[μ] (chi F ζ hζ ε : ℂ) • g := by
    intro ε
    have h1 : (v : CoveredSpherical F ζ hζ U → ℂ) ∘ z F ζ hζ U ε =ᵐ[μ]
        g ∘ z F ζ hζ U ε :=
      (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε).quasiMeasurePreserving.ae_eq_comp
        hvu
    have h2 : (chi F ζ hζ ε : ℂ) • (v : CoveredSpherical F ζ hζ U → ℂ) =ᵐ[μ]
        (chi F ζ hζ ε : ℂ) • g := by
      filter_upwards [hvu] with x hx
      simp only [Pi.smul_apply, hx]
    exact h1.symm.trans ((hgen ε).trans h2)
  have hcard : Fintype.card (rootsOfUnity 3 F) = 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact (IsPrimitiveRoot.pow (n := 12) (a := 4) (b := 3) (by norm_num) hζ
      (by norm_num)).card_rootsOfUnity
  have havg : average F ζ hζ U g =ᵐ[μ] g := by
    filter_upwards [(Filter.eventually_all).mpr (fun ε => hgε ε)] with w hw
    unfold average
    have hterm : ∀ ε : rootsOfUnity 3 F,
        (chi F ζ hζ ε : ℂ)⁻¹ * g (z F ζ hζ U ε w) = g w := by
      intro ε
      have hwε : g (z F ζ hζ U ε w) = (chi F ζ hζ ε : ℂ) * g w := by
        simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] using hw ε
      rw [hwε, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero (chi F ζ hζ ε)), one_mul]
    rw [Finset.sum_congr rfl (fun ε _ => hterm ε)]
    have hsum : (∑ _ : rootsOfUnity 3 F, g w) = (3 : ℂ) * g w := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), one_mul]
  refine ⟨havg, ?_⟩
  have hfLp : MemLp (average F ζ hζ U g) 2 μ := (memLp_congr_ae havg).mpr hgLp
  refine ⟨hfLp, ?_⟩
  rw [MemLp.toLp_congr hfLp hgLp havg]
  exact hgu

theorem average_independent (u : H F ζ hζ R U)
    (g₁ g₂ : CoveredSpherical F ζ hζ U → ℂ)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hg₁Lp : MemLp g₁ 2 (coveredMeasure F ζ hζ R U))
    (hg₂Lp : MemLp g₂ 2 (coveredMeasure F ζ hζ R U))
    (h₁u : hg₁Lp.toLp g₁ = (u : CoveredL2 F ζ hζ R U))
    (h₂u : hg₂Lp.toLp g₂ = (u : CoveredL2 F ζ hζ R U)) :
    average F ζ hζ U g₁ =ᵐ[coveredMeasure F ζ hζ R U]
      average F ζ hζ U g₂ := by
  have h1 := (average_represents F ζ hζ R U u g₁ hg₁ hg₁Lp h₁u).1
  have h2 := (average_represents F ζ hζ R U u g₂ hg₂ hg₂Lp h₂u).1
  have h12 : g₁ =ᵐ[coveredMeasure F ζ hζ R U] g₂ :=
    (MemLp.coeFn_toLp hg₁Lp).symm.trans
      ((Filter.EventuallyEq.of_eq (by rw [h₁u, h₂u])).trans (MemLp.coeFn_toLp hg₂Lp))
  exact h1.trans (h12.trans h2.symm)

theorem equivariant_vanish_of_fixed (f : CoveredSpherical F ζ hζ U → ℂ)
    (hf : ∀ (ε : rootsOfUnity 3 F) (v : CoveredSpherical F ζ hζ U),
      f (z F ζ hζ U ε v) = (chi F ζ hζ ε : ℂ) * f v)
    (ε : rootsOfUnity 3 F) (v : CoveredSpherical F ζ hζ U)
    (hfixed : z F ζ hζ U ε v = v) (hchi : (chi F ζ hζ ε : ℂ) ≠ 1) :
    f v = 0 := by
  have h := hf ε v
  rw [hfixed] at h
  have h0 : ((chi F ζ hζ ε : ℂ) - 1) * f v = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hchi)

theorem exists_exact_borel_representative (u : H F ζ hζ R U) :
    ∃ (g : CoveredSpherical F ζ hζ U → ℂ) (hg : Measurable g)
      (hgLp : MemLp g 2 (coveredMeasure F ζ hζ R U)),
      hgLp.toLp g = (u : CoveredL2 F ζ hζ R U) ∧
      ∃ (f : CoveredSpherical F ζ hζ U → ℂ) (hf : Measurable f)
        (hfLp : MemLp f 2 (coveredMeasure F ζ hζ R U)),
        f = average F ζ hζ U g ∧
        hfLp.toLp f = (u : CoveredL2 F ζ hζ R U) ∧
        (∀ (ε : rootsOfUnity 3 F) (v : CoveredSpherical F ζ hζ U),
          f (z F ζ hζ U ε v) = (chi F ζ hζ ε : ℂ) * f v) ∧
        (∀ (ε : rootsOfUnity 3 F) (v : CoveredSpherical F ζ hζ U),
          z F ζ hζ U ε v = v → (chi F ζ hζ ε : ℂ) ≠ 1 → f v = 0) := by
  set μ : Measure (CoveredSpherical F ζ hζ U) := coveredMeasure F ζ hζ R U
  set v : CoveredL2 F ζ hζ R U := (u : CoveredL2 F ζ hζ R U)
  have hvLp : MemLp (v : CoveredSpherical F ζ hζ U → ℂ) 2 μ := Lp.memLp v
  have hv_asm : AEStronglyMeasurable (v : CoveredSpherical F ζ hζ U → ℂ) μ :=
    hvLp.aestronglyMeasurable
  let g : CoveredSpherical F ζ hζ U → ℂ := hv_asm.mk (v : CoveredSpherical F ζ hζ U → ℂ)
  have hg : Measurable g := hv_asm.measurable_mk
  have hg_ae : g =ᵐ[μ] (v : CoveredSpherical F ζ hζ U → ℂ) := hv_asm.ae_eq_mk.symm
  have hgLp : MemLp g 2 μ := (memLp_congr_ae hg_ae).mpr hvLp
  have hgu : hgLp.toLp g = v := by
    rw [MemLp.toLp_congr hgLp hvLp hg_ae]
    exact Lp.toLp_coeFn v hvLp
  have hfmeas : Measurable (average F ζ hζ U g) := average_measurable F ζ hζ U g hg
  obtain ⟨havg, hfLp, hfLp_toLp⟩ := average_represents F ζ hζ R U u g hg hgLp hgu
  refine ⟨g, hg, hgLp, hgu, average F ζ hζ U g, hfmeas, hfLp, rfl, hfLp_toLp, ?_, ?_⟩
  · intro ε w
    exact average_equivariant F ζ hζ U g ε w
  · intro ε w hfixed hchi
    exact equivariant_vanish_of_fixed F ζ hζ U (average F ζ hζ U g)
      (fun ε w => average_equivariant F ζ hζ U g ε w) ε w hfixed hchi

end DedekindZetaZeroFree.KPContSectorExactBorelRepresentatives

namespace DedekindZetaZeroFree

open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
open KPContSectorClosedLpSubspace KPContSectorExactBorelRepresentatives

theorem kp_cont_sector_exact_borel_representatives
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    (∀ u : H F ζ hζ R U,
      ∃ (f : CoveredSpherical F ζ hζ U → ℂ) (hf : Measurable f)
        (hfLp : MemLp f 2 (coveredMeasure F ζ hζ R U)),
        hfLp.toLp f = (u : CoveredL2 F ζ hζ R U) ∧
        (∀ (ε : rootsOfUnity 3 F) (v : CoveredSpherical F ζ hζ U),
          f (z F ζ hζ U ε v) = (chi F ζ hζ ε : ℂ) * f v) ∧
        (∀ (ε : rootsOfUnity 3 F) (v : CoveredSpherical F ζ hζ U),
          z F ζ hζ U ε v = v → (chi F ζ hζ ε : ℂ) ≠ 1 → f v = 0)) ∧
    (∀ (u : H F ζ hζ R U) (g : CoveredSpherical F ζ hζ U → ℂ)
      (hg : Measurable g) (hgLp : MemLp g 2 (coveredMeasure F ζ hζ R U)),
      hgLp.toLp g = (u : CoveredL2 F ζ hζ R U) →
      Measurable (average F ζ hζ U g) ∧
      average F ζ hζ U g =ᵐ[coveredMeasure F ζ hζ R U] g ∧
      (∃ hfLp : MemLp (average F ζ hζ U g) 2 (coveredMeasure F ζ hζ R U),
        hfLp.toLp (average F ζ hζ U g) = (u : CoveredL2 F ζ hζ R U)) ∧
      (∀ (ε : rootsOfUnity 3 F) (v : CoveredSpherical F ζ hζ U),
        average F ζ hζ U g (z F ζ hζ U ε v) =
          (chi F ζ hζ ε : ℂ) * average F ζ hζ U g v)) ∧
    (∀ (u : H F ζ hζ R U) (g₁ g₂ : CoveredSpherical F ζ hζ U → ℂ)
      (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
      (hg₁Lp : MemLp g₁ 2 (coveredMeasure F ζ hζ R U))
      (hg₂Lp : MemLp g₂ 2 (coveredMeasure F ζ hζ R U)),
      hg₁Lp.toLp g₁ = (u : CoveredL2 F ζ hζ R U) →
      hg₂Lp.toLp g₂ = (u : CoveredL2 F ζ hζ R U) →
      average F ζ hζ U g₁ =ᵐ[coveredMeasure F ζ hζ R U]
        average F ζ hζ U g₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    obtain ⟨g, hg, hgLp, hgu, f, hf, hfLp, hfavg, hfLp_toLp, heq, hvanish⟩ :=
      exists_exact_borel_representative F ζ hζ R U u
    exact ⟨f, hf, hfLp, hfLp_toLp, heq, hvanish⟩
  · intro u g hg hgLp hgu
    exact ⟨average_measurable F ζ hζ U g hg,
      (average_represents F ζ hζ R U u g hg hgLp hgu).1,
      (average_represents F ζ hζ R U u g hg hgLp hgu).2,
      fun ε v => average_equivariant F ζ hζ U g ε v⟩
  · intro u g₁ g₂ hg₁ hg₂ hg₁Lp hg₂Lp h₁u h₂u
    exact average_independent F ζ hζ R U u g₁ g₂ hg₁ hg₂ hg₁Lp hg₂Lp h₁u h₂u

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.LineBundles.SmoothSectionsAndSupport
section






noncomputable section
open scoped Classical NumberField
open Topology

namespace DedekindZetaZeroFree.KPContSectorSmoothFramesSupport

open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)

def IsSmoothCovered (f : GenuineCoveredScalars F ζ hζ U) : Prop :=
  ∀ c : FiniteCover F ζ hζ,
    ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F => (J F ζ hζ U f).val (x, c))

def smoothCovered : Submodule ℂ (GenuineCoveredScalars F ζ hζ U) where
  carrier := {f | IsSmoothCovered F ζ hζ U f}
  zero_mem' := by
    intro c
    have h : (fun x : SymmetricSpace F => (J F ζ hζ U 0).val (x, c)) = fun _ => (0 : ℂ) := by
      funext x; simp
    rw [h]; exact contDiff_const
  add_mem' := by
    intro f g hf hg c
    have h : (fun x : SymmetricSpace F => (J F ζ hζ U (f + g)).val (x, c))
        = fun x => (J F ζ hζ U f).val (x, c) + (J F ζ hζ U g).val (x, c) := by
      funext x; simp [map_add]
    rw [h]; exact (hf c).add (hg c)
  smul_mem' := by
    intro a f hf c
    have h : (fun x : SymmetricSpace F => (J F ζ hζ U (a • f)).val (x, c))
        = fun x => a • (J F ζ hζ U f).val (x, c) := by
      funext x; simp [map_smul]
    rw [h]; exact (hf c).const_smul a

variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

abbrev Sections := ∀ i : Fin (H.atlas U).componentCount,
  KPCuspGenuineMonodromy.sections F ζ hζ U
    ((H.atlas U).representative i) ((H.atlas U).line i).rho

def IsSmoothSections (s : Sections F ζ hζ U R P H) : Prop :=
  ∀ i, ContDiff ℝ (⊤ : ℕ∞) (s i).val

def smoothSections : Submodule ℂ (Sections F ζ hζ U R P H) where
  carrier := {s | IsSmoothSections F ζ hζ U R P H s}
  zero_mem' := by
    intro i
    have h : ((0 : Sections F ζ hζ U R P H) i).val = fun _ => (0 : ℂ) := by
      funext x; simp
    rw [h]; exact contDiff_const
  add_mem' := by
    intro s t hs ht i
    have h : ((s + t) i).val = fun x => (s i).val x + (t i).val x := by
      funext x; simp
    rw [h]; exact (hs i).add (ht i)
  smul_mem' := by
    intro a s hs i
    have h : ((a • s) i).val = fun x => a • (s i).val x := by
      funext x; simp
    rw [h]; exact (hs i).const_smul a

theorem smooth_iff (f : GenuineCoveredScalars F ζ hζ U) :
    IsSmoothCovered F ζ hζ U f ↔
      IsSmoothSections F ζ hζ U R P H (S F ζ hζ U R P H f) := by
  constructor
  · intro hf i
    have h := hf ((H.atlas U).representative i)
    have heq : ((S F ζ hζ U R P H) f i).val =
        fun x => (J F ζ hζ U f).val (x, (H.atlas U).representative i) := by
      funext x; rw [S_apply, J_apply]
    rwa [heq]
  · intro hs c
    classical
    set x0 : SymmetricSpace F := Classical.arbitrary _
    obtain ⟨w, hw⟩ := (H.atlas U).components.surjective
      (Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U) (x0, c))
    obtain ⟨i, y⟩ := w
    obtain ⟨x', hx'⟩ : ∃ x' : SymmetricSpace F,
        Quotient.mk (MulAction.orbitRel
          (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
          (SymmetricSpace F)) x' = y := ⟨Quotient.out y, Quotient.out_eq y⟩
    have hc_eq : Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U) (x0, c) =
        Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
          (x', (H.atlas U).representative i) := by
      rw [← hw, ← hx', (H.atlas U).components_formula]
      rfl
    obtain ⟨γ, ε, u, hx, hrep⟩ := Quotient.exact hc_eq
    have hcentral : ∀ (a : rootsOfUnity 3 F) (b : FiniteCover F ζ hζ),
        KPCuspGenuineMonodromy.central F ζ hζ a * b =
          b * KPCuspGenuineMonodromy.central F ζ hζ a := by
      intro a b
      apply Subtype.ext
      exact (Subgroup.mem_center_iff.mp
        (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨a, rfl⟩) b).symm
    have hrep' : (H.atlas U).representative i =
        KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
          KPCuspGenuineMonodromy.central F ζ hζ ε * c * u := hrep
    have hc : c = (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
        KPCuspGenuineMonodromy.central F ζ hζ ε)⁻¹ *
        (H.atlas U).representative i * u⁻¹ := by
      rw [hrep']
      rw [show (↑(u⁻¹) : FiniteCover F ζ hζ) = (↑u : FiniteCover F ζ hζ)⁻¹ from by simp]
      group
    have hc' : c = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ⁻¹ *
        KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
        (H.atlas U).representative i * u⁻¹ := by
      rw [hc, mul_inv_rev,
        ← map_inv (KPCuspGenuineMonodromy.central F ζ hζ) ε,
        ← map_inv (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ) γ,
        hcentral ε⁻¹ (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ⁻¹)]
    have hfun : (fun x : SymmetricSpace F => (J F ζ hζ U f).val (x, c)) =
        fun x => (chi F ζ hζ ε⁻¹ : ℂ) * (S F ζ hζ U R P H f i).val (γ • x) := by
      funext x
      rw [J_apply, S_apply]
      have hrel : Quotient.mk (coveredRelation F ζ hζ U) (x, c) =
          Quotient.mk (coveredRelation F ζ hζ U)
            (γ • x, KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
              (H.atlas U).representative i) :=
        (Quotient.sound (show coveredRelation F ζ hζ U
            (γ • x, KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ * (H.atlas U).representative i)
            (x, c) from ⟨γ⁻¹, u⁻¹, by simp, by rw [hc']; group⟩)).symm
      rw [hrel, ← z_mk F ζ hζ U ε⁻¹ (γ • x) ((H.atlas U).representative i)]
      exact f.property ε⁻¹ _
    rw [hfun]
    have hact : ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F => γ • x) := by
      obtain ⟨B, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
      have he : (fun x : SymmetricSpace F =>
          (Matrix.ProjGenLinGroup.mk B : KPCuspArithmetic.PGL2 F) • x) =
          KPCuspSiegel.glAction F B := by
        funext x; exact KPCuspSiegel.action_mk F B x
      rw [he]
      exact (KPArch.productAction_contDiff (KPCuspLogShape.dimension F)
        (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding B)).of_le le_top
    exact ContDiff.const_smul (chi F ζ hζ ε⁻¹ : ℂ) ((hs i).comp hact)

def smoothS : smoothCovered F ζ hζ U ≃ₗ[ℂ] smoothSections F ζ hζ U R P H where
  toFun f := ⟨S F ζ hζ U R P H f.val, (smooth_iff F ζ hζ U R P H f.val).mp f.property⟩
  invFun s := ⟨(S F ζ hζ U R P H).symm s.val,
    (smooth_iff F ζ hζ U R P H ((S F ζ hζ U R P H).symm s.val)).mpr (by
      rw [LinearEquiv.apply_symm_apply]
      exact s.property)⟩
  left_inv f := by apply Subtype.ext; simp
  right_inv s := by apply Subtype.ext; simp
  map_add' f g := by apply Subtype.ext; simp
  map_smul' a f := by apply Subtype.ext; simp

theorem smoothS_apply (f : smoothCovered F ζ hζ U) :
    (smoothS F ζ hζ U R P H f).val = S F ζ hζ U R P H f.val := rfl

abbrev Coefficient := KPCuspGenuineMonodromy.scalarFiber F ζ hζ U

def phaseTransport (ε : rootsOfUnity 3 F) :
    Coefficient F ζ hζ U ≃ₗᵢ[ℂ] Coefficient F ζ hζ U where
  toFun v := ⟨(chi F ζ hζ ε : ℂ) * (v : ℂ), by
    intro δ hδ
    show (chi F ζ hζ δ : ℂ) * ((chi F ζ hζ ε : ℂ) * (v : ℂ)) =
      (chi F ζ hζ ε : ℂ) * (v : ℂ)
    have hv : (chi F ζ hζ δ : ℂ) * (v : ℂ) = (v : ℂ) := by
      rw [chi_coe F ζ hζ δ]; exact v.property δ hδ
    calc (chi F ζ hζ δ : ℂ) * ((chi F ζ hζ ε : ℂ) * (v : ℂ))
        = ((chi F ζ hζ δ : ℂ) * (chi F ζ hζ ε : ℂ)) * (v : ℂ) := by ring
      _ = ((chi F ζ hζ ε : ℂ) * (chi F ζ hζ δ : ℂ)) * (v : ℂ) := by ring
      _ = (chi F ζ hζ ε : ℂ) * ((chi F ζ hζ δ : ℂ) * (v : ℂ)) := by ring
      _ = (chi F ζ hζ ε : ℂ) * (v : ℂ) := by rw [hv]⟩
  invFun v := ⟨(chi F ζ hζ ε⁻¹ : ℂ) * (v : ℂ), by
    intro δ hδ
    show (chi F ζ hζ δ : ℂ) * ((chi F ζ hζ ε⁻¹ : ℂ) * (v : ℂ)) =
      (chi F ζ hζ ε⁻¹ : ℂ) * (v : ℂ)
    have hv : (chi F ζ hζ δ : ℂ) * (v : ℂ) = (v : ℂ) := by
      rw [chi_coe F ζ hζ δ]; exact v.property δ hδ
    calc (chi F ζ hζ δ : ℂ) * ((chi F ζ hζ ε⁻¹ : ℂ) * (v : ℂ))
        = ((chi F ζ hζ δ : ℂ) * (chi F ζ hζ ε⁻¹ : ℂ)) * (v : ℂ) := by ring
      _ = ((chi F ζ hζ ε⁻¹ : ℂ) * (chi F ζ hζ δ : ℂ)) * (v : ℂ) := by ring
      _ = (chi F ζ hζ ε⁻¹ : ℂ) * ((chi F ζ hζ δ : ℂ) * (v : ℂ)) := by ring
      _ = (chi F ζ hζ ε⁻¹ : ℂ) * (v : ℂ) := by rw [hv]⟩
  left_inv v := by
    apply Subtype.ext
    show (chi F ζ hζ ε⁻¹ : ℂ) * ((chi F ζ hζ ε : ℂ) * (v : ℂ)) = (v : ℂ)
    have h1 : (chi F ζ hζ ε⁻¹ : ℂ) * (chi F ζ hζ ε : ℂ) = 1 := by
      rw [← Circle.coe_mul, map_inv, inv_mul_cancel, Circle.coe_one]
    rw [← mul_assoc, h1, one_mul]
  right_inv v := by
    apply Subtype.ext
    show (chi F ζ hζ ε : ℂ) * ((chi F ζ hζ ε⁻¹ : ℂ) * (v : ℂ)) = (v : ℂ)
    have h1 : (chi F ζ hζ ε : ℂ) * (chi F ζ hζ ε⁻¹ : ℂ) = 1 := by
      rw [← Circle.coe_mul, map_inv, mul_inv_cancel, Circle.coe_one]
    rw [← mul_assoc, h1, one_mul]
  map_add' v w := by
    apply Subtype.ext
    show (chi F ζ hζ ε : ℂ) * ((v : ℂ) + (w : ℂ)) =
      (chi F ζ hζ ε : ℂ) * (v : ℂ) + (chi F ζ hζ ε : ℂ) * (w : ℂ)
    ring
  map_smul' a v := by
    apply Subtype.ext
    show (chi F ζ hζ ε : ℂ) * (a * (v : ℂ)) = a * ((chi F ζ hζ ε : ℂ) * (v : ℂ))
    ring
  norm_map' v := by
    show ‖(chi F ζ hζ ε : ℂ) * (v : ℂ)‖ = ‖(v : ℂ)‖
    rw [norm_mul, chi_coe F ζ hζ ε, chi_norm F ζ hζ ε, one_mul]

theorem phaseTransport_apply (ε : rootsOfUnity 3 F) (v : Coefficient F ζ hζ U) :
    (phaseTransport F ζ hζ U ε v : ℂ) = (chi F ζ hζ ε : ℂ) * (v : ℂ) := rfl

theorem phaseTransport_level_ambiguity (ε η : rootsOfUnity 3 F)
    (h : KPCuspGenuineMonodromy.central F ζ hζ (η⁻¹ * ε) ∈ U.toOpenSubgroup)
    (v : Coefficient F ζ hζ U) :
    phaseTransport F ζ hζ U ε v = phaseTransport F ζ hζ U η v := by
  apply Subtype.ext
  show (chi F ζ hζ ε : ℂ) * (v : ℂ) = (chi F ζ hζ η : ℂ) * (v : ℂ)
  have hmul : (chi F ζ hζ ε : ℂ) =
      (chi F ζ hζ η : ℂ) * (chi F ζ hζ (η⁻¹ * ε) : ℂ) := by
    conv_lhs => rw [← mul_inv_cancel_left η ε]
    rw [map_mul, Circle.coe_mul]
  have hv : (chi F ζ hζ (η⁻¹ * ε) : ℂ) * (v : ℂ) = (v : ℂ) := by
    rw [chi_coe F ζ hζ (η⁻¹ * ε)]; exact v.property (η⁻¹ * ε) h
  rw [hmul, mul_assoc, hv]

theorem phase_lift_formula (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount) (ε : rootsOfUnity 3 F)
    (x : SymmetricSpace F) :
    f.val (Quotient.mk (coveredRelation F ζ hζ U)
      (x, KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i)) =
      (chi F ζ hζ ε : ℂ) * (S F ζ hζ U R P H f i).val x := by
  rw [S_apply]
  rw [← z_mk F ζ hζ U ε x ((H.atlas U).representative i)]
  exact f.property ε _

def liftFrame (x : SymmetricSpace F) :
    Coefficient F ζ hζ U ≃ₗᵢ[ℂ] Coefficient F ζ hζ U :=
  LinearIsometryEquiv.refl ℂ _

theorem liftFrame_unitary (x : SymmetricSpace F) (v : Coefficient F ζ hζ U) :
    ‖liftFrame F ζ hζ U x v‖ = ‖v‖ := by
  simp [liftFrame]

theorem liftFrame_equivariant (i : Fin (H.atlas U).componentCount)
    (γ : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
    (x : SymmetricSpace F) (v : Coefficient F ζ hζ U) :
    liftFrame F ζ hζ U ((γ : KPCuspArithmetic.PGL2 F) • x)
      (phaseTransport F ζ hζ U (((H.atlas U).line i).rho γ) v) =
    phaseTransport F ζ hζ U (((H.atlas U).line i).rho γ)
      (liftFrame F ζ hζ U x v) := by
  simp [liftFrame]

def liftCoefficient (s : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F) :
    Coefficient F ζ hζ U := ⟨(s i).val x, (s i).property.1 x⟩

theorem liftCoefficient_transition (s : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount)
    (γ : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
    (x : SymmetricSpace F) :
    liftCoefficient F ζ hζ U R P H s i ((γ : KPCuspArithmetic.PGL2 F) • x) =
      phaseTransport F ζ hζ U (((H.atlas U).line i).rho γ)
        (liftCoefficient F ζ hζ U R P H s i x) ∧
    ‖liftCoefficient F ζ hζ U R P H s i ((γ : KPCuspArithmetic.PGL2 F) • x)‖ =
      ‖liftCoefficient F ζ hζ U R P H s i x‖ := by
  have h1 : liftCoefficient F ζ hζ U R P H s i ((γ : KPCuspArithmetic.PGL2 F) • x) =
      phaseTransport F ζ hζ U (((H.atlas U).line i).rho γ)
        (liftCoefficient F ζ hζ U R P H s i x) := by
    apply Subtype.ext
    rw [phaseTransport_apply]
    exact (s i).property.2 γ x
  refine ⟨h1, ?_⟩
  rw [h1]
  exact (phaseTransport F ζ hζ U (((H.atlas U).line i).rho γ)).norm_map
    (liftCoefficient F ζ hζ U R P H s i x)

def phaseCoefficient (s : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount)
    (m : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U)
    (x : SymmetricSpace F) : Coefficient F ζ hζ U :=
  Quotient.lift (fun ε => phaseTransport F ζ hζ U ε
    (liftCoefficient F ζ hζ U R P H s i x)) (by
    intro a b hab
    have hmem : KPCuspGenuineMonodromy.central F ζ hζ (a⁻¹ * b) ∈ U.toOpenSubgroup := by
      have h1 := QuotientGroup.leftRel_apply.mp hab
      simpa [KPContSectorPhaseComponentCharts.centralLevel] using h1
    have hmem' : KPCuspGenuineMonodromy.central F ζ hζ (b⁻¹ * a) ∈ U.toOpenSubgroup := by
      have hconj : KPCuspGenuineMonodromy.central F ζ hζ (b⁻¹ * a) =
          (KPCuspGenuineMonodromy.central F ζ hζ (a⁻¹ * b))⁻¹ := by
        simp only [map_inv, map_mul]
        group
      rw [hconj]; exact U.toOpenSubgroup.inv_mem hmem
    exact phaseTransport_level_ambiguity F ζ hζ U a b hmem'
      (liftCoefficient F ζ hζ U R P H s i x)) m

theorem phaseCoefficient_class (s : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (ε : rootsOfUnity 3 F)
    (x : SymmetricSpace F) :
    (phaseCoefficient F ζ hζ U R P H s i
      (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ε) x : ℂ) =
      (chi F ζ hζ ε : ℂ) * (s i).val x := by
  rw [phaseCoefficient, KPContSectorPhaseComponentCharts.phaseClass,
    QuotientGroup.mk'_apply, Quotient.lift_mk, phaseTransport_apply]
  rfl

theorem phase_component_restriction (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount)
    (m : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U)
    (x : SymmetricSpace F) :
    f.val (KPContSectorPhaseComponentCharts.componentHomeomorph F ζ hζ U R P H
      ⟨i, Quotient.mk _ (m,x)⟩) =
      (phaseCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f) i m x : ℂ) := by
  refine Quotient.inductionOn m ?_
  intro ε
  have hm : KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ε =
      (Quotient.mk _ ε : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U) := rfl
  rw [← hm]
  rw [KPContSectorPhaseComponentCharts.componentHomeomorph_mk, phaseCoefficient_class,
    S_apply]
  rw [← z_mk F ζ hζ U ε x ((H.atlas U).representative i)]
  exact f.property ε _

theorem orbifold_restriction_commutes (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x)
    (m : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U) (y : O.neighborhood) :
    f.val (KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H i x O
      (Quotient.mk _ (m,y))).val =
      (phaseCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f) i m y.val : ℂ) := by
  refine Quotient.inductionOn m ?_
  intro ε
  have hm : KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ε =
      (Quotient.mk _ ε : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U) := rfl
  rw [← hm]
  rw [KPContSectorPhaseComponentCharts.coveredChart_mk, phaseCoefficient_class, S_apply]
  rw [← z_mk F ζ hζ U ε y.val ((H.atlas U).representative i)]
  exact f.property ε _

theorem orbifold_frame_equivariant (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F)
    (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x)
    (σ : MulAction.stabilizer
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) x)
    (y : O.neighborhood) (v : Coefficient F ζ hζ U) :
    liftFrame F ζ hζ U ((σ.val : KPCuspArithmetic.PGL2 F) • y.val)
      (phaseTransport F ζ hζ U (((H.atlas U).line i).rho σ.val) v) =
      phaseTransport F ζ hζ U (((H.atlas U).line i).rho σ.val)
        (liftFrame F ζ hζ U y.val v) := by
  simp [liftFrame]

theorem lift_restriction_commutes (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount) (V : Set (SymmetricSpace F)) :
    (fun x : V => (liftCoefficient F ζ hζ U R P H
      (S F ζ hζ U R P H f) i x.val : ℂ)) =
    (fun x : V => (J F ζ hζ U f).val (x.val, (H.atlas U).representative i)) := by
  funext x
  show ((S F ζ hζ U R P H f) i).val x.val =
    (J F ζ hζ U f).val (x.val, (H.atlas U).representative i)
  rw [S_apply, J_apply]

def cuspPoint (i : Fin (H.atlas U).componentCount)
    (j : Fin ((H.atlas U).cuspAtlas i).cuspCount) (p : KPCuspCharts.Coordinates F) :
    SymmetricSpace F :=
  ((H.atlas U).cuspAtlas i).representative j • KPCuspCharts.toArch F p

def cuspCoefficient (s : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount)
    (j : Fin ((H.atlas U).cuspAtlas i).cuspCount) (p : KPCuspCharts.Coordinates F) :
    Coefficient F ζ hζ U :=
  liftCoefficient F ζ hζ U R P H s i (cuspPoint F ζ hζ U R P H i j p)

private theorem rationalAction_smooth (γ : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F => γ • x) := by
  obtain ⟨B, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  have he : (fun x : SymmetricSpace F =>
      (Matrix.ProjGenLinGroup.mk B : KPCuspArithmetic.PGL2 F) • x) =
      KPCuspSiegel.glAction F B := by
    funext x
    exact KPCuspSiegel.action_mk F B x
  rw [he]
  exact (KPArch.productAction_contDiff (KPCuspLogShape.dimension F)
    (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding B)).of_le le_top

theorem cuspCoefficient_smooth (s : Sections F ζ hζ U R P H)
    (hs : IsSmoothSections F ζ hζ U R P H s)
    (i : Fin (H.atlas U).componentCount)
    (j : Fin ((H.atlas U).cuspAtlas i).cuspCount) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : KPCuspCharts.Coordinates F =>
      (cuspCoefficient F ζ hζ U R P H s i j p : ℂ)) := by
  exact (hs i).comp ((rationalAction_smooth F
    (((H.atlas U).cuspAtlas i).representative j)).comp
      ((KPCuspCharts.toArch_contDiff F).of_le le_top))

theorem cuspCoefficient_transition (s : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount)
    (j : Fin ((H.atlas U).cuspAtlas i).cuspCount)
    (g : KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
      (((H.atlas U).cuspAtlas i).cusp j) (((H.atlas U).cuspAtlas i).representative j))
    (p : KPCuspCharts.Cross F) (t : ℝ) :
    let γ := KPCuspGenuineMonodromy.cuspInclusion F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
      (((H.atlas U).cuspAtlas i).cusp j) (((H.atlas U).cuspAtlas i).representative j) g
    cuspCoefficient F ζ hζ U R P H s i j
      ((((H.atlas U).cuspAtlas i).geometry j).crossAction g p, t) =
      phaseTransport F ζ hζ U (((H.atlas U).line i).rho γ)
        (cuspCoefficient F ζ hζ U R P H s i j (p,t)) ∧
    ‖cuspCoefficient F ζ hζ U R P H s i j
      ((((H.atlas U).cuspAtlas i).geometry j).crossAction g p, t)‖ =
      ‖cuspCoefficient F ζ hζ U R P H s i j (p,t)‖ := by
  dsimp only
  let D := ((H.atlas U).cuspAtlas i).parabolic j
  let G := ((H.atlas U).cuspAtlas i).geometry j
  let γ := KPCuspGenuineMonodromy.cuspInclusion F
    (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
    (((H.atlas U).cuspAtlas i).cusp j) (((H.atlas U).cuspAtlas i).representative j) g
  have ha : (g : KPCuspArithmetic.PGL2 F) • KPCuspCharts.toArch F (p,t) =
      KPCuspCharts.toArch F (G.crossAction g p,t) := by
    obtain ⟨A, hA, hc⟩ := D.upper g g.property
    change KPCuspSiegel.action F _ _ = _
    rw [G.actual_action g A hA hc, G.crossAction_formula g A hA hc p]
    rfl
  have hp : cuspPoint F ζ hζ U R P H i j (G.crossAction g p,t) =
      (γ : KPCuspArithmetic.PGL2 F) • cuspPoint F ζ hζ U R P H i j (p,t) := by
    unfold cuspPoint
    rw [← ha]
    dsimp only [γ]
    rw [KPCuspGenuineMonodromy.cuspInclusion_formula]
    simp only [mul_smul, inv_smul_smul]
  dsimp only [cuspCoefficient]
  change liftCoefficient F ζ hζ U R P H s i
      (cuspPoint F ζ hζ U R P H i j (G.crossAction g p,t)) = _ ∧
    ‖liftCoefficient F ζ hζ U R P H s i
      (cuspPoint F ζ hζ U R P H i j (G.crossAction g p,t))‖ = _
  rw [hp]
  exact liftCoefficient_transition F ζ hζ U R P H s i γ
    (cuspPoint F ζ hζ U R P H i j (p,t))

theorem actual_cusp_atlas_overlap (s : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount)
    (j : Fin ((H.atlas U).cuspAtlas i).cuspCount) :
    let D := ((H.atlas U).cuspAtlas i).parabolic j
    let G := ((H.atlas U).cuspAtlas i).geometry j
    ∀ (a b : Fin G.atlas.chartCount)
      (u : G.atlas.shapeLift a) (v : G.atlas.shapeLift b),
      (QuotientAddGroup.mk u.val : KPCuspCharts.Base F H.totallyComplex
        D.E D.integralUnits) = QuotientAddGroup.mk v.val →
      ∃ g : KPCuspArithmetic.conjugatedStabilizer F
        (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
        (((H.atlas U).cuspAtlas i).cusp j) (((H.atlas U).cuspAtlas i).representative j),
        v.val = u.val + KPCuspLogShape.logarithm F H.totallyComplex D.E
          D.integralUnits (Additive.ofMul (D.ratio g)) ∧
        (∀ z : KPCuspCharts.Torus F D.L,
          G.atlas.lift (z,u.val) = G.atlas.lift (G.torusAction (D.ratio g) z,v.val)) ∧
        (∀ (p : KPCuspCharts.Cross F) (t : ℝ),
          ‖cuspCoefficient F ζ hζ U R P H s i j (G.crossAction g p,t)‖ =
            ‖cuspCoefficient F ζ hζ U R P H s i j (p,t)‖) := by
  dsimp only
  intro a b u v huv
  obtain ⟨g, hv, hg⟩ := (((H.atlas U).cuspAtlas i).geometry j).atlas.transitions
    a b u v huv
  exact ⟨g, hv, hg, fun p t =>
    (cuspCoefficient_transition F ζ hζ U R P H s i j g p t).2⟩

def IsSmoothOrbifoldCuspSections (s : Sections F ζ hζ U R P H) : Prop :=
  (∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x),
      ContDiffOn ℝ (⊤ : ℕ∞) (s i).val O.neighborhood) ∧
  (∀ (i : Fin (H.atlas U).componentCount)
    (j : Fin ((H.atlas U).cuspAtlas i).cuspCount),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : KPCuspCharts.Coordinates F =>
        (cuspCoefficient F ζ hζ U R P H s i j p : ℂ)))

theorem smooth_sections_iff_lifts (s : Sections F ζ hζ U R P H) :
    IsSmoothSections F ζ hζ U R P H s ↔
      IsSmoothOrbifoldCuspSections F ζ hζ U R P H s := by
  constructor
  · intro hs
    exact ⟨fun i _ _ => (hs i).contDiffOn,
      fun i j => cuspCoefficient_smooth F ζ hζ U R P H s hs i j⟩
  · intro hs i
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨O⟩ := KPContSectorPhaseComponentCharts.orbifoldChart_exists F ζ hζ U R P H i x
    exact (hs.1 i x O).contDiffAt (O.isOpen.mem_nhds O.center_mem)

theorem actual_cusp_shape_lift_smooth (s : Sections F ζ hζ U R P H)
    (hs : IsSmoothSections F ζ hζ U R P H s)
    (i : Fin (H.atlas U).componentCount)
    (j : Fin ((H.atlas U).cuspAtlas i).cuspCount)
    (a : Fin (((H.atlas U).cuspAtlas i).geometry j).atlas.chartCount) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : KPCuspCharts.Coordinates F =>
        (cuspCoefficient F ζ hζ U R P H s i j p : ℂ))
      {p | p.1.2 ∈ (((H.atlas U).cuspAtlas i).geometry j).atlas.shapeLift a ∧
        ((H.atlas U).cuspAtlas i).threshold < p.2} := by
  exact (cuspCoefficient_smooth F ζ hζ U R P H s hs i j).contDiffOn

theorem cusp_restriction_commutes (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount)
    (j : Fin ((H.atlas U).cuspAtlas i).cuspCount) (p : KPCuspCharts.Cross F) (t : ℝ) :
    (cuspCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f) i j (p,t) : ℂ) =
      (J F ζ hζ U f).val
        (((H.atlas U).cuspAtlas i).representative j • KPCuspCharts.toArch F (p,t),
          (H.atlas U).representative i) := by
  show ((S F ζ hζ U R P H f) i).val (cuspPoint F ζ hζ U R P H i j (p,t)) =
    (J F ζ hζ U f).val (cuspPoint F ζ hζ U R P H i j (p,t),
      (H.atlas U).representative i)
  rw [S_apply, J_apply]

def componentNorm (s : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) :
    KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i)) → ℝ :=
  Quotient.lift (fun x => ‖(s i).val x‖) (by
    intro x y hxy
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
    have hγy : (s i).val (γ • y) =
        (chi F ζ hζ (((H.atlas U).line i).rho γ) : ℂ) * (s i).val y :=
      (s i).property.2 γ y
    rw [← hγ, hγy, norm_mul, chi_coe F ζ hζ (((H.atlas U).line i).rho γ),
      chi_norm F ζ hζ (((H.atlas U).line i).rho γ), one_mul])

def sectionNorm (s : Sections F ζ hζ U R P H) :
    KPMsFixedHaarDisintegration.Spherical F ζ hζ U → ℝ :=
  fun b => let p := (H.atlas U).components.symm b; componentNorm F ζ hζ U R P H s p.1 p.2

theorem sectionNorm_component (s : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F) :
    sectionNorm F ζ hζ U R P H s
      ((H.atlas U).components ⟨i, Quotient.mk _ x⟩) = ‖(s i).val x‖ := by
  simp only [sectionNorm, componentNorm]
  rw [Homeomorph.symm_apply_apply, Quotient.lift_mk]

theorem sectionNorm_pullback (f : GenuineCoveredScalars F ζ hζ U)
    (v : CoveredSpherical F ζ hζ U) :
    sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H f) (q F ζ hζ U v) = ‖f.val v‖ := by
  obtain ⟨⟨i, w⟩, rfl⟩ :=
    (KPContSectorPhaseComponentCharts.componentHomeomorph F ζ hζ U R P H).surjective v
  refine Quotient.inductionOn w ?_
  rintro ⟨m, x⟩
  refine Quotient.inductionOn m ?_
  intro ε
  rw [KPContSectorPhaseComponentCharts.componentHomeomorph_forget]
  change sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H f)
    ((H.atlas U).components ⟨i, Quotient.mk _ x⟩) = _
  rw [sectionNorm_component, phase_component_restriction]
  change ‖((S F ζ hζ U R P H f) i).val x‖ =
    ‖(phaseCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f) i
      (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ε) x : ℂ)‖
  rw [phaseCoefficient_class, norm_mul, chi_coe, chi_norm, one_mul]

theorem q_closed_and_proper :
    IsClosedMap (q F ζ hζ U) ∧
    ∀ K : Set (KPMsFixedHaarDisintegration.Spherical F ζ hζ U),
      IsCompact K → IsCompact ((q F ζ hζ U) ⁻¹' K) := by
  have hcont := KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U
  have hsurj := KPContSectorQuotientRelationsComparison.q_surjective F ζ hζ U
  have hquot := (KPContSectorQuotientRelationsComparison.q_isOpenMap F ζ hζ U).isQuotientMap
    hcont hsurj
  have hclosed : IsClosedMap (q F ζ hζ U) := by
    intro C hC
    apply hquot.isCoinducing.isClosed_preimage.mp
    have hsat : (q F ζ hζ U) ⁻¹' ((q F ζ hζ U) '' C) =
        ⋃ ε : rootsOfUnity 3 F, (z F ζ hζ U ε) '' C := by
      ext v
      constructor
      · rintro ⟨w, hw, hq⟩
        obtain ⟨ε, hε⟩ := (KPContSectorQuotientRelationsComparison.q_eq_iff
          F ζ hζ U w v).mp hq
        exact Set.mem_iUnion.mpr ⟨ε, w, hw, hε.symm⟩
      · intro hv
        obtain ⟨ε, w, hw, rfl⟩ := Set.mem_iUnion.mp hv
        exact ⟨w, hw, (q_z F ζ hζ U ε w).symm⟩
    rw [hsat]
    exact isClosed_iUnion_of_finite (fun ε => (z F ζ hζ U ε).isClosedMap _ hC)
  have hfib : ∀ y, IsCompact ((q F ζ hζ U) ⁻¹' {y}) := by
    intro y
    obtain ⟨v, rfl⟩ := hsurj y
    have heq : (q F ζ hζ U) ⁻¹' {q F ζ hζ U v} =
        Set.range (fun ε : rootsOfUnity 3 F => z F ζ hζ U ε v) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
      rw [eq_comm, KPContSectorQuotientRelationsComparison.q_eq_iff]
      exact ⟨fun ⟨ε, hε⟩ => ⟨ε, hε.symm⟩, fun ⟨ε, hε⟩ => ⟨ε, hε.symm⟩⟩
    rw [heq]
    exact (Set.finite_range _).isCompact
  exact ⟨hclosed, fun K hK =>
    (isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hcont, hclosed, hfib⟩).isCompact_preimage hK⟩

private theorem sectionNorm_support_preimage (f : GenuineCoveredScalars F ζ hζ U) :
    (q F ζ hζ U) ⁻¹' Function.support
      (sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H f)) = Function.support f.val := by
  ext v
  simp only [Set.mem_preimage, Function.mem_support, sectionNorm_pullback, norm_ne_zero_iff]

theorem tsupport_sectionNorm (f : GenuineCoveredScalars F ζ hζ U) :
    tsupport (sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H f)) =
      q F ζ hζ U '' tsupport f.val := by
  have hs : Function.support (sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H f)) =
      q F ζ hζ U '' Function.support f.val := by
    rw [← sectionNorm_support_preimage F ζ hζ U R P H f]
    exact (Set.image_preimage_eq _
      (KPContSectorQuotientRelationsComparison.q_surjective F ζ hζ U)).symm
  change closure _ = _
  rw [hs]
  exact (q_closed_and_proper F ζ hζ U).1.closure_image_eq_of_continuous
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U) _

theorem hasCompactSupport_iff (f : GenuineCoveredScalars F ζ hζ U) :
    HasCompactSupport f.val ↔
      HasCompactSupport (sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H f)) := by
  change IsCompact (tsupport f.val) ↔ IsCompact (tsupport
    (sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H f)))
  rw [tsupport_sectionNorm F ζ hζ U R P H f]
  constructor
  · intro hf
    exact hf.image (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U)
  · intro hs
    exact ((q_closed_and_proper F ζ hζ U).2 _ hs).of_isClosed_subset
      isClosed_closure (fun v hv => ⟨v, hv, rfl⟩)

end DedekindZetaZeroFree.KPContSectorSmoothFramesSupport

namespace DedekindZetaZeroFree

open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra
open KPContSectorSmoothFramesSupport

theorem kp_cont_sector_smooth_frames_support
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) :
    (∃ E : smoothCovered F ζ hζ U ≃ₗ[ℂ] smoothSections F ζ hζ U R P H,
      ∀ f, (E f).val = S F ζ hζ U R P H f.val) ∧
    (∀ s : Sections F ζ hζ U R P H,
      IsSmoothSections F ζ hζ U R P H s ↔
        IsSmoothOrbifoldCuspSections F ζ hζ U R P H s) ∧
    (∀ (f : GenuineCoveredScalars F ζ hζ U)
      (i : Fin (H.atlas U).componentCount) (ε : rootsOfUnity 3 F)
      (x : SymmetricSpace F),
      f.val (KPContSectorPhaseComponentCharts.componentHomeomorph F ζ hζ U R P H
        ⟨i, Quotient.mk _ (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ε,x)⟩) =
        (chi F ζ hζ ε : ℂ) * (S F ζ hζ U R P H f i).val x) ∧
    (∀ f : GenuineCoveredScalars F ζ hζ U,
      tsupport (sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H f)) =
        q F ζ hζ U '' tsupport f.val) ∧
    (∀ f : GenuineCoveredScalars F ζ hζ U,
      HasCompactSupport f.val ↔
        HasCompactSupport (sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H f))) := by
  refine ⟨⟨smoothS F ζ hζ U R P H, fun f => smoothS_apply F ζ hζ U R P H f⟩, ?_, ?_, ?_, ?_⟩
  · intro s; exact smooth_sections_iff_lifts F ζ hζ U R P H s
  · intro f i ε x
    rw [phase_component_restriction F ζ hζ U R P H f i
        (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ε) x,
      phaseCoefficient_class F ζ hζ U R P H (S F ζ hζ U R P H f) i ε x]
  · intro f; exact tsupport_sectionNorm F ζ hζ U R P H f
  · intro f; exact hasCompactSupport_iff F ζ hζ U R P H f

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Quotients.FiniteOrbitIntegration
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPContSectorFiniteOrbitIntegral

open KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _

include ζ hζ in

theorem card_cubic_center : Nat.card (rootsOfUnity 3 F) = 3 := by
  exact (IsPrimitiveRoot.pow (by norm_num : 0 < 12) hζ
    (by norm_num : 12 = 4 * 3)).card_rootsOfUnity

private lemma ennreal_inv_mul_eq_inv {o c : ℕ} (h : o * c = 3) :
    (3 : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞) = (o : ℝ≥0∞)⁻¹ := by
  have hcast : (o : ℝ≥0∞) * (c : ℝ≥0∞) = 3 := by
    rw [← Nat.cast_mul, h]; norm_num
  have ho0 : o ≠ 0 := by rintro rfl; simp at h
  have hc0 : c ≠ 0 := by rintro rfl; simp at h
  have ho0' : (o : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr ho0
  have hc0' : (c : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  rw [← hcast, ENNReal.mul_inv (Or.inl ho0') (Or.inr hc0'), mul_assoc,
    ENNReal.inv_mul_cancel hc0' ENNReal.coe_ne_top, mul_one]

private lemma measurable_iff_comp_q (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (a : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞) :
    Measurable a ↔ Measurable (a ∘ q F ζ hζ U) := by
  have hmap := Continuous.map_borel_eq
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U)
    (KPContSectorQuotientRelationsComparison.q_surjective F ζ hζ U)
  rw [show KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU F ζ hζ U =
        borel (KPFiniteCuspAtlas.rawXU F ζ hζ U) from rfl,
      show instMeasurableSpaceCoveredSpherical F ζ hζ U =
        borel (CoveredSpherical F ζ hζ U) from rfl]
  rw [measurable_iff_le_map, measurable_iff_le_map, ← hmap, MeasurableSpace.map_comp]

def centralAverage (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞) :
    CoveredSpherical F ζ hζ U → ℝ≥0∞ :=
  fun v => (3 : ℝ≥0∞)⁻¹ * ∑ ε : rootsOfUnity 3 F, ψ (z F ζ hζ U ε v)

def distinctOrbitAverage (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞)
    (v : CoveredSpherical F ζ hζ U) : ℝ≥0∞ :=
  (Nat.card (MulAction.orbit (rootsOfUnity 3 F) v) : ℝ≥0∞)⁻¹ *
    ∑ w ∈ (Finite.finite_mulAction_orbit (M := rootsOfUnity 3 F) v).toFinset, ψ w

theorem centralAverage_invariant (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞)
    (ε : rootsOfUnity 3 F) (v : CoveredSpherical F ζ hζ U) :
    centralAverage F ζ hζ U ψ (z F ζ hζ U ε v) =
      centralAverage F ζ hζ U ψ v := by
  simp only [centralAverage]
  congr 1
  have h1 : (∑ δ : rootsOfUnity 3 F, ψ (z F ζ hζ U δ (z F ζ hζ U ε v))) =
      ∑ δ : rootsOfUnity 3 F, ψ (z F ζ hζ U (δ * ε) v) := by
    apply Finset.sum_congr rfl
    intro δ _
    congr 1
    exact (mul_smul δ ε v).symm
  have h2 : (∑ δ : rootsOfUnity 3 F, ψ (z F ζ hζ U (δ * ε) v)) =
      ∑ δ : rootsOfUnity 3 F, ψ (z F ζ hζ U δ v) := by
    rw [show (∑ δ : rootsOfUnity 3 F, ψ (z F ζ hζ U (δ * ε) v)) =
        ∑ δ : rootsOfUnity 3 F, ψ (z F ζ hζ U ((Equiv.mulRight ε) δ) v) from rfl]
    rw [Equiv.sum_comp (Equiv.mulRight ε) (fun δ => ψ (z F ζ hζ U δ v))]
  rw [h1, h2]

theorem centralAverage_measurable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞) (hψ : Measurable ψ) :
    Measurable (centralAverage F ζ hζ U ψ) := by
  show Measurable (fun v => (3 : ℝ≥0∞)⁻¹ *
    ∑ ε : rootsOfUnity 3 F, ψ (z F ζ hζ U ε v))
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro ε _
  exact hψ.comp (z F ζ hζ U ε).continuous.measurable

theorem existsUnique_borel_descent (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞) (hψ : Measurable ψ) :
    ∃! a : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞,
      Measurable a ∧ ∀ v, a (q F ζ hζ U v) = centralAverage F ζ hζ U ψ v := by
  have hf : Measurable (centralAverage F ζ hζ U ψ) := centralAverage_measurable F ζ hζ U ψ hψ
  have hfiber : ∀ v w, q F ζ hζ U v = q F ζ hζ U w →
      centralAverage F ζ hζ U ψ v = centralAverage F ζ hζ U ψ w := by
    intro v w hvw
    obtain ⟨ε, rfl⟩ :=
      (KPContSectorQuotientRelationsComparison.q_eq_iff F ζ hζ U v w).mp hvw
    exact (centralAverage_invariant F ζ hζ U ψ ε v).symm
  obtain ⟨g, hg⟩ :=
    (KPContSectorQuotientRelationsComparison.q_surjective F ζ hζ U).hasRightInverse
  have hgq : ∀ v, q F ζ hζ U (g (q F ζ hζ U v)) = q F ζ hζ U v :=
    fun v => hg (q F ζ hζ U v)
  refine ⟨fun b => centralAverage F ζ hζ U ψ (g b), ⟨?_, ?_⟩, ?_⟩
  · rw [measurable_iff_comp_q F ζ hζ U]
    have hcomp : (fun b => centralAverage F ζ hζ U ψ (g b)) ∘ q F ζ hζ U =
        centralAverage F ζ hζ U ψ := by
      funext v
      exact hfiber (g (q F ζ hζ U v)) v (hgq v)
    rw [hcomp]
    exact hf
  · intro v
    exact hfiber (g (q F ζ hζ U v)) v (hgq v)
  · intro a ha
    funext b
    obtain ⟨v, rfl⟩ := KPContSectorQuotientRelationsComparison.q_surjective F ζ hζ U b
    exact (ha.2 v).trans (hfiber (g (q F ζ hζ U v)) v (hgq v)).symm

def borelDescent (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞) (hψ : Measurable ψ) :
    KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞ :=
  Classical.choose (existsUnique_borel_descent F ζ hζ U ψ hψ).exists

theorem borelDescent_measurable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞) (hψ : Measurable ψ) :
    Measurable (borelDescent F ζ hζ U ψ hψ) :=
  (Classical.choose_spec (existsUnique_borel_descent F ζ hζ U ψ hψ).exists).1

theorem borelDescent_q (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞) (hψ : Measurable ψ)
    (v : CoveredSpherical F ζ hζ U) :
    borelDescent F ζ hζ U ψ hψ (q F ζ hζ U v) =
      centralAverage F ζ hζ U ψ v :=
  (Classical.choose_spec (existsUnique_borel_descent F ζ hζ U ψ hψ).exists).2 v

private lemma lintegral_centralAverage
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞) (hψ : Measurable ψ) :
    (∫⁻ v, centralAverage F ζ hζ U ψ v ∂coveredMeasure F ζ hζ R U) =
      ∫⁻ v, ψ v ∂coveredMeasure F ζ hζ R U := by
  have hcard : Nat.card (rootsOfUnity 3 F) = 3 :=
    (IsPrimitiveRoot.pow (by norm_num : 0 < 12) hζ
      (by norm_num : 12 = 4 * 3)).card_rootsOfUnity
  have hzmeas : ∀ ε : rootsOfUnity 3 F, Measurable (z F ζ hζ U ε) :=
    fun ε => (z F ζ hζ U ε).continuous.measurable
  have hmp : ∀ ε : rootsOfUnity 3 F,
      (∫⁻ v, ψ (z F ζ hζ U ε v) ∂coveredMeasure F ζ hζ R U) =
        ∫⁻ v, ψ v ∂coveredMeasure F ζ hζ R U :=
    fun ε =>
      (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε).lintegral_comp hψ
  have hmeas : Measurable (fun v => ∑ ε : rootsOfUnity 3 F, ψ (z F ζ hζ U ε v)) :=
    Finset.measurable_sum _ (fun ε _ => hψ.comp (hzmeas ε))
  calc
    (∫⁻ v, centralAverage F ζ hζ U ψ v ∂coveredMeasure F ζ hζ R U)
        = ∫⁻ v, (3 : ℝ≥0∞)⁻¹ * (∑ ε : rootsOfUnity 3 F, ψ (z F ζ hζ U ε v))
            ∂coveredMeasure F ζ hζ R U := rfl
    _ = (3 : ℝ≥0∞)⁻¹ * ∫⁻ v, (∑ ε : rootsOfUnity 3 F, ψ (z F ζ hζ U ε v))
            ∂coveredMeasure F ζ hζ R U := lintegral_const_mul _ hmeas
    _ = (3 : ℝ≥0∞)⁻¹ * ∑ ε : rootsOfUnity 3 F,
            ∫⁻ v, ψ (z F ζ hζ U ε v) ∂coveredMeasure F ζ hζ R U := by
          rw [lintegral_finsetSum (f := fun ε v => ψ (z F ζ hζ U ε v)) Finset.univ
            (fun ε _ => hψ.comp (hzmeas ε))]
    _ = (3 : ℝ≥0∞)⁻¹ * ∑ _ε : rootsOfUnity 3 F,
            ∫⁻ v, ψ v ∂coveredMeasure F ζ hζ R U := by
          congr 1
          exact Finset.sum_congr rfl (fun ε _ => hmp ε)
    _ = (3 : ℝ≥0∞)⁻¹ * ((Nat.card (rootsOfUnity 3 F) : ℝ≥0∞) *
            ∫⁻ v, ψ v ∂coveredMeasure F ζ hζ R U) := by
          congr 1
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    _ = ∫⁻ v, ψ v ∂coveredMeasure F ζ hζ R U := by
          rw [hcard, show (↑(3 : ℕ) : ℝ≥0∞) = 3 from by norm_num, ← mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem lintegral_borelDescent
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞) (hψ : Measurable ψ) :
    (∫⁻ v, ψ v ∂coveredMeasure F ζ hζ R U) =
      ∫⁻ b, borelDescent F ζ hζ U ψ hψ b
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U := by
  rw [← map_q_coveredMeasure F ζ hζ R P U]
  rw [lintegral_map (borelDescent_measurable F ζ hζ U ψ hψ)
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable]
  rw [show (∫⁻ v, borelDescent F ζ hζ U ψ hψ (q F ζ hζ U v)
        ∂coveredMeasure F ζ hζ R U) =
      ∫⁻ v, centralAverage F ζ hζ U ψ v ∂coveredMeasure F ζ hζ R U from
    lintegral_congr (fun v => borelDescent_q F ζ hζ U ψ hψ v)]
  exact (lintegral_centralAverage F ζ hζ R U ψ hψ).symm

theorem orbit_card_mul_stabilizer_card
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (v : CoveredSpherical F ζ hζ U) :
    Nat.card (MulAction.orbit (rootsOfUnity 3 F) v) *
      Nat.card (MulAction.stabilizer (rootsOfUnity 3 F) v) = 3 := by
  have h := Nat.card_congr
    (MulAction.orbitProdStabilizerEquivGroup (G := rootsOfUnity 3 F) v)
  rw [Nat.card_prod] at h
  rw [h, (IsPrimitiveRoot.pow (by norm_num : 0 < 12) hζ (by norm_num : 12 = 4 * 3)).card_rootsOfUnity]

theorem fiber_point_repetitions (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (v w : CoveredSpherical F ζ hζ U) (hw : q F ζ hζ U w = q F ζ hζ U v) :
    Nat.card {ε : rootsOfUnity 3 F // z F ζ hζ U ε v = w} =
      Nat.card (MulAction.stabilizer (rootsOfUnity 3 F) v) := by
  obtain ⟨ε₀, hε₀⟩ := (KPContSectorQuotientRelationsComparison.q_eq_iff F ζ hζ U v w).mp hw.symm
  refine Nat.card_congr ?_
  refine
    { toFun := fun e => ⟨ε₀⁻¹ * e.1, ?_⟩
      invFun := fun h => ⟨ε₀ * h.1, ?_⟩
      left_inv := fun e => Subtype.ext (by
        show (ε₀ : rootsOfUnity 3 F) * (ε₀⁻¹ * (e : rootsOfUnity 3 F)) = (e : rootsOfUnity 3 F)
        rw [← mul_assoc, mul_inv_cancel, one_mul])
      right_inv := fun h => Subtype.ext (by
        show (ε₀ : rootsOfUnity 3 F)⁻¹ * (ε₀ * (h : rootsOfUnity 3 F)) = (h : rootsOfUnity 3 F)
        rw [← mul_assoc, inv_mul_cancel, one_mul]) }
  · rw [MulAction.mem_stabilizer_iff]
    show (ε₀⁻¹ * (e : rootsOfUnity 3 F)) • v = v
    have he : e.1 • v = w := e.2
    rw [mul_smul, he, hε₀, show z F ζ hζ U ε₀ v = ε₀ • v from rfl, ← mul_smul, inv_mul_cancel,
      one_smul]
  · have hh : h.1 • v = v := h.2
    rw [show z F ζ hζ U (ε₀ * (h : rootsOfUnity 3 F)) v =
        (ε₀ * (h : rootsOfUnity 3 F)) • v from rfl, mul_smul, hh, hε₀,
      show z F ζ hζ U ε₀ v = ε₀ • v from rfl]

theorem centralAverage_eq_distinctOrbitAverage
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞)
    (v : CoveredSpherical F ζ hζ U) :
    centralAverage F ζ hζ U ψ v = distinctOrbitAverage F ζ hζ U ψ v := by
  rw [centralAverage, distinctOrbitAverage]
  set S := (Finite.finite_mulAction_orbit (M := rootsOfUnity 3 F) v).toFinset with hS_def
  set g : rootsOfUnity 3 F → CoveredSpherical F ζ hζ U :=
    fun ε => z F ζ hζ U ε v with hg_def
  have hS : Finset.univ.image g = S := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hS_def, Set.Finite.mem_toFinset,
      MulAction.mem_orbit_iff, hg_def]
    exact ⟨fun ⟨a, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, h⟩⟩
  have hfiber : ∀ w ∈ S, (Finset.univ.filter (fun ε => g ε = w)).card =
      Nat.card (MulAction.stabilizer (rootsOfUnity 3 F) v) := by
    intro w hw
    have hwq : q F ζ hζ U w = q F ζ hζ U v := by
      rw [hS_def, Set.Finite.mem_toFinset, MulAction.mem_orbit_iff] at hw
      obtain ⟨ε, hε⟩ := hw
      rw [← hε]
      exact KPContSectorCoveredQuotientVocabulary.q_z F ζ hζ U ε v
    have hcard : (Finset.univ.filter (fun ε => g ε = w)).card =
        Nat.card {ε : rootsOfUnity 3 F // z F ζ hζ U ε v = w} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard, fiber_point_repetitions F ζ hζ U v w hwq]
  have hsum : (∑ ε : rootsOfUnity 3 F, ψ (z F ζ hζ U ε v)) =
      (Nat.card (MulAction.stabilizer (rootsOfUnity 3 F) v) : ℝ≥0∞) * ∑ w ∈ S, ψ w := by
    rw [show (∑ ε : rootsOfUnity 3 F, ψ (z F ζ hζ U ε v)) =
        ∑ ε ∈ Finset.univ, ψ (g ε) from rfl, Finset.sum_comp (fun w => ψ w) g, hS]
    rw [show (∑ w ∈ S,
        (Finset.univ.filter (fun ε => g ε = w)).card • ψ w) =
        ∑ w ∈ S, (Nat.card (MulAction.stabilizer (rootsOfUnity 3 F) v) : ℝ≥0∞) * ψ w from
      Finset.sum_congr rfl fun w hw => by rw [hfiber w hw, nsmul_eq_mul]]
    rw [Finset.mul_sum]
  rw [hsum, ← mul_assoc, ennreal_inv_mul_eq_inv (orbit_card_mul_stabilizer_card F ζ hζ U v)]

theorem centralAverage_indicator
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞)
    (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) :
    centralAverage F ζ hζ U ((q F ζ hζ U ⁻¹' E).indicator ψ) =
      (q F ζ hζ U ⁻¹' E).indicator (centralAverage F ζ hζ U ψ) := by
  funext v
  by_cases hv : q F ζ hζ U v ∈ E
  · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hv), centralAverage, centralAverage]
    congr 1
    apply Finset.sum_congr rfl
    intro ε _
    rw [Set.indicator_of_mem]
    show q F ζ hζ U (z F ζ hζ U ε v) ∈ E
    rw [KPContSectorCoveredQuotientVocabulary.q_z F ζ hζ U ε v]
    exact hv
  · rw [Set.indicator_of_notMem (by simpa using hv), centralAverage]
    have hzero : (∑ ε : rootsOfUnity 3 F,
        ((q F ζ hζ U ⁻¹' E).indicator ψ) (z F ζ hζ U ε v)) = 0 := by
      apply Finset.sum_eq_zero
      intro ε _
      rw [Set.indicator_of_notMem]
      show q F ζ hζ U (z F ζ hζ U ε v) ∉ E
      rw [KPContSectorCoveredQuotientVocabulary.q_z F ζ hζ U ε v]
      exact hv
    rw [hzero, mul_zero]

theorem lintegral_indicator_borelDescent
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞) (hψ : Measurable ψ)
    (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hE : MeasurableSet E) :
    (∫⁻ v, (q F ζ hζ U ⁻¹' E).indicator ψ v ∂coveredMeasure F ζ hζ R U) =
      ∫⁻ b, E.indicator (borelDescent F ζ hζ U ψ hψ) b
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U := by
  have hqm : Measurable (q F ζ hζ U) :=
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable
  have hφ : Measurable ((q F ζ hζ U ⁻¹' E).indicator ψ) := hψ.indicator (hqm hE)
  rw [lintegral_borelDescent F ζ hζ R P U ((q F ζ hζ U ⁻¹' E).indicator ψ) hφ]
  refine lintegral_congr (fun b => ?_)
  obtain ⟨v, rfl⟩ := KPContSectorQuotientRelationsComparison.q_surjective F ζ hζ U b
  rw [borelDescent_q F ζ hζ U ((q F ζ hζ U ⁻¹' E).indicator ψ) hφ v,
    centralAverage_indicator F ζ hζ U ψ E]
  by_cases hv : q F ζ hζ U v ∈ E
  · rw [Set.indicator_of_mem (s := q F ζ hζ U ⁻¹' E) (a := v) (by simpa using hv)
        (centralAverage F ζ hζ U ψ),
      Set.indicator_of_mem (s := E) (a := q F ζ hζ U v) hv (borelDescent F ζ hζ U ψ hψ),
      borelDescent_q F ζ hζ U ψ hψ v]
  · rw [Set.indicator_of_notMem (s := q F ζ hζ U ⁻¹' E) (a := v) (by simpa using hv)
        (centralAverage F ζ hζ U ψ),
      Set.indicator_of_notMem (s := E) (a := q F ζ hζ U v) hv (borelDescent F ζ hζ U ψ hψ)]

end DedekindZetaZeroFree.KPContSectorFiniteOrbitIntegral

namespace DedekindZetaZeroFree

open KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport
open KPContSectorFiniteOrbitIntegral

theorem kp_cont_sector_finite_orbit_integral
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞) (hψ : Measurable ψ) :
    Nat.card (rootsOfUnity 3 F) = 3 ∧
    (∀ (ε : rootsOfUnity 3 F) v,
      centralAverage F ζ hζ U ψ (z F ζ hζ U ε v) = centralAverage F ζ hζ U ψ v) ∧
    (∀ v, centralAverage F ζ hζ U ψ v = distinctOrbitAverage F ζ hζ U ψ v) ∧
    (∀ (v w : CoveredSpherical F ζ hζ U), q F ζ hζ U w = q F ζ hζ U v →
      Nat.card {ε : rootsOfUnity 3 F // z F ζ hζ U ε v = w} =
        Nat.card (MulAction.stabilizer (rootsOfUnity 3 F) v)) ∧
    ∃! a : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞,
      Measurable a ∧
      (∀ v, a (q F ζ hζ U v) = centralAverage F ζ hζ U ψ v) ∧
      ((∫⁻ v, ψ v ∂coveredMeasure F ζ hζ R U) =
        ∫⁻ b, a b ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) ∧
      (∀ E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), MeasurableSet E →
        (∫⁻ v, (q F ζ hζ U ⁻¹' E).indicator ψ v ∂coveredMeasure F ζ hζ R U) =
          ∫⁻ b, E.indicator a b
            ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (IsPrimitiveRoot.pow (by norm_num : 0 < 12) hζ
      (by norm_num : 12 = 4 * 3)).card_rootsOfUnity
  · intro ε v
    exact centralAverage_invariant F ζ hζ U ψ ε v
  · intro v
    exact centralAverage_eq_distinctOrbitAverage F ζ hζ U ψ v
  · intro v w hw
    exact fiber_point_repetitions F ζ hζ U v w hw
  · refine ⟨borelDescent F ζ hζ U ψ hψ, ⟨borelDescent_measurable F ζ hζ U ψ hψ,
      borelDescent_q F ζ hζ U ψ hψ, lintegral_borelDescent F ζ hζ R P U ψ hψ,
      fun E hE => lintegral_indicator_borelDescent F ζ hζ R P U ψ hψ E hE⟩, ?_⟩
    intro a ha
    exact (existsUnique_borel_descent F ζ hζ U ψ hψ).unique ⟨ha.1, ha.2.1⟩
      ⟨borelDescent_measurable F ζ hζ U ψ hψ, borelDescent_q F ζ hζ U ψ hψ⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.GenuineL2.LineNormDisintegration
section







noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPContSectorFixedLineNormIntegrals

open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra
open KPContSectorSmoothFramesSupport KPContSectorFixedPushforwardSupport
open KPMsFixedHaarDisintegration

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def lineNorm (f : GenuineCoveredScalars F ζ hζ U) :
    KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞ :=
  fun b => ENNReal.ofReal (sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H f) b ^ 2)

def componentLineNorm (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount) :
    KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i)) → ℝ≥0∞ :=
  fun x => ENNReal.ofReal
    (componentNorm F ζ hζ U R P H (S F ζ hζ U R P H f) i x ^ 2)

structure NormIdentities (f : GenuineCoveredScalars F ζ hζ U) : Prop where

  fiber_norm : ∀ v w : CoveredSpherical F ζ hζ U,
    q F ζ hζ U v = q F ζ hζ U w → ‖f.val v‖ ^ 2 = ‖f.val w‖ ^ 2

  pullback : ∀ v : CoveredSpherical F ζ hζ U,
    lineNorm F ζ hζ U R P H f (q F ζ hζ U v) = ENNReal.ofReal (‖f.val v‖ ^ 2)

  borel : Measurable (lineNorm F ζ hζ U R P H f)

  unique : ∀ n : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞,
    (∀ v, n (q F ζ hζ U v) = ENNReal.ofReal (‖f.val v‖ ^ 2)) →
      n = lineNorm F ζ hζ U R P H f
  component : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F),
    lineNorm F ζ hζ U R P H f ((H.atlas U).components ⟨i, Quotient.mk _ x⟩) =
      ENNReal.ofReal (‖(S F ζ hζ U R P H f i).val x‖ ^ 2)
  component_pullback : ∀ (i : Fin (H.atlas U).componentCount)
      (x : KPCuspSiegel.OrbitQuotient F
        (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))),
    lineNorm F ζ hζ U R P H f
      (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i) x) =
        componentLineNorm F ζ hζ U R P H f i x
  component_borel : ∀ i, Measurable (componentLineNorm F ζ hζ U R P H f i)

  restricted_pushforward : ∀ E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), MeasurableSet E →
    (∫⁻ v in (q F ζ hζ U) ⁻¹' E, ENNReal.ofReal (‖f.val v‖ ^ 2)
      ∂coveredMeasure F ζ hζ R U) =
    ∫⁻ b in E, lineNorm F ζ hζ U R P H f b ∂sphericalMeasure F ζ hζ R P U

  cutoff_pushforward : ∀ (c : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞), Measurable c →
    ∀ E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), MeasurableSet E →
    (∫⁻ v in (q F ζ hζ U) ⁻¹' E,
      c (q F ζ hζ U v) * ENNReal.ofReal (‖f.val v‖ ^ 2) ∂coveredMeasure F ζ hζ R U) =
    ∫⁻ b in E, c b * lineNorm F ζ hζ U R P H f b ∂sphericalMeasure F ζ hζ R P U

  component_integral : ∀ E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), MeasurableSet E →
    (∫⁻ b in E, lineNorm F ζ hζ U R P H f b ∂sphericalMeasure F ζ hζ R P U) =
    ∑ i : Fin (H.atlas U).componentCount, (H.disintegration U).componentWeight i *
      ∫⁻ x in (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i)) ⁻¹' E,
        componentLineNorm F ζ hζ U R P H f i x
        ∂KPFiniteCuspAtlas.quotientVolume F
          (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
          ((H.atlas U).cuspAtlas i).fundamentalDomain
  cutoff_component_integral :
    ∀ (c : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞), Measurable c →
    ∀ E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), MeasurableSet E →
    (∫⁻ b in E, c b * lineNorm F ζ hζ U R P H f b ∂sphericalMeasure F ζ hζ R P U) =
    ∑ i : Fin (H.atlas U).componentCount, (H.disintegration U).componentWeight i *
      ∫⁻ x in (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i)) ⁻¹' E,
        c (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i) x) *
          componentLineNorm F ζ hζ U R P H f i x
        ∂KPFiniteCuspAtlas.quotientVolume F
          (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
          ((H.atlas U).cuspAtlas i).fundamentalDomain

  cusp_integral : ∀ (Y : ℝ) (hY : AdmissibleCutoff (H.atlas U) Y),
    (∫⁻ b in cuspEnds (H.atlas U) Y, lineNorm F ζ hζ U R P H f b
      ∂sphericalMeasure F ζ hζ R P U) =
    (H.disintegration U).beta Set.univ *
      ∫⁻ r : Set.Ioi Y, ∫⁻ ω, ∫⁻ x,
        lineNorm F ζ hζ U R P H f ((H.disintegration U).chart Y hY (x,r))
        ∂(H.disintegration U).unipotent ω ∂probability (H.atlas U) (H.disintegration U).beta
        ∂Measure.comap (Subtype.val : Set.Ioi Y → ℝ) radialMeasure

  cutoff_cusp_integral : ∀ (Y : ℝ) (hY : AdmissibleCutoff (H.atlas U) Y)
      (c : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞), Measurable c →
    ∀ E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), MeasurableSet E →
    (∫⁻ b in cuspEnds (H.atlas U) Y ∩ E,
      c b * lineNorm F ζ hζ U R P H f b ∂sphericalMeasure F ζ hζ R P U) =
    (H.disintegration U).beta Set.univ *
      ∫⁻ r : Set.Ioi Y, ∫⁻ ω, ∫⁻ x,
        E.indicator (fun b => c b * lineNorm F ζ hζ U R P H f b)
          ((H.disintegration U).chart Y hY (x,r))
        ∂(H.disintegration U).unipotent ω ∂probability (H.atlas U) (H.disintegration U).beta
        ∂Measure.comap (Subtype.val : Set.Ioi Y → ℝ) radialMeasure

  chart_coefficient : ∀ (Y : ℝ) (hY : AdmissibleCutoff (H.atlas U) Y)
      (j : CuspIndex (H.atlas U)) (p : KPCuspCharts.Cross F) (r : Set.Ioi Y),
    lineNorm F ζ hζ U R P H f ((H.disintegration U).chart Y hY (⟨j, Quotient.mk _ p⟩,r)) =
    ENNReal.ofReal (‖cuspCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f) j.1 j.2
      ((p.1, p.2 + sectionShape F H.totallyComplex (H.disintegration U).radial.slot
        ⟨r.val, lt_trans hY.1 r.property⟩), logHeight (F := F) r.val)‖ ^ 2)

  cutoff_section_integral : ∀ (Y : ℝ) (hY : AdmissibleCutoff (H.atlas U) Y)
      (c : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞), Measurable c →
    (∫⁻ b in cuspEnds (H.atlas U) Y, c b * lineNorm F ζ hζ U R P H f b
      ∂sphericalMeasure F ζ hζ R P U) =
    ∫⁻ r : Set.Ioi Y, ∑ j : CuspIndex (H.atlas U),
      ((H.disintegration U).componentWeight j.1 /
        ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
        ∫⁻ x, c ((H.disintegration U).chart Y hY (⟨j,x⟩,r)) *
          lineNorm F ζ hζ U R P H f ((H.disintegration U).chart Y hY (⟨j,x⟩,r))
          ∂(Geometry (H.atlas U) j).sectionMeasure
      ∂Measure.comap (Subtype.val : Set.Ioi Y → ℝ) radialMeasure

  lp_norm : ∀ hf : MemLp f.val 2 (coveredMeasure F ζ hζ R U),
    ‖hf.toLp f.val‖ ^ 2 =
      (∫⁻ b, lineNorm F ζ hζ U R P H f b ∂sphericalMeasure F ζ hζ R P U).toReal

end DedekindZetaZeroFree.KPContSectorFixedLineNormIntegrals

namespace DedekindZetaZeroFree

open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra
open KPContSectorSmoothFramesSupport KPContSectorFixedPushforwardSupport
open KPContSectorFiniteOrbitIntegral KPContSectorFixedLineNormIntegrals
open KPContSectorQuotientRelationsComparison
open KPMsFixedHaarDisintegration

private theorem fixedLine_sigma_integral {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, OpensMeasurableSpace (X i)]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : (Σ i, X i) ≃ₜ Y) (μ : Measure Y) (w : ι → ℝ≥0∞) (ν : ∀ i, Measure (X i))
    (hm : ∀ i, μ.restrict (Set.range (fun x : X i => e ⟨i,x⟩)) =
      w i • Measure.map (fun x : X i => e ⟨i,x⟩) (ν i))
    (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂μ) = ∑ i, w i * ∫⁻ x, g (e ⟨i,x⟩) ∂ν i := by
  classical
  let s : ι → Set Y := fun i => Set.range (fun x : X i => e ⟨i,x⟩)
  have hs : ∀ i, MeasurableSet (s i) := by
    intro i
    have heq : s i = e '' Set.range (@Sigma.mk ι X i) := by
      exact Set.range_comp e (@Sigma.mk ι X i)
    rw [heq]
    exact (e.isOpenMap _ isOpen_range_sigmaMk).measurableSet
  have hd : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨x, rfl⟩ ⟨z, he⟩
    have h := congrArg Sigma.fst (e.injective he)
    exact hij h.symm
  have hu : (⋃ i, s i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨⟨i,x⟩, rfl⟩ := e.surjective y
    exact Set.mem_iUnion.mpr ⟨i, x, rfl⟩
  have hμ : μ = Measure.sum (fun i => μ.restrict (s i)) := by
    rw [← Measure.restrict_iUnion hd hs, hu, Measure.restrict_univ]
  rw [hμ, lintegral_sum_measure, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i hi
  have hmi : Measurable (fun x : X i => e ⟨i,x⟩) :=
    (e.continuous.comp continuous_sigmaMk).measurable
  rw [hm i, lintegral_smul_measure, lintegral_map hg hmi]
  rfl

theorem kp_cont_sector_fixed_line_norm_integrals
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (f : KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ U)
    (hf : Measurable f.val) :
    KPContSectorFixedLineNormIntegrals.NormIdentities F ζ hζ U R P H f := by
  classical
  letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
  let ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞ :=
    fun v => ENNReal.ofReal (‖f.val v‖ ^ 2)
  have hψ : Measurable ψ :=
    ENNReal.measurable_ofReal.comp (hf.norm.pow_const 2)
  have hqm : Measurable (q F ζ hζ U) := (q_continuous F ζ hζ U).measurable
  have hpull : ∀ v : CoveredSpherical F ζ hζ U,
      lineNorm F ζ hζ U R P H f (q F ζ hζ U v) = ENNReal.ofReal (‖f.val v‖ ^ 2) := by
    intro v
    simp only [lineNorm, sectionNorm_pullback F ζ hζ U R P H f v]
  have havg : ∀ v : CoveredSpherical F ζ hζ U,
      centralAverage F ζ hζ U ψ v = ENNReal.ofReal (‖f.val v‖ ^ 2) := by
    intro v
    have hsum : (∑ ε : rootsOfUnity 3 F, ψ (z F ζ hζ U ε v)) = 3 * ψ v := by
      refine Quotient.inductionOn v ?_
      intro p
      obtain ⟨x, c⟩ := p
      have hterm : ∀ ε : rootsOfUnity 3 F,
          ψ (z F ζ hζ U ε (Quotient.mk _ (x, c))) = ψ (Quotient.mk _ (x, c)) := by
        intro ε
        have hε : f.val (Quotient.mk (coveredRelation F ζ hζ U)
              (x, KPCuspGenuineMonodromy.central F ζ hζ ε * c)) =
            (chi F ζ hζ ε : ℂ) * f.val (Quotient.mk (coveredRelation F ζ hζ U) (x, c)) := by
          have h := f.property ε (Quotient.mk (coveredRelation F ζ hζ U) (x, c))
          simpa only [z_mk] using h
        show ENNReal.ofReal (‖f.val (z F ζ hζ U ε
              (Quotient.mk (coveredRelation F ζ hζ U) (x, c)))‖ ^ 2) =
            ENNReal.ofReal (‖f.val (Quotient.mk (coveredRelation F ζ hζ U) (x, c))‖ ^ 2)
        rw [z_mk, hε, norm_mul]
        rw [show ‖((chi F ζ hζ) ε : ℂ)‖ = 1 by
          rw [chi_coe F ζ hζ ε]; exact chi_norm F ζ hζ ε]
        rw [one_mul]
      rw [Finset.sum_congr rfl (fun ε _ => hterm ε), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, card_cubic_center F ζ hζ]
      simp
    simp only [centralAverage]
    rw [hsum, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hdesc : borelDescent F ζ hζ U ψ hψ = lineNorm F ζ hζ U R P H f := by
    funext b
    obtain ⟨v, rfl⟩ := q_surjective F ζ hζ U b
    rw [borelDescent_q F ζ hζ U ψ hψ v, havg v, hpull v]
  have hcpl : ∀ (i : Fin (H.atlas U).componentCount)
      (x : KPCuspSiegel.OrbitQuotient F
        (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))),
      lineNorm F ζ hζ U R P H f
        (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i) x) =
        componentLineNorm F ζ hζ U R P H f i x := by
    intro i x
    refine Quotient.inductionOn x ?_
    intro y
    simp only [lineNorm, componentLineNorm, sectionNorm]
    rw [← (H.atlas U).components_formula i (Quotient.mk _ y)]
    rw [show (H.atlas U).components.symm ((H.atlas U).components ⟨i, Quotient.mk _ y⟩) =
        ⟨i, Quotient.mk _ y⟩ from Equiv.symm_apply_apply _ _]
  have hcompNorm : ∀ i : Fin (H.atlas U).componentCount,
      Measurable (componentNorm F ζ hζ U R P H (S F ζ hζ U R P H f) i) := by
    intro i
    rw [measurable_from_quotient]
    show Measurable (fun x : SymmetricSpace F => ‖(S F ζ hζ U R P H f i).val x‖)
    have h1 : Measurable (fun x : SymmetricSpace F => (S F ζ hζ U R P H f i).val x) := by
      have h2 : (fun x : SymmetricSpace F => (S F ζ hζ U R P H f i).val x) =
          fun x => f.val (Quotient.mk (coveredRelation F ζ hζ U)
            (x, (H.atlas U).representative i)) := by
        funext x; rw [S_apply]
      rw [h2]
      refine hf.comp ?_
      exact (continuous_quotient_mk'.comp
        (continuous_id.prodMk continuous_const)).measurable
    exact h1.norm
  have hdecomp (g : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞) (hg : Measurable g)
      (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hE : MeasurableSet E) :
      (∫⁻ b in E, g b ∂sphericalMeasure F ζ hζ R P U) =
      ∑ i : Fin (H.atlas U).componentCount, (H.disintegration U).componentWeight i *
        ∫⁻ x in (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i)) ⁻¹' E,
          g (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i) x)
          ∂KPFiniteCuspAtlas.quotientVolume F
            (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
            ((H.atlas U).cuspAtlas i).fundamentalDomain := by
    rw [← lintegral_indicator hE]
    letI : ∀ i : Fin (H.atlas U).componentCount,
        OpensMeasurableSpace (KPCuspSiegel.OrbitQuotient F
          (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))) :=
      fun i => ⟨MeasurableSpace.generateFrom_le (fun s hs =>
        measurableSet_quotient.mpr
          ((show IsOpen s from hs).preimage continuous_quotient_mk').measurableSet)⟩
    have hmaps : ∀ i, KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i) =
        fun x => (H.atlas U).components ⟨i,x⟩ := by
      intro i; funext x; exact ((H.atlas U).components_formula i x).symm
    have hm := fun i => (H.disintegration U).component_measure i
    simp only [hmaps] at hm ⊢
    rw [fixedLine_sigma_integral (H.atlas U).components _ _ _ hm _ (hg.indicator hE)]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    have hmi : Measurable (fun x => (H.atlas U).components ⟨i,x⟩) :=
      ((H.atlas U).components.continuous.comp continuous_sigmaMk).measurable
    rw [← lintegral_indicator (hE.preimage hmi)]
    apply lintegral_congr
    intro x
    by_cases hx : (H.atlas U).components ⟨i,x⟩ ∈ E <;> simp [hx]
  have hln : Measurable (lineNorm F ζ hζ U R P H f) := by
    rw [← hdesc]; exact borelDescent_measurable F ζ hζ U ψ hψ
  refine
    { fiber_norm := fun v w h => ?_
      pullback := hpull
      borel := ?_
      unique := fun n hn => ?_
      component := fun i x => ?_
      component_pullback := hcpl
      component_borel := fun i => ?_
      restricted_pushforward := fun E hE => ?_
      cutoff_pushforward := fun c hc E hE => ?_
      component_integral := fun E hE => ?_
      cutoff_component_integral := fun c hc E hE => ?_
      cusp_integral := fun Y hY => ?_
      cutoff_cusp_integral := fun Y hY c hc E hE => ?_
      chart_coefficient := fun Y hY j p r => ?_
      cutoff_section_integral := fun Y hY c hc => ?_
      lp_norm := fun hf2 => ?_ }
  · have hab : ENNReal.ofReal (‖f.val v‖ ^ 2) = ENNReal.ofReal (‖f.val w‖ ^ 2) := by
      rw [← hpull v, h, hpull w]
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hab
  · rw [← hdesc]; exact borelDescent_measurable F ζ hζ U ψ hψ
  · funext b
    obtain ⟨v, rfl⟩ := q_surjective F ζ hζ U b
    rw [hn v, hpull v]
  · simp only [lineNorm, sectionNorm_component F ζ hζ U R P H (S F ζ hζ U R P H f) i x]
  · exact ENNReal.measurable_ofReal.comp ((hcompNorm i).pow_const 2)
  · have hmeas : MeasurableSet ((q F ζ hζ U) ⁻¹' E) := hE.preimage hqm
    rw [← lintegral_indicator hmeas ψ, ← lintegral_indicator hE (lineNorm F ζ hζ U R P H f)]
    rw [← hdesc]
    exact lintegral_indicator_borelDescent F ζ hζ R P U ψ hψ E hE
  · have hmeas : MeasurableSet ((q F ζ hζ U) ⁻¹' E) := hE.preimage hqm
    have hFmeas : Measurable (fun b => E.indicator
        (fun b => c b * lineNorm F ζ hζ U R P H f b) b) :=
      (hc.mul (by rw [← hdesc]; exact borelDescent_measurable F ζ hζ U ψ hψ)).indicator hE
    have h1 : (∫⁻ b, E.indicator (fun b => c b * lineNorm F ζ hζ U R P H f b) b
          ∂sphericalMeasure F ζ hζ R P U) =
        ∫⁻ v, (q F ζ hζ U ⁻¹' E).indicator
            (fun v => c (q F ζ hζ U v) * ψ v) v ∂coveredMeasure F ζ hζ R U := by
      rw [← map_q_coveredMeasure F ζ hζ R P U, lintegral_map hFmeas hqm]
      apply lintegral_congr
      intro v
      by_cases hv : q F ζ hζ U v ∈ E
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (Set.mem_preimage.mpr hv)]
        exact congrArg (fun t => c (q F ζ hζ U v) * t) (hpull v)
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (by
          simpa only [Set.mem_preimage] using hv)]
    rw [← lintegral_indicator hmeas (fun v => c (q F ζ hζ U v) * ψ v),
      ← lintegral_indicator hE (fun b => c b * lineNorm F ζ hζ U R P H f b)]
    exact h1.symm
  · rw [hdecomp _ hln E hE]
    apply Finset.sum_congr rfl
    intro i hi
    simp_rw [hcpl i]
  · rw [hdecomp (fun b => c b * lineNorm F ζ hζ U R P H f b) (hc.mul hln) E hE]
    apply Finset.sum_congr rfl
    intro i hi
    simp_rw [hcpl i]
  · exact (H.disintegration U).cusp_integral Y hY (lineNorm F ζ hζ U R P H f) (by
      rw [← hdesc]; exact borelDescent_measurable F ζ hζ U ψ hψ)
  · have hφ : Measurable (E.indicator (fun b => c b * lineNorm F ζ hζ U R P H f b)) :=
      (hc.mul (by rw [← hdesc]; exact borelDescent_measurable F ζ hζ U ψ hψ)).indicator hE
    have hD := (H.disintegration U).cusp_integral Y hY
      (E.indicator (fun b => c b * lineNorm F ζ hζ U R P H f b)) hφ
    have hstep : (∫⁻ b in cuspEnds (H.atlas U) Y ∩ E,
          c b * lineNorm F ζ hζ U R P H f b ∂sphericalMeasure F ζ hζ R P U)
        = ∫⁻ b in cuspEnds (H.atlas U) Y,
            E.indicator (fun b => c b * lineNorm F ζ hζ U R P H f b) b
          ∂sphericalMeasure F ζ hζ R P U := by
      rw [show cuspEnds (H.atlas U) Y ∩ E = E ∩ cuspEnds (H.atlas U) Y from Set.inter_comm _ _,
        ← setLIntegral_indicator hE]
    exact hstep.trans hD
  · rw [(H.disintegration U).chart_formula Y hY j p r, hcpl j.1]
    simp only [componentLineNorm]
    have h1 : componentNorm F ζ hζ U R P H (S F ζ hζ U R P H f) j.1
        (KPCuspSiegel.projection F
          (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative j.1))
          (((H.atlas U).cuspAtlas j.1).representative j.2 •
            KPCuspCharts.toArch F
              ((p.1, p.2 + sectionShape F H.totallyComplex
                (H.disintegration U).radial.slot ⟨r.val, lt_trans hY.1 r.property⟩),
                logHeight (F := F) r.val))) =
        ‖cuspCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f) j.1 j.2
          ((p.1, p.2 + sectionShape F H.totallyComplex
            (H.disintegration U).radial.slot ⟨r.val, lt_trans hY.1 r.property⟩),
            logHeight (F := F) r.val)‖ := by
      rw [show KPCuspSiegel.projection F
          (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative j.1)) _ =
          Quotient.mk _ _ from rfl]
      rw [componentNorm, Quotient.lift_mk]
      rw [show (S F ζ hζ U R P H f j.1).val _ =
          ((cuspCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f) j.1 j.2
            ((p.1, p.2 + sectionShape F H.totallyComplex
              (H.disintegration U).radial.slot ⟨r.val, lt_trans hY.1 r.property⟩),
              logHeight (F := F) r.val)) : ℂ) from ?_]
      · rfl
      · rw [S_apply, ← J_apply]
        exact (cusp_restriction_commutes F ζ hζ U R P H f j.1 j.2 _ _).symm
    rw [h1]
  · let D := H.disintegration U
    have hφ : Measurable (fun b => c b * lineNorm F ζ hζ U R P H f b) := hc.mul hln
    rw [D.cusp_integral Y hY _ hφ]
    rw [← lintegral_const_mul' (D.beta Set.univ) _ D.finite_beta.measure_univ_lt_top.ne]
    apply lintegral_congr
    intro r
    rw [probability, lintegral_smul_measure]
    change D.beta Set.univ * ((D.beta Set.univ)⁻¹ * _) = _
    rw [← mul_assoc, ENNReal.mul_inv_cancel D.positive_beta D.finite_beta.measure_univ_lt_top.ne,
      one_mul]
    exact (D.section_disintegration
      (fun x => c (D.chart Y hY (x,r)) * lineNorm F ζ hζ U R P H f (D.chart Y hY (x,r)))
      (hφ.comp ((D.measurable_chart Y hY).comp
        (measurable_id.prodMk measurable_const)))).symm
  · rw [Lp.norm_toLp f.val hf2,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
        hf2.aestronglyMeasurable]
    have hlm : Measurable (lineNorm F ζ hζ U R P H f) := by
      rw [← hdesc]; exact borelDescent_measurable F ζ hζ U ψ hψ
    have hkey : (∫⁻ v, ψ v ∂coveredMeasure F ζ hζ R U) =
        ∫⁻ b, lineNorm F ζ hζ U R P H f b
          ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U := by
      rw [← map_q_coveredMeasure F ζ hζ R P U, lintegral_map hlm hqm]
      apply lintegral_congr
      intro v
      exact (hpull v).symm
    have hinner : (∫⁻ v, ‖f.val v‖ₑ ^ (ENNReal.toReal 2)
          ∂coveredMeasure F ζ hζ R U) =
        ∫⁻ v, ψ v ∂coveredMeasure F ζ hζ R U := by
      apply lintegral_congr
      intro v
      rw [show ‖f.val v‖ₑ = ENNReal.ofReal ‖f.val v‖ by simp, ENNReal.toReal_ofNat,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f.val v)) (by norm_num),
        show (‖f.val v‖ : ℝ) ^ (2 : ℝ) = ‖f.val v‖ ^ 2 from Real.rpow_two _]
    rw [hinner, hkey]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ENNReal.toReal_nonneg]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.GenuineL2.LineSectionIsometry
section







noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContSectorLineL2Isometry

open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra
open KPContSectorFixedPushforwardSupport KPContSectorSmoothFramesSupport
open KPContSectorPhaseComponentCharts
open KPMsFixedHaarDisintegration

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def scalarRepresentative (s : Sections F ζ hζ U R P H) :
    GenuineCoveredScalars F ζ hζ U :=
  (J F ζ hζ U).symm ((H.atlas U).scalar_realization.symm s)

theorem scalarRepresentative_mk (s : Sections F ζ hζ U R P H)
    (x : SymmetricSpace F) (c : FiniteCover F ζ hζ) :
    (scalarRepresentative F ζ hζ U R P H s).val
      (Quotient.mk (coveredRelation F ζ hζ U) (x,c)) =
        ((H.atlas U).scalar_realization.symm s).val (x,c) := by
  rfl

theorem scalarRepresentative_eq_symm (s : Sections F ζ hζ U R P H) :
    scalarRepresentative F ζ hζ U R P H s = (S F ζ hζ U R P H).symm s := by
  rfl

private lemma recovery_phase (s : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (m : PhaseSheets F ζ hζ U) (x : SymmetricSpace F) :
    (scalarRepresentative F ζ hζ U R P H s).val
      (componentHomeomorph F ζ hζ U R P H ⟨i, Quotient.mk _ (m,x)⟩) =
      (phaseCoefficient F ζ hζ U R P H s i m x : ℂ) := by
  have heq : S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s) = s :=
    (S F ζ hζ U R P H).apply_symm_apply s
  simpa only [heq] using phase_component_restriction F ζ hζ U R P H
    (scalarRepresentative F ζ hζ U R P H s) i m x

theorem borel_iff (s : Sections F ζ hζ U R P H) :
    (∀ i, Measurable (s i).val) ↔
      Measurable (scalarRepresentative F ζ hζ U R P H s).val := by
  constructor
  · intro hs
    let D := Fin (H.atlas U).componentCount × (PhaseSheets F ζ hζ U × SymmetricSpace F)
    let π : D → CoveredSpherical F ζ hζ U := fun p =>
      componentHomeomorph F ζ hζ U R P H ⟨p.1, Quotient.mk _ p.2⟩
    have hπ : Continuous π := by
      apply continuous_prod_of_discrete_left.mpr
      intro i
      have hq : Continuous (fun p : PhaseSheets F ζ hζ U × SymmetricSpace F =>
          (Quotient.mk _ p : PhaseComponent F ζ hζ U R P H i)) := continuous_quotient_mk'
      exact (componentHomeomorph F ζ hζ U R P H).continuous.comp
        (continuous_sigmaMk.comp hq)
    have hsurj : Function.Surjective π := by
      intro v
      obtain ⟨⟨i,w⟩, hw⟩ := (componentHomeomorph F ζ hζ U R P H).surjective v
      obtain ⟨p, rfl⟩ := Quotient.exists_rep w
      exact ⟨(i,p), hw⟩
    letI : MeasurableSpace (PhaseSheets F ζ hζ U) := borel _
    letI : BorelSpace (PhaseSheets F ζ hζ U) := ⟨rfl⟩
    have hmeas : Measurable ((scalarRepresentative F ζ hζ U R P H s).val ∘ π) := by
      apply measurable_from_prod_countable_right
      intro i
      apply measurable_from_prod_countable_right
      intro m
      refine Quotient.inductionOn m ?_
      intro ε
      have heq : (fun x : SymmetricSpace F =>
        (scalarRepresentative F ζ hζ U R P H s).val (π (i, (Quotient.mk _ ε, x)))) =
          fun x => (chi F ζ hζ ε : ℂ) * (s i).val x := by
        funext x
        rw [recovery_phase]
        exact phaseCoefficient_class F ζ hζ U R P H s i ε x
      change Measurable (fun x : SymmetricSpace F =>
        (scalarRepresentative F ζ hζ U R P H s).val (π (i, (Quotient.mk _ ε, x))))
      rw [heq]
      exact measurable_const.mul (hs i)
    rw [measurable_iff_comap_le]
    have hmap := hπ.map_eq_borel hsurj
    rw [← BorelSpace.measurable_eq (α := CoveredSpherical F ζ hζ U)] at hmap
    rw [← hmap, ← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
    exact hmeas.comap_le
  · intro hf i
    have heq : (fun x : SymmetricSpace F => (scalarRepresentative F ζ hζ U R P H s).val
      (Quotient.mk (coveredRelation F ζ hζ U) (x, (H.atlas U).representative i))) = (s i).val := by
      funext x
      have h := congrArg (fun t : Sections F ζ hζ U R P H => (t i).val x)
        ((S F ζ hζ U R P H).apply_symm_apply s)
      rw [S_apply] at h
      exact h
    rw [← heq]
    exact hf.comp ((continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)).measurable)

theorem continuous_iff (s : Sections F ζ hζ U R P H) :
    (∀ i, Continuous (s i).val) ↔
      Continuous (scalarRepresentative F ζ hζ U R P H s).val := by
  constructor
  · intro hs
    have hg : Continuous ((scalarRepresentative F ζ hζ U R P H s).val ∘
        componentHomeomorph F ζ hζ U R P H) := by
      apply continuous_sigma
      intro i
      apply isQuotientMap_quotient_mk'.continuous_iff.mpr
      apply continuous_prod_of_discrete_left.mpr
      intro m
      refine Quotient.inductionOn m ?_
      intro ε
      have heq : (fun x : SymmetricSpace F =>
          (scalarRepresentative F ζ hζ U R P H s).val
            (componentHomeomorph F ζ hζ U R P H ⟨i, Quotient.mk _ (Quotient.mk _ ε,x)⟩)) =
          fun x => (chi F ζ hζ ε : ℂ) * (s i).val x := by
        funext x
        rw [recovery_phase]
        exact phaseCoefficient_class F ζ hζ U R P H s i ε x
      change Continuous (fun x : SymmetricSpace F =>
          (scalarRepresentative F ζ hζ U R P H s).val
            (componentHomeomorph F ζ hζ U R P H ⟨i, Quotient.mk _ (Quotient.mk _ ε,x)⟩))
      rw [heq]
      exact continuous_const.mul (hs i)
    have h := hg.comp (componentHomeomorph F ζ hζ U R P H).symm.continuous
    simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using h
  · intro hf i
    have heq : (fun x : SymmetricSpace F => (scalarRepresentative F ζ hζ U R P H s).val
      (Quotient.mk (coveredRelation F ζ hζ U) (x, (H.atlas U).representative i))) = (s i).val := by
      funext x
      have h := congrArg (fun t : Sections F ζ hζ U R P H => (t i).val x)
        ((S F ζ hζ U R P H).apply_symm_apply s)
      rw [S_apply] at h
      exact h
    rw [← heq]
    exact hf.comp (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const))

def squaredNorm (s : Sections F ζ hζ U R P H) :
    KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞ :=
  fun b => ENNReal.ofReal (sectionNorm F ζ hζ U R P H s b ^ 2)

def normIntegral (s : Sections F ζ hζ U R P H) : ℝ≥0∞ :=
  ∫⁻ b, squaredNorm F ζ hζ U R P H s b ∂sphericalMeasure F ζ hζ R P U

 theorem sectionNorm_zero :
    sectionNorm F ζ hζ U R P H (0 : Sections F ζ hζ U R P H) = 0 := by
  funext b
  simp only [sectionNorm]
  refine Quotient.inductionOn ((H.atlas U).components.symm b).2 ?_
  intro x
  simp [componentNorm]

 theorem squaredNorm_zero :
    squaredNorm F ζ hζ U R P H (0 : Sections F ζ hζ U R P H) = 0 := by
  funext b
  simp only [squaredNorm, sectionNorm_zero]
  simp

private theorem componentNorm_add_le (s t : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount)
    (y : KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))) :
    componentNorm F ζ hζ U R P H (s + t) i y ≤
      componentNorm F ζ hζ U R P H s i y + componentNorm F ζ hζ U R P H t i y := by
  refine Quotient.inductionOn y ?_
  intro x
  simp only [componentNorm, Quotient.lift_mk]
  calc ‖((s + t) i).val x‖ = ‖(s i).val x + (t i).val x‖ := by simp
    _ ≤ ‖(s i).val x‖ + ‖(t i).val x‖ := norm_add_le _ _

 theorem sectionNorm_nonneg (s : Sections F ζ hζ U R P H)
    (b : KPMsFixedHaarDisintegration.Spherical F ζ hζ U) :
    0 ≤ sectionNorm F ζ hζ U R P H s b := by
  simp only [sectionNorm]
  refine Quotient.inductionOn ((H.atlas U).components.symm b).2 ?_
  intro x
  simp only [componentNorm, Quotient.lift_mk]
  exact norm_nonneg _

 theorem sectionNorm_add_le (s t : Sections F ζ hζ U R P H) :
    sectionNorm F ζ hζ U R P H (s + t) ≤
      sectionNorm F ζ hζ U R P H s + sectionNorm F ζ hζ U R P H t := by
  intro b
  simp only [sectionNorm]
  exact componentNorm_add_le F ζ hζ U R P H s t _ _

 theorem sectionNorm_smul (c : ℂ) (s : Sections F ζ hζ U R P H) :
    sectionNorm F ζ hζ U R P H (c • s) =
      fun b => ‖c‖ * sectionNorm F ζ hζ U R P H s b := by
  funext b
  simp only [sectionNorm]
  refine Quotient.inductionOn ((H.atlas U).components.symm b).2 ?_
  intro x
  simp only [componentNorm, Quotient.lift_mk]
  rw [show ((c • s) ((H.atlas U).components.symm b).fst).val x =
      c * (s ((H.atlas U).components.symm b).fst).val x from by simp, norm_mul]

 theorem squaredNorm_add_le (s t : Sections F ζ hζ U R P H)
    (b : KPMsFixedHaarDisintegration.Spherical F ζ hζ U) :
    squaredNorm F ζ hζ U R P H (s + t) b ≤
      (2 : ℝ≥0∞) * squaredNorm F ζ hζ U R P H s b +
        (2 : ℝ≥0∞) * squaredNorm F ζ hζ U R P H t b := by
  have ha := sectionNorm_nonneg F ζ hζ U R P H s b
  have hb := sectionNorm_nonneg F ζ hζ U R P H t b
  have hc := sectionNorm_nonneg F ζ hζ U R P H (s + t) b
  have hle : sectionNorm F ζ hζ U R P H (s + t) b ≤
      sectionNorm F ζ hζ U R P H s b + sectionNorm F ζ hζ U R P H t b :=
    sectionNorm_add_le F ζ hζ U R P H s t b
  have hmain : (sectionNorm F ζ hζ U R P H (s + t) b) ^ 2 ≤
      2 * sectionNorm F ζ hζ U R P H s b ^ 2 + 2 * sectionNorm F ζ hζ U R P H t b ^ 2 := by
    calc (sectionNorm F ζ hζ U R P H (s + t) b) ^ 2
        ≤ (sectionNorm F ζ hζ U R P H s b + sectionNorm F ζ hζ U R P H t b) ^ 2 :=
          pow_le_pow_left₀ hc hle 2
      _ ≤ 2 * (sectionNorm F ζ hζ U R P H s b ^ 2 + sectionNorm F ζ hζ U R P H t b ^ 2) :=
          add_sq_le
      _ = _ := by ring
  simp only [squaredNorm]
  calc ENNReal.ofReal (sectionNorm F ζ hζ U R P H (s + t) b ^ 2)
      ≤ ENNReal.ofReal (2 * sectionNorm F ζ hζ U R P H s b ^ 2 +
          2 * sectionNorm F ζ hζ U R P H t b ^ 2) := ENNReal.ofReal_le_ofReal hmain
    _ = (2 : ℝ≥0∞) * ENNReal.ofReal (sectionNorm F ζ hζ U R P H s b ^ 2) +
          (2 : ℝ≥0∞) * ENNReal.ofReal (sectionNorm F ζ hζ U R P H t b ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num),
          ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num)]
        norm_num

 theorem squaredNorm_smul (c : ℂ) (s : Sections F ζ hζ U R P H)
    (b : KPMsFixedHaarDisintegration.Spherical F ζ hζ U) :
    squaredNorm F ζ hζ U R P H (c • s) b =
      ENNReal.ofReal (‖c‖ ^ 2) * squaredNorm F ζ hζ U R P H s b := by
  have ha := sectionNorm_nonneg F ζ hζ U R P H s b
  simp only [squaredNorm]
  rw [show sectionNorm F ζ hζ U R P H (c • s) b =
      ‖c‖ * sectionNorm F ζ hζ U R P H s b from
        congrFun (sectionNorm_smul F ζ hζ U R P H c s) b]
  rw [mul_pow, ENNReal.ofReal_mul (by positivity)]

 theorem squaredNorm_measurable_aux (s : Sections F ζ hζ U R P H)
    (hs : ∀ i, Measurable (s i).val) :
    Measurable (squaredNorm F ζ hζ U R P H s) := by
  have hn := (DedekindZetaZeroFree.kp_cont_sector_fixed_line_norm_integrals
    F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s)
      ((borel_iff F ζ hζ U R P H s).mp hs)).borel
  have heq : S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s) = s :=
    (S F ζ hζ U R P H).apply_symm_apply s
  change Measurable (fun b => ENNReal.ofReal
    (sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H
      (scalarRepresentative F ζ hζ U R P H s)) b ^ 2)) at hn
  rw [heq] at hn
  exact hn

def BorelL2Sections : Submodule ℂ (Sections F ζ hζ U R P H) where
  carrier := {s | (∀ i, Measurable (s i).val) ∧ normIntegral F ζ hζ U R P H s < ⊤}
  zero_mem' := ⟨fun _ => measurable_zero, by
    rw [normIntegral, squaredNorm_zero]; simp⟩
  add_mem' := by
    intro s t hs ht
    refine ⟨fun i => (hs.1 i).add (ht.1 i), ?_⟩
    have hle : normIntegral F ζ hζ U R P H (s + t) ≤
        (2 : ℝ≥0∞) * normIntegral F ζ hζ U R P H s +
          (2 : ℝ≥0∞) * normIntegral F ζ hζ U R P H t := by
      simp only [normIntegral]
      calc ∫⁻ b, squaredNorm F ζ hζ U R P H (s + t) b ∂sphericalMeasure F ζ hζ R P U
          ≤ ∫⁻ b, ((2 : ℝ≥0∞) * squaredNorm F ζ hζ U R P H s b +
              (2 : ℝ≥0∞) * squaredNorm F ζ hζ U R P H t b)
              ∂sphericalMeasure F ζ hζ R P U :=
            lintegral_mono (fun b => squaredNorm_add_le F ζ hζ U R P H s t b)
        _ = (2 : ℝ≥0∞) * ∫⁻ b, squaredNorm F ζ hζ U R P H s b
              ∂sphericalMeasure F ζ hζ R P U +
            (2 : ℝ≥0∞) * ∫⁻ b, squaredNorm F ζ hζ U R P H t b
              ∂sphericalMeasure F ζ hζ R P U := by
            rw [lintegral_add_left ((squaredNorm_measurable_aux F ζ hζ U R P H s hs.1).const_mul 2),
              lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num),
              lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num)]
    refine lt_of_le_of_lt hle ?_
    rw [ENNReal.add_lt_top]
    exact ⟨ENNReal.mul_lt_top (by norm_num) hs.2, ENNReal.mul_lt_top (by norm_num) ht.2⟩
  smul_mem' := by
    intro c s hs
    refine ⟨fun i => (hs.1 i).const_smul c, ?_⟩
    have heq : normIntegral F ζ hζ U R P H (c • s) =
        ENNReal.ofReal (‖c‖ ^ 2) * normIntegral F ζ hζ U R P H s := by
      simp only [normIntegral]
      rw [← lintegral_const_mul' (ENNReal.ofReal (‖c‖ ^ 2)) _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro b
      exact squaredNorm_smul F ζ hζ U R P H c s b
    rw [heq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.2

def BorelL2Scalars : Submodule ℂ (GenuineCoveredScalars F ζ hζ U) where
  carrier := {f | Measurable f.val ∧ MemLp f.val 2 (coveredMeasure F ζ hζ R U)}
  zero_mem' := ⟨measurable_zero, by simp⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := by
    intro c f hf
    exact ⟨hf.1.const_smul c, hf.2.const_smul c⟩

theorem finite_integral_iff (s : Sections F ζ hζ U R P H)
    (hs : ∀ i, Measurable (s i).val) :
    normIntegral F ζ hζ U R P H s < ⊤ ↔
      MemLp (scalarRepresentative F ζ hζ U R P H s).val 2
        (coveredMeasure F ζ hζ R U) := by
  have hf : Measurable (scalarRepresentative F ζ hζ U R P H s).val :=
    (borel_iff F ζ hζ U R P H s).mp hs
  have hbridge : normIntegral F ζ hζ U R P H s =
      ∫⁻ v, ENNReal.ofReal
        (‖(scalarRepresentative F ζ hζ U R P H s).val v‖ ^ 2)
        ∂coveredMeasure F ζ hζ R U := by
    have hq : Measurable (q F ζ hζ U) :=
      (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable
    rw [normIntegral, ← map_q_coveredMeasure F ζ hζ R P U,
      lintegral_map (squaredNorm_measurable_aux F ζ hζ U R P H s hs) hq]
    apply lintegral_congr
    intro v
    have heq : S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s) = s :=
      (S F ζ hζ U R P H).apply_symm_apply s
    have hsn : sectionNorm F ζ hζ U R P H
        (S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s)) (q F ζ hζ U v) =
        ‖(scalarRepresentative F ζ hζ U R P H s).val v‖ :=
      sectionNorm_pullback F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s) v
    simp only [squaredNorm]
    conv_lhs => rw [← heq]
    rw [hsn]
  have hIntEq : (∫⁻ v, ENNReal.ofReal
        (‖(scalarRepresentative F ζ hζ U R P H s).val v‖ ^ 2)
        ∂coveredMeasure F ζ hζ R U) =
      ∫⁻ v, ‖(scalarRepresentative F ζ hζ U R P H s).val v‖ₑ ^
        (2 : ℝ≥0∞).toReal ∂coveredMeasure F ζ hζ R U := by
    apply lintegral_congr
    intro v
    rw [ENNReal.toReal_ofNat,
      show (‖(scalarRepresentative F ζ hζ U R P H s).val v‖ : ℝ) ^ 2 =
        ‖(scalarRepresentative F ζ hζ U R P H s).val v‖ ^ (2 : ℝ) from
          (Real.rpow_two _).symm,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
    simp
  rw [hbridge, memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) hf.aestronglyMeasurable, hIntEq]

def borelS : BorelL2Scalars F ζ hζ U R ≃ₗ[ℂ] BorelL2Sections F ζ hζ U R P H where
  toFun f := by
    have hmeas : ∀ i, Measurable ((S F ζ hζ U R P H f.val) i).val := by
      intro i
      have hc : Measurable (fun x : SymmetricSpace F =>
          Quotient.mk (coveredRelation F ζ hζ U) (x, (H.atlas U).representative i)) :=
        (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)).measurable
      have heq : (S F ζ hζ U R P H f.val i).val =
          fun x => f.val.val (Quotient.mk (coveredRelation F ζ hζ U)
            (x, (H.atlas U).representative i)) := by
        funext x; rw [S_apply]
      rw [heq]; exact f.property.1.comp hc
    refine ⟨S F ζ hζ U R P H f.val, hmeas, ?_⟩
    refine (finite_integral_iff F ζ hζ U R P H (S F ζ hζ U R P H f.val) hmeas).mpr ?_
    rw [scalarRepresentative_eq_symm F ζ hζ U R P H (S F ζ hζ U R P H f.val),
      (S F ζ hζ U R P H).symm_apply_apply f.val]
    exact f.property.2
  invFun s := ⟨scalarRepresentative F ζ hζ U R P H s.val,
    (borel_iff F ζ hζ U R P H s.val).mp s.property.1,
    (finite_integral_iff F ζ hζ U R P H s.val s.property.1).mp s.property.2⟩
  left_inv := by
    intro f
    apply Subtype.ext
    show scalarRepresentative F ζ hζ U R P H (S F ζ hζ U R P H f.val) =
      (f.val : GenuineCoveredScalars F ζ hζ U)
    rw [scalarRepresentative_eq_symm F ζ hζ U R P H (S F ζ hζ U R P H f.val),
      (S F ζ hζ U R P H).symm_apply_apply f.val]
  right_inv := by
    intro s
    apply Subtype.ext
    show S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s.val) =
      (s.val : Sections F ζ hζ U R P H)
    rw [scalarRepresentative_eq_symm F ζ hζ U R P H s.val,
      (S F ζ hζ U R P H).apply_symm_apply s.val]
  map_add' := by
    intro f g
    apply Subtype.ext
    simp [map_add]
  map_smul' := by
    intro c f
    apply Subtype.ext
    simp [map_smul]

def nullSections : Submodule ℂ (BorelL2Sections F ζ hζ U R P H) where
  carrier := {s | squaredNorm F ζ hζ U R P H s.val =ᵐ[
    sphericalMeasure F ζ hζ R P U] 0}
  zero_mem' := by
    change squaredNorm F ζ hζ U R P H ((0 : BorelL2Sections F ζ hζ U R P H).val)
      =ᵐ[sphericalMeasure F ζ hζ R P U] 0
    rw [show (0 : BorelL2Sections F ζ hζ U R P H).val =
      (0 : Sections F ζ hζ U R P H) from rfl, squaredNorm_zero]
  add_mem' := by
    intro s t hs ht
    change squaredNorm F ζ hζ U R P H (s.val + t.val) =ᵐ[sphericalMeasure F ζ hζ R P U] 0
    have hs' : squaredNorm F ζ hζ U R P H s.val =ᵐ[sphericalMeasure F ζ hζ R P U] 0 := hs
    have ht' : squaredNorm F ζ hζ U R P H t.val =ᵐ[sphericalMeasure F ζ hζ R P U] 0 := ht
    have hle : squaredNorm F ζ hζ U R P H (s.val + t.val) ≤ᵐ[sphericalMeasure F ζ hζ R P U]
        fun b => (2 : ℝ≥0∞) * squaredNorm F ζ hζ U R P H s.val b +
          (2 : ℝ≥0∞) * squaredNorm F ζ hζ U R P H t.val b :=
      Filter.Eventually.of_forall (fun b => squaredNorm_add_le F ζ hζ U R P H s.val t.val b)
    have hzero : (fun b => (2 : ℝ≥0∞) * squaredNorm F ζ hζ U R P H s.val b +
          (2 : ℝ≥0∞) * squaredNorm F ζ hζ U R P H t.val b)
        =ᵐ[sphericalMeasure F ζ hζ R P U] 0 := by
      filter_upwards [hs', ht'] with b hb hbt
      simp [hb, hbt]
    exact (hle.trans_eq hzero).antisymm
      (Filter.Eventually.of_forall
        (fun b => (zero_le : (0 : ℝ≥0∞) ≤ squaredNorm F ζ hζ U R P H (s.val + t.val) b)))
  smul_mem' := by
    intro c s hs
    change squaredNorm F ζ hζ U R P H (c • s.val) =ᵐ[sphericalMeasure F ζ hζ R P U] 0
    have hs' : squaredNorm F ζ hζ U R P H s.val =ᵐ[sphericalMeasure F ζ hζ R P U] 0 := hs
    filter_upwards [hs'] with b hb
    rw [squaredNorm_smul F ζ hζ U R P H c s.val b, hb]
    simp

local instance : HasQuotient (BorelL2Sections F ζ hζ U R P H)
    (Submodule ℂ (BorelL2Sections F ζ hζ U R P H)) :=
  @Submodule.hasQuotient ℂ (BorelL2Sections F ζ hζ U R P H)
    inferInstance inferInstance inferInstance

abbrev L2Line := ↥(BorelL2Sections F ζ hζ U R P H) ⧸ nullSections F ζ hζ U R P H

def mk : BorelL2Sections F ζ hζ U R P H →ₗ[ℂ] L2Line F ζ hζ U R P H :=
  @Submodule.mkQ ℂ (BorelL2Sections F ζ hζ U R P H)
    inferInstance inferInstance inferInstance (nullSections F ζ hζ U R P H)

theorem mk_eq_mk_iff (s t : BorelL2Sections F ζ hζ U R P H) :
    mk F ζ hζ U R P H s = mk F ζ hζ U R P H t ↔
      squaredNorm F ζ hζ U R P H (s.val - t.val) =ᵐ[
        sphericalMeasure F ζ hζ R P U] 0 := by
  change Submodule.Quotient.mk s = Submodule.Quotient.mk t ↔
    s - t ∈ nullSections F ζ hζ U R P H
  exact @Submodule.Quotient.eq ℂ (BorelL2Sections F ζ hζ U R P H)
    inferInstance inferInstance inferInstance (nullSections F ζ hζ U R P H) s t

theorem null_iff_scalar_ae_eq (s t : BorelL2Sections F ζ hζ U R P H) :
    squaredNorm F ζ hζ U R P H (s.val - t.val) =ᵐ[
        sphericalMeasure F ζ hζ R P U] 0 ↔
      (scalarRepresentative F ζ hζ U R P H s.val).val =ᵐ[
        coveredMeasure F ζ hζ R U]
          (scalarRepresentative F ζ hζ U R P H t.val).val := by
  have hmeas := squaredNorm_measurable_aux F ζ hζ U R P H
    (s.val - t.val) (s - t).property.1
  have hq : Measurable (q F ζ hζ U) :=
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable
  have hdesc : (squaredNorm F ζ hζ U R P H (s.val - t.val) =ᵐ[
      sphericalMeasure F ζ hζ R P U] 0) ↔
      ∀ᵐ v ∂coveredMeasure F ζ hζ R U,
        squaredNorm F ζ hζ U R P H (s.val - t.val) (q F ζ hζ U v) = 0 := by
    rw [← map_q_coveredMeasure F ζ hζ R P U]
    exact ae_map_iff hq.aemeasurable (measurableSet_eq_fun hmeas measurable_const)
  rw [hdesc]
  have hpoint (v : CoveredSpherical F ζ hζ U) :
      squaredNorm F ζ hζ U R P H (s.val - t.val) (q F ζ hζ U v) = 0 ↔
      (scalarRepresentative F ζ hζ U R P H s.val).val v =
        (scalarRepresentative F ζ hζ U R P H t.val).val v := by
    have heq : S F ζ hζ U R P H
        (scalarRepresentative F ζ hζ U R P H (s.val - t.val)) = s.val - t.val :=
      (S F ζ hζ U R P H).apply_symm_apply _
    have hnorm := sectionNorm_pullback F ζ hζ U R P H
      (scalarRepresentative F ζ hζ U R P H (s.val - t.val)) v
    rw [heq] at hnorm
    have hsub : scalarRepresentative F ζ hζ U R P H (s.val - t.val) =
        scalarRepresentative F ζ hζ U R P H s.val -
          scalarRepresentative F ζ hζ U R P H t.val := by
      simp only [scalarRepresentative_eq_symm]
      exact (S F ζ hζ U R P H).symm.toLinearMap.map_sub s.val t.val
    rw [squaredNorm, hnorm, hsub]
    change ENNReal.ofReal
      (‖(scalarRepresentative F ζ hζ U R P H s.val).val v -
        (scalarRepresentative F ζ hζ U R P H t.val).val v‖ ^ 2) = 0 ↔ _
    rw [ENNReal.ofReal_eq_zero]
    constructor
    · intro hh
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm hh (sq_nonneg _))))
    · intro hh
      simp [hh]
  exact Filter.eventually_congr (Filter.Eventually.of_forall hpoint)

theorem representative_memLp (s : BorelL2Sections F ζ hζ U R P H) :
    MemLp (scalarRepresentative F ζ hζ U R P H s.val).val 2
      (coveredMeasure F ζ hζ R U) :=
  (finite_integral_iff F ζ hζ U R P H s.val s.property.1).mp s.property.2

def toSector : BorelL2Sections F ζ hζ U R P H →ₗ[ℂ]
    KPContSectorClosedLpSubspace.H F ζ hζ R U where
  toFun s := ⟨(representative_memLp F ζ hζ U R P H s).toLp
    (scalarRepresentative F ζ hζ U R P H s.val).val, by
      rw [KPContSectorClosedLpSubspace.mem_H_iff]
      intro ε
      have hcoef : ((representative_memLp F ζ hζ U R P H s).toLp
          (scalarRepresentative F ζ hζ U R P H s.val).val :
            CoveredSpherical F ζ hζ U → ℂ) =ᵐ[coveredMeasure F ζ hζ R U]
          (scalarRepresentative F ζ hζ U R P H s.val).val :=
        MemLp.coeFn_toLp _
      have h1 : ((representative_memLp F ζ hζ U R P H s).toLp
          (scalarRepresentative F ζ hζ U R P H s.val).val :
            CoveredSpherical F ζ hζ U → ℂ) ∘ z F ζ hζ U ε =ᵐ[coveredMeasure F ζ hζ R U]
          (scalarRepresentative F ζ hζ U R P H s.val).val ∘ z F ζ hζ U ε :=
        (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε).quasiMeasurePreserving.ae_eq_comp
          hcoef
      have h2 : (scalarRepresentative F ζ hζ U R P H s.val).val ∘ z F ζ hζ U ε =ᵐ[
          coveredMeasure F ζ hζ R U]
          (chi F ζ hζ ε : ℂ) • (scalarRepresentative F ζ hζ U R P H s.val).val :=
        Filter.Eventually.of_forall (fun v => by
          rw [Pi.smul_apply, smul_eq_mul]
          exact (scalarRepresentative F ζ hζ U R P H s.val).property ε v)
      have h3 : (chi F ζ hζ ε : ℂ) • (scalarRepresentative F ζ hζ U R P H s.val).val =ᵐ[
          coveredMeasure F ζ hζ R U]
          (chi F ζ hζ ε : ℂ) • ((representative_memLp F ζ hζ U R P H s).toLp
            (scalarRepresentative F ζ hζ U R P H s.val).val :
              CoveredSpherical F ζ hζ U → ℂ) :=
        (hcoef.const_smul (chi F ζ hζ ε : ℂ)).symm
      exact h1.trans (h2.trans h3)⟩
  map_add' := by
    intro s t
    apply Subtype.ext
    simp only [Submodule.coe_add]
    have hsadd : scalarRepresentative F ζ hζ U R P H (s + t) =
        scalarRepresentative F ζ hζ U R P H s + scalarRepresentative F ζ hζ U R P H t := by
      simp only [scalarRepresentative, map_add]
    have hfg : (scalarRepresentative F ζ hζ U R P H (s + t)).val =
        (scalarRepresentative F ζ hζ U R P H s).val +
          (scalarRepresentative F ζ hζ U R P H t).val := by
      rw [hsadd, Submodule.coe_add]
    have hA : (representative_memLp F ζ hζ U R P H (s + t)).toLp
        (scalarRepresentative F ζ hζ U R P H (s + t)).val =
        ((representative_memLp F ζ hζ U R P H s).add
          (representative_memLp F ζ hζ U R P H t)).toLp
          ((scalarRepresentative F ζ hζ U R P H s).val +
            (scalarRepresentative F ζ hζ U R P H t).val) :=
      MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (fun v => congrFun hfg v))
    rw [hA, MemLp.toLp_add]
  map_smul' := by
    intro c s
    apply Subtype.ext
    simp only [Submodule.coe_smul]
    have hsmul : scalarRepresentative F ζ hζ U R P H (c • s) =
        c • scalarRepresentative F ζ hζ U R P H s := by
      simp only [scalarRepresentative, map_smul]
    have hfg : (scalarRepresentative F ζ hζ U R P H (c • s)).val =
        c • (scalarRepresentative F ζ hζ U R P H s).val := by
      rw [hsmul, Submodule.coe_smul]
    have hA : (representative_memLp F ζ hζ U R P H (c • s)).toLp
        (scalarRepresentative F ζ hζ U R P H (c • s)).val =
        ((representative_memLp F ζ hζ U R P H s).const_smul c).toLp
          (c • (scalarRepresentative F ζ hζ U R P H s).val) :=
      MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (fun v => congrFun hfg v))
    rw [hA]
    exact MemLp.toLp_const_smul c (representative_memLp F ζ hζ U R P H s)

def quotientToSector : L2Line F ζ hζ U R P H →ₗ[ℂ]
    KPContSectorClosedLpSubspace.H F ζ hζ R U :=
  @Submodule.liftQ ℂ (BorelL2Sections F ζ hζ U R P H)
    inferInstance inferInstance inferInstance (nullSections F ζ hζ U R P H)
    ℂ (KPContSectorClosedLpSubspace.H F ζ hζ R U)
    inferInstance inferInstance inferInstance (RingHom.id ℂ)
    (toSector F ζ hζ U R P H) (by
      intro s hs
      change toSector F ζ hζ U R P H s = 0
      rw [← map_zero (toSector F ζ hζ U R P H)]
      apply Subtype.ext
      have hnull : squaredNorm F ζ hζ U R P H (s.val - (0 : Sections F ζ hζ U R P H)) =ᵐ[
          sphericalMeasure F ζ hζ R P U] 0 := by
        change squaredNorm F ζ hζ U R P H s.val =ᵐ[sphericalMeasure F ζ hζ R P U] 0 at hs
        simpa using hs
      have hae := (null_iff_scalar_ae_eq F ζ hζ U R P H s 0).mp hnull
      exact (representative_memLp F ζ hζ U R P H s).toLp_congr
        (representative_memLp F ζ hζ U R P H 0) hae)

set_option maxHeartbeats 1000000 in

theorem quotientToSector_bijective : Function.Bijective (quotientToSector F ζ hζ U R P H) := by
  constructor
  · intro x y hxy
    obtain ⟨s, hs⟩ := Quotient.exists_rep x
    obtain ⟨t, ht⟩ := Quotient.exists_rep y
    change mk F ζ hζ U R P H s = x at hs
    change mk F ζ hζ U R P H t = y at ht
    rw [← hs, ← ht] at hxy ⊢
    apply (mk_eq_mk_iff F ζ hζ U R P H s t).mpr
    apply (null_iff_scalar_ae_eq F ζ hζ U R P H s t).mpr
    apply ((representative_memLp F ζ hζ U R P H s).toLp_eq_toLp_iff
      (representative_memLp F ζ hζ U R P H t)).mp
    exact congrArg Subtype.val hxy
  · intro u
    obtain ⟨g, hg, hgLp, hgu, f, hf, hfLp, hfg, hfu, hfeq, _⟩ :=
      KPContSectorExactBorelRepresentatives.exists_exact_borel_representative F ζ hζ R U u
    let f₀ : GenuineCoveredScalars F ζ hζ U := ⟨f, hfeq⟩
    let f₁ : BorelL2Scalars F ζ hζ U R := ⟨f₀, hf, hfLp⟩
    let s := borelS F ζ hζ U R P H f₁
    refine ⟨mk F ζ hζ U R P H s, ?_⟩
    apply Subtype.ext
    change (representative_memLp F ζ hζ U R P H s).toLp
      (scalarRepresentative F ζ hζ U R P H s.val).val = _
    have heq : scalarRepresentative F ζ hζ U R P H s.val = f₀ := by
      change (S F ζ hζ U R P H).symm (S F ζ hζ U R P H f₀) = f₀
      exact (S F ζ hζ U R P H).symm_apply_apply f₀
    have hae : (scalarRepresentative F ζ hζ U R P H s.val).val =ᵐ[
        coveredMeasure F ζ hζ R U] f := by rw [heq]
    exact ((representative_memLp F ζ hζ U R P H s).toLp_congr hfLp hae).trans hfu

def lineToSector : L2Line F ζ hζ U R P H ≃ₗ[ℂ]
    KPContSectorClosedLpSubspace.H F ζ hζ R U :=
  LinearEquiv.ofBijective (quotientToSector F ζ hζ U R P H)
    (quotientToSector_bijective F ζ hζ U R P H)

instance instNormedAddCommGroupL2Line : NormedAddCommGroup (L2Line F ζ hζ U R P H) :=
  NormedAddCommGroup.induced _ _ (lineToSector F ζ hζ U R P H).toAddMonoidHom
    (lineToSector F ζ hζ U R P H).injective

instance instNormedSpaceL2Line : NormedSpace ℂ (L2Line F ζ hζ U R P H) :=
  NormedSpace.induced ℂ _ _ (lineToSector F ζ hζ U R P H).toLinearMap

def sectorLineIsometry : KPContSectorClosedLpSubspace.H F ζ hζ R U ≃ₗᵢ[ℂ]
    L2Line F ζ hζ U R P H where
  __ := (lineToSector F ζ hζ U R P H).symm
  norm_map' := by
    intro u
    change ‖lineToSector F ζ hζ U R P H ((lineToSector F ζ hζ U R P H).symm u)‖ = ‖u‖
    rw [LinearEquiv.apply_symm_apply]

instance instCompleteSpaceL2Line : CompleteSpace (L2Line F ζ hζ U R P H) :=
  (sectorLineIsometry F ζ hζ U R P H).symm.toIsometryEquiv.completeSpace

instance instInnerProductSpaceL2Line : InnerProductSpace ℂ (L2Line F ζ hζ U R P H) :=
  InnerProductSpace.induced (lineToSector F ζ hζ U R P H)

theorem norm_sq (s : BorelL2Sections F ζ hζ U R P H) :
    ‖mk F ζ hζ U R P H s‖ ^ 2 = (normIntegral F ζ hζ U R P H s.val).toReal := by
  have hf := (borel_iff F ζ hζ U R P H s.val).mp s.property.1
  have hn := (DedekindZetaZeroFree.kp_cont_sector_fixed_line_norm_integrals
    F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s.val) hf).lp_norm
      (representative_memLp F ζ hζ U R P H s)
  have heq : S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s.val) = s.val :=
    (S F ζ hζ U R P H).apply_symm_apply s.val
  change ‖(representative_memLp F ζ hζ U R P H s).toLp
    (scalarRepresentative F ζ hζ U R P H s.val).val‖ ^ 2 = _
  simpa only [KPContSectorFixedLineNormIntegrals.lineNorm, heq, normIntegral, squaredNorm] using hn

theorem ofReal_norm_sq (s : BorelL2Sections F ζ hζ U R P H) :
    ENNReal.ofReal (‖mk F ζ hζ U R P H s‖ ^ 2) = normIntegral F ζ hζ U R P H s.val := by
  rw [norm_sq, ENNReal.ofReal_toReal (ne_of_lt s.property.2)]

theorem sectorLineIsometry_symm_mk (s : BorelL2Sections F ζ hζ U R P H) :
    ((sectorLineIsometry F ζ hζ U R P H).symm (mk F ζ hζ U R P H s) :
      KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) =
    (representative_memLp F ζ hζ U R P H s).toLp
      (scalarRepresentative F ζ hζ U R P H s.val).val := by
  rfl

theorem sectorLineIsometry_toSector (f : BorelL2Scalars F ζ hζ U R) :
    sectorLineIsometry F ζ hζ U R P H
      (toSector F ζ hζ U R P H (borelS F ζ hζ U R P H f)) =
        mk F ζ hζ U R P H (borelS F ζ hζ U R P H f) := by
  change (lineToSector F ζ hζ U R P H).symm
    (lineToSector F ζ hζ U R P H (mk F ζ hζ U R P H (borelS F ζ hζ U R P H f))) = _
  exact (lineToSector F ζ hζ U R P H).symm_apply_apply _

def scalarEmbedding : BorelL2Scalars F ζ hζ U R →ₗ[ℂ]
    KPContSectorClosedLpSubspace.H F ζ hζ R U :=
  (toSector F ζ hζ U R P H).comp (borelS F ζ hζ U R P H).toLinearMap

theorem scalarEmbedding_coe (f : BorelL2Scalars F ζ hζ U R) :
    (scalarEmbedding F ζ hζ U R P H f : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) =
      f.property.2.toLp f.val.val := by
  have heq : scalarRepresentative F ζ hζ U R P H (borelS F ζ hζ U R P H f).val = f.val :=
    (S F ζ hζ U R P H).symm_apply_apply f.val
  have hae : (scalarRepresentative F ζ hζ U R P H (borelS F ζ hζ U R P H f).val).val =ᵐ[
      coveredMeasure F ζ hζ R U] f.val.val := by rw [heq]
  exact (representative_memLp F ζ hζ U R P H (borelS F ζ hζ U R P H f)).toLp_congr
    f.property.2 hae

theorem sectorLineIsometry_representative
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (f : BorelL2Scalars F ζ hζ U R)
    (hf : f.property.2.toLp f.val.val =
      (u : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U)) :
    sectorLineIsometry F ζ hζ U R P H u =
      mk F ζ hζ U R P H (borelS F ζ hζ U R P H f) := by
  have heq : scalarEmbedding F ζ hζ U R P H f = u :=
    Subtype.ext ((scalarEmbedding_coe F ζ hζ U R P H f).trans hf)
  rw [← heq]
  exact sectorLineIsometry_toSector F ζ hζ U R P H f

def ContinuousL2Scalars : Submodule ℂ (BorelL2Scalars F ζ hζ U R) where
  carrier := {f | Continuous f.val.val}
  zero_mem' := continuous_const
  add_mem' := by
    intro f g hf hg
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    exact hf.const_smul c

def ContinuousL2Sections : Submodule ℂ (BorelL2Sections F ζ hζ U R P H) where
  carrier := {s | ∀ i, Continuous (s.val i).val}
  zero_mem' := fun _ => continuous_const
  add_mem' := by
    intro s t hs ht i
    exact (hs i).add (ht i)
  smul_mem' := by
    intro c s hs i
    exact (hs i).const_smul c

def continuousScalarEmbedding : ContinuousL2Scalars F ζ hζ U R →ₗ[ℂ]
    KPContSectorClosedLpSubspace.H F ζ hζ R U :=
  (scalarEmbedding F ζ hζ U R P H).comp (ContinuousL2Scalars F ζ hζ U R).subtype

def continuousSectionEmbedding : ContinuousL2Sections F ζ hζ U R P H →ₗ[ℂ]
    L2Line F ζ hζ U R P H :=
  (mk F ζ hζ U R P H).comp (ContinuousL2Sections F ζ hζ U R P H).subtype

theorem continuousScalarEmbedding_injective :
    Function.Injective (continuousScalarEmbedding F ζ hζ U R P H) := by
  letI := (levelSupport F ζ hζ R P
    (KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1 U).covered_open_positive
  intro f g hfg
  have hlp := congrArg (fun u : KPContSectorClosedLpSubspace.H F ζ hζ R U => u.val) hfg
  change (scalarEmbedding F ζ hζ U R P H f.val).val =
    (scalarEmbedding F ζ hζ U R P H g.val).val at hlp
  rw [scalarEmbedding_coe, scalarEmbedding_coe] at hlp
  have hae := (f.val.property.2.toLp_eq_toLp_iff g.val.property.2).mp hlp
  have heq := (f.property.ae_eq_iff_eq (coveredMeasure F ζ hζ R U) g.property).mp hae
  apply Subtype.ext
  apply Subtype.ext
  exact Subtype.ext heq

theorem continuousSectionEmbedding_injective :
    Function.Injective (continuousSectionEmbedding F ζ hζ U R P H) := by
  letI := (levelSupport F ζ hζ R P
    (KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1 U).covered_open_positive
  intro s t hst
  have hae := (null_iff_scalar_ae_eq F ζ hζ U R P H s.val t.val).mp
    ((mk_eq_mk_iff F ζ hζ U R P H s.val t.val).mp hst)
  have hs := (continuous_iff F ζ hζ U R P H s.val.val).mp s.property
  have ht := (continuous_iff F ζ hζ U R P H t.val.val).mp t.property
  have heq := (hs.ae_eq_iff_eq (coveredMeasure F ζ hζ R U) ht).mp hae
  have hsct : scalarRepresentative F ζ hζ U R P H s.val.val =
      scalarRepresentative F ζ hζ U R P H t.val.val := Subtype.ext heq
  have hval : s.val.val = t.val.val := (S F ζ hζ U R P H).symm.injective hsct
  exact Subtype.ext (Subtype.ext hval)

def SmoothCompactL2Scalars : Submodule ℂ (BorelL2Scalars F ζ hζ U R) where
  carrier := {f | IsSmoothCovered F ζ hζ U f.val ∧ HasCompactSupport f.val.val}
  zero_mem' := ⟨by
      show IsSmoothCovered F ζ hζ U (0 : GenuineCoveredScalars F ζ hζ U)
      intro c
      have h : (fun x : SymmetricSpace F => (J F ζ hζ U 0).val (x, c))
          = fun _ => (0 : ℂ) := by
        funext x; simp
      rw [h]; exact contDiff_const,
    by
      show HasCompactSupport (0 : CoveredSpherical F ζ hζ U → ℂ)
      rw [hasCompactSupport_iff_eventuallyEq]⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, ?_⟩
    · show IsSmoothCovered F ζ hζ U (f.val + g.val)
      intro c
      have h : (fun x : SymmetricSpace F => (J F ζ hζ U (f.val + g.val)).val (x, c))
          = fun x => (J F ζ hζ U f.val).val (x, c) + (J F ζ hζ U g.val).val (x, c) := by
        funext x; simp [map_add]
      rw [h]; exact (hf.1 c).add (hg.1 c)
    · simpa using hf.2.add hg.2
  smul_mem' := by
    intro a f hf
    refine ⟨?_, ?_⟩
    · show IsSmoothCovered F ζ hζ U (a • f.val)
      intro c
      have h : (fun x : SymmetricSpace F => (J F ζ hζ U (a • f.val)).val (x, c))
          = fun x => a • (J F ζ hζ U f.val).val (x, c) := by
        funext x; simp [map_smul]
      rw [h]; exact (hf.1 c).const_smul a
    · have heq : (a • f).val.val = fun x => a * f.val.val x := by
        funext x; simp [Pi.smul_apply, smul_eq_mul]
      rw [heq]; exact hf.2.comp_left (g := fun z => a * z) (by simp)

def smoothCompactScalarEmbedding : SmoothCompactL2Scalars F ζ hζ U R →ₗ[ℂ]
    KPContSectorClosedLpSubspace.H F ζ hζ R U :=
  (scalarEmbedding F ζ hζ U R P H).comp (SmoothCompactL2Scalars F ζ hζ U R).subtype

theorem smoothCompactScalarEmbedding_injective :
    Function.Injective (smoothCompactScalarEmbedding F ζ hζ U R P H) := by
  intro f g hfg
  have hcont : ∀ h : SmoothCompactL2Scalars F ζ hζ U R, Continuous h.val.val.val := by
    intro h
    have hs := (smooth_iff F ζ hζ U R P H h.val.val).mp h.property.1
    have hc := (continuous_iff F ζ hζ U R P H (S F ζ hζ U R P H h.val.val)).mp
      (fun i => (hs i).continuous)
    simpa only [scalarRepresentative_eq_symm, LinearEquiv.symm_apply_apply] using hc
  let f₀ : ContinuousL2Scalars F ζ hζ U R := ⟨f.val, hcont f⟩
  let g₀ : ContinuousL2Scalars F ζ hζ U R := ⟨g.val, hcont g⟩
  have heq : continuousScalarEmbedding F ζ hζ U R P H f₀ =
      continuousScalarEmbedding F ζ hζ U R P H g₀ := hfg
  have hval := congrArg (fun h : ContinuousL2Scalars F ζ hζ U R => h.val)
    (continuousScalarEmbedding_injective F ζ hζ U R P H heq)
  exact Subtype.ext hval

def SmoothCompactL2Sections : Submodule ℂ (BorelL2Sections F ζ hζ U R P H) where
  carrier := {s | IsSmoothSections F ζ hζ U R P H s.val ∧
    HasCompactSupport (sectionNorm F ζ hζ U R P H s.val)}
  zero_mem' := ⟨by
      show IsSmoothSections F ζ hζ U R P H (0 : Sections F ζ hζ U R P H)
      intro i
      have h : ((0 : Sections F ζ hζ U R P H) i).val = fun _ => (0 : ℂ) := by
        funext x; simp
      rw [h]; exact contDiff_const,
    by
      show HasCompactSupport (sectionNorm F ζ hζ U R P H (0 : Sections F ζ hζ U R P H))
      rw [sectionNorm_zero, hasCompactSupport_iff_eventuallyEq]⟩
  add_mem' := by
    intro s t hs ht
    refine ⟨?_, ?_⟩
    · show IsSmoothSections F ζ hζ U R P H (s.val + t.val)
      intro i
      have h : ((s.val + t.val) i).val = fun x => (s.val i).val x + (t.val i).val x := by
        funext x; simp
      rw [h]; exact (hs.1 i).add (ht.1 i)
    · refine (hs.2.add ht.2).mono (fun b hb => ?_)
      intro h0
      exact hb (le_antisymm (h0 ▸ sectionNorm_add_le F ζ hζ U R P H s.val t.val b)
        (sectionNorm_nonneg F ζ hζ U R P H (s.val + t.val) b))
  smul_mem' := by
    intro c s hs
    refine ⟨?_, ?_⟩
    · show IsSmoothSections F ζ hζ U R P H (c • s.val)
      intro i
      have h : ((c • s.val) i).val = fun x => c • (s.val i).val x := by
        funext x; simp
      rw [h]; exact (hs.1 i).const_smul c
    · change HasCompactSupport (sectionNorm F ζ hζ U R P H (c • s.val))
      have heq : sectionNorm F ζ hζ U R P H (c • s.val) =
          (fun _ => ‖c‖) * sectionNorm F ζ hζ U R P H s.val := by
        rw [sectionNorm_smul]
        funext b; rfl
      rw [heq]
      exact HasCompactSupport.mul_left (f := fun _ => ‖c‖)
        (f' := sectionNorm F ζ hζ U R P H s.val) hs.2

def smoothCompactSectionEmbedding : SmoothCompactL2Sections F ζ hζ U R P H →ₗ[ℂ]
    L2Line F ζ hζ U R P H :=
  (mk F ζ hζ U R P H).comp (SmoothCompactL2Sections F ζ hζ U R P H).subtype

theorem smoothCompactSectionEmbedding_injective :
    Function.Injective (smoothCompactSectionEmbedding F ζ hζ U R P H) := by
  intro s t hst
  let s₀ : ContinuousL2Sections F ζ hζ U R P H :=
    ⟨s.val, fun i => (s.property.1 i).continuous⟩
  let t₀ : ContinuousL2Sections F ζ hζ U R P H :=
    ⟨t.val, fun i => (t.property.1 i).continuous⟩
  have heq : continuousSectionEmbedding F ζ hζ U R P H s₀ =
      continuousSectionEmbedding F ζ hζ U R P H t₀ := hst
  have hval := congrArg Subtype.val
    (continuousSectionEmbedding_injective F ζ hζ U R P H heq)
  exact Subtype.ext hval

theorem squaredNorm_measurable (s : Sections F ζ hζ U R P H)
    (hs : ∀ i, Measurable (s i).val) :
    Measurable (squaredNorm F ζ hζ U R P H s) := by
  have hn := (DedekindZetaZeroFree.kp_cont_sector_fixed_line_norm_integrals
    F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s)
      ((borel_iff F ζ hζ U R P H s).mp hs)).borel
  have heq : S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s) = s :=
    (S F ζ hζ U R P H).apply_symm_apply s
  change Measurable (fun b => ENNReal.ofReal
    (sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H
      (scalarRepresentative F ζ hζ U R P H s)) b ^ 2)) at hn
  rw [heq] at hn
  exact hn

theorem squaredNorm_pullback (s : Sections F ζ hζ U R P H)
    (v : CoveredSpherical F ζ hζ U) :
    squaredNorm F ζ hζ U R P H s (q F ζ hζ U v) =
      ENNReal.ofReal (‖(scalarRepresentative F ζ hζ U R P H s).val v‖ ^ 2) := by
  have heq : S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s) = s :=
    (S F ζ hζ U R P H).apply_symm_apply s
  unfold squaredNorm
  rw [← heq, sectionNorm_pullback, heq]

theorem base_restriction (s : Sections F ζ hζ U R P H)
    (hs : ∀ i, Measurable (s i).val)
    (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hE : MeasurableSet E) :
    Measurable (fun b : E => squaredNorm F ζ hζ U R P H s b.val) ∧
    Measurable (fun v : (q F ζ hζ U) ⁻¹' E =>
      (scalarRepresentative F ζ hζ U R P H s).val v.val) ∧
    (∫⁻ b in E, squaredNorm F ζ hζ U R P H s b ∂sphericalMeasure F ζ hζ R P U) =
      ∫⁻ v in (q F ζ hζ U) ⁻¹' E,
        ENNReal.ofReal (‖(scalarRepresentative F ζ hζ U R P H s).val v‖ ^ 2)
          ∂coveredMeasure F ζ hζ R U := by
  have hf := (borel_iff F ζ hζ U R P H s).mp hs
  refine ⟨(squaredNorm_measurable F ζ hζ U R P H s hs).comp measurable_subtype_coe,
    hf.comp measurable_subtype_coe, ?_⟩
  have hn := (DedekindZetaZeroFree.kp_cont_sector_fixed_line_norm_integrals
    F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s) hf).restricted_pushforward E hE
  have heq : S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s) = s :=
    (S F ζ hζ U R P H).apply_symm_apply s
  simpa only [KPContSectorFixedLineNormIntegrals.lineNorm, heq, squaredNorm] using hn.symm

theorem lift_restriction (s : Sections F ζ hζ U R P H)
    (hs : ∀ i, Measurable (s i).val)
    (i : Fin (H.atlas U).componentCount) (V : Set (SymmetricSpace F))
    (hV : MeasurableSet V) :
    Measurable (fun x : V => (s i).val x.val) ∧
    (fun x : V => (J F ζ hζ U (scalarRepresentative F ζ hζ U R P H s)).val
      (x.val, (H.atlas U).representative i)) = (fun x : V => (s i).val x.val) ∧
    (∀ x : V, squaredNorm F ζ hζ U R P H s
      ((H.atlas U).components ⟨i, Quotient.mk _ x.val⟩) =
        ENNReal.ofReal (‖(s i).val x.val‖ ^ 2)) := by
  refine ⟨(hs i).comp measurable_subtype_coe, ?_, ?_⟩
  · funext x
    have heq := congrArg (fun t : Sections F ζ hζ U R P H => (t i).val x.val)
      ((S F ζ hζ U R P H).apply_symm_apply s)
    rw [S_apply, ← J_apply] at heq
    exact heq
  · intro x
    unfold squaredNorm
    rw [sectionNorm_component]

instance instMeasurableSpaceCoveredChartDomain
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x) :
    MeasurableSpace (KPContSectorPhaseComponentCharts.CoveredChartDomain F ζ hζ U R P H i x O) :=
  borel _

instance instBorelSpaceCoveredChartDomain
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x) :
    BorelSpace (KPContSectorPhaseComponentCharts.CoveredChartDomain F ζ hζ U R P H i x O) :=
  ⟨rfl⟩

theorem orbifold_restriction (s : Sections F ζ hζ U R P H)
    (hs : ∀ i, Measurable (s i).val)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x) :
    Measurable (fun v : KPContSectorPhaseComponentCharts.CoveredChartDomain F ζ hζ U R P H i x O =>
      (scalarRepresentative F ζ hζ U R P H s).val
        (KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H i x O v).val) ∧
    (∀ (m : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U) (y : O.neighborhood),
      (scalarRepresentative F ζ hζ U R P H s).val
        (KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H i x O
          (Quotient.mk _ (m,y))).val =
        (phaseCoefficient F ζ hζ U R P H s i m y.val : ℂ)) ∧
    (∀ (ε : rootsOfUnity 3 F) (y : O.neighborhood),
      squaredNorm F ζ hζ U R P H s
        (q F ζ hζ U (KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H i x O
          (Quotient.mk _ (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ε,y))).val) =
        ENNReal.ofReal (‖(s i).val y.val‖ ^ 2)) := by
  have hf := (borel_iff F ζ hζ U R P H s).mp hs
  have heq : S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s) = s :=
    (S F ζ hζ U R P H).apply_symm_apply s
  refine ⟨hf.comp (measurable_subtype_coe.comp
    (KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H i x O).measurable), ?_, ?_⟩
  · intro m y
    simpa only [heq] using orbifold_restriction_commutes F ζ hζ U R P H
      (scalarRepresentative F ζ hζ U R P H s) i x O m y
  · intro ε y
    rw [squaredNorm_pullback,
      KPContSectorPhaseComponentCharts.coveredChart_mk, scalarRepresentative_mk]
    have hc : ((H.atlas U).scalar_realization.symm s).val
        (y.val, KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i) =
        (chi F ζ hζ ε : ℂ) * (s i).val y.val := by
      simpa only [scalarRepresentative_mk, heq] using phase_lift_formula
        F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H s) i ε y.val
    rw [hc, norm_mul, chi_coe, chi_norm, one_mul]

theorem restricted_integral_congr (s t : BorelL2Sections F ζ hζ U R P H)
    (hst : mk F ζ hζ U R P H s = mk F ζ hζ U R P H t)
    (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hE : MeasurableSet E) :
    (∫⁻ b in E, squaredNorm F ζ hζ U R P H s.val b ∂sphericalMeasure F ζ hζ R P U) =
      ∫⁻ b in E, squaredNorm F ζ hζ U R P H t.val b ∂sphericalMeasure F ζ hζ R P U := by
  rw [(base_restriction F ζ hζ U R P H s.val s.property.1 E hE).2.2,
    (base_restriction F ζ hζ U R P H t.val t.property.1 E hE).2.2]
  have hae := (null_iff_scalar_ae_eq F ζ hζ U R P H s t).mp
    ((mk_eq_mk_iff F ζ hζ U R P H s t).mp hst)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hae] with v hv
  rw [hv]

theorem subsingleton_of_sector_eq_bot
    (hzero : KPContSectorClosedLpSubspace.H F ζ hζ R U = ⊥) :
    Subsingleton (L2Line F ζ hζ U R P H) := by
  have hs : Subsingleton (KPContSectorClosedLpSubspace.H F ζ hζ R U) := by
    rw [hzero]
    infer_instance
  exact ⟨fun x y => (lineToSector F ζ hζ U R P H).injective (hs.elim _ _)⟩

structure RealizationIdentities : Prop where
  borel : ∀ s : Sections F ζ hζ U R P H,
    (∀ i, Measurable (s i).val) ↔ Measurable (scalarRepresentative F ζ hζ U R P H s).val
  reconstruction : ∀ (s : Sections F ζ hζ U R P H)
      (x : SymmetricSpace F) (c : FiniteCover F ζ hζ),
    (scalarRepresentative F ζ hζ U R P H s).val
      (Quotient.mk (coveredRelation F ζ hζ U) (x,c)) =
        ((H.atlas U).scalar_realization.symm s).val (x,c)
  null_relation : ∀ s t : BorelL2Sections F ζ hζ U R P H,
    mk F ζ hζ U R P H s = mk F ζ hζ U R P H t ↔
      squaredNorm F ζ hζ U R P H (s.val - t.val) =ᵐ[sphericalMeasure F ζ hζ R P U] 0
  norm_formula : ∀ s : BorelL2Sections F ζ hζ U R P H,
    ‖mk F ζ hζ U R P H s‖ ^ 2 = (normIntegral F ζ hζ U R P H s.val).toReal
  extended_norm_formula : ∀ s : BorelL2Sections F ζ hζ U R P H,
    ENNReal.ofReal (‖mk F ζ hζ U R P H s‖ ^ 2) = normIntegral F ζ hζ U R P H s.val
  forward : ∀ (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
      (f : BorelL2Scalars F ζ hζ U R),
    f.property.2.toLp f.val.val = (u : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) →
      sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H (borelS F ζ hζ U R P H f)
  inverse : ∀ s : BorelL2Sections F ζ hζ U R P H,
    ((sectorLineIsometry F ζ hζ U R P H).symm (mk F ζ hζ U R P H s) :
      KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) =
        (representative_memLp F ζ hζ U R P H s).toLp
          (scalarRepresentative F ζ hζ U R P H s.val).val
  continuous_scalars : Function.Injective (continuousScalarEmbedding F ζ hζ U R P H)
  continuous_sections : Function.Injective (continuousSectionEmbedding F ζ hζ U R P H)
  smooth_compact_scalars : Function.Injective (smoothCompactScalarEmbedding F ζ hζ U R P H)
  smooth_compact_sections : Function.Injective (smoothCompactSectionEmbedding F ζ hζ U R P H)
  restricted_norm : ∀ (s : Sections F ζ hζ U R P H), (∀ i, Measurable (s i).val) →
    ∀ E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), MeasurableSet E →
      (∫⁻ b in E, squaredNorm F ζ hζ U R P H s b ∂sphericalMeasure F ζ hζ R P U) =
        ∫⁻ v in (q F ζ hζ U) ⁻¹' E,
          ENNReal.ofReal (‖(scalarRepresentative F ζ hζ U R P H s).val v‖ ^ 2)
            ∂coveredMeasure F ζ hζ R U
  restricted_borel : ∀ (s : Sections F ζ hζ U R P H), (∀ i, Measurable (s i).val) →
    ∀ E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), MeasurableSet E →
      Measurable (fun b : E => squaredNorm F ζ hζ U R P H s b.val) ∧
      Measurable (fun v : (q F ζ hζ U) ⁻¹' E =>
        (scalarRepresentative F ζ hζ U R P H s).val v.val)
  chart_borel : ∀ (s : Sections F ζ hζ U R P H), (∀ i, Measurable (s i).val) →
    ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
      (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x),
      Measurable (fun v : KPContSectorPhaseComponentCharts.CoveredChartDomain F ζ hζ U R P H i x O =>
        (scalarRepresentative F ζ hζ U R P H s).val
          (KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H i x O v).val)
  chart_norm : ∀ (s : Sections F ζ hζ U R P H)
      (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
      (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x)
      (ε : rootsOfUnity 3 F) (y : O.neighborhood),
    squaredNorm F ζ hζ U R P H s
      (q F ζ hζ U (KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H i x O
        (Quotient.mk _ (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ε,y))).val) =
        ENNReal.ofReal (‖(s i).val y.val‖ ^ 2)

end DedekindZetaZeroFree.KPContSectorLineL2Isometry

namespace DedekindZetaZeroFree

theorem kp_cont_sector_line_l2_isometry
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) :
    KPContSectorLineL2Isometry.RealizationIdentities F ζ hζ U R P H := by
  exact {
    borel := KPContSectorLineL2Isometry.borel_iff F ζ hζ U R P H
    reconstruction := KPContSectorLineL2Isometry.scalarRepresentative_mk F ζ hζ U R P H
    null_relation := KPContSectorLineL2Isometry.mk_eq_mk_iff F ζ hζ U R P H
    norm_formula := KPContSectorLineL2Isometry.norm_sq F ζ hζ U R P H
    extended_norm_formula := KPContSectorLineL2Isometry.ofReal_norm_sq F ζ hζ U R P H
    forward := KPContSectorLineL2Isometry.sectorLineIsometry_representative F ζ hζ U R P H
    inverse := KPContSectorLineL2Isometry.sectorLineIsometry_symm_mk F ζ hζ U R P H
    continuous_scalars := KPContSectorLineL2Isometry.continuousScalarEmbedding_injective F ζ hζ U R P H
    continuous_sections := KPContSectorLineL2Isometry.continuousSectionEmbedding_injective F ζ hζ U R P H
    smooth_compact_scalars := KPContSectorLineL2Isometry.smoothCompactScalarEmbedding_injective F ζ hζ U R P H
    smooth_compact_sections := KPContSectorLineL2Isometry.smoothCompactSectionEmbedding_injective F ζ hζ U R P H
    restricted_norm := fun s hs E hE =>
      (KPContSectorLineL2Isometry.base_restriction F ζ hζ U R P H s hs E hE).2.2
    restricted_borel := fun s hs E hE =>
      ⟨(KPContSectorLineL2Isometry.base_restriction F ζ hζ U R P H s hs E hE).1,
        (KPContSectorLineL2Isometry.base_restriction F ζ hζ U R P H s hs E hE).2.1⟩
    chart_borel := fun s hs i x O =>
      (KPContSectorLineL2Isometry.orbifold_restriction F ζ hζ U R P H s hs i x O).1
    chart_norm := by
      intro s i x O ε y
      rw [KPContSectorLineL2Isometry.squaredNorm_pullback,
        KPContSectorPhaseComponentCharts.coveredChart_mk]
      have hp := KPContSectorSmoothFramesSupport.phase_lift_formula F ζ hζ U R P H
        (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s) i ε y.val
      have heq : KPContSectorScalarLineAlgebra.S F ζ hζ U R P H
          (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s) = s :=
        (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply s
      rw [hp, heq, norm_mul, KPContSectorCoveredQuotientVocabulary.chi_coe,
        KPContSectorCoveredQuotientVocabulary.chi_norm, one_mul]
  }

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Finite.OscillatoryIntegralStabilization
section








noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter
open scoped Classical Topology ENNReal

namespace DedekindZetaZeroFree.SArithmeticData

variable {F : Type} [Field F] [NumberField F]

def finiteTraceAnnihilator (v : HeightOneSpectrum (𝓞 F))
    (H : AddSubgroup (v.adicCompletion F)) : AddSubgroup (v.adicCompletion F) where
  carrier := {y | ∀ x ∈ H, ResidueTrace.localTraceCharacter v (x * y) = 1}
  zero_mem' := by simp
  add_mem' := by
    intro y z hy hz x hx
    rw [mul_add, AddChar.map_add_eq_mul, hy x hx, hz x hx, one_mul]
  neg_mem' := by
    intro y hy x hx
    rw [mul_neg, AddChar.map_neg_eq_inv, hy x hx, inv_one]

def finiteStationarySubgroup (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) (H : AddSubgroup (v.adicCompletion F)) :
    AddSubgroup (v.adicCompletion F) :=
  (finiteTraceAnnihilator v H).comap
    (AddMonoidHom.mulLeft ((2 : v.adicCompletion F) * (a : v.adicCompletion F)))

def FiniteQuadraticAdmissible (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) (H : AddSubgroup (v.adicCompletion F)) : Prop :=
  (∃ c : (v.adicCompletion F)ˣ,
    H = (v.adicCompletionIntegers F).toSubring.toAddSubgroup.map
      (AddMonoidHom.mulLeft (c : v.adicCompletion F))) ∧
  (∀ h ∈ H, ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F) * h ^ 2) = 1) ∧
  H ≤ finiteStationarySubgroup v a H

abbrev finiteStationaryQuotient (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) (H : AddSubgroup (v.adicCompletion F)) :=
  finiteStationarySubgroup v a H ⧸
    H.comap (finiteStationarySubgroup v a H).subtype

def finiteStationaryPhase (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) (H : AddSubgroup (v.adicCompletion F))
    (x : finiteStationaryQuotient v a H) : Circle :=
  ResidueTrace.localTraceCharacter v
    ((a : v.adicCompletion F) * ((Quotient.out x : finiteStationarySubgroup v a H) : v.adicCompletion F) ^ 2)

def finiteStationaryGauss (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (H : AddSubgroup (v.adicCompletion F)) : ℂ := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  exact (((A.finiteTraceHaar v) (H : Set (v.adicCompletion F))).toReal : ℂ) *
    ∑ᶠ x : finiteStationaryQuotient v a H, (finiteStationaryPhase v a H x : ℂ)

def finiteOscillatoryIntegral (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) (n : ℕ) : ℂ := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  exact ∫ x in exteriorQuadraticCutoff v n,
    (ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F) * x ^ 2) : ℂ)
      ∂A.finiteTraceHaar v

def finiteOscillatoryValue (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) : ℂ :=
  A.finiteGamma v a /
    (Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖ : ℂ)

private theorem prime_eq (v : HeightOneSpectrum (𝓞 F)) :
    ResidueTrace.rationalPrimeBelow v = PlaceTraceAdapter.prime F v := by
  apply Subtype.ext
  change ringChar (𝓞 F ⧸ v.asIdeal) = Rat.HeightOneSpectrum.natGenerator _
  rw [Ideal.ringChar_quot]
  have h := Rat.HeightOneSpectrum.span_natGenerator (PlaceTraceAdapter.rationalPlace F v)
  have he : (v.asIdeal.under ℤ) =
      (PlaceTraceAdapter.rationalPlace F v).asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
    ext x
    rw [← Ideal.comap_symm]
    rw [Ideal.mem_comap]
    change algebraMap ℤ (𝓞 F) x ∈ v.asIdeal ↔
      algebraMap (𝓞 ℚ) (𝓞 F) ((Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm x) ∈ v.asIdeal
    rw [DFunLike.congr_fun (RingHom.ext_int (algebraMap ℤ (𝓞 F))
      ((algebraMap (𝓞 ℚ) (𝓞 F)).comp (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom)) x]
    rfl
  rw [he, ← h, Ideal.absNorm_span_singleton]
  simp
private theorem continuous_cast_map {p q : Nat.Primes} {K : Type} [Field K]
    [TopologicalSpace K] (h : p = q) (j : ℚ_[q] →+* K) (hc : Continuous j) :
    Continuous ((cast (congrArg (fun p : Nat.Primes => ℚ_[p] →+* K) h.symm) j) :
      ℚ_[p] →+* K) := by
  subst q
  exact hc

private theorem traceChar_cast {p q : Nat.Primes} {K : Type} [Field K]
    (h : p = q) (j : ℚ_[q] →+* K) :
    (letI := (cast (congrArg (fun p : Nat.Primes => ℚ_[p] →+* K) h.symm) j).toAlgebra
     letI : Fact p.1.Prime := ⟨p.2⟩
     (rationalPadicCharacter p).compAddMonoidHom (Algebra.trace ℚ_[p] K).toAddMonoidHom) =
    (letI := j.toAlgebra
     letI : Fact q.1.Prime := ⟨q.2⟩
     (rationalPadicCharacter q).compAddMonoidHom (Algebra.trace ℚ_[q] K).toAddMonoidHom) := by
  subst q
  rfl

private theorem char_eq (v : HeightOneSpectrum (𝓞 F)) :
    ResidueTrace.localTraceCharacter v = localFiniteCharacter F v := by
  have hp := prime_eq v
  have hmap : Continuous (PlaceTraceAdapter.padicMap F v) := by
    letI : Algebra ℚ ((PlaceTraceAdapter.rationalPlace F v).adicCompletion ℚ) :=
      HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (PlaceTraceAdapter.rationalPlace F v)
    exact (finitePlaceAdicCompletionMap_continuous ℚ F
      (PlaceTraceAdapter.rationalPlace F v) ⟨v, rfl⟩).comp
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv
        (PlaceTraceAdapter.rationalPlace F v)).symm.continuous
  let j : ℚ_[ResidueTrace.rationalPrimeBelow v] →+* v.adicCompletion F :=
    cast (congrArg (fun p : Nat.Primes => ℚ_[p] →+* v.adicCompletion F) hp.symm)
      (PlaceTraceAdapter.padicMap F v)
  have hj (q : ℚ) : j (q : ℚ_[ResidueTrace.rationalPrimeBelow v]) =
      algebraMap F (v.adicCompletion F) (algebraMap ℚ F q) := by
    exact DFunLike.congr_fun (RingHom.ext_rat (j.comp (algebraMap ℚ _))
      ((algebraMap F _).comp (algebraMap ℚ F))) q
  have hc : Continuous j := continuous_cast_map hp _ hmap
  have hb : j = ResidueTrace.baseEmbedding v :=
    (Classical.choose_spec (ResidueTrace.existsUnique_baseEmbedding v)).2 j ⟨hc, hj⟩
  unfold ResidueTrace.localTraceCharacter localFiniteCharacter PlaceTraceAdapter.trace
  rw [← hb]
  exact traceChar_cast hp (PlaceTraceAdapter.padicMap F v)

 def twoA (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) :
    (v.adicCompletion F)ˣ :=
  Units.mk0 ((2 : v.adicCompletion F) * (a : v.adicCompletion F))
    (mul_ne_zero (by exact_mod_cast (show (2 : F) ≠ 0 from two_ne_zero)) a.ne_zero)

private theorem stationary_ball (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) (m : ℤ) :
    finiteStationarySubgroup v a (finiteCompletionBall F v m) =
      localScaledBallDual F v (twoA v a) m := by
  ext x
  change (∀ h ∈ finiteCompletionBall F v m,
    ResidueTrace.localTraceCharacter v (h * (2 * (a : v.adicCompletion F) * x)) = 1) ↔ _
  simp only [char_eq]
  rfl

private theorem admissible_ball (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) (H : AddSubgroup (v.adicCompletion F))
    (hH : FiniteQuadraticAdmissible v a H) :
    ∃ m : ℤ, H = finiteCompletionBall F v m := by
  obtain ⟨c, rfl⟩ := hH.1
  refine ⟨finiteCompletionUnitOrder F v c, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change Valued.v ((c : v.adicCompletion F) * y) ≤ _
    rw [map_mul, finiteCompletionUnitOrder_valuation]
    change Valued.v y ≤ 1 at hy
    simpa using mul_le_mul_left hy (WithZero.exp (-finiteCompletionUnitOrder F v c))
  · intro hx
    refine ⟨(↑c⁻¹ : v.adicCompletion F) * x, ?_, by simp [mul_assoc]⟩
    change Valued.v ((↑c⁻¹ : v.adicCompletion F) * x) ≤ 1
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, finiteCompletionUnitOrder_valuation]
    exact (inv_mul_le_one₀ WithZero.exp_pos).mpr hx

private theorem phase_ball (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v (twoA v a) m) :
    (fun x : localScaledBallDualQuotient F v (twoA v a) m =>
      ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F) *
        ((Quotient.out x : localScaledBallDual F v (twoA v a) m) : v.adicCompletion F) ^ 2)) =
      localFinitePerfectQuadraticPhase F v a (twoA v a) rfl m hq hHL := by
  funext x
  rw [char_eq]
  change localFinitePerfectQuadraticPhase F v a (twoA v a) rfl m hq hHL
    (QuotientAddGroup.mk (Quotient.out x)) = _
  exact congrArg _ (Quotient.out_eq x)

 local instance stabilizationMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
 local instance stabilizationBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

private theorem haar_scalar (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ c : ℝ≥0∞, A.finiteTraceHaar v = c • localNormalizedHaar F v := by
  let μ : Measure (v.adicCompletion F) := Measure.addHaar
  let K := finiteCompletionIntegersPositiveCompacts F v
  have hμ : μ = μ K • Measure.addHaarMeasure K := Measure.addHaarMeasure_unique μ K
  have hO : (K : Set (v.adicCompletion F)) = {x | ‖x‖ ≤ (1 : ℝ)} := by
    rw [coe_finiteCompletionIntegersPositiveCompacts]
    ext x
    exact ⟨norm_le_one_of_mem_adicCompletionIntegers v,
      mem_adicCompletionIntegers_of_norm_le_one v⟩
  have hp : μ K ≠ 0 := (MeasureTheory.Measure.measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
  have hf : μ K ≠ ⊤ := K.isCompact.measure_lt_top.ne
  refine ⟨ENNReal.ofReal (PoissonS.integerVolume F v) /
    ENNReal.ofReal (localHalfDifferentFactor F v), ?_⟩
  change (ENNReal.ofReal (PoissonS.integerVolume F v) / μ {x | ‖x‖ ≤ (1 : ℝ)}) • μ = _
  rw [← hO]
  conv_lhs => arg 2; rw [hμ]
  rw [smul_smul]
  rw [localNormalizedHaar, smul_smul]
  congr 1
  rw [ENNReal.div_mul_cancel hp hf,
    ENNReal.div_mul_cancel (by simpa using localHalfDifferentFactor_pos F v)
      ENNReal.ofReal_ne_top]

private theorem cutoff_ball (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    exteriorQuadraticCutoff v n =
      (finiteCompletionBall F v (-(n : ℤ)) : Set (v.adicCompletion F)) := by
  let u := Units.mk0 (finiteCompletionUniformizer F v)
    (finiteCompletionUniformizer_ne_zero F v)
  have hu : finiteCompletionUnitOrder F v u = 1 := by
    simp [finiteCompletionUnitOrder, u, finiteCompletionUniformizer_valuation]
  have hv : Valued.v ((u : v.adicCompletion F) ^ (-(n : ℤ))) = WithZero.exp (n : ℤ) := by
    rw [map_zpow₀, finiteCompletionUnitOrder_valuation, hu, ← WithZero.exp_zsmul]
    congr 1
    simp
  have hn : ‖((u : v.adicCompletion F) ^ (-(n : ℤ)))‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ n := by
    rw [norm_zpow, finiteCompletionUnitOrder_norm, hu]
    simp
  ext x
  change ‖x‖ ≤ _ ↔ Valued.v x ≤ _
  rw [← hn]
  simpa only [hv, neg_neg] using (Valued.toNormedField.norm_le_iff (x := x)
    (x' := ((u : v.adicCompletion F) ^ (-(n : ℤ)))))

private theorem gauss_ball (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v (twoA v a) m)
    (c : ℝ≥0∞) (hc : A.finiteTraceHaar v = c • localNormalizedHaar F v) :
    A.finiteStationaryGauss v a (finiteCompletionBall F v m) =
      (c.toReal : ℂ) * localFiniteStationaryGaussSum F v a (twoA v a) rfl m hq hHL := by
  letI := finite_localScaledBallDualQuotient F v (twoA v a) m hHL
  letI := Fintype.ofFinite (localScaledBallDualQuotient F v (twoA v a) m)
  unfold finiteStationaryGauss finiteStationaryPhase finiteStationaryQuotient
  rw [stationary_ball]
  have hp (x : localScaledBallDualQuotient F v (twoA v a) m) :=
    congrFun (phase_ball v a m hq hHL) x
  simp_rw [hp]
  rw [finsum_eq_sum_of_fintype]
  rw [hc, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  simp only [Complex.ofReal_mul, localFiniteStationaryGaussSum]
  ring

theorem exists_finiteQuadraticAdmissible (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) :
    ∃ H : AddSubgroup (v.adicCompletion F), FiniteQuadraticAdmissible v a H := by
  letI : Fact (ResidueTrace.rationalPrimeBelow v).1.Prime :=
    ⟨(ResidueTrace.rationalPrimeBelow v).2⟩
  letI := (ResidueTrace.baseEmbedding v).toAlgebra
  letI := ResidueTrace.localTrace_finite v
  letI : ContinuousSMul ℚ_[ResidueTrace.rationalPrimeBelow v] (v.adicCompletion F) := by
    constructor
    change Continuous (fun x : ℚ_[ResidueTrace.rationalPrimeBelow v] × v.adicCompletion F =>
      ResidueTrace.baseEmbedding v x.1 * x.2)
    exact ((ResidueTrace.baseEmbedding_spec v).1.comp continuous_fst).mul continuous_snd
  let t := Algebra.trace ℚ_[ResidueTrace.rationalPrimeBelow v] (v.adicCompletion F)
  have ht : Continuous (fun h : v.adicCompletion F => t ((a : v.adicCompletion F) * h ^ 2)) :=
    t.continuous_of_finiteDimensional.comp (by fun_prop)
  have hopen := PadicInt.isOpenEmbedding_coe (p := (ResidueTrace.rationalPrimeBelow v).1)
  have hn : {h : v.adicCompletion F | t ((a : v.adicCompletion F) * h ^ 2) ∈
      Set.range (fun z : ℤ_[ResidueTrace.rationalPrimeBelow v] =>
        (z : ℚ_[ResidueTrace.rationalPrimeBelow v]))} ∈ 𝓝 (0 : v.adicCompletion F) :=
    (hopen.isOpen_range.preimage ht).mem_nhds (by simp [t])
  obtain ⟨m, _, hm⟩ := (finiteCompletionBall_hasBasis_nhds F v 0).mem_iff.mp hn
  let H := finiteCompletionBall F v m
  have hq : ∀ h ∈ H, ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F) * h ^ 2) = 1 := by
    intro h hh
    exact (rationalPadicCharacter_eq_one_iff _ _).mpr (hm (by simpa [H] using hh))
  refine ⟨H, ?_, hq, ?_⟩
  · refine ⟨Units.mk0 (finiteCompletionUniformizer F v ^ m)
      (zpow_ne_zero m (finiteCompletionUniformizer_ne_zero F v)), ?_⟩
    ext x
    change x ∈ H ↔ ∃ y, y ∈ (v.adicCompletionIntegers F).toSubring.toAddSubgroup ∧
      finiteCompletionUniformizer F v ^ m * y = x
    simpa [H] using (Set.ext_iff.mp (finiteCompletionBall_eq_uniformizer_image F v _
      (finiteCompletionUniformizer_valuation F v) m) x)
  · intro h hh k hk
    have he : (a : v.adicCompletion F) * (k + h) ^ 2 =
        (a : v.adicCompletion F) * k ^ 2 + (a : v.adicCompletion F) * h ^ 2 +
        k * ((2 : v.adicCompletion F) * a * h) := by ring
    have hz := hq (k + h) (H.add_mem hk hh)
    rw [he, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hq k hk, hq h hh,
      one_mul, one_mul] at hz
    exact hz

theorem finiteStationaryQuotient_finite (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) (H : AddSubgroup (v.adicCompletion F))
    (hH : FiniteQuadraticAdmissible v a H) : Finite (finiteStationaryQuotient v a H) := by
  obtain ⟨m, rfl⟩ := admissible_ball v a H hH
  unfold finiteStationaryQuotient
  rw [stationary_ball]
  apply finite_localScaledBallDualQuotient F v (twoA v a) m
  simpa only [stationary_ball] using hH.2.2

theorem finiteStationaryPhase_mk (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) (H : AddSubgroup (v.adicCompletion F))
    (hH : FiniteQuadraticAdmissible v a H) (x : finiteStationarySubgroup v a H) :
    finiteStationaryPhase v a H
        (QuotientAddGroup.mk' (H.comap (finiteStationarySubgroup v a H).subtype) x) =
      ResidueTrace.localTraceCharacter v
        ((a : v.adicCompletion F) * (x : v.adicCompletion F) ^ 2) := by
  let q : finiteStationaryQuotient v a H → Circle := Quotient.lift
    (fun y : finiteStationarySubgroup v a H =>
      ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F) * (y : v.adicCompletion F) ^ 2))
    (by
      intro y z hyz
      have hh : -(y : v.adicCompletion F) + z ∈ H :=
        show -y + z ∈ H.comap (finiteStationarySubgroup v a H).subtype from
          QuotientAddGroup.leftRel_apply.mp hyz
      have hc : ResidueTrace.localTraceCharacter v
          ((-(y : v.adicCompletion F) + z) * ((2 : v.adicCompletion F) * a * y)) = 1 :=
        y.property _ hh
      have he : (a : v.adicCompletion F) * (z : v.adicCompletion F) ^ 2 =
          (a : v.adicCompletion F) * (y : v.adicCompletion F) ^ 2 +
          (a : v.adicCompletion F) * (-(y : v.adicCompletion F) + z) ^ 2 +
          (-(y : v.adicCompletion F) + z) * ((2 : v.adicCompletion F) * a * y) := by ring
      rw [he, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hH.2.1 _ hh,
        hc, mul_one, mul_one])
  have hq (t : finiteStationaryQuotient v a H) : finiteStationaryPhase v a H t = q t := by
    change q (QuotientAddGroup.mk (Quotient.out t)) = q t
    exact congrArg q (Quotient.out_eq t)
  rw [hq]
  rfl

theorem finiteOscillatoryIntegral_eventually_eq_gauss (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (H : AddSubgroup (v.adicCompletion F)) (hH : FiniteQuadraticAdmissible v a H) :
    ∀ᶠ n : ℕ in atTop, A.finiteOscillatoryIntegral v a n = A.finiteStationaryGauss v a H := by
  obtain ⟨m, rfl⟩ := admissible_ball v a H hH
  have hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1 := by
    simpa only [char_eq] using hH.2.1
  have hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v (twoA v a) m := by
    simpa only [stationary_ball] using hH.2.2
  obtain ⟨c, hc⟩ := haar_scalar A v
  obtain ⟨N, hN⟩ := localFiniteQuadraticCutoff_eventually_eq_stationaryGaussSum F v a
    (twoA v a) rfl m hq hHL
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [gauss_ball A v a m hq hHL c hc]
  unfold finiteOscillatoryIntegral
  rw [cutoff_ball, hc, Measure.restrict_smul, integral_smul_measure]
  simp only [smul_eq_mul, char_eq]
  rw [hN n hn]
  simp only [Complex.real_smul]

theorem finiteQuadratic_stabilizes (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) :
    A.FiniteQuadraticStabilizes v a := by
  obtain ⟨H, hH⟩ := exists_finiteQuadraticAdmissible v a
  refine ⟨(Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖ : ℂ) *
    A.finiteStationaryGauss v a H, ?_⟩
  filter_upwards [finiteOscillatoryIntegral_eventually_eq_gauss A v a H hH] with n hn
  change (Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖ : ℂ) *
    A.finiteOscillatoryIntegral v a n = _
  rw [hn]

theorem finiteOscillatoryIntegral_eventually_eq_value (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) :
    ∀ᶠ n : ℕ in atTop, A.finiteOscillatoryIntegral v a n = A.finiteOscillatoryValue v a := by
  have hb : (2 : v.adicCompletion F) * (a : v.adicCompletion F) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show (2 : F) ≠ 0 from two_ne_zero)) a.ne_zero
  have hs : (Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hb)).ne'
  filter_upwards [A.finiteQuadraticCutoff_eventually_eq_gamma v a
    (A.finiteQuadratic_stabilizes v a)] with n hn
  change (Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖ : ℂ) *
    A.finiteOscillatoryIntegral v a n = A.finiteGamma v a at hn
  exact (eq_div_iff hs).mpr (by simpa [mul_comm] using hn)

theorem finiteOscillatoryValue_eq_gauss (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (H : AddSubgroup (v.adicCompletion F)) (hH : FiniteQuadraticAdmissible v a H) :
    A.finiteOscillatoryValue v a = A.finiteStationaryGauss v a H := by
  obtain ⟨n, hv, hg⟩ := ((A.finiteOscillatoryIntegral_eventually_eq_value v a).and
    (A.finiteOscillatoryIntegral_eventually_eq_gauss v a H hH)).exists
  exact hv.symm.trans hg

private theorem localStationaryGauss_norm (v : HeightOneSpectrum (𝓞 F))
    (a b : (v.adicCompletion F)ˣ)
    (hb : (b : v.adicCompletion F) = (2 : v.adicCompletion F) * a) (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v b m) :
    ‖localFiniteStationaryGaussSum F v a b hb m hq hHL‖ =
      (Real.sqrt ‖(b : v.adicCompletion F)‖)⁻¹ := by
  letI := finite_localScaledBallDualQuotient F v b m hHL
  letI := Fintype.ofFinite (localScaledBallDualQuotient F v b m)
  obtain ⟨hz, hl, hr, hn, _⟩ := weil_finite_perfect_quadratic_quotient F v a b hb m hq hHL
  have hnd : ∀ x : localScaledBallDualQuotient F v b m, x ≠ 0 → ∃ y,
      finiteQuadraticPolarization (localFinitePerfectQuadraticPhase F v a b hb m hq hHL) x y ≠ 1 := by
    intro x hx
    by_contra he
    apply hx
    apply hn
    simpa only [localFinitePerfectQuadraticPolar, not_exists, not_not] using he
  have hg := weil_finite_quadratic_gauss_modulus
    (localFinitePerfectQuadraticPhase F v a b hb m hq hHL) hz hl hr hnd
  have hc := natCard_localScaledBallDualQuotient F v b m hHL
  rw [Nat.card_eq_fintype_card] at hc
  have hp := localScaledBallDual_mass_product F v b m
  have hpos := (localScaledBallDual_masses_pos_finite F v b m).1
  have hs : ‖localFiniteStationaryGaussSum F v a b hb m hq hHL‖ ^ 2 =
      ‖(b : v.adicCompletion F)‖⁻¹ := by
    unfold localFiniteStationaryGaussSum
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, hg, hc]
    calc
      _ = (localNormalizedHaar F v (finiteCompletionBall F v m : Set _)).toReal *
          (localNormalizedHaar F v (localScaledBallDual F v b m : Set _)).toReal := by
            field_simp
      _ = _ := hp
  have hbpos : 0 < ‖(b : v.adicCompletion F)‖ := norm_pos_iff.mpr b.ne_zero
  have hsq : ((Real.sqrt ‖(b : v.adicCompletion F)‖)⁻¹) ^ 2 = ‖(b : v.adicCompletion F)‖⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hbpos.le]
  nlinarith [norm_nonneg (localFiniteStationaryGaussSum F v a b hb m hq hHL),
    inv_pos.mpr (Real.sqrt_pos.mpr hbpos)]

private theorem value_norm_of_haar (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (hhaar : A.finiteTraceHaar v = localNormalizedHaar F v) :
    ‖A.finiteOscillatoryValue v a‖ =
      (Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖)⁻¹ := by
  obtain ⟨H, hH⟩ := exists_finiteQuadraticAdmissible v a
  rw [A.finiteOscillatoryValue_eq_gauss v a H hH]
  obtain ⟨m, rfl⟩ := admissible_ball v a H hH
  have hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1 := by
    simpa only [char_eq] using hH.2.1
  have hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v (twoA v a) m := by
    simpa only [stationary_ball] using hH.2.2
  rw [gauss_ball A v a m hq hHL 1 (by simpa using hhaar)]
  simpa only [ENNReal.toReal_one, Complex.ofReal_one, one_mul, twoA, Units.val_mk0] using
    (localStationaryGauss_norm v a (twoA v a) rfl m hq hHL)

theorem norm_finiteOscillatoryValue (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) :
    ‖A.finiteOscillatoryValue v a‖ =
      (Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖)⁻¹ := by
  have hvolume : PoissonS.integerVolume F v = localHalfDifferentFactor F v := by
    rw [PoissonS.integerVolume,
      FiniteOscillatoryStabilization.globalDifferentExponent_eq_localDifferentExponent F v,
      zpow_natCast, localHalfDifferentFactor_eq_inv_sqrt F v,
      localDifferentNorm, Nat.cast_pow, one_div]
  exact value_norm_of_haar A v a
    (FiniteOscillatoryStabilization.finiteTraceHaar_eq_localNormalizedHaar_of_integerVolume
      A v hvolume)

theorem norm_finiteGamma (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) :
    ‖A.finiteGamma v a‖ = 1 := by
  have hb : (2 : v.adicCompletion F) * (a : v.adicCompletion F) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show (2 : F) ≠ 0 from two_ne_zero)) a.ne_zero
  have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr hb)
  have hv := A.norm_finiteOscillatoryValue v a
  rw [finiteOscillatoryValue, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs] at hv
  exact (div_eq_iff hs.ne').mp hv |>.trans (inv_mul_cancel₀ hs.ne')

end DedekindZetaZeroFree.SArithmeticData

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.FiniteQuadraticFourierKernel
section







namespace DedekindZetaZeroFree.SArithmeticData

open NumberField IsDedekindDomain MeasureTheory Set Filter
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]

private theorem rationalPadicCharacter_locallyConstant (p : Nat.Primes) :
    IsLocallyConstant (rationalPadicCharacter p : ℚ_[p] → Circle) := by
  letI : Fact p.1.Prime := ⟨p.2⟩
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  have hopen : IsOpen (Set.range (fun z : ℤ_[p] => (z : ℚ_[p]))) :=
    PadicInt.isOpenEmbedding_coe.isOpen_range
  have hzero : (0 : ℚ_[p]) ∈ Set.range (fun z : ℤ_[p] => (z : ℚ_[p])) :=
    ⟨0, rfl⟩
  have h := ((continuous_id.sub continuous_const :
    Continuous (fun y : ℚ_[p] => y - x)).isOpen_preimage _ hopen).mem_nhds
      (show x - x ∈ Set.range (fun z : ℤ_[p] => (z : ℚ_[p])) by simpa using hzero)
  change ∀ᶠ y in nhds x, y - x ∈ Set.range (fun z : ℤ_[p] => (z : ℚ_[p])) at h
  filter_upwards [h] with y hy
  have heq := (rationalPadicCharacter_eq_one_iff p (y - x)).2 hy
  rw [AddChar.map_sub_eq_div] at heq
  exact div_eq_one.mp heq

private theorem localTraceCharacter_locallyConstant
    (v : HeightOneSpectrum (𝓞 F)) :
    IsLocallyConstant (ResidueTrace.localTraceCharacter v : v.adicCompletion F → Circle) := by
  letI : Fact (ResidueTrace.rationalPrimeBelow v).1.Prime :=
    ⟨(ResidueTrace.rationalPrimeBelow v).2⟩
  letI := (ResidueTrace.baseEmbedding v).toAlgebra
  letI := ResidueTrace.localTrace_finite v
  letI : ContinuousSMul ℚ_[ResidueTrace.rationalPrimeBelow v] (v.adicCompletion F) := by
    constructor
    change Continuous (fun x : ℚ_[ResidueTrace.rationalPrimeBelow v] × v.adicCompletion F =>
      ResidueTrace.baseEmbedding v x.1 * x.2)
    exact ((ResidueTrace.baseEmbedding_spec v).1.comp continuous_fst).mul continuous_snd
  exact (rationalPadicCharacter_locallyConstant (ResidueTrace.rationalPrimeBelow v)).comp_continuous
    (Algebra.trace ℚ_[ResidueTrace.rationalPrimeBelow v]
      (v.adicCompletion F)).continuous_of_finiteDimensional

 theorem localTraceCharacter_exists_ne_one (v : HeightOneSpectrum (𝓞 F)) :
    ∃ x : v.adicCompletion F, ResidueTrace.localTraceCharacter v x ≠ 1 := by
  letI := (ResidueTrace.baseEmbedding v).toAlgebra
  letI := ResidueTrace.localTrace_finite v
  obtain ⟨x, hx⟩ := Algebra.trace_surjective ℚ_[ResidueTrace.rationalPrimeBelow v]
    (v.adicCompletion F)
    (((ResidueTrace.rationalPrimeBelow v).1 : ℚ)⁻¹ : ℚ_[ResidueTrace.rationalPrimeBelow v])
  refine ⟨x, ?_⟩
  have h : ResidueTrace.localTraceCharacter v x =
      rationalPadicCharacter (ResidueTrace.rationalPrimeBelow v)
        (Algebra.trace ℚ_[ResidueTrace.rationalPrimeBelow v]
          (v.adicCompletion F) x) := rfl
  rw [h, hx]
  exact rationalPadicCharacter_inv_prime_ne_one _

private theorem finiteKernel_compact_support_periods {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G]
    (φ : G → ℂ) (hlocal : IsLocallyConstant φ) (hsupport : HasCompactSupport φ) :
    ∃ U : AddSubgroup G, IsOpen (U : Set G) ∧ ∀ u ∈ U, ∀ x, φ (u + x) = φ x := by
  let U : AddSubgroup G :=
    { carrier := {u | ∀ x, φ (u + x) = φ x}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv x
        rw [add_assoc, hu, hv]
      neg_mem' := by
        intro u hu x
        simpa using (hu (-u + x)).symm }
  have hn : IsOpen {p : G × G | φ (p.1 + p.2) = φ p.2} := by
    exact ((hlocal.comp_continuous (continuous_fst.add continuous_snd)).prodMk
      (hlocal.comp_continuous continuous_snd)) {q : ℂ × ℂ | q.1 = q.2}
  obtain ⟨V, W, hVo, hWo, h0V, hKW, hVW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : G))) hsupport.isCompact hn
      (by intro p hp; change φ (p.1 + p.2) = φ p.2; rw [show p.1 = 0 from hp.1, zero_add])
  have h0 : (0 : G) ∈ V := h0V (by simp)
  have hN : V ∩ (fun u : G => -u) ⁻¹' V ∈ 𝓝 (0 : G) :=
    (hVo.inter (hVo.preimage continuous_neg)).mem_nhds (by simpa using And.intro h0 h0)
  have hNU : V ∩ (fun u : G => -u) ⁻¹' V ⊆ (U : Set G) := by
    intro u hu x
    by_cases hx : φ x = 0
    · by_cases hux : φ (u + x) = 0
      · rw [hx, hux]
      · have hK : u + x ∈ tsupport φ := subset_closure hux
        have heq := hVW (show (-u, u + x) ∈ V ×ˢ W from ⟨hu.2, hKW hK⟩)
        simpa using heq.symm
    · exact hVW (show (u, x) ∈ V ×ˢ W from ⟨hu.1, hKW (subset_closure hx)⟩)
  exact ⟨U, U.isOpen_of_mem_nhds (Filter.mem_of_superset hN hNU), fun _ hu => hu⟩

theorem finiteTraceFourier_bruhat (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (f : v.adicCompletion F → ℂ)
    (hf : IsLocallyConstant f ∧ HasCompactSupport f) :
    IsLocallyConstant (A.finiteTraceFourier v f) ∧
      HasCompactSupport (A.finiteTraceFourier v f) := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  letI : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  letI : (A.finiteTraceHaar v).IsAddLeftInvariant := by
    unfold finiteTraceHaar
    infer_instance
  have hχ := ResidueTrace.continuous_localTraceCharacter v
  have he := localTraceCharacter_locallyConstant v
  constructor
  · have ho : IsOpen {p : v.adicCompletion F × v.adicCompletion F |
        ResidueTrace.localTraceCharacter v (-p.1 * p.2) = 1} :=
      (he.comp_continuous (continuous_fst.neg.mul continuous_snd)) {1}
    obtain ⟨V, W, hVo, hWo, hKV, h0W, hVW⟩ :=
      generalized_tube_lemma hf.2.isCompact (isCompact_singleton (x := (0 : v.adicCompletion F))) ho
        (by intro p hp; simp only [Set.mem_setOf_eq, show p.2 = 0 from hp.2, mul_zero, AddChar.map_zero_eq_one])
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro y
    have hn : {z : v.adicCompletion F | z - y ∈ W} ∈ 𝓝 y :=
      (hWo.preimage (continuous_id.sub continuous_const)).mem_nhds
        (by simpa using h0W (by simp : (0 : v.adicCompletion F) ∈ ({0} : Set _)))
    filter_upwards [hn] with z hz
    unfold finiteTraceFourier
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : f x = 0
    · simp [hx]
    · have hp := hVW (show (x, z - y) ∈ V ×ˢ W from ⟨hKV (subset_tsupport f hx), hz⟩)
      change ResidueTrace.localTraceCharacter v (-x * (z - y)) = 1 at hp
      have hxy : -x * z = -x * y + -x * (z - y) := by ring
      rw [hxy, AddChar.map_add_eq_mul, hp, mul_one]
  · obtain ⟨U, hopen, hperiod⟩ := finiteKernel_compact_support_periods f hf.1 hf.2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 U.zero_mem
    obtain ⟨t, ht⟩ := localTraceCharacter_exists_ne_one v
    have hc : IsClosed {y : v.adicCompletion F | ∀ u ∈ U,
        (ResidueTrace.localTraceCharacter v (-u * y) : ℂ) = 1} := by
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun u => isClosed_iInter fun _ => ?_
      exact isClosed_eq ((continuous_subtype_val.comp hχ).comp
        (continuous_const.mul continuous_id)) continuous_const
    have hb : {y : v.adicCompletion F | ∀ u ∈ U,
        (ResidueTrace.localTraceCharacter v (-u * y) : ℂ) = 1} ⊆
        Metric.closedBall 0 (‖t‖ / ε) := by
      intro y hy
      simp only [Metric.mem_closedBall, dist_zero_right]
      by_contra! hlarge
      have hyv : y ≠ 0 := by
        intro hz
        rw [hz, norm_zero] at hlarge
        exact (not_lt_of_ge (div_nonneg (norm_nonneg _) hε.le)) hlarge
      have hsmall : ‖-t / y‖ < ε := by
        rw [norm_div, norm_neg]
        exact (div_lt_iff₀ (norm_pos_iff.mpr hyv)).mpr
          (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hlarge)
      have hu : -t / y ∈ U := hball (by simpa using hsmall)
      have hp := hy _ hu
      simp only [neg_div, neg_neg, div_mul_cancel₀ _ hyv] at hp
      exact ht (Circle.coe_injective (by simpa using hp))
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : v.adicCompletion F) (‖t‖ / ε)).of_isClosed_subset hc hb)
    intro y hy u hu
    by_contra hne
    have hi := integral_add_left_eq_self (μ := A.finiteTraceHaar v)
      (fun x : v.adicCompletion F => f x * (ResidueTrace.localTraceCharacter v (-x * y) : ℂ)) u
    have hphase (x : v.adicCompletion F) :
        f (u + x) * (ResidueTrace.localTraceCharacter v (-(u + x) * y) : ℂ) =
          (ResidueTrace.localTraceCharacter v (-u * y) : ℂ) *
            (f x * (ResidueTrace.localTraceCharacter v (-x * y) : ℂ)) := by
      rw [hperiod u hu x, neg_add, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
      ring
    simp_rw [hphase] at hi
    rw [integral_const_mul] at hi
    change (ResidueTrace.localTraceCharacter v (-u * y) : ℂ) *
      A.finiteTraceFourier v f y = A.finiteTraceFourier v f y at hi
    exact hne ((mul_eq_right₀ hy).mp hi)

private lemma finiteKernel_traceHaar (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) :
    (A.finiteTraceHaar v).IsAddHaarMeasure := by
  let K := v.adicCompletion F
  let μ : Measure K := Measure.addHaar
  have hp : 0 < μ {x | ‖x‖ ≤ (1 : ℝ)} := by
    apply IsOpen.measure_pos
    · simpa [Metric.closedBall, dist_zero_right] using
        IsUltrametricDist.isOpen_closedBall (0 : K) one_ne_zero
    · exact ⟨0, by simp⟩
  have hf : μ {x | ‖x‖ ≤ (1 : ℝ)} ≠ ⊤ := by
    have hc : IsCompact {x : K | ‖x‖ ≤ (1 : ℝ)} := by
      simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : K) (1 : ℝ)
    exact hc.measure_lt_top.ne
  apply Measure.IsAddHaarMeasure.smul μ
  · exact ENNReal.div_ne_zero.mpr ⟨by simpa using PoissonS.integerVolume_pos F v, hf⟩
  · exact ENNReal.div_ne_top ENNReal.ofReal_ne_top hp.ne'

private lemma finiteKernel_cutoff_exhaust (v : HeightOneSpectrum (𝓞 F)) (K : Set (v.adicCompletion F))
    (hK : IsCompact K) : ∀ᶠ n : ℕ in atTop, K ⊆ exteriorQuadraticCutoff v n := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : v.adicCompletion F)
  have hq : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop R] with n hn
  intro x hx
  exact (show ‖x‖ ≤ R from by simpa using hR hx).trans hn

private lemma finiteKernel_translate_ball {K : Type*} [NormedField K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddLeftInvariant]
    (R : ℝ) (t : K) (ht : ‖t‖ ≤ R) (g : K → ℂ) :
    (∫ x in Metric.closedBall 0 R, g (x - t) ∂μ) = ∫ x in Metric.closedBall 0 R, g x ∂μ := by
  have hm (x : K) : x - t ∈ Metric.closedBall 0 R ↔ x ∈ Metric.closedBall 0 R := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      have := (IsUltrametricDist.norm_add_le_max (x - t) t).trans (max_le hx ht)
      simpa using this
    · intro hx
      simpa only [sub_eq_add_neg] using (IsUltrametricDist.norm_add_le_max x (-t)).trans (max_le hx (by simpa using ht))
  have hi := integral_add_left_eq_self (μ := μ)
    ((Metric.closedBall 0 R).indicator g) (-t)
  have he (x : K) : (Metric.closedBall 0 R).indicator g (-t + x) =
      (Metric.closedBall 0 R).indicator (fun x => g (x - t)) x := by
    by_cases hx : x ∈ Metric.closedBall 0 R
    · rw [Set.indicator_of_mem (by simpa [sub_eq_add_neg, add_comm] using (hm x).mpr hx),
        Set.indicator_of_mem hx]
      congr 1; abel
    · rw [Set.indicator_of_notMem (by simpa [sub_eq_add_neg, add_comm] using mt (hm x).mp hx),
        Set.indicator_of_notMem hx]
  simp_rw [he] at hi
  simpa only [integral_indicator measurableSet_closedBall] using hi

theorem finiteQuadraticCutoff_linear_eventually (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) (K : Set (v.adicCompletion F)) (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, ∀ b ∈ K,
      (∫ x in exteriorQuadraticCutoff v n,
        (ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F) * x^2 - b*x) : ℂ)
          ∂A.finiteTraceHaar v) =
        A.finiteOscillatoryValue v a *
          (ResidueTrace.localTraceCharacter v (-b^2/(4*(a : v.adicCompletion F))) : ℂ) := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  letI : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  letI : (A.finiteTraceHaar v).IsAddHaarMeasure := finiteKernel_traceHaar A v
  have ha : (a : v.adicCompletion F) ≠ 0 := a.ne_zero
  have h2 : (2 : v.adicCompletion F) ≠ 0 := by exact_mod_cast (two_ne_zero : (2 : F) ≠ 0)
  have h4 : (4 : v.adicCompletion F) ≠ 0 := by exact_mod_cast (show (4 : F) ≠ 0 by norm_num)
  have hs := finiteKernel_cutoff_exhaust v ((fun b : v.adicCompletion F => b/(2*(a : v.adicCompletion F))) '' K)
    (hK.image (continuous_id.div_const _))
  filter_upwards [hs, A.finiteOscillatoryIntegral_eventually_eq_value v a] with n hn hv b hb
  have ht := hn (mem_image_of_mem _ hb)
  have he (x : v.adicCompletion F) : (a : v.adicCompletion F) * x^2 - b*x =
      (a : v.adicCompletion F) * (x-b/(2*(a : v.adicCompletion F)))^2 +
        (-b^2/(4*(a : v.adicCompletion F))) := by field_simp; ring
  simp_rw [he, AddChar.map_add_eq_mul, Circle.coe_mul]
  rw [integral_mul_const]
  have hbball : exteriorQuadraticCutoff v n = Metric.closedBall 0 ((Ideal.absNorm v.asIdeal : ℝ)^n) := by
    ext x; simp [exteriorQuadraticCutoff, Metric.mem_closedBall, dist_zero_right]
  rw [hbball]
  have hi := finiteKernel_translate_ball (A.finiteTraceHaar v) _ (b/(2*(a : v.adicCompletion F))) ht
    (fun x => (ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F)*x^2) : ℂ))
  rw [hi]
  unfold finiteOscillatoryIntegral at hv
  rw [hbball] at hv
  rw [hv]

private lemma finiteKernel_compact_fubini (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) (f : v.adicCompletion F → ℂ)
    (hf : IsLocallyConstant f ∧ HasCompactSupport f) (y : v.adicCompletion F) :
    A.finiteTraceFourier v (A.finiteQuadraticMultiplier v (a : v.adicCompletion F)
      (A.finiteTraceFourier v f)) y =
    A.finiteOscillatoryValue v a * ∫ z, f z *
      (ResidueTrace.localTraceCharacter v (-(y+z)^2/(4*(a : v.adicCompletion F))) : ℂ)
      ∂A.finiteTraceHaar v := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  letI : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  letI : (A.finiteTraceHaar v).IsAddHaarMeasure := finiteKernel_traceHaar A v
  have hF := A.finiteTraceFourier_bruhat v f hf
  obtain ⟨n, hn, hs⟩ := ((finiteKernel_cutoff_exhaust v _ hF.2.isCompact).and
    (A.finiteQuadraticCutoff_linear_eventually v a ((fun z => y+z) '' tsupport f)
      (hf.2.isCompact.image (continuous_const.add continuous_id)))).exists
  let B := exteriorQuadraticCutoff v n
  have hB : IsCompact B := by
    simpa [B, exteriorQuadraticCutoff, Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : v.adicCompletion F) ((Ideal.absNorm v.asIdeal : ℝ)^n)
  have hmB : MeasurableSet B := hB.measurableSet
  let μ := A.finiteTraceHaar v
  letI : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using hB.measure_lt_top (μ := μ)⟩
  let g : v.adicCompletion F → v.adicCompletion F → ℂ := fun x z =>
    f z * (ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F)*x^2 - (y+z)*x) : ℂ)
  have hg : Integrable (Function.uncurry g) ((μ.restrict B).prod μ) := by
    have hcont : Continuous (Function.uncurry g) := by
      exact (hf.1.continuous.comp continuous_snd).mul
        (continuous_subtype_val.comp ((ResidueTrace.continuous_localTraceCharacter v).comp
          ((continuous_const.mul (continuous_fst.pow 2)).sub
            ((continuous_const.add continuous_snd).mul continuous_fst))))
    have hfint : Integrable f μ := hf.1.continuous.integrable_of_hasCompactSupport hf.2
    have hi := (integrable_const (1 : ℂ) : Integrable (fun _ : v.adicCompletion F => (1 : ℂ)) (μ.restrict B)).mul_prod hfint
    have hir := hi.norm
    apply hir.mono' hcont.aestronglyMeasurable
    filter_upwards [] with p
    simp [g, Function.uncurry, norm_mul]
  have hswap := integral_integral_swap hg
  have hphase (x z : v.adicCompletion F) :
      g x z = (ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F)*x^2) : ℂ) *
        (f z * (ResidueTrace.localTraceCharacter v (-z*x) : ℂ)) *
        (ResidueTrace.localTraceCharacter v (-x*y) : ℂ) := by
    have he : (a : v.adicCompletion F)*x^2 - (y+z)*x =
      (a : v.adicCompletion F)*x^2 + (-z*x) + (-x*y) := by ring
    simp only [g, he, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  have hout : A.finiteTraceFourier v
      (A.finiteQuadraticMultiplier v (a : v.adicCompletion F) (A.finiteTraceFourier v f)) y =
      ∫ x in B, ∫ z, g x z ∂μ ∂μ := by
    unfold finiteTraceFourier finiteQuadraticMultiplier
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (fun x hx => ?_)]
    · apply integral_congr_ae
      filter_upwards [] with x
      simp_rw [hphase]
      rw [integral_mul_const, integral_const_mul]
    · have hz : A.finiteTraceFourier v f x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun hxS => hx (hn hxS)
      simp only [finiteTraceFourier] at hz
      simpa only [hz, mul_zero, zero_mul] using (show (ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F)*x^2) : ℂ) *
        (∫ z, f z * (ResidueTrace.localTraceCharacter v (-z*x) : ℂ) ∂μ) *
        (ResidueTrace.localTraceCharacter v (-x*y) : ℂ) = 0 by rw [hz]; simp)
  rw [hout, hswap]
  have heq : (∫ z, ∫ x in B, g x z ∂μ ∂μ) = ∫ z, f z *
      (A.finiteOscillatoryValue v a *
        (ResidueTrace.localTraceCharacter v (-(y+z)^2/(4*(a : v.adicCompletion F))) : ℂ)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : f z = 0
    · simp [g, hz]
    · simp only [g, integral_const_mul]
      rw [hs (y+z) (mem_image_of_mem _ (subset_tsupport f hz))]
  rw [heq]
  simp_rw [mul_left_comm (f _) (A.finiteOscillatoryValue v a)]
  rw [integral_const_mul]

theorem finiteTraceFourier_quadratic_kernel (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (f : v.adicCompletion F → ℂ)
    (hf : IsLocallyConstant f ∧ HasCompactSupport f)
    (y : v.adicCompletion F) :
    A.finiteTraceFourier v
        (A.finiteQuadraticMultiplier v (a : v.adicCompletion F)
          (A.finiteTraceFourier v f)) y =
      A.finiteGamma v a *
        (↑(Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖)⁻¹ : ℂ) *
        (ResidueTrace.localTraceCharacter v
          (-y ^ 2 / (4 * (a : v.adicCompletion F))) : ℂ) *
        A.finiteTraceFourier v
          (A.finiteQuadraticMultiplier v
            (-1 / (4 * (a : v.adicCompletion F))) f)
          (y / (2 * (a : v.adicCompletion F))) := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  letI : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  rw [finiteKernel_compact_fubini A v a f hf y]
  have ha : (a : v.adicCompletion F) ≠ 0 := a.ne_zero
  have he (z : v.adicCompletion F) : -(y+z)^2/(4*(a : v.adicCompletion F)) =
      -y^2/(4*(a : v.adicCompletion F)) +
      (-1/(4*(a : v.adicCompletion F))) * z^2 + (-z)*(y/(2*(a : v.adicCompletion F))) := by
    field_simp; ring
  simp_rw [he, AddChar.map_add_eq_mul, Circle.coe_mul]
  have hi : (∫ z, f z *
      (((ResidueTrace.localTraceCharacter v (-y^2/(4*(a : v.adicCompletion F))) : ℂ) *
        (ResidueTrace.localTraceCharacter v ((-1/(4*(a : v.adicCompletion F)))*z^2) : ℂ)) *
        (ResidueTrace.localTraceCharacter v ((-z)*(y/(2*(a : v.adicCompletion F)))) : ℂ)) ∂A.finiteTraceHaar v) =
      (ResidueTrace.localTraceCharacter v (-y^2/(4*(a : v.adicCompletion F))) : ℂ) *
        A.finiteTraceFourier v (A.finiteQuadraticMultiplier v (-1/(4*(a : v.adicCompletion F))) f)
          (y/(2*(a : v.adicCompletion F))) := by
    unfold finiteTraceFourier finiteQuadraticMultiplier
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  rw [hi]
  simp only [finiteOscillatoryValue, div_eq_mul_inv, Complex.ofReal_inv]
  ring

theorem finiteTraceFourier_quadratic_operator (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (f : v.adicCompletion F → ℂ)
    (hf : IsLocallyConstant f ∧ HasCompactSupport f) :
    A.finiteTraceFourier v
        (A.finiteQuadraticMultiplier v (a : v.adicCompletion F)
          (A.finiteTraceFourier v f)) =
      fun y => A.finiteGamma v a *
        (↑(Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖)⁻¹ : ℂ) *
        A.finiteQuadraticMultiplier v
          (-1 / (4 * (a : v.adicCompletion F)))
          (A.finiteDilation v (1 / (2 * (a : v.adicCompletion F)))
            (A.finiteTraceFourier v
              (A.finiteQuadraticMultiplier v
                (-1 / (4 * (a : v.adicCompletion F))) f))) y := by
  funext y
  simpa only [finiteQuadraticMultiplier, finiteDilation, div_eq_mul_inv,
    neg_mul, mul_neg, one_mul, mul_comm, mul_left_comm, mul_assoc] using
    A.finiteTraceFourier_quadratic_kernel v a f hf y

end DedekindZetaZeroFree.SArithmeticData

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.SquareScalingAndPhaseNorms
section







noncomputable section
namespace DedekindZetaZeroFree.SArithmeticData
open NumberField IsDedekindDomain MeasureTheory Filter
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

local instance (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
local instance (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩

private lemma squareScaling_cutoff_scale (v : HeightOneSpectrum (𝓞 F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (a t : (v.adicCompletion F)ˣ) (n m : ℕ)
    (h : (v.asIdeal.absNorm : ℝ)^m = ‖t.val‖ * (v.asIdeal.absNorm : ℝ)^n) :
    exteriorRawQuadraticCutoff v μ (a * t^2) n = exteriorRawQuadraticCutoff v μ a m := by
  let f : v.adicCompletion F → ℂ := fun x =>
    (ResidueTrace.localTraceCharacter v (a.val * x^2) : ℂ)
  have hs (r : ℕ) : MeasurableSet (exteriorQuadraticCutoff v r) :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have he : ∀ x : v.adicCompletion F,
      (exteriorQuadraticCutoff v m).indicator f (t.val * x) =
      (exteriorQuadraticCutoff v n).indicator
        (fun x => (ResidueTrace.localTraceCharacter v ((a * t^2).val * x^2) : ℂ)) x := by
    intro x
    have ht : 0 < ‖t.val‖ := norm_pos_iff.mpr t.ne_zero
    have hx : t.val * x ∈ exteriorQuadraticCutoff v m ↔ x ∈ exteriorQuadraticCutoff v n := by
      change ‖t.val*x‖ ≤ _ ↔ ‖x‖ ≤ _
      rw [norm_mul, h]
      exact mul_le_mul_iff_right₀ ht
    by_cases H : x ∈ exteriorQuadraticCutoff v n
    · rw [Set.indicator_of_mem (hx.mpr H), Set.indicator_of_mem H]
      dsimp [f]
      congr 1
      congr 1
      ring
    · rw [Set.indicator_of_notMem (mt hx.mp H), Set.indicator_of_notMem H]
  have hi := PoissonS.finite_unit_integral_scale F v μ t⁻¹
    ((exteriorQuadraticCutoff v m).indicator f)
  simp only [inv_inv] at hi
  simp_rw [he] at hi
  rw [integral_indicator (hs n), integral_indicator (hs m)] at hi
  unfold exteriorRawQuadraticCutoff
  rw [hi]
  have hn : ‖(2 : v.adicCompletion F) * (a * t ^ 2).val‖ =
      ‖(2 : v.adicCompletion F) * a.val‖ * ‖t.val‖^2 := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, ← mul_assoc, norm_mul, norm_pow]
  rw [hn, Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [Complex.ofReal_mul]
  have ht : (‖t.val‖ : ℂ) * (‖t⁻¹.val‖ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← norm_mul, Units.mul_inv, norm_one, Complex.ofReal_one]
  change ((Real.sqrt ‖(2 : v.adicCompletion F) * a.val‖ : ℂ) * (‖t.val‖ : ℂ)) *
    ((‖t⁻¹.val‖ : ℂ) * _) = _
  rw [mul_assoc, ← mul_assoc (‖t.val‖ : ℂ), ht, one_mul]
private lemma squareScaling_traceHaar (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) :
    (A.finiteTraceHaar v).IsAddHaarMeasure := by
  let K := v.adicCompletion F
  letI : LocallyCompactSpace K :=
    (PoissonS.finite_components_locallyCompact F {v}).1 ⟨v, Finset.mem_singleton_self v⟩
  let μ : Measure K := Measure.addHaar
  have hp : 0 < μ {x | ‖x‖ ≤ (1 : ℝ)} := by
    apply IsOpen.measure_pos
    · simpa [Metric.closedBall, dist_zero_right] using
        IsUltrametricDist.isOpen_closedBall (0 : K) one_ne_zero
    · exact ⟨0, by simp⟩
  have hf : μ {x | ‖x‖ ≤ (1 : ℝ)} ≠ ⊤ := by
    have hc : IsCompact {x : K | ‖x‖ ≤ (1 : ℝ)} := by
      simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : K) (1 : ℝ)
    exact hc.measure_lt_top.ne
  apply Measure.IsAddHaarMeasure.smul μ
  · exact ENNReal.div_ne_zero.mpr ⟨by simpa using PoissonS.integerVolume_pos F v, hf⟩
  · exact ENNReal.div_ne_top ENNReal.ofReal_ne_top hp.ne'

theorem finiteGamma_mul_sq (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a t : (v.adicCompletion F)ˣ) :
    A.finiteGamma v (a * t ^ 2) = A.finiteGamma v a := by
  haveI := squareScaling_traceHaar A v
  have hq : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  have ht : Valued.v t.val ≠ (0 : WithZero (Multiplicative ℤ)) :=
    (Valued.v.map_eq_zero_iff).not.mpr t.ne_zero
  let k : ℤ := WithZero.log (Valued.v t.val)
  have hk : ‖t.val‖ = (v.asIdeal.absNorm : ℝ)^k := by
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ ht]
    simp [k]
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (A.finiteQuadraticCutoff_eventually_eq_gamma v (a*t^2) (A.finiteQuadratic_stabilizes v _))
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (A.finiteQuadraticCutoff_eventually_eq_gamma v a (A.finiteQuadratic_stabilizes v _))
  let n := N + M + (-k).toNat
  let m := N + M + k.toNat
  have hm : (m : ℤ) = k + (n : ℤ) := by
    dsimp [n, m]
    omega
  have hh : (v.asIdeal.absNorm : ℝ)^m = ‖t.val‖ * (v.asIdeal.absNorm : ℝ)^n := by
    rw [hk, ← zpow_natCast, ← zpow_natCast, hm, zpow_add₀ hq.ne']
  rw [← hN n (by dsimp [n]; omega), ← hM m (by dsimp [m]; omega)]
  exact squareScaling_cutoff_scale v (A.finiteTraceHaar v) a t n m hh

theorem finiteGamma_norm (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) :
    ‖A.finiteGamma v a‖ = 1 := by
  exact A.norm_finiteGamma v a

theorem finiteWeilPhase_mul_sq (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a t : (v.adicCompletion F)ˣ) :
    A.finiteWeilPhase v (a * t ^ 2) = A.finiteWeilPhase v a := by
  rw [finiteWeilPhase, finiteWeilPhase, finiteGamma_mul_sq]

theorem finiteWeilPhase_one (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) : A.finiteWeilPhase v 1 = 1 := by
  have hne : A.finiteGamma v 1 ≠ 0 := by
    intro h0
    have h := A.finiteGamma_norm v 1
    rw [h0, norm_zero] at h
    exact one_ne_zero h.symm
  rw [finiteWeilPhase, div_self hne]

theorem finiteWeilPhase_sq (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) :
    A.finiteWeilPhase v (a ^ 2) = 1 := by
  rw [← one_mul (a ^ 2), finiteWeilPhase_mul_sq, finiteWeilPhase_one]

theorem finiteWeilPhase_norm (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) :
    ‖A.finiteWeilPhase v a‖ = 1 := by
  rw [finiteWeilPhase, norm_div, A.finiteGamma_norm v a, A.finiteGamma_norm v 1, div_one]

theorem complexWeilPhase_mul_sq (A : SArithmeticData F)
    (w : InfinitePlace F) (a t : w.Completionˣ) :
    A.complexWeilPhase w (a * t ^ 2) = A.complexWeilPhase w a := by
  simp [complexWeilPhase, complexGamma]

theorem complexWeilPhase_one (A : SArithmeticData F)
    (w : InfinitePlace F) : A.complexWeilPhase w 1 = 1 := by
  simp [complexWeilPhase, complexGamma]

end DedekindZetaZeroFree.SArithmeticData

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.SquareClassOpennessAndPhaseContinuity
section







namespace DedekindZetaZeroFree

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

variable {F : Type} [Field F] [NumberField F]

def finiteSquareSubgroup (v : HeightOneSpectrum (𝓞 F)) :
    Subgroup (v.adicCompletion F)ˣ := (powMonoidHom 2).range

open Polynomial in
private theorem finite_square_hensel (v : HeightOneSpectrum (𝓞 F))
    (z : (v.adicCompletion F)ˣ)
    (hz : Valued.v ((z : v.adicCompletion F)-1) < Valued.v (2 : v.adicCompletion F)^2) :
    ∃ t : (v.adicCompletion F)ˣ, t^2 = z := by
  let K := v.adicCompletion F
  let ν : Valuation K (WithZero (Multiplicative ℤ)) := Valued.v
  let O := ν.valuationSubring
  let m : Ideal O := IsLocalRing.maximalIdeal O
  letI : HenselianRing O m :=
    (LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation ν).henselianRing
  have h4 : ν (4 : K) = ν (2 : K)^2 := by
    rw [show (4 : K) = 2^2 by norm_num, map_pow]
  have h4n : ν (4 : K) ≠ 0 := (ν.map_eq_zero_iff).not.mpr (by norm_num)
  have hc : ν (((z : K)-1)/4) < 1 := by
    rw [map_div₀, div_lt_one₀ (pos_iff_ne_zero.mpr h4n), h4]
    exact hz
  let c : O := ⟨((z : K)-1)/4, hc.le⟩
  have hcm : c ∈ m := (Valuation.mem_maximalIdeal_iff K ν).mpr hc
  let P : O[X] := X^2 - X - C c
  have hm : P.Monic := by
    rw [show P = X^2 - (X + C c) by dsimp [P]; ring]
    apply monic_X_pow_sub
    compute_degree
    norm_num
  have he : P.eval 1 ∈ m := by
    simpa [P] using m.neg_mem hcm
  have hd : IsUnit ((Ideal.Quotient.mk m) (P.derivative.eval 1)) := by
    have h : P.derivative.eval 1 = 1 := by simp [P]
    rw [h, map_one]
    exact isUnit_one
  obtain ⟨b, hb, _⟩ := HenselianRing.is_henselian P hm 1 he hd
  have hb' : (b : K)^2 - (b : K) - ((z : K)-1)/4 = 0 := by
    have h : b^2 - b - c = 0 := by simpa [Polynomial.IsRoot, P] using hb
    exact congrArg (fun x : O => (x : K)) h
  have ht : (2*(b : K)-1)^2 = (z : K) := by
    linear_combination 4*hb'
  have htn : 2*(b : K)-1 ≠ 0 := by
    intro h
    exact z.ne_zero (by simpa [h] using ht.symm)
  exact ⟨Units.mk0 _ htn, Units.ext (by simpa using ht)⟩

theorem finiteSquareSubgroup_isOpen (v : HeightOneSpectrum (𝓞 F)) :
    IsOpen (finiteSquareSubgroup v : Set (v.adicCompletion F)ˣ) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have h : ∀ᶠ z : (v.adicCompletion F)ˣ in nhds 1,
      Valued.v ((z : v.adicCompletion F)-1) < Valued.v (2 : v.adicCompletion F)^2 := by
    have h0 : Valued.v (2 : v.adicCompletion F)^2 ≠ 0 := by
      exact pow_ne_zero _ ((Valued.v.map_eq_zero_iff).not.mpr (by norm_num : (2 : v.adicCompletion F) ≠ 0))
    have hball : {x : v.adicCompletion F | Valued.v x < Valued.v (2 : v.adicCompletion F)^2} ∈ nhds 0 := by
      apply Valued.mem_nhds_zero.mpr
      refine ⟨Units.mk0 (Valued.v.restrict (2 : v.adicCompletion F) ^ 2) ?_, ?_⟩
      · simpa using h0
      · intro x hx
        simpa only [Units.val_mk0, ← map_pow, Valuation.restrict_lt_iff] using hx
    have ht : Filter.Tendsto (fun z : (v.adicCompletion F)ˣ => (z : v.adicCompletion F)-1)
        (nhds 1) (nhds 0) := by
      have hc : Continuous (fun z : (v.adicCompletion F)ˣ => (z : v.adicCompletion F)-1) :=
        Units.continuous_val.sub continuous_const
      simpa only [ContinuousAt, Units.val_one, sub_self] using hc.continuousAt (x := 1)
    exact ht.eventually hball
  apply Filter.mem_of_superset h
  intro z hz
  exact finite_square_hensel v z hz

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.FiniteAndDyadicSquareClasses
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

theorem weil_finite_squareclass_approximation
    (F : Type) [Field F] [NumberField F]
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (aLocal : (v : {v : HeightOneSpectrum (𝓞 F) // v ∈ T}) →
      (v.val.adicCompletion F)ˣ) :
    ∃ a : Fˣ, ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∈ T},
      IsSquare
        (Units.map (algebraMap F (v.val.adicCompletion F)).toMonoidHom a /
          aLocal v) := by
  obtain ⟨a, ha⟩ :=
    IdeleGroup.exists_principal_quotient_mem_openLocalSubgroups_finset T
      (IdeleGroup.ideleOfFiniteLocalFamily T aLocal)
      (fun v => finiteSquareSubgroup v.val)
      (fun v => finiteSquareSubgroup_isOpen v.val)
  refine ⟨a, fun v => ?_⟩
  have hv := ha v
  rw [IdeleGroup.ideleOfFiniteLocalFamily_finiteComponent] at hv
  have he : ((IdeleGroup.principalIdele F a).2 v.val) =
      Units.map (algebraMap F (v.val.adicCompletion F)).toMonoidHom a := by
    apply Units.ext
    exact IdeleGroup.finiteComponent_principalIdele a v.val
  rw [he] at hv
  obtain ⟨r, hr⟩ := hv
  have hs : IsSquare (aLocal v *
      (Units.map (algebraMap F (v.val.adicCompletion F)).toMonoidHom a)⁻¹) :=
    (isSquare_iff_exists_sq _).mpr ⟨r, hr.symm⟩
  simpa [div_eq_mul_inv, mul_comm] using hs.inv

theorem weil_dyadic_squareclass_approximation
    (F : Type) [Field F] [NumberField F]
    (v₀ : HeightOneSpectrum (𝓞 F)) (hv₀ : (2 : 𝓞 F) ∈ v₀.asIdeal)
    (a₀ : (v₀.adicCompletion F)ˣ) :
    ∃ a : Fˣ,
      IsSquare
        (Units.map (algebraMap F (v₀.adicCompletion F)).toMonoidHom a / a₀) ∧
      ∀ (v : HeightOneSpectrum (𝓞 F)), (2 : 𝓞 F) ∈ v.asIdeal → v ≠ v₀ →
        IsSquare (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) := by
  classical
  have hfinite : {v : HeightOneSpectrum (𝓞 F) | (2 : 𝓞 F) ∈ v.asIdeal}.Finite :=
    (Ring.HasFiniteQuotients.finite_setOfPred_mem (2 : 𝓞 F) (by norm_num)).preimage
      (fun _ _ _ _ h => HeightOneSpectrum.ext h)
  let T := hfinite.toFinset
  have hT (v : HeightOneSpectrum (𝓞 F)) : v ∈ T ↔ (2 : 𝓞 F) ∈ v.asIdeal :=
    hfinite.mem_toFinset
  let aLocal : (v : {v : HeightOneSpectrum (𝓞 F) // v ∈ T}) →
      (v.val.adicCompletion F)ˣ :=
    fun v => if h : v.val = v₀ then h.symm ▸ a₀ else 1
  obtain ⟨a, ha⟩ := weil_finite_squareclass_approximation F T aLocal
  refine ⟨a, ?_, ?_⟩
  · have h := ha ⟨v₀, (hT v₀).mpr hv₀⟩
    simpa [aLocal] using h
  · intro v hv hne
    have h := ha ⟨v, (hT v).mpr hv⟩
    simpa [aLocal, hne] using h

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.ThetaAndQuadraticOperators
section








noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.QuadraticRawProduct

variable (F : Type) [Field F] [NumberField F]

def theta (T : Finset (HeightOneSpectrum (𝓞 F)))
    (f : PoissonS.Space F T → ℂ) : ℂ :=
  ∑' x : sIntegerRing F T, f (PoissonS.diagonalHom F T (x : F))

def chirp (T : Finset (HeightOneSpectrum (𝓞 F))) (b : F)
    (f : PoissonS.Space F T → ℂ) : PoissonS.Space F T → ℂ :=
  fun x => (sLocalTraceCharacter F T
    (sLocalDiagonal F T b * ((PoissonS.localProductToSpace F T).symm x) ^ 2) : ℂ) * f x

def dilation (T : Finset (HeightOneSpectrum (𝓞 F))) (c : F)
    (f : PoissonS.Space F T → ℂ) : PoissonS.Space F T → ℂ :=
  fun x => f (PoissonS.localProductToSpace F T
    (sLocalDiagonal F T c * (PoissonS.localProductToSpace F T).symm x))

local instance completionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance completionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

abbrev fourier (T : Finset (HeightOneSpectrum (𝓞 F))) :=
  PoissonS.fourierIntegral F T (fun v : T => localFiniteCharacter F v.val)
    (fun v : T => localNormalizedHaar F v.val)

def testSpace (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Submodule ℂ (PoissonS.Space F T → ℂ) :=
  Submodule.span ℂ {f | ∃ (fArch : SchwartzMap (PoissonArch.Space F) ℂ)
    (φ : (v : T) → v.val.adicCompletion F → ℂ),
    (∀ v, IsLocallyConstant (φ v)) ∧ (∀ v, HasCompactSupport (φ v)) ∧
    f = PoissonS.tensorFunction F T fArch φ}

theorem theta_const_mul (T : Finset (HeightOneSpectrum (𝓞 F)))
    (c : ℂ) (f : PoissonS.Space F T → ℂ) :
    theta F T (fun x => c * f x) = c * theta F T f := by
  exact tsum_mul_left

end DedekindZetaZeroFree.QuadraticRawProduct

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.SchwartzBruhatStability
section








noncomputable section
open scoped NumberField Classical SchwartzMap
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.QuadraticRawProduct

variable (F : Type) [Field F] [NumberField F]

private theorem phase_eq_traceCharacter
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (x y : PoissonS.Space F S) :
    PoissonS.tracePhase F S (fun v => localFiniteCharacter F v.val) x y =
      (sLocalTraceCharacter F S
        ((PoissonS.localProductToSpace F S).symm x *
          (PoissonS.localProductToSpace F S).symm y) : ℂ) := by
  have harch (u v : InfiniteAdeleRing F) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F (PoissonArch.infiniteAdeleToSpace F u)
          (PoissonArch.infiniteAdeleToSpace F v) : ℂ)) =
        ∏ w : InfinitePlace F, (archTraceCharacter w (u w * v w) : ℂ) := by
    have htrace : PoissonArch.tracePairing F (PoissonArch.infiniteAdeleToSpace F u)
        (PoissonArch.infiniteAdeleToSpace F v) =
        ∑ w : InfinitePlace F, archTrace w (u w * v w) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace F => w.IsReal)]
      unfold PoissonArch.tracePairing
      rw [PoissonArch.infiniteAdeleToSpace_coordinates,
        PoissonArch.infiniteAdeleToSpace_coordinates]
      dsimp only
      congr 1
      · apply Finset.sum_congr rfl
        intro w hw
        rw [archTrace_of_isReal w.val w.property, map_mul]
        rfl
      · rw [Finset.mul_sum]
        apply Fintype.sum_equiv
          (Equiv.subtypeEquivRight fun w : InfinitePlace F =>
            InfinitePlace.not_isReal_iff_isComplex).symm
        intro w
        change 2 * _ = archTrace w.val (u w.val * v w.val)
        rw [archTrace_of_isComplex w.val w.property, map_mul]
        rfl
    rw [htrace, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro w hw
    change _ = (Circle.exp (2 * Real.pi * archTrace w (u w * v w)) : ℂ)
    rw [Circle.coe_exp]
    push_cast
    ring_nf
  let u := (PoissonS.localProductToSpace F S).symm x
  let v := (PoissonS.localProductToSpace F S).symm y
  have hx : PoissonArch.infiniteAdeleToSpace F u.1 = x.1 :=
    congrArg Prod.fst ((PoissonS.localProductToSpace F S).apply_symm_apply x)
  have hy : PoissonArch.infiniteAdeleToSpace F v.1 = y.1 :=
    congrArg Prod.fst ((PoissonS.localProductToSpace F S).apply_symm_apply y)
  have hx2 : u.2 = x.2 := rfl
  have hy2 : v.2 = y.2 := rfl
  rw [sLocalTraceCharacter_apply]
  simp only [Circle.coe_mul, map_prod, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  unfold PoissonS.tracePhase
  rw [← hx, ← hy, harch]
  change _ = Circle.coeHom (∏ w : InfinitePlace F, archTraceCharacter w (u.1 w * v.1 w)) *
    Circle.coeHom (∏ w : S, localFiniteCharacter F w.val (u.2 w * v.2 w))
  rw [map_prod, map_prod]
  rfl

variable {F : Type} [Field F] [NumberField F]

local instance stabilityCompletionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance stabilityCompletionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

private theorem kernel_integrable (T : Finset (HeightOneSpectrum (𝓞 F)))
    (f : PoissonS.Space F T → ℂ)
    (hf : Integrable f (PoissonS.productMeasure F T (fun v => localNormalizedHaar F v.val)))
    (y : PoissonS.Space F T) :
    Integrable (fun x => f x *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
      ∏ v : T, (localFiniteCharacter F v.val (-x.2 v * y.2 v) : ℂ))
      (PoissonS.productMeasure F T (fun v => localNormalizedHaar F v.val)) := by
  have hc : Continuous (fun x : PoissonS.Space F T =>
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
      ∏ v : T, (localFiniteCharacter F v.val (-x.2 v * y.2 v) : ℂ)) := by
    apply Continuous.mul
    · unfold PoissonArch.tracePairing
      fun_prop
    · apply continuous_finsetProd
      intro v hv
      exact continuous_subtype_val.comp ((continuous_localFiniteCharacter F v.val).comp
        ((continuous_apply v).comp continuous_snd |>.neg.mul continuous_const))
  have hn (x : PoissonS.Space F T) :
      ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
        ∏ v : T, (localFiniteCharacter F v.val (-x.2 v * y.2 v) : ℂ)‖ = 1 := by
    rw [norm_mul]
    rw [show (-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ) =
        ((-2 * Real.pi * PoissonArch.tracePairing F x.1 y.1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
    exact Finset.prod_eq_one fun v _ => Circle.norm_coe _
  simpa only [mul_assoc] using hf.mul_bdd hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => (hn x).le))

private theorem fourier_stable (T : Finset (HeightOneSpectrum (𝓞 F)))
    (f : PoissonS.Space F T → ℂ) (hf : f ∈ testSpace F T) :
    Integrable f (PoissonS.productMeasure F T (fun v => localNormalizedHaar F v.val)) ∧
      fourier F T f ∈ testSpace F T := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨fArch, φ, hl, hs, rfl⟩ := hf
    refine ⟨PoissonS.tensorFunction_integrable F T _ fArch φ hl hs, ?_⟩
    obtain ⟨g, ψ, hψl, hψs, hψ⟩ := PoissonS.fourierIntegral_tensor_bruhatSchwartz
      F T (fun v => localFiniteCharacter F v.val) (fun v => localNormalizedHaar F v.val)
      (fun v => continuous_localFiniteCharacter F v.val)
      (fun v => by simpa using localFiniteCharacter_right_nondegenerate F v.val 1 one_ne_zero)
      fArch φ hl hs
    have heq : fourier F T (PoissonS.tensorFunction F T fArch φ) =
        PoissonS.tensorFunction F T g ψ := funext hψ
    rw [heq]
    exact Submodule.subset_span ⟨g, ψ, hψl, hψs, rfl⟩
  | zero =>
    refine ⟨integrable_zero _ _ _, ?_⟩
    have heq : fourier F T 0 = 0 := by
      funext x
      simp [fourier, PoissonS.fourierIntegral]
    rw [heq]
    exact (testSpace F T).zero_mem
  | add f g hf hg ihf ihg =>
    refine ⟨ihf.1.add ihg.1, ?_⟩
    have heq : fourier F T (f + g) = fourier F T f + fourier F T g := by
      funext y
      simp only [fourier, PoissonS.fourierIntegral, Pi.add_apply, add_mul]
      exact integral_add (kernel_integrable T f ihf.1 y) (kernel_integrable T g ihg.1 y)
    rw [heq]
    exact (testSpace F T).add_mem ihf.2 ihg.2
  | smul a f hf ih =>
    refine ⟨ih.1.smul a, ?_⟩
    have heq : fourier F T (a • f) = a • fourier F T f := by
      funext y
      simp only [fourier, PoissonS.fourierIntegral, Pi.smul_apply, smul_eq_mul, mul_assoc,
        integral_const_mul]
    rw [heq]
    exact (testSpace F T).smul_mem a ih.2

private theorem fieldMul_coordinates (T : Finset (HeightOneSpectrum (𝓞 F)))
    (b : F) (x : PoissonS.Space F T) :
    (PoissonS.localProductToSpace F T
      (sLocalDiagonal F T b * (PoissonS.localProductToSpace F T).symm x)).1 =
      PoissonArch.fieldMul F b x.1 := by
  apply (NumberField.mixedEmbedding.euclidean.toMixed F).injective
  rw [PoissonArch.fieldMul, ContinuousLinearEquiv.apply_symm_apply]
  change NumberField.mixedEmbedding.euclidean.toMixed F
    (PoissonArch.infiniteAdeleToSpace F (algebraMap F (InfiniteAdeleRing F) b *
      (PoissonArch.infiniteAdeleToSpace F).symm x.1)) = _
  rw [PoissonArch.infiniteAdeleToSpace_coordinates, map_mul,
    ← NumberField.InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  have hx := PoissonArch.infiniteAdeleToSpace_coordinates F
    ((PoissonArch.infiniteAdeleToSpace F).symm x.1)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hx
  rw [← hx]

private theorem chirp_tensor (T : Finset (HeightOneSpectrum (𝓞 F))) (b : F)
    (fArch : SchwartzMap (PoissonArch.Space F) ℂ)
    (φ : (v : T) → v.val.adicCompletion F → ℂ)
    (hl : ∀ v, IsLocallyConstant (φ v)) (hs : ∀ v, HasCompactSupport (φ v)) :
    chirp F T b (PoissonS.tensorFunction F T fArch φ) ∈ testSpace F T := by
  let p : PoissonArch.Space F → ℂ := fun x => Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I *
      (PoissonArch.tracePairing F x (PoissonArch.fieldMul F b x) : ℂ))
  have hp : p.HasTemperateGrowth := by
    have hq : (fun x : PoissonArch.Space F =>
        PoissonArch.tracePairing F x (PoissonArch.fieldMul F b x)).HasTemperateGrowth := by
      simp only [PoissonArch.tracePairing_eq_inner]
      apply (innerSL ℝ).bilinear_hasTemperateGrowth Function.HasTemperateGrowth.id
      apply (PoissonArch.traceAdapter F).hasTemperateGrowth.comp
      unfold PoissonArch.fieldMul
      fun_prop
    have hp' := Complex.hasTemperateGrowth_exp_mul_I.comp
      ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul hq)
    convert hp' using 1
    funext x
    simp only [p, Function.comp_apply, Pi.mul_apply, Complex.ofReal_mul]
    congr 1
    push_cast
    ring
  let g := SchwartzMap.smulLeftCLM ℂ p fArch
  let ψ : (v : T) → v.val.adicCompletion F → ℂ := fun v x =>
    (localFiniteCharacter F v.val (algebraMap F (v.val.adicCompletion F) b * x ^ 2) : ℂ) * φ v x
  have hψl : ∀ v, IsLocallyConstant (ψ v) := by
    intro v
    exact (((isLocallyConstant_localFiniteCharacter F v.val).comp_continuous
      (continuous_const.mul (continuous_id.pow 2))).comp
      (fun z : Circle => (z : ℂ))).mul (hl v)
  have hψs : ∀ v, HasCompactSupport (ψ v) := fun v => (hs v).mul_left
  have hfun : chirp F T b (PoissonS.tensorFunction F T fArch φ) =
      PoissonS.tensorFunction F T g ψ := by
    funext x
    have hphase := phase_eq_traceCharacter F T x
      (PoissonS.localProductToSpace F T
        (sLocalDiagonal F T b * (PoissonS.localProductToSpace F T).symm x))
    rw [AddEquiv.symm_apply_apply] at hphase
    have heq : (PoissonS.localProductToSpace F T).symm x *
        (sLocalDiagonal F T b * (PoissonS.localProductToSpace F T).symm x) =
        sLocalDiagonal F T b * ((PoissonS.localProductToSpace F T).symm x) ^ 2 := by ring
    rw [heq] at hphase
    unfold chirp
    rw [← hphase]
    simp only [PoissonS.tracePhase,
      fieldMul_coordinates, PoissonS.tensorFunction, g,
      SchwartzMap.smulLeftCLM_apply_apply hp, smul_eq_mul, ψ, Finset.prod_mul_distrib]
    change _ = _
    have hfin (v : T) : x.2 v *
        (PoissonS.localProductToSpace F T
          (sLocalDiagonal F T b * (PoissonS.localProductToSpace F T).symm x)).2 v =
        algebraMap F (v.val.adicCompletion F) b * (x.2 v) ^ 2 := by
      change x.2 v * (algebraMap F (v.val.adicCompletion F) b * x.2 v) = _
      ring
    simp_rw [hfin]
    dsimp [p]
    ring
  rw [hfun]
  exact Submodule.subset_span ⟨g, ψ, hψl, hψs, rfl⟩

theorem fourier_smul (T : Finset (HeightOneSpectrum (𝓞 F))) (c : ℂ)
    (f : PoissonS.Space F T → ℂ) :
    fourier F T (c • f) = c • fourier F T f := by
  funext y
  simp only [fourier, PoissonS.fourierIntegral, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← integral_const_mul]

theorem testSpace_integrable (T : Finset (HeightOneSpectrum (𝓞 F)))
    (f : PoissonS.Space F T → ℂ) (hf : f ∈ testSpace F T) :
    Integrable f (PoissonS.productMeasure F T
      (fun v => localNormalizedHaar F v.val)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨fArch, φ, hl, hs, rfl⟩ := hf
    exact PoissonS.tensorFunction_integrable F T _ fArch φ hl hs
  | zero => exact integrable_zero (PoissonS.Space F T) ℂ (PoissonS.productMeasure F T (fun v => localNormalizedHaar F v.val))
  | add f g hf hg ihf ihg => exact ihf.add ihg
  | smul c f hf ih => exact ih.smul c

theorem testSpace_stability (A : SArithmeticData F)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (b : F)
    (f : PoissonS.Space F T → ℂ) (hf : f ∈ testSpace F T) :
    fourier F T f ∈ testSpace F T ∧ chirp F T b f ∈ testSpace F T := by
  constructor
  · exact (fourier_stable T f hf).2
  · induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨fArch, φ, hl, hs, rfl⟩ := hf
      exact chirp_tensor T b fArch φ hl hs
    | zero =>
      have heq : chirp F T b 0 = 0 := by
        funext x
        simp [chirp]
      rw [heq]
      exact (testSpace F T).zero_mem
    | add f g hf hg ihf ihg =>
      have heq : chirp F T b (f + g) = chirp F T b f + chirp F T b g := by
        funext x
        simp [chirp, mul_add]
      rw [heq]
      exact (testSpace F T).add_mem ihf ihg
    | smul a f hf ih =>
      have heq : chirp F T b (a • f) = a • chirp F T b f := by
        funext x
        simp [chirp, smul_eq_mul, mul_left_comm]
      rw [heq]
      exact (testSpace F T).smul_mem a ih

end DedekindZetaZeroFree.QuadraticRawProduct

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.ArchimedeanProductQuadraticOperators
section







section

noncomputable section
open scoped Classical ENNReal NNReal

namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps

private theorem productFourier_tensor {ι : Type*} [Fintype ι]
    (g : ι → ℂ → ℂ) (y : ι → ℂ) :
    productFourier (fun z => ∏ i, g i (z i)) y = ∏ i, ComplexWeil.F 2 (g i) (y i) := by
  letI : MeasureTheory.SigmaFinite (ComplexWeil.mu 2) := by
    unfold ComplexWeil.mu
    rw [show ENNReal.ofReal ‖(2 : ℂ)‖ = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num]
    change MeasureTheory.SigmaFinite ((2 : ℝ≥0) • (MeasureTheory.volume : MeasureTheory.Measure ℂ))
    infer_instance
  unfold productFourier ComplexWeil.F
  simp_rw [← Finset.prod_mul_distrib]
  exact MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : ι => ℂ)
    (fun i x => g i x * ComplexWeil.psi 2 (-x * y i))

private theorem productChirp_tensor {ι : Type*} [Fintype ι]
    (b : ι → ℂ) (g : ι → ℂ → ℂ) :
    productChirp b (fun z => ∏ i, g i (z i)) =
      (fun z => ∏ i, ComplexWeil.M 2 (b i) (g i) (z i)) := by
  funext z
  simp only [productChirp, ComplexWeil.M, Finset.prod_mul_distrib]

theorem product_quadratic_on_tensor {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (ha : ∀ i, a i ≠ 0) (f : SchwartzMap (ι → ℂ) ℂ)
    (g : ι → SchwartzMap ℂ ℂ) (hf : ∀ z, f z = ∏ i, g i (z i)) (y : ι → ℂ) :
    productFourier (productChirp a (productFourier (⇑f))) y =
      (∏ i, ((1 / (2 * ‖a i‖) : ℝ) : ℂ)) *
        productChirp (fun i => -1 / (4 * a i))
          (productDilation (fun i => 1 / (2 * a i))
            (productFourier (productChirp (fun i => -1 / (4 * a i)) (⇑f)))) y := by
  have hfg : (⇑f : (ι → ℂ) → ℂ) = fun z => ∏ i, g i (z i) := funext hf
  rw [hfg]
  have hF : productFourier (fun z => ∏ i, g i (z i)) =
      fun z => ∏ i, ComplexWeil.F 2 (⇑(g i)) (z i) :=
    funext (productFourier_tensor (fun i => ⇑(g i)))
  rw [hF, productChirp_tensor, productFourier_tensor, productChirp_tensor]
  unfold productChirp productDilation
  rw [productFourier_tensor]
  simp_rw [ComplexWeil.F_M_F_quadratic_kernel 2 _ (by norm_num) (ha _) (g _)]
  simp only [Finset.prod_mul_distrib]
  rw [mul_assoc]
  congr 1
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    congr 1
    ring
  · apply Finset.prod_congr rfl
    intro i hi
    congr 1
    ring

end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical NNReal RealInnerProductSpace
namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps
variable {ι : Type*} [Fintype ι]
 def coords : PiLp 2 (fun _ : ι => ℂ) ≃L[ℝ] (ι → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℝ _
 def freq : (ι → ℂ) ≃L[ℝ] PiLp 2 (fun _ : ι => ℂ) :=
  (ContinuousLinearEquiv.piCongrRight (fun _ : ι =>
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
      (Units.mk0 (2 : ℂ) (by norm_num))).trans Complex.conjCLE)).trans coords.symm
private lemma freq_apply (y : ι → ℂ) (i : ι) :
    freq y i = (starRingEnd ℂ) (2 * y i) := rfl
 instance mu_haar : (ComplexWeil.mu 2).IsAddHaarMeasure := by
  rw [ComplexWeil.mu_two]
  exact Measure.IsAddHaarMeasure.smul _ (by norm_num) (by norm_num)
 def prodMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi (fun _ : ι => ComplexWeil.mu 2)
 instance prod_haar : (prodMeasure ι).IsAddHaarMeasure := by
  dsimp [prodMeasure]
  infer_instance
 def scalar (ι : Type*) [Fintype ι] : ℝ≥0 :=
  ((prodMeasure ι).map (coords (ι := ι)).symm).addHaarScalarFactor volume
private lemma measure_eq :
    (prodMeasure ι).map (coords (ι := ι)).symm = scalar ι • volume := by
  letI := (coords (ι := ι)).symm.isAddHaarMeasure_map (prodMeasure ι)
  exact Measure.isAddLeftInvariant_eq_smul _ _
private lemma kernel_eq (z : PiLp 2 (fun _ : ι => ℂ)) (y : ι → ℂ) :
    (∏ i, ComplexWeil.psi 2 (-z i * y i)) =
      (Real.fourierChar (- inner ℝ z (freq y)) : ℂ) := by
  simp only [ComplexWeil.psi, Real.fourierChar_apply]
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [freq_apply, Complex.inner]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im]
  push_cast
  ring
private lemma prodFourier_eq (f : (ι → ℂ) → ℂ) (y : ι → ℂ) :
    productFourier f y = (scalar ι : ℂ) *
      FourierTransform.fourier (fun z => f (coords z)) (freq y) := by
  have hi := integral_map_equiv (μ := prodMeasure ι)
    (coords (ι := ι)).symm.toHomeomorph.toMeasurableEquiv
    (fun z : PiLp 2 (fun _ : ι => ℂ) =>
      f (coords z) * ∏ i, ComplexWeil.psi 2 (-z i * y i))
  change (∫ z : PiLp 2 (fun _ : ι => ℂ),
    f (coords z) * ∏ i, ComplexWeil.psi 2 (-z i * y i)
      ∂(prodMeasure ι).map (coords (ι := ι)).symm) = productFourier f y at hi
  rw [measure_eq, integral_smul_nnreal_measure] at hi
  simp only [Complex.real_smul] at hi
  rw [← hi, Real.fourier_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  rw [kernel_eq, Circle.smul_def]
  ring
set_option backward.isDefEq.respectTransparency false in
private lemma chirp_growth (b : ι → ℂ) :
    (fun z : ι → ℂ => ∏ i, ComplexWeil.psi 2 (b i * z i ^ 2)).HasTemperateGrowth := by
  have hp (i : ι) : (fun z : ι → ℂ => ComplexWeil.psi 2 (b i * z i ^ 2)).HasTemperateGrowth := by
    have he : (fun z : ι → ℂ => z i).HasTemperateGrowth :=
      (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).hasTemperateGrowth
    have hm : (fun z : ι → ℂ => 2 * (b i * z i ^ 2)).HasTemperateGrowth := by
      convert! ((Function.HasTemperateGrowth.const (2 : ℂ)).mul
        ((Function.HasTemperateGrowth.const (b i)).mul (he.pow 2))) using 1
    have hq : (fun z : ι → ℂ => (2 * (b i * z i ^ 2)).re).HasTemperateGrowth := by
      exact Complex.reCLM.hasTemperateGrowth.comp hm
    have h := Complex.hasTemperateGrowth_exp_mul_I.comp
      ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul hq)
    simpa [ComplexWeil.psi, Function.comp_def] using h
  have hprod (s : Finset ι) :
      (fun z : ι → ℂ => ∏ i ∈ s, ComplexWeil.psi 2 (b i * z i ^ 2)).HasTemperateGrowth := by
    induction s using Finset.induction_on with
    | empty => simpa using (Function.HasTemperateGrowth.const (1 : ℂ))
    | @insert i s hi hs =>
      simp only [Finset.prod_insert hi]
      convert! (hp i).mul hs using 1
  exact hprod Finset.univ
 def chirpCLM (b : ι → ℂ) :
    SchwartzMap (ι → ℂ) ℂ →L[ℂ] SchwartzMap (ι → ℂ) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun z => ∏ i, ComplexWeil.psi 2 (b i * z i ^ 2))
private lemma chirpCLM_apply (b : ι → ℂ) (f : SchwartzMap (ι → ℂ) ℂ) :
    ⇑(chirpCLM b f) = productChirp b (⇑f) := by
  funext z
  rw [chirpCLM, SchwartzMap.smulLeftCLM_apply_apply (chirp_growth b)]
  rfl
 def fourierCLM :
    SchwartzMap (ι → ℂ) ℂ →L[ℂ] SchwartzMap (ι → ℂ) ℂ :=
  (scalar ι : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq ∘L
      SchwartzMap.fourierTransformCLM ℂ ∘L
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coords)
private lemma fourierCLM_apply (f : SchwartzMap (ι → ℂ) ℂ) :
    ⇑(fourierCLM f) = productFourier (⇑f) := by
  funext y
  rw [prodFourier_eq]
  simp [fourierCLM, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.fourier_coe, Function.comp_def, smul_eq_mul]
 def evalCLM (y : ι → ℂ) : SchwartzMap (ι → ℂ) ℂ →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ y).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (ι → ℂ) ℂ)
private lemma evalCLM_apply (y : ι → ℂ) (f : SchwartzMap (ι → ℂ) ℂ) : evalCLM y f = f y := rfl

theorem product_quadratic_continuous_linear {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (ha : ∀ i, a i ≠ 0) (y : ι → ℂ) :
    ∃ L R : SchwartzMap (ι → ℂ) ℂ →L[ℂ] ℂ,
      (∀ f, L f = productFourier (productChirp a (productFourier (⇑f))) y) ∧
      (∀ f, R f = (∏ i, ((1 / (2 * ‖a i‖) : ℝ) : ℂ)) *
        productChirp (fun i => -1 / (4 * a i))
          (productDilation (fun i => 1 / (2 * a i))
            (productFourier (productChirp (fun i => -1 / (4 * a i)) (⇑f)))) y) := by
  let b : ι → ℂ := fun i => -1 / (4 * a i)
  let c : ℂ := (∏ i, ((1 / (2 * ‖a i‖) : ℝ) : ℂ)) *
    ∏ i, ComplexWeil.psi 2 (b i * y i ^ 2)
  refine ⟨evalCLM y ∘L fourierCLM ∘L chirpCLM a ∘L fourierCLM,
    c • (evalCLM (fun i => 1 / (2 * a i) * y i) ∘L fourierCLM ∘L chirpCLM b), ?_, ?_⟩
  · intro f
    simp only [ContinuousLinearMap.comp_apply, evalCLM_apply]
    rw [fourierCLM_apply, chirpCLM_apply, fourierCLM_apply]
  · intro f
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      evalCLM_apply, smul_eq_mul]
    rw [fourierCLM_apply, chirpCLM_apply]
    simp only [c, b, productChirp, productDilation]
    ring
end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps

end

end

section

noncomputable section
open NumberField
open scoped NumberField Classical

namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps

def complexCoordinates (F : Type) [Field F] [NumberField F] (x : PoissonArch.Space F) :
    {w : InfinitePlace F // w.IsComplex} → ℂ :=
  (mixedEmbedding.euclidean.toMixed F x).2

def complexLift (F : Type) [Field F] [NumberField F]
    (z : {w : InfinitePlace F // w.IsComplex} → ℂ) : PoissonArch.Space F :=
  (mixedEmbedding.euclidean.toMixed F).symm (0, z)

theorem complex_coordinate_transport {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) :
    (∀ x, complexLift F (complexCoordinates F x) = x) ∧
    (∀ (f : PoissonArch.Space F → ℂ) y,
      PoissonArch.traceFourier F f y =
        productFourier (fun z => f (complexLift F z)) (complexCoordinates F y)) ∧
    (∀ f : SchwartzMap (PoissonArch.Space F) ℂ,
      ∃ g : SchwartzMap ({w : InfinitePlace F // w.IsComplex} → ℂ) ℂ,
        ∀ z, g z = f (complexLift F z)) := by
  letI : IsEmpty {w : InfinitePlace F // w.IsReal} :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place w.val)) w.property⟩
  have hl : ∀ x, complexLift F (complexCoordinates F x) = x := by
    intro x
    apply (mixedEmbedding.euclidean.toMixed F).injective
    simp only [complexLift, complexCoordinates, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (Subsingleton.elim _ _) rfl
  refine ⟨hl, ?_, ?_⟩
  · intro f y
    have hi (h : PoissonArch.Space F → ℂ) :
        (∫ x, h x ∂PoissonArch.traceMeasure F) =
          (PoissonArch.haarScalar F : ℂ) * ∫ z, h (complexLift F z) := by
      rw [PoissonArch.traceMeasure, MeasureTheory.integral_smul_measure,
        ENNReal.toReal_ofReal (PoissonArch.haarScalar_pos F).le]
      change (PoissonArch.haarScalar F : ℂ) * _ = _
      congr 1
      have hm := (mixedEmbedding.euclidean.volumePreserving_toMixed F).integral_comp
        (mixedEmbedding.euclidean.toMixed F).toHomeomorph.measurableEmbedding
        (fun x : mixedEmbedding.mixedSpace F =>
          h ((mixedEmbedding.euclidean.toMixed F).symm x))
      simp only [ContinuousLinearEquiv.symm_apply_apply] at hm
      rw [hm, MeasureTheory.Measure.volume_eq_prod]
      have hp := MeasureTheory.integral_prod_mul
        (μ := (MeasureTheory.volume : MeasureTheory.Measure
          ({w : InfinitePlace F // w.IsReal} → ℝ)))
        (ν := (MeasureTheory.volume : MeasureTheory.Measure
          ({w : InfinitePlace F // w.IsComplex} → ℂ)))
        (fun _ => (1 : ℂ)) (fun z => h (complexLift F z))
      simp only [one_mul] at hp
      have he : (fun x : mixedEmbedding.mixedSpace F =>
          h ((mixedEmbedding.euclidean.toMixed F).symm x)) =
          (fun x => h (complexLift F x.2)) := by
        funext x
        apply congrArg h
        apply congrArg (mixedEmbedding.euclidean.toMixed F).symm
        exact Prod.ext (Subsingleton.elim _ _) rfl
      rw [he, hp]
      simp only [MeasureTheory.integral_const, MeasureTheory.Measure.real,
        MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ,
        Finset.prod_of_isEmpty, ENNReal.toReal_one, one_smul, one_mul]
    letI : MeasureTheory.SigmaFinite (ComplexWeil.mu 2) := by
      rw [ComplexWeil.mu_two]
      change MeasureTheory.SigmaFinite ((2 : NNReal) • (MeasureTheory.volume : MeasureTheory.Measure ℂ))
      infer_instance
    have hm : MeasureTheory.Measure.pi
        (fun _ : {w : InfinitePlace F // w.IsComplex} => ComplexWeil.mu 2) =
        ENNReal.ofReal (PoissonArch.haarScalar F) • MeasureTheory.volume := by
      apply MeasureTheory.Measure.pi_eq
      intro s hs
      rw [MeasureTheory.Measure.smul_apply, MeasureTheory.volume_pi,
        MeasureTheory.Measure.pi_pi]
      simp only [ComplexWeil.mu, MeasureTheory.Measure.smul_apply,
        Finset.prod_mul_distrib, Finset.prod_const, PoissonArch.haarScalar]
      norm_num [ENNReal.ofReal_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      rfl
    rw [PoissonArch.traceFourier, hi, productFourier, hm,
      MeasureTheory.integral_smul_measure,
      ENNReal.toReal_ofReal (PoissonArch.haarScalar_pos F).le]
    change (PoissonArch.haarScalar F : ℂ) * _ =
      (PoissonArch.haarScalar F : ℂ) * _
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with z
    congr 1
    unfold complexLift complexCoordinates PoissonArch.tracePairing
    simp only [ContinuousLinearEquiv.apply_symm_apply, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add]
    unfold ComplexWeil.psi
    simp only [map_neg, Complex.mul_re, Complex.ofReal_ofNat]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    norm_num [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]
    push_cast
    ring
  · intro f
    let e : ({w : InfinitePlace F // w.IsComplex} → ℂ) ≃L[ℝ] PoissonArch.Space F :=
      (ContinuousLinearEquiv.uniqueProd ℝ
        ({w : InfinitePlace F // w.IsComplex} → ℂ)
        ({w : InfinitePlace F // w.IsReal} → ℝ)).symm.trans
        (mixedEmbedding.euclidean.toMixed F).symm
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f, ?_⟩
    intro z
    change f (e z) = f (complexLift F z)
    apply congrArg f
    apply congrArg (mixedEmbedding.euclidean.toMixed F).symm
    exact Prod.ext (Subsingleton.elim _ _) rfl

end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps

end

end

section

noncomputable section
open NumberField
open scoped NumberField Classical

namespace DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps

theorem complex_coefficient {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (a : Fˣ) :
    ((Real.sqrt (∏ w : InfinitePlace F, w (2 * (a : F)) ^ w.mult))⁻¹ : ℂ) =
      ∏ w : {w : InfinitePlace F // w.IsComplex},
        ((1 / (2 * ‖(mixedEmbedding F (a : F)).2 w‖) : ℝ) : ℂ) := by
  letI : IsEmpty {w : InfinitePlace F // w.IsReal} :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place w.1)) w.2⟩
  have hp : (∏ w : InfinitePlace F, w (2 * (a : F)) ^ w.mult) =
      ∏ w : {w : InfinitePlace F // w.IsComplex},
        (2 * ‖(mixedEmbedding F (a : F)).2 w‖) ^ 2 := by
    rw [InfinitePlace.prod_eq_prod_mul_prod]
    simp only [Fintype.prod_empty, one_mul]
    apply Finset.prod_congr rfl
    intro w _
    rw [w.2.mult_eq_two, mixedEmbedding.mixedEmbedding_apply_isComplex,
      ← InfinitePlace.norm_embedding_eq]
    simp only [map_mul, map_ofNat, norm_mul]
    norm_num
  have habs (w : {w : InfinitePlace F // w.IsComplex}) :
      |2 * ‖(mixedEmbedding F (a : F)).2 w‖| =
        2 * ‖(mixedEmbedding F (a : F)).2 w‖ := abs_of_nonneg (by positivity)
  rw [hp, Real.sqrt_prod _ (fun w _ => sq_nonneg _)]
  simp_rw [Real.sqrt_sq_eq_abs, habs, one_div]
  push_cast
  rw [Finset.prod_inv_distrib]

end DedekindZetaZeroFree.QuadraticRawProduct.ArchimedeanSteps

end

end

section

noncomputable section
open scoped NumberField Classical FourierTransform
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.QuadraticRawProduct.TensorKernelSteps

variable (F : Type) [Field F] [NumberField F]

def archChirp (b : F) (f : PoissonArch.Space F → ℂ) : PoissonArch.Space F → ℂ :=
  fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (PoissonArch.tracePairing F (PoissonArch.fieldMul F b x) x : ℂ)) * f x

def archDilation (c : F) (f : PoissonArch.Space F → ℂ) : PoissonArch.Space F → ℂ :=
  fun x => f (PoissonArch.fieldMul F c x)

variable {F}

def archComplexLift (F : Type) [Field F] [NumberField F]
    (z : {w : InfinitePlace F // w.IsComplex} → ℂ) : PoissonArch.Space F :=
  (mixedEmbedding.euclidean.toMixed F).symm (0, z)

theorem archChirp_complexCoordinates (b : F)
    (f : PoissonArch.Space F → ℂ) (z : {w : InfinitePlace F // w.IsComplex} → ℂ) :
    archChirp F b f (archComplexLift F z) =
      (∏ w, ComplexWeil.psi 2 ((mixedEmbedding F b).2 w * z w ^ 2)) *
        f (archComplexLift F z) := by
  unfold archChirp
  congr 1
  unfold archComplexLift PoissonArch.tracePairing PoissonArch.fieldMul
  simp only [ContinuousLinearEquiv.apply_symm_apply, Prod.fst_mul, Prod.snd_mul,
    Pi.mul_apply, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  unfold ComplexWeil.psi
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  norm_num [pow_two, Complex.mul_re, Complex.mul_im]
  push_cast
  ring

theorem archDilation_complexCoordinates (c : F)
    (f : PoissonArch.Space F → ℂ) (z : {w : InfinitePlace F // w.IsComplex} → ℂ) :
    archDilation F c f (archComplexLift F z) =
      f (archComplexLift F (fun w => (mixedEmbedding F c).2 w * z w)) := by
  unfold archDilation archComplexLift PoissonArch.fieldMul
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  apply congrArg f
  apply congrArg (mixedEmbedding.euclidean.toMixed F).symm
  exact Prod.ext (by ext w; simp) rfl

theorem archimedean_quadratic_operator (A : SArithmeticData F) (a : Fˣ)
    (fArch : SchwartzMap (PoissonArch.Space F) ℂ) :
    PoissonArch.traceFourier F
        (archChirp F (a : F) (PoissonArch.traceFourier F fArch)) =
      fun y => ((Real.sqrt (∏ w : InfinitePlace F,
          w (2 * (a : F)) ^ w.mult))⁻¹ : ℂ) *
        archChirp F (-1 / (4 * (a : F)))
          (archDilation F (1 / (2 * (a : F)))
            (PoissonArch.traceFourier F
              (archChirp F (-1 / (4 * (a : F))) fArch))) y := by
  let ι := {w : InfinitePlace F // w.IsComplex}
  let ac : ι → ℂ := fun w => (mixedEmbedding F (a : F)).2 w
  have hac : ∀ w, ac w ≠ 0 := by
    intro w
    dsimp [ac]
    rw [mixedEmbedding.mixedEmbedding_apply_isComplex]
    exact (map_ne_zero w.val.embedding).mpr (Units.ne_zero a)
  obtain ⟨hlift, hFourier, hSchwartz⟩ := ArchimedeanSteps.complex_coordinate_transport A
  obtain ⟨g, hg⟩ := hSchwartz fArch
  have hproduct : ∀ y : ι → ℂ,
      ArchimedeanSteps.productFourier
          (ArchimedeanSteps.productChirp ac (ArchimedeanSteps.productFourier (⇑g))) y =
        (∏ i, ((1 / (2 * ‖ac i‖) : ℝ) : ℂ)) *
          ArchimedeanSteps.productChirp (fun i => -1 / (4 * ac i))
            (ArchimedeanSteps.productDilation (fun i => 1 / (2 * ac i))
              (ArchimedeanSteps.productFourier
                (ArchimedeanSteps.productChirp (fun i => -1 / (4 * ac i)) (⇑g)))) y := by
    intro y
    obtain ⟨L, R, hL, hR⟩ :=
      ArchimedeanSteps.product_quadratic_continuous_linear ac hac y
    have heq : ∀ f ∈ ArchimedeanSteps.tensorCore ι, L f = R f := by
      apply Submodule.span_induction
      · intro f hf
        obtain ⟨gs, hfs⟩ := hf
        rw [hL, hR]
        exact ArchimedeanSteps.product_quadratic_on_tensor ac hac f gs hfs y
      · simp
      · intro f₁ f₂ hf₁ hf₂ he₁ he₂
        simp only [map_add, he₁, he₂]
      · intro c f hf he
        simp only [map_smul, he]
    have hLR : (L : SchwartzMap (ι → ℂ) ℂ → ℂ) = R :=
      Continuous.ext_on (ArchimedeanSteps.tensorCore_dense ι)
        L.continuous R.continuous heq
    rw [← hL, ← hR, hLR]
  have hchirp (b : F) (f : PoissonArch.Space F → ℂ) (z : ι → ℂ) :
      archChirp F b f (ArchimedeanSteps.complexLift F z) =
        ArchimedeanSteps.productChirp (fun w => (mixedEmbedding F b).2 w)
          (fun z => f (ArchimedeanSteps.complexLift F z)) z := by
    exact archChirp_complexCoordinates b f z
  have hcoords (z : ι → ℂ) :
      ArchimedeanSteps.complexCoordinates F (ArchimedeanSteps.complexLift F z) = z := by
    simp [ArchimedeanSteps.complexCoordinates, ArchimedeanSteps.complexLift]
  have hb : (fun w : ι => (mixedEmbedding F (-1 / (4 * (a : F)))).2 w) =
      (fun w => -1 / (4 * ac w)) := by
    funext w
    simp [ac, mixedEmbedding.mixedEmbedding_apply_isComplex, map_div₀, map_ofNat]
  have hc : (fun w : ι => (mixedEmbedding F (1 / (2 * (a : F)))).2 w) =
      (fun w => 1 / (2 * ac w)) := by
    funext w
    simp [ac, mixedEmbedding.mixedEmbedding_apply_isComplex, map_div₀, map_ofNat]
  have hF (f : PoissonArch.Space F → ℂ) (z : ι → ℂ) :
      PoissonArch.traceFourier F f (ArchimedeanSteps.complexLift F z) =
        ArchimedeanSteps.productFourier (fun z => f (ArchimedeanSteps.complexLift F z)) z := by
    rw [hFourier, hcoords]
  have hgfun : (fun z : ι → ℂ => fArch (ArchimedeanSteps.complexLift F z)) = ⇑g := by
    funext z
    exact (hg z).symm
  have hFfun (f : PoissonArch.Space F → ℂ) :
      (fun z : ι → ℂ => PoissonArch.traceFourier F f (ArchimedeanSteps.complexLift F z)) =
        ArchimedeanSteps.productFourier (fun z => f (ArchimedeanSteps.complexLift F z)) := by
    funext z
    exact hF f z
  have hMfun (b : F) (f : PoissonArch.Space F → ℂ) :
      (fun z : ι → ℂ => archChirp F b f (ArchimedeanSteps.complexLift F z)) =
        ArchimedeanSteps.productChirp (fun w => (mixedEmbedding F b).2 w)
          (fun z => f (ArchimedeanSteps.complexLift F z)) := by
    funext z
    exact hchirp b f z
  have hD (c : F) (f : PoissonArch.Space F → ℂ) (z : ι → ℂ) :
      archDilation F c f (ArchimedeanSteps.complexLift F z) =
        f (ArchimedeanSteps.complexLift F (fun w => (mixedEmbedding F c).2 w * z w)) := by
    exact archDilation_complexCoordinates c f z
  funext y
  have hy := hlift y
  rw [← hy]
  rw [hF, hMfun, hFfun, hgfun, hproduct, ArchimedeanSteps.complex_coefficient A a]
  rw [hchirp]
  simp only [ArchimedeanSteps.productChirp]
  rw [hD, hF, hMfun, hgfun]
  simp only [hb, hc, ArchimedeanSteps.productChirp, ArchimedeanSteps.productDilation,
    ac, mul_assoc]
  rfl

end DedekindZetaZeroFree.QuadraticRawProduct.TensorKernelSteps

end

end

end
