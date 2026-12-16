-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0466
public import DZ436.P0468
public import DZ436.P0481
public import DZ436.P0381
public import DZ436.P0394

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnergy.RadialGreenIdentity
section






section

noncomputable section
open MeasureTheory
open scoped Classical

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDescent
open KPMeanZeroWeightedEnergy

theorem half_norm_sq_high_descent
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ}
    (G : KPCuspCharts.ChartOutput F hF S D)
    {T : ℝ} (v : Representative ζ hζ S ρ V T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ‖v.val z‖ ^ 2 / 2)
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z} ∧
    (∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q →
      ‖v.val (KPCuspCharts.toArch F p.val)‖ ^ 2 / 2 =
        ‖v.val (KPCuspCharts.toArch F q.val)‖ ^ 2 / 2) := by
  constructor
  · simpa using (v.smooth.norm_sq (𝕜 := ℂ)).div_const 2
  · intro p q hrel
    have h := scalar_norm_high_orbit_invariant G v hrel
    simp only [Representative.scalar] at h ⊢
    rw [h]

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDescent

end

end

section

noncomputable section
open MeasureTheory
open Filter

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDescent

theorem integral_weighted_radial_divergence_eq_zero
    (b : ℝ) (J : ℝ → ℝ) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (hcompact : HasCompactSupport J) :
    (∫ t, (-deriv J t + b * J t)
      ∂(volume.withDensity (fun t => ENNReal.ofReal (Real.exp (-b * t))))) = 0 := by

  have hFcd : ContDiff ℝ (⊤ : ℕ∞) (fun t => -(J t * Real.exp (-b * t))) := by
    fun_prop
  have hFcomp : HasCompactSupport (fun t => -(J t * Real.exp (-b * t))) := by
    have h : HasCompactSupport (fun t => J t * Real.exp (-b * t)) := hcompact.mul_right
    exact h.neg
  have hderiv : ∀ t, HasDerivAt (fun t => -(J t * Real.exp (-b * t)))
      (Real.exp (-b * t) * (-deriv J t + b * J t)) t := by
    intro t
    have hJt : HasDerivAt J (deriv J t) t := (hJ.differentiable (by simp) t).hasDerivAt
    have he : HasDerivAt (fun s => Real.exp (-b * s)) (Real.exp (-b * t) * (-b)) t := by
      have h0 : HasDerivAt (fun s : ℝ => -b * s) (-b) t := by
        simpa using (hasDerivAt_id t).const_mul (-b)
      simpa using h0.exp
    have h := (hJt.mul he).neg
    convert h using 1
    ring
  have hderivF : ∀ t, HasDerivAt (fun t => -(J t * Real.exp (-b * t)))
      (deriv (fun t => -(J t * Real.exp (-b * t))) t) t :=
    fun t => (hFcd.differentiable (by simp) t).hasDerivAt
  have hIntF : Integrable (fun t => -(J t * Real.exp (-b * t))) :=
    hFcd.continuous.integrable_of_hasCompactSupport hFcomp
  have hIntdF : Integrable (deriv (fun t => -(J t * Real.exp (-b * t)))) :=
    (hFcd.continuous_deriv (by simp)).integrable_of_hasCompactSupport hFcomp.deriv
  have hzero : ∫ t, deriv (fun t => -(J t * Real.exp (-b * t))) t ∂volume = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderivF hIntdF hIntF
  have htoReal : ∀ t, (ENNReal.ofReal (Real.exp (-b * t))).toReal = Real.exp (-b * t) :=
    fun t => ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  simp only [htoReal, smul_eq_mul]
  rw [show (∫ t, Real.exp (-b * t) * (-deriv J t + b * J t) ∂volume)
      = ∫ t, deriv (fun t => -(J t * Real.exp (-b * t))) t ∂volume from
    integral_congr_ae (Eventually.of_forall fun t => ((hderiv t).deriv).symm)]
  exact hzero

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDescent

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPCompactGreen
open KPMeanZeroWeightedEnergy

namespace GreenFlux
open HyperbolicChart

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

private theorem arch_real (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  ext i <;> simp [arch, real]

private theorem smooth_arch (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (arch d) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).contDiff.prodMk
       (EuclideanSpace.proj (𝕜 := ℝ) (i, (1 : Fin 3))).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff

private theorem smooth_height (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
    (fun x : Space d => KPCuspLogShape.meanHeight d (arch d x)) := by
  unfold KPCuspLogShape.meanHeight arch
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i hi
  exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff

private theorem continuous_height (d : ℕ) : Continuous (KPCuspLogShape.meanHeight d) := by
  unfold KPCuspLogShape.meanHeight
  exact (continuous_finsetSum _ (fun i _ => (continuous_apply i).snd)).div_const _

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {ρ : S →* rootsOfUnity 3 F}
    {V : Submodule ℂ ℂ} {T : ℝ}

private theorem representative_smoothAt (v : Representative ζ hζ S ρ V T)
    (x : Space (KPCuspLogShape.dimension F))
    (hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (v.val ∘ arch (KPCuspLogShape.dimension F)) x := by
  have hopen : IsOpen {z : KPArch.Space (KPCuspLogShape.dimension F) |
      T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z} :=
    isOpen_lt continuous_const (continuous_height _)
  exact (v.smooth.contDiffAt (hopen.mem_nhds hx)).comp x (smooth_arch _).contDiffAt

def radialFlux (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ) :
    Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F) :=
  fun x i k => star (cutoffUpstairs v (fun t => η t ^ 2) x) *
    differential (KPCuspLogShape.dimension F) (v.val ∘ arch (KPCuspLogShape.dimension F)) x i k

private theorem cutoff_eventually_zero (v : Representative ζ hζ S ρ V T)
    (η : ℝ → ℝ) (x : Space (KPCuspLogShape.dimension F))
    (hx : KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x) ∉ tsupport η) :
    cutoffUpstairs v (fun t => η t ^ 2) =ᶠ[nhds x] 0 := by
  have hh := (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto
    (smooth_height _).continuous.continuousAt
  filter_upwards [hh] with q hq
  change η (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
    (arch (KPCuspLogShape.dimension F) q)) = 0 at hq
  simp [cutoffUpstairs, hq]

private theorem flux_eventually_zero (v : Representative ζ hζ S ρ V T)
    (η : ℝ → ℝ) (x : Space (KPCuspLogShape.dimension F))
    (hx : KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x) ∉ tsupport η) :
    radialFlux v η =ᶠ[nhds x] 0 := by
  filter_upwards [cutoff_eventually_zero v η x hx] with q hq
  funext i k
  simp [radialFlux, hq]

theorem radialFlux_smooth (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : CompactRadialTest T η) :
    ContDiff ℝ (⊤ : ℕ∞) (radialFlux v η) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x) ∈ tsupport η
  · have hv := representative_smoothAt v x (hη.2.2 hx)
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (cutoffUpstairs v (fun t => η t^2)) x :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((hη.1.pow 2).contDiffAt.comp x (smooth_height _).contDiffAt)).mul hv
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro k
    exact ((starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.contDiffAt.comp x hc).mul
      (differential_smoothAt _ _ x hv i k)
  · exact contDiffAt_const.congr_of_eventuallyEq (flux_eventually_zero v η x hx)

theorem compact_radial_green_defect
    (hd : 0 < KPCuspLogShape.dimension F)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : CompactRadialTest T η) (p : KPCuspCharts.Coordinates F) :
    weightedGreenDensity v η p -
      η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re =
    -(codifferential (KPCuspLogShape.dimension F) (radialFlux v η)
      (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))).re := by
  let d := KPCuspLogShape.dimension F
  let x := real d (KPCuspCharts.toArch F p)
  have hx : arch d x = KPCuspCharts.toArch F p := arch_real d _
  have ht : KPCuspLogShape.meanHeight d (arch d x) = p.2 := by
    rw [hx, KPCuspCharts.toArch_meanHeight F hd]
  by_cases hp : p.2 ∈ tsupport η
  · have hv := representative_smoothAt v x (by rw [ht]; exact hη.2.2 hp)
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (cutoffUpstairs v (fun t => η t^2)) x :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((hη.1.pow 2).contDiffAt.comp x (smooth_height _).contDiffAt)).mul hv
    have hf := codifferential_star_mul d _ (differential d (v.val ∘ arch d)) x
      (hc.differentiableAt (by simp))
      (fun i k => (differential_smoothAt d _ x hv i k).differentiableAt (by simp))
    rw [codifferential_differential_at d _ x hv] at hf
    change codifferential d (radialFlux v η) x = _ at hf
    have hcval : cutoffUpstairs v (fun t => η t^2) x =
        (η p.2 ^ 2 : ℝ) * v.scalar p := by
      change ((η (KPCuspLogShape.meanHeight d (arch d x)) ^ 2 : ℝ) : ℂ) *
        v.val (arch d x) = _
      rw [ht, hx]
      rfl
    rw [hcval, star_mul] at hf
    have hstar : star ((η p.2 ^ 2 : ℝ) : ℂ) = ((η p.2 ^ 2 : ℝ) : ℂ) := by simp
    rw [hstar, mul_assoc] at hf
    have hf_re := congrArg Complex.re hf
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at hf_re
    change _ = -(codifferential d (radialFlux v η) x).re
    dsimp only [weightedGreenDensity, Representative.laplacian]
    simp only [Complex.mul_re]
    linear_combination hf_re
  · have hp' : KPCuspLogShape.meanHeight d (arch d x) ∉ tsupport η := by
      simpa only [ht] using hp
    have hc := cutoff_eventually_zero v η x hp'
    have hf := flux_eventually_zero v η x hp'
    have hd0 : differential d (cutoffUpstairs v (fun t => η t^2)) x = 0 := by
      have hh := hc.fderiv_eq (𝕜 := ℝ)
      have hz : fderiv ℝ (0 : Space d → ℂ) x = 0 := congrFun fderiv_zero x
      rw [hz] at hh
      funext i k
      fin_cases k <;> simp [differential, coordinateDerivative, hh]
    have hδ : codifferential d (radialFlux v η) x = 0 := by
      have hh (i : Fin d) (k : Fin 3) :
          (fun q => radialFlux v η q i k) =ᶠ[nhds x] 0 := by
        filter_upwards [hf] with q hq
        change radialFlux v η q = 0 at hq
        rw [hq]
        rfl
      have hder (i : Fin d) (j k : Fin 3) :
          coordinateDerivative d i j (fun q => radialFlux v η q i k) x = 0 := by
        have he := (hh i k).fderiv_eq (𝕜 := ℝ)
        have hz : fderiv ℝ (0 : Space d → ℂ) x = 0 := congrFun fderiv_zero x
        rw [hz] at he
        unfold coordinateDerivative
        rw [he]
        rfl
      simp [codifferential, hder, hf.eq_of_nhds]
    have hzero : η p.2 = 0 := image_eq_zero_of_notMem_tsupport hp
    dsimp only [weightedGreenDensity]
    change _ = -(codifferential d (radialFlux v η) x).re
    rw [hd0, hδ, hzero]
    simp [pairing]

variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {D : KPCuspCharts.ParabolicData F S}

theorem compact_radial_green_integral_defect
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : CompactRadialTest T η) :
    (∫ p, weightedGreenDensity v η p ∂KPMeanZeroWeightedEnergy.chartMeasure G) -
      (∫ p, η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re
        ∂KPMeanZeroWeightedEnergy.chartMeasure G) =
    -(∫ p : KPCuspCharts.Coordinates F,
      (codifferential (KPCuspLogShape.dimension F) (radialFlux v η)
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))).re
      ∂KPMeanZeroWeightedEnergy.chartMeasure G) := by
  obtain ⟨_, _, _, hL, _, hGreen⟩ := compact_radial_densities_integrable G v η hη
  rw [← integral_sub hGreen hL, ← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (compact_radial_green_defect G.positive_dimension v η hη)

theorem coordinateDerivative_half_norm_sq (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : DifferentiableAt ℝ g x) (i : Fin d) (k : Fin 3) :
    coordinateDerivative d i k (fun q => ((‖g q‖ ^ 2 / 2 : ℝ) : ℂ)) x =
      ((star (g x) * coordinateDerivative d i k g x).re : ℂ) := by
  have hh := Complex.ofRealCLM.hasFDerivAt.comp x (hg.hasFDerivAt.norm_sq.mul_const (2 : ℝ)⁻¹)
  have he := congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k)) hh.fderiv
  simpa [coordinateDerivative, Function.comp_def, ContinuousLinearMap.comp_apply,
    RCLike.inner_apply, Complex.star_def, div_eq_mul_inv, mul_comm] using he

theorem differential_half_norm_sq (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : DifferentiableAt ℝ g x) (i : Fin d) (k : Fin 3) :
    differential d (fun q => ((‖g q‖ ^ 2 / 2 : ℝ) : ℂ)) x i k =
      ((star (g x) * differential d g x i k).re : ℂ) := by
  have hexp (j : Fin 3) :
      (Real.exp (x (i,2)) : ℂ) * coordinateDerivative d i j
        (fun q => ((‖g q‖ ^ 2 / 2 : ℝ) : ℂ)) x =
      ((star (g x) * ((Real.exp (x (i,2)) : ℂ) * coordinateDerivative d i j g x)).re : ℂ) := by
    rw [coordinateDerivative_half_norm_sq d g x hg]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero, ← Complex.ofReal_mul]
    congr 1
    ring
  fin_cases k
  · exact coordinateDerivative_half_norm_sq d g x hg i 2
  · exact hexp 0
  · exact hexp 1

theorem coordinateDerivative_realPart (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : DifferentiableAt ℝ g x) (i : Fin d) (k : Fin 3) :
    coordinateDerivative d i k (fun q => ((g q).re : ℂ)) x =
      ((coordinateDerivative d i k g x).re : ℂ) := by
  have hh := Complex.ofRealCLM.hasFDerivAt.comp x
    (Complex.reCLM.hasFDerivAt.comp x hg.hasFDerivAt)
  exact congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k)) hh.fderiv

theorem codifferential_realPart (d : ℕ) (W : Space d → Cotangent d) (x : Space d)
    (hW : ∀ i k, DifferentiableAt ℝ (fun q => W q i k) x) :
    codifferential d (fun q i k => ((W q i k).re : ℂ)) x =
      ((codifferential d W x).re : ℂ) := by
  simp only [codifferential, coordinateDerivative_realPart d _ x (hW _ _)]
  rw [show (∑ i, (-coordinateDerivative d i 2 (fun q => W q i 0) x + 2 * W x i 0 -
      (Real.exp (x (i,2)) : ℂ) * coordinateDerivative d i 0 (fun q => W q i 1) x -
      (Real.exp (x (i,2)) : ℂ) * coordinateDerivative d i 1 (fun q => W q i 2) x)).re =
      ∑ i, (-coordinateDerivative d i 2 (fun q => W q i 0) x + 2 * W x i 0 -
      (Real.exp (x (i,2)) : ℂ) * coordinateDerivative d i 0 (fun q => W q i 1) x -
      (Real.exp (x (i,2)) : ℂ) * coordinateDerivative d i 1 (fun q => W q i 2) x).re by
      exact map_sum Complex.reAddGroupHom _ _]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp

def scalarRadialFlux (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ) :
    Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F) :=
  fun x i k => ((η (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x)) ^ 2 : ℝ) : ℂ) *
    differential (KPCuspLogShape.dimension F)
      (fun q => ((‖v.val (arch (KPCuspLogShape.dimension F) q)‖ ^ 2 / 2 : ℝ) : ℂ)) x i k

theorem scalarRadialFlux_eq_realPart (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : CompactRadialTest T η) :
    scalarRadialFlux v η = fun x i k => ((radialFlux v η x i k).re : ℂ) := by
  funext x i k
  let d := KPCuspLogShape.dimension F
  let t := KPCuspLogShape.meanHeight d (arch d x)
  by_cases hz : η t = 0
  · have hz' : η (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
        (arch (KPCuspLogShape.dimension F) x)) = 0 := hz
    simp [scalarRadialFlux, radialFlux, cutoffUpstairs, hz']
  · have ht : T < t := hη.2.2 (subset_tsupport η hz)
    have hg : DifferentiableAt ℝ (v.val ∘ arch d) x :=
      (representative_smoothAt v x ht).differentiableAt (by simp)
    change ((η t ^ 2 : ℝ) : ℂ) * differential d
        (fun q => ((‖(v.val ∘ arch d) q‖ ^ 2 / 2 : ℝ) : ℂ)) x i k = _
    rw [differential_half_norm_sq d _ x hg]
    simp only [radialFlux, cutoffUpstairs, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero]
    dsimp only [d, t, Function.comp_def]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    push_cast
    ring

theorem scalarRadialFlux_codifferential (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : CompactRadialTest T η) (x : Space (KPCuspLogShape.dimension F)) :
    codifferential (KPCuspLogShape.dimension F) (scalarRadialFlux v η) x =
      ((codifferential (KPCuspLogShape.dimension F) (radialFlux v η) x).re : ℂ) := by
  rw [scalarRadialFlux_eq_realPart v η hη]
  apply codifferential_realPart
  intro i k
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun q => radialFlux v η q i k) :=
    contDiff_pi.mp (contDiff_pi.mp (radialFlux_smooth v η hη) i) k
  exact hs.contDiffAt.differentiableAt (by simp)

theorem compact_radial_scalar_flux_criterion
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ) (hη : CompactRadialTest T η) :
    (∫ p, weightedGreenDensity v η p ∂KPMeanZeroWeightedEnergy.chartMeasure G) =
      (∫ p, η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re
        ∂KPMeanZeroWeightedEnergy.chartMeasure G) ↔
    (∫ p : KPCuspCharts.Coordinates F,
      (codifferential (KPCuspLogShape.dimension F) (scalarRadialFlux v η)
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))).re
      ∂KPMeanZeroWeightedEnergy.chartMeasure G) = 0 := by
  have he := compact_radial_green_integral_defect G v η hη
  have hf : (∫ p : KPCuspCharts.Coordinates F,
      (codifferential (KPCuspLogShape.dimension F) (scalarRadialFlux v η)
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))).re
      ∂KPMeanZeroWeightedEnergy.chartMeasure G) =
      ∫ p : KPCuspCharts.Coordinates F,
      (codifferential (KPCuspLogShape.dimension F) (radialFlux v η)
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))).re
      ∂KPMeanZeroWeightedEnergy.chartMeasure G := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p => by
      dsimp only
      rw [scalarRadialFlux_codifferential v η hη]
      rfl)
  rw [hf]
  constructor
  · intro h
    rw [h, sub_self] at he
    exact neg_eq_zero.mp he.symm
  · intro h
    rw [h, neg_zero] at he
    exact sub_eq_zero.mp he

end GreenFlux

theorem compact_radial_green_descent
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ}
    (G : KPCuspCharts.ChartOutput F hF S D)
    {T : ℝ} (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : CompactRadialTest T η) :
    (∫ p, weightedGreenDensity v η p ∂chartMeasure G) =
      ∫ p, η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re ∂chartMeasure G := by
  apply (GreenFlux.compact_radial_scalar_flux_criterion G v η hη).mpr
  obtain ⟨hu, hinv⟩ := ScalarFluxDescent.half_norm_sq_high_descent G v
  have hweight : CompactRadialTest T (fun t => η t ^ 2) := by
    refine ⟨hη.1.pow 2, ?_, ?_⟩
    · apply hη.2.1.mono
      intro t ht
      change η t ^ 2 ≠ 0 at ht
      change η t ≠ 0
      exact fun hz => ht (by simp [hz])
    · apply Set.Subset.trans _ hη.2.2
      apply closure_mono
      intro t ht
      change η t ^ 2 ≠ 0 at ht
      change η t ≠ 0
      exact fun hz => ht (by simp [hz])
  obtain ⟨hJ, hcJ, hdiv⟩ := ScalarFluxDescent.scalar_flux_radial_disintegration G
    (fun z => ‖v.val z‖ ^ 2 / 2) hu hinv (fun t => η t ^ 2) hweight
  change (∫ p : KPCuspCharts.Coordinates F,
    (HyperbolicChart.codifferential (KPCuspLogShape.dimension F) (GreenFlux.scalarRadialFlux v η)
      (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))).re
    ∂chartMeasure G) = _ at hdiv
  rw [hdiv]
  have hz := ScalarFluxDescent.integral_weighted_radial_divergence_eq_zero
    (2 * (KPCuspLogShape.dimension F : ℝ))
    (ScalarFluxDescent.radialMarginal G (fun x i k =>
      ((η (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
        (arch (KPCuspLogShape.dimension F) x)) ^ 2 : ℝ) : ℂ) *
      HyperbolicChart.differential (KPCuspLogShape.dimension F)
        (fun q => ((‖v.val (arch (KPCuspLogShape.dimension F) q)‖ ^ 2 / 2 : ℝ) : ℂ)) x i k))
    hJ hcJ
  simpa only [KPCuspCharts.radialMeasure, neg_mul] using hz

end DedekindZetaZeroFree.KPCompactGreen

end

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.DifferentialOperators.CoframeCalculus
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorTestDifferentialDescentCalculus

open KPContActualSectorSmoothTestModules KPContActualCotangentCountableShrinking
open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
open KPContCotangentOverlapRationalBranches KPContActualCotangentMeasurableFamilies

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

 def zext (a : ActualChart (U := U) (H := H)) (f : omega a → ℂ) : KPContCotangentActualOverlap.M F → ℂ :=
  fun x => if hx : x ∈ omega a then f ⟨x, hx⟩ else 0

 def rext (a : ActualChart (U := U) (H := H)) (f : omega a → ℝ) : KPContCotangentActualOverlap.M F → ℝ :=
  fun x => if hx : x ∈ omega a then f ⟨x, hx⟩ else 0

private theorem continuous_labeledA_self :
    Continuous (labeledA (placeEquiv F ζ hζ) : KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) := by
  apply continuous_pi
  intro k
  exact (continuous_apply (placeEquiv F ζ hζ |>.symm k)).comp
    (CotangentLogCoframe.A (d F)).continuous

private theorem isOpen_omega (a : ActualChart (U := U) (H := H)) : IsOpen (omega a) :=
  a.domain_open.preimage continuous_labeledA_self

private theorem contDiffAt_zext {a : ActualChart (U := U) (H := H)} {f : omega a → ℂ}
    (hf : SmoothOnLift a f) (x : omega a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (zext a f) x.val := by
  obtain ⟨g, hg, hge⟩ := hf
  have hmem : omega a ∈ 𝓝 x.val := (isOpen_omega a).mem_nhds x.2
  have heq : zext a f =ᶠ[𝓝 x.val] g := by
    filter_upwards [hmem] with y hy
    simp only [zext, dif_pos hy]
    exact (hge ⟨y, hy⟩).symm
  exact (hg.contDiffAt hmem).congr_of_eventuallyEq heq

private theorem contDiffAt_rext {a : ActualChart (U := U) (H := H)} {f : omega a → ℝ}
    (hf : SmoothOnLift a f) (x : omega a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rext a f) x.val := by
  obtain ⟨g, hg, hge⟩ := hf
  have hmem : omega a ∈ 𝓝 x.val := (isOpen_omega a).mem_nhds x.2
  have heq : rext a f =ᶠ[𝓝 x.val] g := by
    filter_upwards [hmem] with y hy
    simp only [rext, dif_pos hy]
    exact (hge ⟨y, hy⟩).symm
  exact (hg.contDiffAt hmem).congr_of_eventuallyEq heq

private lemma zext_add (a : ActualChart (U := U) (H := H)) (f g : omega a → ℂ) :
    zext a (f + g) = zext a f + zext a g := by
  funext y; by_cases hy : y ∈ omega a <;> simp [zext, hy]

private lemma zext_smul (a : ActualChart (U := U) (H := H)) (c : ℂ) (f : omega a → ℂ) :
    zext a (c • f) = c • zext a f := by
  funext y; by_cases hy : y ∈ omega a <;> simp [zext, hy]

private lemma zext_ofReal (a : ActualChart (U := U) (H := H)) (η : omega a → ℝ) :
    zext a (fun y => (η y : ℂ)) = fun y => ((rext a η) y : ℂ) := by
  funext y; by_cases hy : y ∈ omega a <;> simp [zext, rext, hy]

private lemma differential_add (d : ℕ) (φ ψ : HyperbolicChart.Space d → ℂ)
    (p : HyperbolicChart.Space d) (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) :
    HyperbolicChart.differential d (φ + ψ) p =
      HyperbolicChart.differential d φ p + HyperbolicChart.differential d ψ p := by
  funext i k
  have h1 : ∀ k, HyperbolicChart.coordinateDerivative d i k (φ + ψ) p =
      HyperbolicChart.coordinateDerivative d i k φ p +
        HyperbolicChart.coordinateDerivative d i k ψ p := by
    intro k
    simp only [HyperbolicChart.coordinateDerivative, fderiv_add hφ hψ,
      ContinuousLinearMap.add_apply]
  fin_cases k <;> simp [HyperbolicChart.differential, h1, mul_add]

private lemma differential_smul (d : ℕ) (c : ℂ) (φ : HyperbolicChart.Space d → ℂ)
    (p : HyperbolicChart.Space d) (hφ : DifferentiableAt ℝ φ p) :
    HyperbolicChart.differential d (c • φ) p = c • HyperbolicChart.differential d φ p := by
  funext i k
  have h1 : ∀ k, HyperbolicChart.coordinateDerivative d i k (c • φ) p =
      c * HyperbolicChart.coordinateDerivative d i k φ p := by
    intro k
    simp only [HyperbolicChart.coordinateDerivative, fderiv_const_smul hφ,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  fin_cases k <;> simp [HyperbolicChart.differential, h1] <;> ring

private lemma differential_mul (d : ℕ) (φ ψ : HyperbolicChart.Space d → ℂ)
    (p : HyperbolicChart.Space d) (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) :
    HyperbolicChart.differential d (φ * ψ) p =
      φ p • HyperbolicChart.differential d ψ p + ψ p • HyperbolicChart.differential d φ p := by
  funext i k
  have h1 : ∀ k, HyperbolicChart.coordinateDerivative d i k (φ * ψ) p =
      φ p * HyperbolicChart.coordinateDerivative d i k ψ p +
        ψ p * HyperbolicChart.coordinateDerivative d i k φ p := by
    intro k
    simp only [HyperbolicChart.coordinateDerivative, fderiv_mul hφ hψ,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.mul_apply, smul_eq_mul]
  fin_cases k <;> simp [HyperbolicChart.differential, h1] <;> ring_nf

private lemma coordinateDerivative_ofReal_im (d : ℕ) (i : Fin d) (k : Fin 3)
    (ψ : HyperbolicChart.Space d → ℝ) (p : HyperbolicChart.Space d)
    (hψ : DifferentiableAt ℝ ψ p) :
    (HyperbolicChart.coordinateDerivative d i k (fun y => (ψ y : ℂ)) p).im = 0 := by
  have h : fderiv ℝ (fun y : HyperbolicChart.Space d => (ψ y : ℂ)) p =
      (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (fderiv ℝ ψ p) :=
    (Complex.ofRealCLM.hasFDerivAt.comp p hψ.hasFDerivAt).fderiv
  simp only [HyperbolicChart.coordinateDerivative, h, ContinuousLinearMap.comp_apply]
  simp

private lemma differential_ofReal_im (d : ℕ) (ψ : HyperbolicChart.Space d → ℝ)
    (p : HyperbolicChart.Space d) (hψ : DifferentiableAt ℝ ψ p) (i : Fin d) (k : Fin 3) :
    ((HyperbolicChart.differential d (fun y => (ψ y : ℂ)) p) i k).im = 0 := by
  fin_cases k <;>
    simp [HyperbolicChart.differential, coordinateDerivative_ofReal_im d i _ ψ p hψ,
      Complex.mul_im]

 def zcplx (a : ActualChart (U := U) (H := H)) (η : omega a → ℝ) : KPContCotangentActualOverlap.M F → ℂ :=
  fun y => ((rext a η) y : ℂ)

 def zcot (a : ActualChart (U := U) (H := H)) (W : omega a → E F) :
    KPContCotangentActualOverlap.M F → HyperbolicChart.Cotangent (d F) :=
  fun y => (CotangentLogCoframe.j (d F)).symm (if hy : y ∈ omega a then W ⟨y, hy⟩ else 0)

 def ctr : E F → E F → ℂ := fun v W => ∑ i : Fin (d F), ∑ k : Fin 3, v (i,k) * W (i,k)

 def ZD (a : ActualChart (U := U) (H := H)) (f : omega a → ℂ) : omega a → E F :=
  fun x => CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) (zext a f) x.val)

 def ZC (a : ActualChart (U := U) (H := H)) (W : omega a → E F) : omega a → ℂ :=
  fun x => HyperbolicChart.codifferential (d F) (zcot a W) x.val

private lemma zcot_apply_eq_zext (a : ActualChart (U := U) (H := H)) (W : omega a → E F)
    (i : Fin (d F)) (k : Fin 3) :
    (fun q => zcot a W q i k) = zext a (fun y => W y (i,k)) := by
  funext q; by_cases hq : q ∈ omega a
  · simp only [zcot, zext, dif_pos hq]; rfl
  · simp [zcot, zext, dif_neg hq]

private theorem smoothOnLift_component {a : ActualChart (U := U) (H := H)} {W : omega a → E F}
    (hW : SmoothOnLift a W) (i : Fin (d F)) (k : Fin 3) :
    SmoothOnLift a (fun y => W y (i,k)) := by
  obtain ⟨G, hG, hGe⟩ := hW
  refine ⟨fun y => G y (i,k), ?_, ?_⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℂ) (i,k)).restrictScalars ℝ).contDiff.comp_contDiffOn hG
  · intro y; show (G y.val) (i,k) = (W y) (i,k); rw [hGe y]

private lemma codifferential_congr (d : ℕ)
    {W W' : HyperbolicChart.Space d → HyperbolicChart.Cotangent d}
    {p : HyperbolicChart.Space d} (h : W =ᶠ[𝓝 p] W') :
    HyperbolicChart.codifferential d W p = HyperbolicChart.codifferential d W' p := by
  simp only [HyperbolicChart.codifferential, HyperbolicChart.coordinateDerivative]
  apply Finset.sum_congr rfl
  intro i hi
  have h0 : (fun q => W q i 0) =ᶠ[𝓝 p] (fun q => W' q i 0) :=
    h.mono fun q hq => by show W q i 0 = W' q i 0; rw [hq]
  have h1 : (fun q => W q i 1) =ᶠ[𝓝 p] (fun q => W' q i 1) :=
    h.mono fun q hq => by show W q i 1 = W' q i 1; rw [hq]
  have h2 : (fun q => W q i 2) =ᶠ[𝓝 p] (fun q => W' q i 2) :=
    h.mono fun q hq => by show W q i 2 = W' q i 2; rw [hq]
  rw [h0.fderiv_eq, h1.fderiv_eq, h2.fderiv_eq, h.self_of_nhds]

private lemma star_of_im_zero {z : ℂ} (h : z.im = 0) : star z = z := by
  rw [Complex.star_def, Complex.conj_eq_iff_im.mpr h]

private lemma pairing_eq_ctr' (A : HyperbolicChart.Cotangent (d F)) (W : E F)
    (hA : ∀ i k, (A i k).im = 0) :
    HyperbolicChart.pairing (d F) A (fun i k => W (i,k)) = ∑ i, ∑ k, A i k * W (i,k) := by
  simp only [HyperbolicChart.pairing]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _
  rw [star_of_im_zero (hA i k)]

private lemma coordinateDerivative_add (d : ℕ) (i : Fin d) (k : Fin 3)
    (f g : HyperbolicChart.Space d → ℂ) (p : HyperbolicChart.Space d)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    HyperbolicChart.coordinateDerivative d i k (f + g) p =
      HyperbolicChart.coordinateDerivative d i k f p +
        HyperbolicChart.coordinateDerivative d i k g p := by
  simp only [HyperbolicChart.coordinateDerivative, fderiv_add hf hg, ContinuousLinearMap.add_apply]

private lemma coordinateDerivative_smul (d : ℕ) (i : Fin d) (k : Fin 3) (c : ℂ)
    (f : HyperbolicChart.Space d → ℂ) (p : HyperbolicChart.Space d)
    (hf : DifferentiableAt ℝ f p) :
    HyperbolicChart.coordinateDerivative d i k (c • f) p =
      c * HyperbolicChart.coordinateDerivative d i k f p := by
  simp only [HyperbolicChart.coordinateDerivative, fderiv_const_smul hf,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

private lemma codifferential_add (d : ℕ)
    (A B : HyperbolicChart.Space d → HyperbolicChart.Cotangent d) (p : HyperbolicChart.Space d)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) p)
    (hB : ∀ i k, DifferentiableAt ℝ (fun q => B q i k) p) :
    HyperbolicChart.codifferential d (A + B) p =
      HyperbolicChart.codifferential d A p + HyperbolicChart.codifferential d B p := by
  simp only [HyperbolicChart.codifferential]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h0 : HyperbolicChart.coordinateDerivative d i 2 (fun q => (A + B) q i 0) p =
      HyperbolicChart.coordinateDerivative d i 2 (fun q => A q i 0) p +
        HyperbolicChart.coordinateDerivative d i 2 (fun q => B q i 0) p := by
    rw [show (fun q => (A + B) q i 0) = (fun q => A q i 0) + (fun q => B q i 0) from by
      funext q; rfl]
    exact coordinateDerivative_add d i 2 _ _ p (hA i 0) (hB i 0)
  have h1 : HyperbolicChart.coordinateDerivative d i 0 (fun q => (A + B) q i 1) p =
      HyperbolicChart.coordinateDerivative d i 0 (fun q => A q i 1) p +
        HyperbolicChart.coordinateDerivative d i 0 (fun q => B q i 1) p := by
    rw [show (fun q => (A + B) q i 1) = (fun q => A q i 1) + (fun q => B q i 1) from by
      funext q; rfl]
    exact coordinateDerivative_add d i 0 _ _ p (hA i 1) (hB i 1)
  have h2 : HyperbolicChart.coordinateDerivative d i 1 (fun q => (A + B) q i 2) p =
      HyperbolicChart.coordinateDerivative d i 1 (fun q => A q i 2) p +
        HyperbolicChart.coordinateDerivative d i 1 (fun q => B q i 2) p := by
    rw [show (fun q => (A + B) q i 2) = (fun q => A q i 2) + (fun q => B q i 2) from by
      funext q; rfl]
    exact coordinateDerivative_add d i 1 _ _ p (hA i 2) (hB i 2)
  have hmid : (A + B) p i 0 = A p i 0 + B p i 0 := rfl
  rw [h0, h1, h2, hmid]; ring

private lemma codifferential_smul (d : ℕ) (c : ℂ)
    (A : HyperbolicChart.Space d → HyperbolicChart.Cotangent d) (p : HyperbolicChart.Space d)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) p) :
    HyperbolicChart.codifferential d (c • A) p = c * HyperbolicChart.codifferential d A p := by
  simp only [HyperbolicChart.codifferential]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h0 : HyperbolicChart.coordinateDerivative d i 2 (fun q => (c • A) q i 0) p =
      c * HyperbolicChart.coordinateDerivative d i 2 (fun q => A q i 0) p := by
    rw [show (fun q => (c • A) q i 0) = c • (fun q => A q i 0) from by funext q; rfl]
    exact coordinateDerivative_smul d i 2 c _ p (hA i 0)
  have h1 : HyperbolicChart.coordinateDerivative d i 0 (fun q => (c • A) q i 1) p =
      c * HyperbolicChart.coordinateDerivative d i 0 (fun q => A q i 1) p := by
    rw [show (fun q => (c • A) q i 1) = c • (fun q => A q i 1) from by funext q; rfl]
    exact coordinateDerivative_smul d i 0 c _ p (hA i 1)
  have h2 : HyperbolicChart.coordinateDerivative d i 1 (fun q => (c • A) q i 2) p =
      c * HyperbolicChart.coordinateDerivative d i 1 (fun q => A q i 2) p := by
    rw [show (fun q => (c • A) q i 2) = c • (fun q => A q i 2) from by funext q; rfl]
    exact coordinateDerivative_smul d i 1 c _ p (hA i 2)
  have hmid : (c • A) p i 0 = c * (A p i 0) := rfl
  rw [h0, h1, h2, hmid]; ring

private lemma zcot_apply (a : ActualChart (U := U) (H := H)) (W : omega a → E F)
    (y : KPContCotangentActualOverlap.M F) (hy : y ∈ omega a) :
    zcot a W y = (CotangentLogCoframe.j (d F)).symm (W ⟨y, hy⟩) := by
  simp only [zcot, dif_pos hy]

private lemma ZD_add (a : ActualChart (U := U) (H := H)) (f g : omega a → ℂ)
    (hf : SmoothOnLift a f) (hg : SmoothOnLift a g) :
    ZD a (f + g) = ZD a f + ZD a g := by
  funext x
  simp only [ZD, Pi.add_apply]
  rw [zext_add, differential_add (d F) (zext a f) (zext a g) x.val
      ((contDiffAt_zext hf x).differentiableAt (by simp))
      ((contDiffAt_zext hg x).differentiableAt (by simp)),
    map_add]

private lemma ZD_smul (a : ActualChart (U := U) (H := H)) (c : ℂ) (f : omega a → ℂ)
    (hf : SmoothOnLift a f) :
    ZD a (c • f) = c • ZD a f := by
  funext x
  simp only [ZD, Pi.smul_apply]
  rw [zext_smul, differential_smul (d F) c (zext a f) x.val
      ((contDiffAt_zext hf x).differentiableAt (by simp)),
    map_smul]

private lemma ZC_add (a : ActualChart (U := U) (H := H)) (V W : omega a → E F)
    (hV : SmoothOnLift a V) (hW : SmoothOnLift a W) :
    ZC a (V + W) = ZC a V + ZC a W := by
  have hzw : zcot a (V + W) = zcot a V + zcot a W := by
    funext y
    by_cases hy : y ∈ omega a
    · rw [Pi.add_apply, zcot_apply a (V + W) y hy, zcot_apply a V y hy,
        zcot_apply a W y hy,
        show (V + W) ⟨y, hy⟩ = V ⟨y, hy⟩ + W ⟨y, hy⟩ from rfl, map_add]
    · simp only [zcot, dif_neg hy, Pi.add_apply]; simp
  funext x
  simp only [ZC, Pi.add_apply]
  rw [hzw]
  exact codifferential_add (d F) (zcot a V) (zcot a W) x.val
    (fun i k => by
      rw [zcot_apply_eq_zext]
      exact (contDiffAt_zext (smoothOnLift_component hV i k) x).differentiableAt (by simp))
    (fun i k => by
      rw [zcot_apply_eq_zext]
      exact (contDiffAt_zext (smoothOnLift_component hW i k) x).differentiableAt (by simp))

private lemma ZC_smul (a : ActualChart (U := U) (H := H)) (c : ℂ) (W : omega a → E F)
    (hW : SmoothOnLift a W) :
    ZC a (c • W) = c • ZC a W := by
  have hzw : zcot a (c • W) = c • zcot a W := by
    funext y
    by_cases hy : y ∈ omega a
    · rw [Pi.smul_apply, zcot_apply a (c • W) y hy, zcot_apply a W y hy,
        show (c • W) ⟨y, hy⟩ = c • W ⟨y, hy⟩ from rfl, map_smul]
    · simp only [zcot, dif_neg hy, Pi.smul_apply]; simp
  funext x
  simp only [ZC, Pi.smul_apply]
  rw [hzw]
  exact codifferential_smul (d F) c (zcot a W) x.val
    (fun i k => by
      rw [zcot_apply_eq_zext]
      exact (contDiffAt_zext (smoothOnLift_component hW i k) x).differentiableAt (by simp))

private lemma ZC_ZD (a : ActualChart (U := U) (H := H)) (f : omega a → ℂ)
    (hf : SmoothOnLift a f) (x : omega a) :
    ZC a (ZD a f) x = HyperbolicChart.laplacian (d F) (zext a f) x.val := by
  have hmem : omega a ∈ 𝓝 x.val := (isOpen_omega a).mem_nhds x.2
  have hΨ : zcot a (ZD a f) = fun y : KPContCotangentActualOverlap.M F =>
      if hy : y ∈ omega a then HyperbolicChart.differential (d F) (zext a f) y else 0 := by
    funext y
    by_cases hy : y ∈ omega a
    · rw [zcot_apply a (ZD a f) y hy, ZD, LinearEquiv.symm_apply_apply, dif_pos hy]
    · simp [zcot, dif_neg hy]
  have heq : (fun y : KPContCotangentActualOverlap.M F => if hy : y ∈ omega a then
        HyperbolicChart.differential (d F) (zext a f) y else 0)
      =ᶠ[𝓝 x.val] HyperbolicChart.differential (d F) (zext a f) := by
    filter_upwards [hmem] with y hy
    exact dif_pos hy
  simp only [ZC, hΨ]
  rw [codifferential_congr (d F) heq]
  exact KPCompactGreen.GreenFlux.codifferential_differential_at (d F) (zext a f) x.val
    (contDiffAt_zext hf x)

private lemma ZD_ofReal_im (a : ActualChart (U := U) (H := H)) (η : omega a → ℝ)
    (hη : SmoothOnLift a η) (x : omega a) (i : Fin (d F)) (k : Fin 3) :
    (ZD a (fun y => (η y : ℂ)) x (i,k)).im = 0 := by
  have hd : DifferentiableAt ℝ (rext a η) x.val :=
    (contDiffAt_rext hη x).differentiableAt (by simp)
  simp only [ZD, CotangentLogCoframe.j_apply, zext_ofReal]
  exact differential_ofReal_im (d F) (rext a η) x.val hd i k

private lemma ZD_mul (a : ActualChart (U := U) (H := H)) (η : omega a → ℝ) (f : omega a → ℂ)
    (hη : SmoothOnLift a η) (hf : SmoothOnLift a f) (x : omega a) :
    ZD a (fun y => (η y : ℂ) * f y) x =
      (η x : ℂ) • ZD a f x + f x • ZD a (fun y => (η y : ℂ)) x := by
  have hdη : DifferentiableAt ℝ (rext a η) x.val := (contDiffAt_rext hη x).differentiableAt (by simp)
  have hdηc : DifferentiableAt ℝ (fun y => ((rext a η) y : ℂ)) x.val :=
    Complex.ofRealCLM.differentiableAt.comp x.val hdη
  have hdf : DifferentiableAt ℝ (zext a f) x.val := (contDiffAt_zext hf x).differentiableAt (by simp)
  have hze : zext a (fun y => (η y : ℂ) * f y) =
      (fun y => ((rext a η) y : ℂ)) * zext a f := by
    funext y; by_cases hy : y ∈ omega a <;> simp [zext, rext, hy]
  simp only [ZD]
  rw [hze, zext_ofReal,
    differential_mul (d F) (fun y => ((rext a η) y : ℂ)) (zext a f) x.val hdηc hdf,
    map_add, map_smul, map_smul]
  simp only [zext, rext, dif_pos x.2]

private lemma ZC_smul_mul (a : ActualChart (U := U) (H := H)) (η : omega a → ℝ)
    (W : omega a → E F) (hη : SmoothOnLift a η) (hW : SmoothOnLift a W) (x : omega a) :
    ZC a (fun y => (η y : ℂ) • W y) x =
      (η x : ℂ) * ZC a W x - ctr (ZD a (fun y => (η y : ℂ)) x) (W x) := by
  have hdη : DifferentiableAt ℝ (rext a η) x.val := (contDiffAt_rext hη x).differentiableAt (by simp)
  have hdφ : DifferentiableAt ℝ (zcplx a η) x.val :=
    Complex.ofRealCLM.differentiableAt.comp x.val hdη
  have hdΨ : ∀ i k, DifferentiableAt ℝ (fun q => zcot a W q i k) x.val := by
    intro i k
    rw [zcot_apply_eq_zext]
    exact (contDiffAt_zext (smoothOnLift_component hW i k) x).differentiableAt (by simp)
  have hφstar : ∀ q, star (zcplx a η q) = zcplx a η q := by
    intro q
    have hz : (zcplx a η q).im = 0 := by
      simp only [zcplx, rext]; split <;> simp
    rw [Complex.star_def, Complex.conj_eq_iff_im.mpr hz]
  have hArg : zcot a (fun y => (η y : ℂ) • W y)
      = fun q i k => star (zcplx a η q) * zcot a W q i k := by
    funext q i k
    by_cases hq : q ∈ omega a
    · rw [zcot_apply a (fun y => (η y : ℂ) • W y) q hq, zcot_apply a W q hq, map_smul]
      rw [show zcplx a η q = (η ⟨q, hq⟩ : ℂ) from by simp only [zcplx, rext, dif_pos hq]]
      rw [show star ((η ⟨q, hq⟩ : ℂ)) = (η ⟨q, hq⟩ : ℂ) from by
        rw [Complex.star_def, Complex.conj_eq_iff_im]; simp]
      simp only [Pi.smul_apply, smul_eq_mul]
    · simp only [zcot, dif_neg hq, zcplx, rext, dif_neg hq]; simp
  have hpair : HyperbolicChart.pairing (d F)
      (HyperbolicChart.differential (d F) (zcplx a η) x.val)
      (zcot a W x.val) = ctr (ZD a (fun y => (η y : ℂ)) x) (W x) := by
    have hA : ∀ i k, ((HyperbolicChart.differential (d F) (zcplx a η) x.val) i k).im = 0 := by
      intro i k
      exact differential_ofReal_im (d F) (rext a η) x.val hdη i k
    rw [show zcot a W x.val = fun i k => (W x) (i,k) from by
      funext i k
      rw [zcot_apply a W x.val x.2,
        show (⟨x.val, x.2⟩ : omega a) = x from Subtype.ext rfl]
      rfl]
    rw [pairing_eq_ctr' _ _ hA]
    simp only [ctr, ZD, zext_ofReal, CotangentLogCoframe.j_apply]
    rfl
  have hstar := KPCompactGreen.GreenFlux.codifferential_star_mul (d F) (zcplx a η)
    (zcot a W) x.val hdφ hdΨ
  rw [ZC, hArg, hstar, hpair, ZC]
  have h1 : star (zcplx a η x.val) = (η x : ℂ) := by
    have hz : (zcplx a η x.val).im = 0 := by
      simp only [zcplx, rext]; split <;> simp
    rw [Complex.star_def, Complex.conj_eq_iff_im.mpr hz]
    simp only [zcplx, rext, dif_pos x.2]
  rw [h1]

theorem coframe_calculus :
  let L : (a : ActualChart (U := U) (H := H)) → (omega a → ℂ) → KPContCotangentActualOverlap.M F → ℂ :=
    fun a f x => if hx : x ∈ omega a then f ⟨x, hx⟩ else 0
  let D : (a : ActualChart (U := U) (H := H)) → (omega a → ℂ) → omega a → E F :=
    fun a f x => CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (L a f) x.val)
  let C : (a : ActualChart (U := U) (H := H)) → (omega a → E F) → omega a → ℂ :=
    fun a W x => HyperbolicChart.codifferential (d F)
      (fun y => (CotangentLogCoframe.j (d F)).symm
        (if hy : y ∈ omega a then W ⟨y, hy⟩ else 0)) x.val
  let contract : E F → E F → ℂ :=
    fun v W => ∑ i : Fin (d F), ∑ k : Fin 3, v (i, k) * W (i, k)
  (∀ (a : ActualChart (U := U) (H := H)) (f g : omega a → ℂ),
    SmoothOnLift a f → SmoothOnLift a g →
    D a (f + g) = D a f + D a g) ∧
  (∀ (a : ActualChart (U := U) (H := H)) (c : ℂ) (f : omega a → ℂ),
    SmoothOnLift a f → D a (c • f) = c • D a f) ∧
  (∀ (a : ActualChart (U := U) (H := H)) (V W : omega a → E F),
    SmoothOnLift a V → SmoothOnLift a W →
    C a (V + W) = C a V + C a W) ∧
  (∀ (a : ActualChart (U := U) (H := H)) (c : ℂ) (W : omega a → E F),
    SmoothOnLift a W → C a (c • W) = c • C a W) ∧
  (∀ (a : ActualChart (U := U) (H := H)) (f : omega a → ℂ),
    SmoothOnLift a f → ∀ x : omega a,
    C a (D a f) x = HyperbolicChart.laplacian (d F) (L a f) x.val) ∧
  (∀ (a : ActualChart (U := U) (H := H)) (η : omega a → ℝ),
    SmoothOnLift a η → ∀ (x : omega a) (i : Fin (d F)) (k : Fin 3),
    (D a (fun y => (η y : ℂ)) x (i, k)).im = 0) ∧
  (∀ (a : ActualChart (U := U) (H := H)) (η : omega a → ℝ)
      (f : omega a → ℂ), SmoothOnLift a η → SmoothOnLift a f →
    ∀ x : omega a,
    D a (fun y => (η y : ℂ) * f y) x =
      (η x : ℂ) • D a f x + f x • D a (fun y => (η y : ℂ)) x) ∧
  (∀ (a : ActualChart (U := U) (H := H)) (η : omega a → ℝ)
      (W : omega a → E F), SmoothOnLift a η → SmoothOnLift a W →
    ∀ x : omega a,
    C a (fun y => (η y : ℂ) • W y) x =
      (η x : ℂ) * C a W x - contract (D a (fun y => (η y : ℂ)) x) (W x)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a f g hf hg; exact ZD_add a f g hf hg
  · intro a c f hf; exact ZD_smul a c f hf
  · intro a V W hV hW; exact ZC_add a V W hV hW
  · intro a c W hW; exact ZC_smul a c W hW
  · intro a f hf x; exact ZC_ZD a f hf x
  · intro a η hη x i k; exact ZD_ofReal_im a η hη x i k
  · intro a η f hη hf x; exact ZD_mul a η f hη hf x
  · intro a η W hη hW x; exact ZC_smul_mul a η W hη hW x

end DedekindZetaZeroFree.KPContActualSectorTestDifferentialDescentCalculus

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.FlatRightWordJets
section








noncomputable section
open scoped Classical NumberField Matrix

namespace DedekindZetaZeroFree.KPContinuation.ChamberFlatSource
namespace ChartMatrix

open KPAdelicCoverRestrictedProduct
open NumberField

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def diagonalUnit (x : ℂ) : ℂˣ := if h : x = 0 then 1 else Units.mk0 x h

def chartMatrix (x : Fin 3 → ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  KubotaRankTwo.n ℂ (x 0) * KubotaRankTwo.d ℂ (diagonalUnit (x 1)) 1 *
    KPStandardLocalRootLifts.lowerN ℂ (x 2)

theorem chartMatrix_val (x : Fin 3 → ℂ) (hx : x 1 ≠ 0) :
    (chartMatrix x).val = !![x 1 + x 0 * x 2, x 0; x 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chartMatrix, diagonalUnit, hx,
    KPStandardLocalRootLifts.lowerN, Matrix.mul_apply, Fin.sum_univ_two]

 def sectionTuple (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    RestrictedCover F ζ hζ :=
  ⟨fun v => match v with
    | Sum.inl w => KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (Matrix.GeneralLinearGroup.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (r w))
    | Sum.inr _ => 1,
    Filter.Eventually.of_forall (by intro v; cases v <;> simp [compact])⟩

private theorem tuple_prod (a : RestrictedCover F ζ hζ)
    (ha : ∀ q, a (Sum.inr q) = 1) :
    a = ((Finset.univ : Finset (InfinitePlace F)).toList.map
      (fun w => localToRestricted F ζ hζ (Sum.inl w) (a (Sum.inl w)))).prod := by
  apply RestrictedProduct.ext
  intro v
  change a v = (RestrictedProduct.evalMonoidHom _ v) _
  rw [map_list_prod, List.map_map]
  cases v with
  | inl w =>
    simp only [Function.comp_def, localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply]
    simp only [RestrictedProduct.evalMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply]
    have he : (fun x : InfinitePlace F => Pi.mulSingle (Sum.inl x) (a (Sum.inl x)) (Sum.inl w)) =
        fun x => if x = w then a (Sum.inl w) else 1 := by
      funext x
      by_cases h : x = w
      · subst x; simp
      · simp [Pi.mulSingle_apply, Sum.inl_injective.ne h, h]
    rw [he]
    rw [List.prod_map_eq_pow_single w _ (by intro x hx _; simp [hx])]
    rw [List.nodup_iff_count_le_one.mp (Finset.nodup_toList _) w |>.antisymm
      (Nat.succ_le_of_lt (List.count_pos_iff.mpr (by simp)))]
    simp
  | inr q =>
    simp [ha, localToRestricted, Function.comp_def, RestrictedProduct.coe_mulSingle_apply,
      Pi.mulSingle_apply]

private theorem sectionTuple_insertion
    (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ (sectionTuple F ζ hζ r)) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (r w)) := by
  rw [tuple_prod F ζ hζ (sectionTuple F ζ hζ r) (by intro q; rfl)]
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  exact (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2 r |>.symm

 def complexSectionHom (w : InfinitePlace F) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ →* KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) where
  toFun r := KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
    (Matrix.GeneralLinearGroup.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom r)
  map_one' := by simp [KPLocalCover.sectionMap]; rfl
  map_mul' := by
    intro r s
    change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ _
    congr 1
    · simp
    · simp [KPLocalChartTopology.complex_sigmaTwo_eq_one]

private theorem mapped_diagonalUnit (w : InfinitePlace F) (x : ℂ) :
    Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (diagonalUnit x) =
      (if h : x = 0 then (1 : (w.Completion)ˣ) else Units.mk0
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm x)
        (by
          intro hx
          apply h
          simpa using congrArg (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)) hx)) := by
  by_cases hx : x = 0
  · simp [diagonalUnit, hx]
  · simp only [diagonalUnit, hx, ↓reduceDIte]
    apply Units.ext; rfl

private theorem sectionTuple_right (x : KPGlobalResidualConstruction.ArchCoordinates F) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ
      (sectionTuple F ζ hζ (fun w => chartMatrix (x w)))) =
      KPGlobalResidualConstruction.archChart F ζ hζ x := by
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q => rfl
  | inl w =>
    change complexSectionHom F ζ hζ w (chartMatrix (x w)) = _
    simp only [chartMatrix, map_mul]
    congr 1
    · congr 1
      · simp [complexSectionHom, KPStandardLocalRootLifts.N, KPLocalCover.sectionMap]
        apply Matrix.GeneralLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.GeneralLinearGroup.map]
      · simp [complexSectionHom, KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
        rw [← mapped_diagonalUnit F ζ hζ w (x w 1)]
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]
    · simp [complexSectionHom, KPStandardLocalRootLifts.LowerN, KPLocalCover.sectionMap]
      apply Matrix.GeneralLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.map, KPStandardLocalRootLifts.lowerN]

theorem archChart_eq_insertion_chartMatrix
    (x : KPGlobalResidualConstruction.ArchCoordinates F) :
    KPGlobalResidualConstruction.archChart F ζ hζ x =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (chartMatrix (x w))) := by
  rw [← sectionTuple_right F ζ hζ x, sectionTuple_insertion F ζ hζ]

end ChartMatrix
end DedekindZetaZeroFree.KPContinuation.ChamberFlatSource

end

section

noncomputable section
open scoped Classical NumberField BigOperators Topology ContDiff Matrix Matrix.Norms.Operator

namespace DedekindZetaZeroFree.KPContinuation.ChamberFlatSource

namespace ChartMatrix

open KPAdelicCoverRestrictedProduct
open NumberField

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def chartCoordinates (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ :=
  ![M 0 1 / M 1 1, M.det / (M 1 1) ^ 2, M 1 0 / M 1 1]

theorem chartCoordinates_nonzero (M : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hM : M.val 1 1 ≠ 0) : chartCoordinates M.val 1 ≠ 0 := by
  simp only [chartCoordinates, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact div_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero M) (pow_ne_zero _ hM)

theorem chartCoordinates_reconstruct (M : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hM : M.val 1 1 ≠ 0) :
    Matrix.ProjGenLinGroup.mk (chartMatrix (chartCoordinates M.val)) =
      Matrix.ProjGenLinGroup.mk M := by
  have he : chartMatrix (chartCoordinates M.val) =
      M * Matrix.GeneralLinearGroup.scalar (Fin 2) ((Units.mk0 (M.val 1 1) hM)⁻¹) := by
    apply Matrix.GeneralLinearGroup.ext
    rw [chartMatrix_val _ (chartCoordinates_nonzero M hM)]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Units.val_inv_eq_inv_val, Units.val_mk0]
    all_goals simp [chartCoordinates, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.scalar]
    all_goals field_simp <;> ring
  rw [he, map_mul, Matrix.ProjGenLinGroup.mk_scalar, mul_one]

end ChartMatrix

open KPGlobalResidualConstruction
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private def flowMatrix (b : KPSmoothActualFlowData.B F) (t : ℝ)
    (v : NumberField.InfinitePlace F) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  KPSmoothActualFlowData.matrixExponential
    (KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = b then t else 0))
private def theta (b : KPSmoothActualFlowData.B F) (t : ℝ) : ArchCoordinates F :=
  fun v => ChartMatrix.chartCoordinates (flowMatrix F b t v).val
private theorem flowMatrix_zero (b : KPSmoothActualFlowData.B F) (v : NumberField.InfinitePlace F) :
    flowMatrix F b 0 v = 1 := by
  apply Units.ext
  change (NormedSpace.exp _) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [show KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = b then (0 : ℝ) else 0) = 0 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [KPSmoothActualFlowData.sl2Matrix]]
  exact NormedSpace.exp_zero
private theorem theta_zero (b : KPSmoothActualFlowData.B F) : theta F b 0 = archBase F := by
  funext v i
  rw [theta, flowMatrix_zero]
  fin_cases i <;> simp [ChartMatrix.chartCoordinates, archBase]
private theorem flowEntry_smooth (b : KPSmoothActualFlowData.B F)
    (v : NumberField.InfinitePlace F) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val i j) := by
  letI : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedSpace
  letI : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  let L : ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun t => KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = b then t else 0)
      map_add' := by intro x y; ext i j; fin_cases i <;> fin_cases j <;>
        simp [KPSmoothActualFlowData.sl2Matrix]; all_goals split_ifs <;> simp <;> ring
      map_smul' := by intro x y; ext i j; fin_cases i <;> fin_cases j <;>
        simp [KPSmoothActualFlowData.sl2Matrix]; all_goals split_ifs <;> simp <;> ring }
  let ev : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) Set.univ from fun _ _ => NormedSpace.exp_analytic _).contDiff
  exact ev.toContinuousLinearMap.contDiff.comp (he.comp L.toContinuousLinearMap.contDiff)

private theorem theta_smooth (b : KPSmoothActualFlowData.B F) :
    ContDiffAt ℝ (⊤ : ℕ∞) (theta F b) 0 := by
  apply contDiffAt_pi.mpr; intro v
  apply contDiffAt_pi.mpr; intro i
  have hc (i j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val i j) 0 :=
    (flowEntry_smooth F b v i j).contDiffAt
  have hn : (flowMatrix F b 0 v).val 1 1 ≠ 0 := by rw [flowMatrix_zero]; simp
  fin_cases i <;> simp only [theta, ChartMatrix.chartCoordinates, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val 0 1 / (flowMatrix F b t v).val 1 1) 0
    simpa only [div_eq_mul_inv] using! (hc 0 1).mul ((hc 1 1).inv hn)
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val.det / (flowMatrix F b t v).val 1 1 ^ 2) 0
    simp only [Matrix.det_fin_two]
    simpa only [div_eq_mul_inv] using! (((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).mul
      (((hc 1 1).pow 2).inv (pow_ne_zero _ hn))
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val 1 0 / (flowMatrix F b t v).val 1 1) 0
    simpa only [div_eq_mul_inv] using! (hc 1 0).mul ((hc 1 1).inv hn)
private theorem theta_chart (b : KPSmoothActualFlowData.B F) :
    ∀ᶠ t in nhds (0 : ℝ), KPGlobalResidualConstruction.archChart F ζ hζ (theta F b t) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t) := by
  have hn : ∀ᶠ t in nhds (0 : ℝ), ∀ v : NumberField.InfinitePlace F,
      (flowMatrix F b t v).val 1 1 ≠ 0 := by
    rw [Filter.eventually_all]
    intro v
    have hc : ContinuousAt (fun t => (flowMatrix F b t v).val 1 1) 0 :=
      (flowEntry_smooth F b v 1 1).continuous.continuousAt
    exact hc.eventually_ne (by rw [flowMatrix_zero]; simp)
  filter_upwards [hn] with t ht
  rw [ChartMatrix.archChart_eq_insertion_chartMatrix]
  congr 1
  funext v
  exact ChartMatrix.chartCoordinates_reconstruct (flowMatrix F b t v) (ht v)
private def chartProduct (p : ArchCoordinates F × ArchCoordinates F) : ArchCoordinates F := fun q =>
  ![p.1 q 0 + p.1 q 1 * p.2 q 0 / (1 + p.1 q 2 * p.2 q 0),
    p.1 q 1 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)^2,
    p.2 q 2 + p.1 q 2 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)]
private theorem chartProduct_base_right (x : ArchCoordinates F) :
    chartProduct F (x,archBase F) = x := by
  funext q i
  fin_cases i <;> simp [chartProduct, archBase]
private def transport (b : KPSmoothActualFlowData.B F) (p : ArchCoordinates F × ℝ) : ArchCoordinates F :=
  chartProduct F (p.1, theta F b p.2)
private def field (b : KPSmoothActualFlowData.B F) (x : ArchCoordinates F) : ArchCoordinates F :=
  fderiv ℝ (transport F b) (x,0) (0,1)
private theorem transport_zero (b : KPSmoothActualFlowData.B F) (x : ArchCoordinates F) :
    transport F b (x,0) = x := by
  simp [transport, theta_zero, chartProduct_base_right]
private theorem transport_smooth (b : KPSmoothActualFlowData.B F)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V)) (x : ArchCoordinates F) (hx : x ∈ V) :
    ContDiffAt ℝ (⊤ : ℕ∞) (transport F b) (x,0) := by
  have hpair : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ArchCoordinates F × ℝ => (p.1,theta F b p.2)) (x,0) :=
    contDiffAt_fst.prodMk ((theta_smooth F b).comp (x,0) contDiffAt_snd)
  exact (hμ.contDiffAt ((hVo.prod hVo).mem_nhds ⟨hx, by simpa [theta_zero] using hb⟩)).comp (x,0) hpair
private theorem field_smooth (b : KPSmoothActualFlowData.B F)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (field F b) V := by
  intro x hx
  have ht := transport_smooth F b V hVo hb hμ x hx
  have hd := (ht.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp x
    (contDiffAt_id.prodMk contDiffAt_const)
  exact (hd.clm_apply contDiffAt_const).contDiffWithinAt
private theorem transport_hasDeriv (b : KPSmoothActualFlowData.B F)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V)) (x : ArchCoordinates F) (hx : x ∈ V) :
    HasDerivAt (fun t => transport F b (x,t)) (field F b x) 0 := by
  have ht := (transport_smooth F b V hVo hb hμ x hx).differentiableAt (by simp)
  exact ht.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0))

section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem variable_jet_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E → ℂ) (n : ℕ) (d : Fin n → E → E)
    (x v : E) (hu : ContDiffAt ℝ (⊤ : ℕ∞) u x)
    (hd : ∀ i, DifferentiableAt ℝ (d i) x) :
    fderiv ℝ (fun y => iteratedFDeriv ℝ n u y (fun i => d i y)) x v =
      iteratedFDeriv ℝ (n+1) u x (Fin.cons v (fun i => d i x)) +
        ∑ i, iteratedFDeriv ℝ n u x (Function.update (fun i => d i x) i (fderiv ℝ (d i) x v)) := by
  have ht : DifferentiableAt ℝ (iteratedFDeriv ℝ n u) x :=
    (hu.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  have hh := (ht.hasFDerivAt.continuousMultilinearMap_apply (fun i => (hd i).hasFDerivAt)).fderiv
  rw [hh]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousMultilinearMap.apply_apply, ContinuousLinearMap.sum_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply]
  rw [iteratedFDeriv_succ_apply_left]
  simp
private def coordWord {ι : Type*} (fields : ι → E → E) : List ι → (E → ℂ) → E → ℂ
  | [], u => u
  | b :: w, u => fun x => fderiv ℝ (coordWord fields w u) x (fields b x)
private theorem coordWord_smooth {ι : Type*} (fields : ι → E → E) (U : Set E)
    (hU : IsOpen U) (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (w : List ι) (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordWord fields w u) U := by
  induction w with
  | nil => exact hu
  | cons b w ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply (hf b)
private def directionJet (t : Σ n : ℕ, Fin n → E → E) (u : E → ℂ) (x : E) : ℂ :=
  iteratedFDeriv ℝ t.1 u x (fun i => t.2 i x)
private theorem list_fderiv {α : Type*} (ts : List α) (f : α → E → ℂ) (x : E)
    (hf : ∀ t ∈ ts, DifferentiableAt ℝ (f t) x) :
    HasFDerivAt (fun y => (ts.map (fun t => f t y)).sum)
      (ts.map (fun t => fderiv ℝ (f t) x)).sum x := by
  induction ts with
  | nil => simpa using hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x
  | cons t ts ih =>
    exact ((hf t (by simp)).hasFDerivAt.fun_add
      (ih (fun r hr => hf r (by simp [hr]))))
private theorem coordWord_expansion {ι : Type*} (fields : ι → E → E) (U : Set E)
    (hU : IsOpen U) (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U) (w : List ι) :
    ∃ ts : List (Σ n : ℕ, Fin n → E → E),
      (∀ t ∈ ts, t.1 ≤ w.length ∧ ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (t.2 i) U) ∧
      ∀ u : E → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u U → ∀ x ∈ U,
        coordWord fields w u x = (ts.map (fun t => directionJet t u x)).sum := by
  induction w with
  | nil =>
    refine ⟨[⟨0, Fin.elim0⟩], ?_, ?_⟩
    · intro t ht; simp only [List.mem_singleton] at ht; subst t
      exact ⟨by simp, fun i => Fin.elim0 i⟩
    · intro u hu x hx; simp [coordWord, directionJet]
  | cons b w ih =>
    obtain ⟨ts, hts, heq⟩ := ih
    let expand : (Σ n : ℕ, Fin n → E → E) → List (Σ n : ℕ, Fin n → E → E) := fun t =>
      ⟨t.1+1, Fin.cons (fields b) t.2⟩ :: (List.finRange t.1).map (fun i =>
        ⟨t.1, Function.update t.2 i (fun x => fderiv ℝ (t.2 i) x (fields b x))⟩)
    refine ⟨ts.flatMap expand, ?_, ?_⟩
    · intro t ht
      obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨hn, hd⟩ := hts r hr
      simp only [expand, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨i, hi, rfl⟩
      · refine ⟨Nat.succ_le_succ hn, ?_⟩
        intro i; refine Fin.cases (hf b) (fun j => hd j) i
      · refine ⟨hn.trans (Nat.le_succ _), ?_⟩
        intro j
        by_cases h : j = i
        · subst j; simp only [Function.update_self]
          exact ((hd i).fderiv_of_isOpen hU (by simp)).clm_apply (hf b)
        · simpa only [Function.update_of_ne h] using hd j
    · intro u hu x hx
      have he : coordWord fields w u =ᶠ[nhds x]
          (fun y => (ts.map (fun t => directionJet t u y)).sum) :=
        Filter.Eventually.mono (hU.mem_nhds hx) (fun y hy => heq u hu y hy)
      simp only [coordWord]
      rw [he.fderiv_eq]
      have ht (t : Σ n : ℕ, Fin n → E → E) (hm : t ∈ ts) :
          DifferentiableAt ℝ (directionJet t u) x :=
        let huAt := hu.contDiffAt (hU.mem_nhds hx)
        let hjet : DifferentiableAt ℝ (iteratedFDeriv ℝ t.1 u) x :=
          (huAt.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
        (hjet.hasFDerivAt.continuousMultilinearMap_apply (fun i =>
          ((((hts t hm).2 i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)).differentiableAt
      rw [(list_fderiv ts (fun t => directionJet t u) x ht).fderiv]
      rw [show (ts.flatMap expand).map (fun t => directionJet t u x) =
          (ts.map (fun t => (expand t).map (fun r => directionJet r u x))).flatten by
        simp [List.flatMap, List.map_flatten, List.map_map, Function.comp_def]]
      rw [List.sum_flatten, List.map_map]
      rw [show ((ts.map (fun t => fderiv ℝ (directionJet t u) x)).sum) (fields b x) =
          (ts.map (fun t => fderiv ℝ (directionJet t u) x (fields b x))).sum by
        simpa only [List.map_map, Function.comp_def, ContinuousLinearMap.apply_apply] using
          map_list_sum (ContinuousLinearMap.apply ℝ ℂ (fields b x)) (ts.map (fun t => fderiv ℝ (directionJet t u) x))]
      congr 1
      apply List.map_congr_left
      intro t htmem
      change fderiv ℝ (fun y => iteratedFDeriv ℝ t.1 u y (fun i => t.2 i y)) x (fields b x) = _
      rw [variable_jet_derivative u t.1 t.2 x (fields b x)
        (hu.contDiffAt (hU.mem_nhds hx)) (fun i =>
          (((hts t htmem).2 i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
      simp only [expand, directionJet, List.map_cons, List.sum_cons, List.map_map,
        ← List.ofFn_eq_map, List.sum_ofFn]
      apply congrArg₂ (fun a b : ℂ => a + b)
      · congr 1; funext i; refine Fin.cases rfl (fun j => rfl) i
      · change _ = (List.map (fun r => iteratedFDeriv ℝ r.1 u x (fun i => r.2 i x))
          (List.ofFn (fun i : Fin t.1 => (⟨t.1, Function.update t.2 i
            (fun x => fderiv ℝ (t.2 i) x (fields b x))⟩ : Σ n : ℕ, Fin n → E → E)))).sum
        rw [List.map_ofFn, List.sum_ofFn]
        apply Finset.sum_congr rfl
        intro i hi
        congr 1; funext j
        by_cases h : j = i
        · subst j; simp
        · simp [h]

end Generic
private theorem literal_word_in_chart
    (φ : KPLiteralRaw.Flat F ζ hζ (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hVD : V ⊆ archDomain F)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V))
    (hprod : ∀ y ∈ V, ∀ x ∈ V, archChart F ζ hζ (chartProduct F (y,x)) =
      archChart F ζ hζ y * archChart F ζ hζ x)
    (w : List (KPSmoothActualFlowData.B F)) (s : ℂ) (g : KPLiteralRaw.G F ζ hζ) :
    ∀ x ∈ V,
      w.foldr (fun b v => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 v)
        (φ.val s) (g * archChart F ζ hζ x) =
      coordWord (field F) w (fun y => φ.val s (g * archChart F ζ hζ y)) x := by
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => φ.val s (g * archChart F ζ hζ y)) V :=
    (((φ.property.1 s).1.2.1 g)).mono hVD
  have hf := fun b => field_smooth F b V hVo hb hμ
  induction w with
  | nil => intro x hx; rfl
  | cons b w ih =>
    intro x hx
    let u := fun y => φ.val s (g * archChart F ζ hζ y)
    let q := coordWord (field F) w u
    have hq : ContDiffOn ℝ (⊤ : ℕ∞) q V := coordWord_smooth (field F) V hVo hf w u hu
    have hqt := ((hq.contDiffAt (hVo.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have htr := transport_hasDeriv F b V hVo hb hμ x hx
    have htr0 := transport_zero F b x
    have hder : HasDerivAt (fun t => q (transport F b (x,t)))
        (fderiv ℝ q x (field F b x)) 0 := by
      have hh := (show HasFDerivAt q (fderiv ℝ q x) (transport F b (x,0)) from htr0.symm ▸ hqt).comp_hasDerivAt 0 htr
      simpa only [htr0, Function.comp_def] using! hh
    have he : (fun t : ℝ =>
        w.foldr (fun b v => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 v)
          (φ.val s) ((g * archChart F ζ hζ x) *
            KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t)))
        =ᶠ[nhds 0] (fun t => q (transport F b (x,t))) := by
      have htV : ∀ᶠ t in nhds (0 : ℝ), theta F b t ∈ V :=
        (theta_smooth F b).continuousAt.eventually (by simpa [theta_zero] using hVo.mem_nhds hb)
      have hpV : ∀ᶠ t in nhds (0 : ℝ), transport F b (x,t) ∈ V :=
        htr.continuousAt.eventually (by simpa only [htr0] using (show ∀ᶠ y in nhds x, y ∈ V from hVo.mem_nhds hx))
      filter_upwards [theta_chart F ζ hζ b, htV, hpV] with t ht htV hpV
      rw [← ht, mul_assoc, ← hprod x hx (theta F b t) htV]
      exact ih (transport F b (x,t)) hpV
    change deriv _ 0 = fderiv ℝ q x (field F b x)
    rw [he.deriv_eq]
    exact hder.deriv

theorem actual_rightWord_jet_expansion_uniform
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : List (KPSmoothActualFlowData.B F)) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (j : Fin n → KPGlobalResidualConstruction.Jet F),
      (∀ i, (j i).1 ≤ w.length) ∧
      ∀ (φ : KPLiteralRaw.Flat F ζ hζ (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K)
        (s : ℂ) (g : KPLiteralRaw.G F ζ hζ),
        w.foldr (fun b v => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 v)
          (φ.val s) g =
            ∑ i, (a i : ℂ) * KPLiteralChamber.rightJet F ζ hζ (j i) (φ.val s) g := by
  obtain ⟨V, hVo, hb, hVD, hμ, hmaps, hprod, hthick, hcomm⟩ :=
    KPLiteralChamber.JointProfile.ArchChartProduct.actual_archChart_product F ζ hζ
  change ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V) at hμ
  change ∀ y ∈ V, ∀ x ∈ V, archChart F ζ hζ (chartProduct F (y,x)) =
    archChart F ζ hζ y * archChart F ζ hζ x at hprod
  obtain ⟨ts, hts, heq⟩ := coordWord_expansion (field F) V hVo
    (fun b => field_smooth F b V hVo hb hμ) w
  let j : Fin ts.length → Jet F := fun i =>
    ⟨(ts.get i).1, fun k => (ts.get i).2 k (archBase F)⟩
  refine ⟨ts.length, fun _ => 1, j, ?_, ?_⟩
  · intro i
    exact (hts (ts.get i) (List.get_mem ts i)).1
  · intro φ s g
    have hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => φ.val s (g * archChart F ζ hζ y)) V :=
      (((φ.property.1 s).1.2.1 g)).mono hVD
    have hword := literal_word_in_chart F ζ hζ φ V hVo hb hVD hμ hprod w s g (archBase F) hb
    rw [KPInterface.ResidueConstruction.Raw.archChart_base, mul_one] at hword
    rw [hword, heq _ hu _ hb]
    simp only [Complex.ofReal_one, one_mul, KPLiteralChamber.rightJet]
    change (ts.map (fun t => directionJet t (fun y => φ.val s (g * archChart F ζ hζ y)) (archBase F))).sum = _
    conv_lhs => rw [← List.ofFn_get ts, List.map_ofFn, List.sum_ofFn]
    rfl

end DedekindZetaZeroFree.KPContinuation.ChamberFlatSource

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.MovingCompactCharts
section






noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMovingCompact

open KPContinuation.ChamberFlatSource.ChartMatrix

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem continuous_chartMatrix :
    Continuous (fun x : {x : Fin 3 → ℂ // x 1 ≠ 0} => chartMatrix x.val) := by
  have hc (i : Fin 3) : Continuous (fun x : {x : Fin 3 → ℂ // x 1 ≠ 0} => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hval : Continuous (fun x : {x : Fin 3 → ℂ // x 1 ≠ 0} => (chartMatrix x.val).val) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    have he : (fun x : {x : Fin 3 → ℂ // x 1 ≠ 0} =>
        (chartMatrix x.val).val i j) =
        (fun x => (!![x.val 1 + x.val 0 * x.val 2, x.val 0; x.val 2, 1] :
          Matrix (Fin 2) (Fin 2) ℂ) i j) := by
      funext x
      rw [chartMatrix_val x.val x.property]
    change Continuous (fun x : {x : Fin 3 → ℂ // x 1 ≠ 0} => (chartMatrix x.val).val i j)
    rw [he]
    fin_cases i <;> fin_cases j <;> simp
    · exact (hc 1).add ((hc 0).mul (hc 2))
    · exact hc 0
    · exact hc 2
    · exact continuous_const
  apply Units.continuous_iff.mpr
  refine ⟨hval, ?_⟩
  change Continuous (fun x : {x : Fin 3 → ℂ // x 1 ≠ 0} => ((chartMatrix x.val)⁻¹).val)
  simp_rw [Matrix.GeneralLinearGroup.coe_inv]
  rw [continuous_iff_continuousAt]
  intro x
  apply (continuousAt_matrix_inv _ ?_).comp hval.continuousAt
  have he : (Ring.inverse : ℂ → ℂ) = Inv.inv := funext Ring.inverse_eq_inv
  rw [he]
  exact continuousAt_inv₀ (Matrix.GeneralLinearGroup.det_ne_zero (chartMatrix x.val))

theorem archChart_continuousOn
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    ContinuousOn (archChart F ζ hζ) (archDomain F) := by
  rw [continuousOn_iff_continuous_restrict]
  have hi := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1
  have he : (fun x : archDomain F => archChart F ζ hζ x.val) =
      (fun x => KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (chartMatrix (x.val w)))) := by
    funext x
    exact archChart_eq_insertion_chartMatrix F ζ hζ x.val
  change Continuous (fun x : archDomain F => archChart F ζ hζ x.val)
  rw [he]
  apply hi.comp
  apply continuous_pi
  intro w
  have hmk : Continuous (Matrix.ProjGenLinGroup.mk (n := Fin 2) (R := ℂ)) :=
    QuotientGroup.continuous_mk
  apply hmk.comp
  let ev : archDomain F → {x : Fin 3 → ℂ // x 1 ≠ 0} :=
    fun x => ⟨x.val w, x.property w⟩
  have hev : Continuous ev :=
    Continuous.subtype_mk ((continuous_apply w).comp
      (continuous_subtype_val : Continuous (fun x : archDomain F => x.val)))
      (fun x => x.property w)
  change Continuous (fun x : archDomain F => chartMatrix (ev x).val)
  exact continuous_chartMatrix.comp hev

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMovingCompact

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ChamberSeries.SpatialDifferentiation
section






noncomputable section
open scoped Classical NumberField Topology ContDiff BigOperators

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalChamberSpatialInsertion

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
 theorem basis_jet_norm_bound (n : ℕ) {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ E) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ,
      ‖L‖ ≤ A * ∑ t : Fin n → ι, ‖L (fun i => b (t i))‖ := by
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ →ₗ[ℝ]
      ((Fin n → ι) → ℂ) :=
    { toFun := fun L t => L (fun i => b (t i))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective ev := by
    intro L M h
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Basis.ext_multilinear (fun _ : Fin n => b)
    intro t
    exact congrFun h t
  let : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  let ec := ev.toContinuousLinearMap
  have hc := ev.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨A, hA⟩ := ec.antilipschitz_of_isEmbedding hc.isEmbedding
  refine ⟨A, A.coe_nonneg, fun L => ?_⟩
  calc
    ‖L‖ ≤ A * ‖ec L‖ := ec.bound_of_antilipschitz hA L
    _ ≤ A * ∑ t : Fin n → ι, ‖L (fun i => b (t i))‖ := by
      apply mul_le_mul_of_nonneg_left _ A.coe_nonneg
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
      intro t
      exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ t)

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open KPLiteralChamber
section PartialJet
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup H] [NormedSpace ℝ H]
open Filter Set

end PartialJet

open Filter Set
section LocalSeries
open Filter Set
variable {α E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {f : α → E → H} {v : ℕ → α → ℝ} {U : Set E}

end LocalSeries

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalChamberSpatialInsertion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.LocallyDiscretePoleLoci
section








section

noncomputable section
open scoped Classical Topology

namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ResidualChamberConstruction.CommonExceptional

theorem negative_order_union_locally_discrete_of_cleared_germs
    {X : Type*} (e : ℂ → X → ℂ) (Ω U : Set ℂ)
    (hlocal : ∀ s ∈ Ω,
      ∃ (r : ℝ) (n : ℕ) (c : ℂ → X → ℂ),
        0 < r ∧ Metric.ball s r ⊆ Ω ∧
        (∀ x, AnalyticOnNhd ℂ (fun z => c z x) (Metric.ball s r)) ∧
        (∀ z ∈ Metric.ball s r \ {s}, ∀ x,
          e z x = (z - s) ^ (-(n : ℤ)) * c z x))
    (hregular : ∀ x, AnalyticOnNhd ℂ (fun z => e z x) U) :
    (∀ s ∈ Ω, ∃ r : ℝ, 0 < r ∧
      ∀ z ∈ Metric.ball s r,
        z ∈ {w : ℂ | w ∈ Ω ∧ ∃ x, meromorphicOrderAt (fun v => e v x) w < 0} →
          z = s) ∧
    Disjoint {w : ℂ | w ∈ Ω ∧ ∃ x, meromorphicOrderAt (fun v => e v x) w < 0} U := by
  constructor
  ·
    intro s hs
    obtain ⟨r, n, c, hr, hsub, hc, heq⟩ := hlocal s hs
    refine ⟨r, hr, ?_⟩
    intro z hz hzN
    by_contra hzs
    obtain ⟨-, x, hx⟩ := hzN
    have hnb : Metric.ball s r \ {s} ∈ 𝓝 z := by
      rw [Set.sdiff_eq]
      exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz)
        ((isClosed_singleton.isOpen_compl).mem_nhds (by simpa using hzs))
    have hev : (fun v => e v x) =ᶠ[𝓝[≠] z]
        (fun v => (v - s) ^ (-(n : ℤ)) * c v x) := by
      filter_upwards [nhdsWithin_le_nhds hnb] with v hv
      exact heq v hv x
    have hzpow : AnalyticAt ℂ (fun v => (v - s) ^ (-(n : ℤ))) z :=
      (analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr hzs)
    have hcaz : AnalyticAt ℂ (fun v => c v x) z := hc x z hz
    have hmul : meromorphicOrderAt (fun v => (v - s) ^ (-(n : ℤ)) * c v x) z
        = meromorphicOrderAt (fun v => (v - s) ^ (-(n : ℤ))) z
          + meromorphicOrderAt (fun v => c v x) z := by
      simpa only [Pi.mul_def] using meromorphicOrderAt_mul (f := fun v => (v - s) ^ (-(n : ℤ)))
        (g := fun v => c v x) hzpow.meromorphicAt hcaz.meromorphicAt
    have hkey : 0 ≤ meromorphicOrderAt (fun v => e v x) z := by
      rw [meromorphicOrderAt_congr hev, hmul]
      exact add_nonneg hzpow.meromorphicOrderAt_nonneg hcaz.meromorphicOrderAt_nonneg
    exact absurd hx (not_lt.mpr hkey)
  ·
    rw [Set.disjoint_left]
    intro w hw hwU
    obtain ⟨-, x, hx⟩ := hw
    exact absurd hx (not_lt.mpr (hregular x w hwU).meromorphicOrderAt_nonneg)

end DedekindZetaZeroFree.KPGlobalResidualKernel.ResidualChamberConstruction.CommonExceptional

end

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ChamberAbsoluteConvergence
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def chamberIndex (c : KPChamberBruhatTwoCells.RationalQuotient F) : KPHeightSeries.P1 F :=
  chamberCosetIndex F c

theorem chamberHeightBound (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) (g : G F ζ hζ) :
    ∃ B : ℝ, ∀ c : KPChamberBruhatTwoCells.RationalQuotient F,
      ‖f.val s (rationalLift F ζ hζ (Quotient.out c) * g)‖ ≤
        B * KPHeightSeries.term (Projectivization.mulHeight (K := F))
          (2 / 3 + s.re) (chamberIndex F c) :=
  chamberCosetHeightBound F ζ hζ K hK f s hs g

theorem summable_of_chamberHeightBound {u : KPChamberBruhatTwoCells.RationalQuotient F → ℂ}
    {a : ℝ} (ha : 1 < a) {B : ℝ}
    (hB : ∀ c, ‖u c‖ ≤
      B * KPHeightSeries.term (Projectivization.mulHeight (K := F)) a (chamberIndex F c)) :
    Summable u := by
  have hsum := (KPHeightSeries.relativeHeight_summable_tail F a ha).1
  have hmaj : Summable (fun c : KPChamberBruhatTwoCells.RationalQuotient F =>
      B * KPHeightSeries.term (Projectivization.mulHeight (K := F)) a (chamberCosetIndex F c)) :=
    (hsum.comp_injective (chamberCosetIndex_injective F)).mul_left B
  exact Summable.of_norm (Summable.of_nonneg_of_le (fun c => norm_nonneg _) hB hmaj)

theorem chamberConvergence (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) (g : G F ζ hζ) :
    Summable (fun c : KPChamberBruhatTwoCells.RationalQuotient F =>
      f.val s (rationalLift F ζ hζ (Quotient.out c) * g)) := by
  have hexp : 1 < (2 : ℝ) / 3 + s.re := by linarith
  obtain ⟨B, hB⟩ := chamberHeightBound F ζ hζ K hK f s hs g
  exact summable_of_chamberHeightBound F hexp hB

end DedekindZetaZeroFree.KPLiteralExceptionalResidue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.RationalBorelQuotientMajorants
section






section

noncomputable section
open scoped Classical NumberField NNReal Topology
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {T : KPMsRationalCompactCrossPairing.ModelData F ζ hζ}
variable {D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (A : KPMsRationalCompactCrossPairing.RawCompactComparison F ζ hζ T D R P H)

private theorem normalized_mem
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (g : KPMsRationalCompactCrossPairing.G F ζ hζ) :
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
      ((KPMsFixedHaarDisintegration.radialSection F ζ hζ
        (H.disintegration (A.atlasLevel U)).radial.slot
        ⟨((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ),
          NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))⟩)⁻¹ * g) = 1 := by
  let B := (H.disintegration (A.atlasLevel U)).radial
  let r : KPMsFixedHaarDisintegration.Radius :=
    ⟨((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ),
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))⟩
  let t := KPGlobalTorusFunctionData.torusArchChart F ζ hζ
    (KPMsFixedHaarDisintegration.positiveSlots F B.slot r)
  have hd : KPGlobalTorusFunctionData.delta F ζ hζ t =
      KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g := by
    apply Units.ext
    apply NNReal.eq
    exact KPMsRationalCompactCrossPairing.compact_radialSection_delta B r
  change KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
    ((t⁻¹).val * g) = 1
  have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have h := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul
    F ζ hζ D (t⁻¹) 0 g
  rw [hN, mul_one] at h
  rw [h, map_inv, hd, inv_mul_cancel]

theorem source_radial_norm (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (s : ℂ) (r : KPMsFixedHaarDisintegration.Radius)
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ D)
    (g : KPMsRationalCompactCrossPairing.NormOne F ζ hζ D) :
    ‖(A.sourceFlat s f).val
      (KPMsFixedHaarDisintegration.radialSection F ζ hζ
        (H.disintegration (A.atlasLevel U)).radial.slot r * g.val)‖ =
      r.val ^ ((2 : ℝ) / 3 + s.re) * ‖A.fullSourceAngular f (Quotient.mk _ g)‖ := by
  rw [(KPMsRationalCompactCrossPairing.full_radial_angular_decomposition
    (A := A) U s r f 0 g).1, norm_mul]
  congr 1
  rw [KPGlobalExceptionalParameter.realLogPower, Complex.norm_exp,
    Real.rpow_def_of_pos r.property]
  simp [Complex.mul_re, mul_comm]

theorem source_iwasawa_norm_bound (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s g,
      ‖(A.sourceFlat s f).val g‖ ≤
        B * (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)) ^
          ((2 : ℝ) / 3 + s.re) := by
  letI := A.fullCompact
  let c : C(KPMsRationalCompactCrossPairing.FullOmega F ζ hζ D, ℂ) :=
    ⟨A.fullSourceAngular f, KPMsRationalCompactCrossPairing.actual_full_source_continuous A f⟩
  refine ⟨‖c‖, norm_nonneg _, ?_⟩
  intro s g
  let r : KPMsFixedHaarDisintegration.Radius :=
    ⟨((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ),
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))⟩
  let a := KPMsFixedHaarDisintegration.radialSection F ζ hζ
    (H.disintegration (A.atlasLevel U)).radial.slot r
  let k : KPMsRationalCompactCrossPairing.NormOne F ζ hζ D :=
    ⟨a⁻¹ * g, normalized_mem A U g⟩
  have hg : a * k.val = g := by dsimp [k]; group
  have hs := source_radial_norm A U s r f k
  rw [hg] at hs
  rw [hs]
  exact (mul_le_mul_of_nonneg_left (c.norm_coe_le_norm (Quotient.mk _ k))
    (Real.rpow_nonneg (le_of_lt r.property) _)).trans_eq (mul_comm _ _)
end DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm

end
end

section

noncomputable section
open scoped Classical NumberField NNReal
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm
open KPLiteralExceptionalResidue KPChamberHeight
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {T : KPMsRationalCompactCrossPairing.ModelData F ζ hζ}
variable {D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (A : KPMsRationalCompactCrossPairing.RawCompactComparison F ζ hζ T D R P H)

private theorem torus_root_upper (t : KPGlobalTorusFunctionData.E F ζ hζ)
    (x : KPAdeles F) :
    ∃ B : KPChamberHeight.AdelGL F, B 1 0 = 0 ∧
      Matrix.ProjGenLinGroup.mk B = coveredHeightProjection F ζ hζ
        (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) := by
  exact covered_torus_root_upper F ζ hζ t x

theorem source_actual_height_decay (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ D)
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : KPMsRationalCompactCrossPairing.G F ζ hζ,
      ‖(A.sourceFlat s f).val g‖ ≤ B * (KPChamberHeight.height F (actualBaseRowLine F)
        (coveredHeightProjection F ζ hζ g)) ^ (-2 * (2 / 3 + s.re)) := by
  obtain ⟨B, hB, hb⟩ := source_iwasawa_norm_bound A U f
  obtain ⟨m, M, hm, hmM, hdist⟩ := actualBaseRowHeight_compact_upper_bounds F ζ hζ D.K D.compact
  have hM : 0 < M := hm.trans_le hmM
  let a : ℝ := 2 / 3 + s.re
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hq : -2 * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) ha
  refine ⟨B * (M⁻¹) ^ (-2 * a), mul_nonneg hB (Real.rpow_nonneg (inv_nonneg.mpr hM.le) _), fun g => ?_⟩
  obtain ⟨t, x, k, hg⟩ := D.decomposition g
  obtain ⟨C, hC, hproj⟩ := torus_root_upper t x
  have hd := (hdist C k hC).2
  rw [hproj, ← map_mul, ← hg] at hd
  let h := KPChamberHeight.height F (actualBaseRowLine F) (coveredHeightProjection F ζ hζ g)
  let ht := KPChamberHeight.height F (actualBaseRowLine F)
    (coveredHeightProjection F ζ hζ (t.val * KPGlobalTorusFunctionData.N F ζ hζ x))
  have hh : 0 < h := height_pos F _ _
  have hht : 0 < ht := height_pos F _ _
  have hlow : M⁻¹ * h ≤ ht := (inv_mul_le_iff₀ hM).mpr hd
  have hpow : ht ^ (-2 * a) ≤ (M⁻¹ * h) ^ (-2 * a) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hM) hh) hlow hq
  have hdelta : (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) ^ a = ht ^ (-2 * a) := by
    rw [← actualBaseRowHeight_torus_root_modulus F ζ hζ t x]
    simpa only [Int.cast_neg, Int.cast_ofNat] using (Real.rpow_intCast_mul hht.le (-2) a).symm
  calc
    ‖(A.sourceFlat s f).val g‖ ≤ B * (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) ^ a := by
      have hn := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_formula F ζ hζ D t x k
      have he := hb s g
      rw [← hg] at hn
      simpa only [hn, a] using he
    _ = B * ht ^ (-2 * a) := by rw [hdelta]
    _ ≤ B * (M⁻¹ * h) ^ (-2 * a) := mul_le_mul_of_nonneg_left hpow hB
    _ = (B * (M⁻¹) ^ (-2 * a)) * h ^ (-2 * a) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hM.le) hh.le]; ring

end DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm

end
end

noncomputable section
open MeasureTheory
open scoped Classical NumberField NNReal
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def rationalEquiv : Matrix.ProjGenLinGroup (Fin 2) F ≃* KPRationalAdelicSplitting.RationalPGL2 F :=
  QuotientGroup.quotientMulEquivOfEq Matrix.GeneralLinearGroup.center_eq_range_scalar
@[simp] private theorem rationalEquiv_mk (m : Matrix.GeneralLinearGroup (Fin 2) F) :
    rationalEquiv F (Matrix.ProjGenLinGroup.mk m) = KPRationalAdelicSplitting.rationalPGLQuotient F m := by
  exact QuotientGroup.quotientMulEquivOfEq_mk _ m
@[simp] private theorem rationalEquiv_lift (g : Matrix.ProjGenLinGroup (Fin 2) F) :
    KPRationalAdelicSplitting.rationalPGLHom F ζ hζ (rationalEquiv F g) = KPLiteralRaw.rationalLift F ζ hζ g := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk m =>
    rw [rationalEquiv_mk, KPLiteralExceptionalResidue.rationalLift_eq_constructed]
    rfl

variable {T : KPMsRationalCompactCrossPairing.ModelData F ζ hζ}
variable {D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (A : KPMsRationalCompactCrossPairing.RawCompactComparison F ζ hζ T D R P H)

 theorem literal_compact_majorants
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re)
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ D)
    (C : Set (KPMsRationalCompactCrossPairing.G F ζ hζ)) (hC : IsCompact C) :
    ∃ b : KPChamberBruhatTwoCells.RationalQuotient F → ℝ, Summable b ∧ ∀ q g, g ∈ C →
      ‖(A.sourceFlat s f).val
        (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out q) * g)‖ ≤ b q := by
  obtain ⟨B, hB, hb⟩ := source_actual_height_decay A U f s hs
  obtain ⟨m, M, hm, hmM, hdist⟩ := KPChamberHeight.compact_uniform_height F
    ((KPLiteralExceptionalResidue.coveredHeightProjection F ζ hζ) '' C)
    (hC.image (KPLiteralExceptionalResidue.coveredHeightProjection_continuous F ζ hζ))
  obtain ⟨d, hd, hcompare⟩ := KPChamberHeight.height_one_compare F
  let a : ℝ := 2 / 3 + s.re
  have ha : 1 < a := by dsimp [a]; linarith
  let index := fun q => KPLiteralExceptionalResidue.chamberCosetIndex F q
  have hinj : Function.Injective index :=
    (KPLiteralExceptionalResidue.chamberCosetIndex_injective F).comp Function.injective_id
  refine ⟨fun q => (B * m ^ (-2 * a)) * KPHeightSeries.term Projectivization.mulHeight a (index q),
    ((KPHeightSeries.relativeHeight_summable_tail F a ha).1.comp_injective hinj).mul_left _, ?_⟩
  intro q g hg
  have hl : m * Projectivization.mulHeight (index q) ≤
      KPChamberHeight.height F
        (KPChamberHeight.bottomRow F (Quotient.out q))
        (KPLiteralExceptionalResidue.coveredHeightProjection F ζ hζ g) := by
    dsimp [index]
    rw [KPLiteralExceptionalResidue.chamberCosetIndex_mulHeight_out]
    exact (mul_le_mul_of_nonneg_left (hcompare _).2.1 hm.le).trans
      (hdist _ _ ⟨g, hg, rfl⟩).1
  have he := hb (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out q) * g)
  rw [KPLiteralExceptionalResidue.actualBaseRowHeight_rational_mul] at he
  have hp := Real.rpow_le_rpow_of_nonpos
    (mul_pos hm (Projectivization.mulHeight_pos (index q))) hl (show -2 * a ≤ 0 by linarith)
  refine he.trans ((mul_le_mul_of_nonneg_left hp hB).trans_eq ?_)
  rw [Real.mul_rpow hm.le (Projectivization.mulHeight_pos _).le]
  dsimp [KPHeightSeries.term, a]
  ring

end DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual

end

end
