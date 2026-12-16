-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0457
public import DZ436.P0481
public import DZ436.P0417
public import DZ436.P0336
public import DZ436.P0394
public import DZ436.P0331
public import DZ436.P0292
public import DZ436.P0454
public import DZ436.P0460
public import DZ436.P0321
public import DZ436.P0395
public import DZ436.P0468
public import DZ436.P0349
public import DZ436.P0388
public import DZ436.P0425
public import DZ436.P0385
public import Mathlib
public import DZ436.P0381

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspDivergence.SliceIdentity
section









section
noncomputable section
open MeasureTheory
open scoped Classical Topology

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice
open KPMeanZeroWeightedEnergy HyperbolicChart

private theorem arch_real (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  ext i <;> simp [arch, real]

 def realL (d : ℕ) : KPArch.Space d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := real d
    map_add' := by
      intro x y; ext ⟨i,k⟩; fin_cases k <;> simp [real]
    map_smul' := by
      intro a x; ext ⟨i,k⟩; fin_cases k <;> simp [real, Complex.real_smul] }

 def tauVec (d : ℕ) : KPArch.Space d := fun _ => (0, 1)

private theorem hasDerivAt_toArch {F : Type} [Field F] [NumberField F]
    (c : KPCuspCharts.Cross F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => KPCuspCharts.toArch F (c, s)) (tauVec (KPCuspLogShape.dimension F)) t := by
  rw [hasDerivAt_pi]
  intro i
  have h1 : HasDerivAt (fun s : ℝ => s + (c.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i) 1 t :=
    (hasDerivAt_id t).add_const _
  have h2 := (hasDerivAt_const (x := t) (c := (c.1 i))).prodMk h1
  simpa [KPCuspCharts.toArch, tauVec] using h2

private theorem realL_tauVec (d : ℕ) :
    realL d (tauVec d) = ∑ j : Fin d, coordinateVector d j 2 := by
  ext ⟨i,k⟩
  fin_cases k <;> simp [realL, real, tauVec, coordinateVector, PiLp.toLp_apply,
    Finset.sum_apply, Finset.sum_ite, Finset.mem_univ, PiLp.proj_apply]

private theorem hasDerivAt_gamma {F : Type} [Field F] [NumberField F]
    (c : KPCuspCharts.Cross F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, s)))
      (∑ j : Fin (KPCuspLogShape.dimension F), coordinateVector (KPCuspLogShape.dimension F) j 2) t := by
  have h := (realL (KPCuspLogShape.dimension F)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_toArch (F := F) c t)
  rwa [realL_tauVec] at h

private theorem re_sum' {n : ℕ} (z : Fin n → ℂ) : (∑ i, z i).re = ∑ i, (z i).re := by
  rw [← Complex.reCLM_apply, map_sum]
  simp

private theorem codiff_add_tang {F : Type} [Field F] [NumberField F]
    (W : Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F))
    (c : KPCuspCharts.Cross F) (t : ℝ) :
    (codifferential (KPCuspLogShape.dimension F) W
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, t)))).re +
      tangentialDivergence F W c t =
    ∑ i : Fin (KPCuspLogShape.dimension F),
      (2 * (W (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, t))) i 0).re -
        (∑ j : Fin (KPCuspLogShape.dimension F),
          (coordinateDerivative (KPCuspLogShape.dimension F) j 2 (fun q => W q i 0)
            (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, t)))).re) /
          (KPCuspLogShape.dimension F : ℝ)) := by
  rw [codifferential, tangentialDivergence]
  dsimp only
  rw [re_sum', ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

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

private theorem derivative_smoothAt (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coordinateDerivative d i k g) x := by
  exact (hg.fderiv_right (by simp)).clm_apply contDiffAt_const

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

private theorem u_arch_smoothAt {F : Type} [Field F] [NumberField F] {T : ℝ}
    (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (x : Space (KPCuspLogShape.dimension F))
    (hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Space (KPCuspLogShape.dimension F) =>
      (u (arch (KPCuspLogShape.dimension F) q) : ℂ)) x := by
  have hopen : IsOpen {z : KPArch.Space (KPCuspLogShape.dimension F) |
      T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z} :=
    isOpen_lt continuous_const (smooth_mean _).continuous
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((hu.contDiffAt (hopen.mem_nhds hx)).comp x (smooth_arch _).contDiffAt)

private theorem cutoffScalarFlux_component_smoothAt {F : Type} [Field F] [NumberField F] {T : ℝ}
    (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (a : ℝ → ℝ) (ha : CompactRadialTest T a)
    (x : Space (KPCuspLogShape.dimension F))
    (hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x))
    (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q => cutoffScalarFlux (KPCuspLogShape.dimension F) u a q i k) x := by
  have hg := u_arch_smoothAt u hu x hx
  have hd1 := differential_smoothAt _ _ x hg i k
  have haa : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Space (KPCuspLogShape.dimension F) =>
      (a (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
        (arch (KPCuspLogShape.dimension F) q)) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (ha.1.contDiffAt.comp x ((smooth_mean _).comp (smooth_arch _)).contDiffAt)
  simpa [cutoffScalarFlux, scalarDifferential] using haa.mul hd1

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice
open KPMeanZeroWeightedEnergy HyperbolicChart

theorem cutoff_scalar_codifferential_pointwise
    {F : Type} [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    {T : ℝ} (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (a : ℝ → ℝ) (ha : CompactRadialTest T a)
    (c : KPCuspCharts.Cross F) (t : ℝ) :
    (codifferential (KPCuspLogShape.dimension F)
      (cutoffScalarFlux (KPCuspLogShape.dimension F) u a)
      (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, t)))).re =
    -deriv (radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c) t +
      2 * (KPCuspLogShape.dimension F : ℝ) *
        radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t -
      tangentialDivergence F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t := by
  set W : Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F) :=
    cutoffScalarFlux (KPCuspLogShape.dimension F) u a with hWdef
  set x : Space (KPCuspLogShape.dimension F) :=
    real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, t)) with hxdef
  have hD : (KPCuspLogShape.dimension F : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hd)

  have hxmean : KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x) = t := by
    rw [hxdef, arch_real]
    exact KPCuspCharts.toArch_meanHeight F hd (c, t)
  have hmean_cont : Filter.Tendsto
      (fun q : Space (KPCuspLogShape.dimension F) =>
        KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
          (arch (KPCuspLogShape.dimension F) q)) (nhds x) (nhds t) := by
    rw [← hxmean]
    exact ((smooth_mean _).comp (smooth_arch _)).continuous.continuousAt

  have hterm (i : Fin (KPCuspLogShape.dimension F)) :
      HasDerivAt (fun s : ℝ =>
          (W (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, s))) i 0).re)
        (∑ j : Fin (KPCuspLogShape.dimension F),
          (coordinateDerivative (KPCuspLogShape.dimension F) j 2 (fun q => W q i 0) x).re) t := by
    by_cases hT : T < t
    · have hxT : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
          (arch (KPCuspLogShape.dimension F) x) := by rw [hxmean]; exact hT
      have hsm := cutoffScalarFlux_component_smoothAt u hu a ha x hxT i 0
      have hF : HasFDerivAt (fun q : Space (KPCuspLogShape.dimension F) => W q i 0)
          (fderiv ℝ (fun q : Space (KPCuspLogShape.dimension F) => W q i 0) x) x :=
        (hsm.differentiableAt (by simp)).hasFDerivAt
      have hγ := hasDerivAt_gamma (F := F) c t
      have hcomp := hF.comp_hasDerivAt t hγ
      have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
      have hgoal : Complex.reCLM ((fderiv ℝ
            (fun q : Space (KPCuspLogShape.dimension F) => W q i 0) x)
            (∑ j : Fin (KPCuspLogShape.dimension F),
              coordinateVector (KPCuspLogShape.dimension F) j 2)) =
          ∑ j : Fin (KPCuspLogShape.dimension F),
            (coordinateDerivative (KPCuspLogShape.dimension F) j 2 (fun q => W q i 0) x).re := by
        simp only [map_sum, Complex.reCLM_apply, coordinateDerivative]
      rw [hgoal] at hreal
      simpa [Function.comp_def, Complex.reCLM_apply] using hreal
    ·
      have ht_not : t ∉ tsupport a := fun h => hT (ha.2.2 h)
      have ha_ev : a =ᶠ[nhds t] 0 := notMem_tsupport_iff_eventuallyEq.mp ht_not
      have hcomp : (fun q : Space (KPCuspLogShape.dimension F) =>
          a (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
            (arch (KPCuspLogShape.dimension F) q))) =ᶠ[nhds x] 0 :=
        ha_ev.comp_tendsto hmean_cont
      have hWev : (fun q : Space (KPCuspLogShape.dimension F) => W q i 0) =ᶠ[nhds x] 0 := by
        filter_upwards [hcomp] with q hq
        rw [hWdef]; simp [cutoffScalarFlux, hq]
      have hfderiv : fderiv ℝ (fun q : Space (KPCuspLogShape.dimension F) => W q i 0) x = 0 := by
        rw [hWev.fderiv_eq]
        exact congrFun fderiv_zero x
      have hzero : ∀ j : Fin (KPCuspLogShape.dimension F),
          (coordinateDerivative (KPCuspLogShape.dimension F) j 2 (fun q => W q i 0) x).re = 0 := by
        intro j; simp [coordinateDerivative, hfderiv]
      have hsum : (∑ j : Fin (KPCuspLogShape.dimension F),
          (coordinateDerivative (KPCuspLogShape.dimension F) j 2 (fun q => W q i 0) x).re) = 0 := by
        simp [hzero]
      have hγcont : ContinuousAt
          (fun s : ℝ => real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, s))) t :=
        (hasDerivAt_gamma (F := F) c t).continuousAt
      have hWev' : (fun s : ℝ =>
          W (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, s))) i 0)
          =ᶠ[nhds t] 0 := hWev.comp_tendsto hγcont
      have hz : (fun s : ℝ =>
          (W (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, s))) i 0).re)
          =ᶠ[nhds t] 0 := by
        filter_upwards [hWev'] with s hs
        simp [hs]
      rw [hsum]
      exact hz.hasDerivAt_iff.mpr (hasDerivAt_const t 0)

  have hsumderiv : HasDerivAt (fun s : ℝ =>
        ∑ i : Fin (KPCuspLogShape.dimension F),
          (W (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, s))) i 0).re)
      (∑ i : Fin (KPCuspLogShape.dimension F), ∑ j : Fin (KPCuspLogShape.dimension F),
        (coordinateDerivative (KPCuspLogShape.dimension F) j 2 (fun q => W q i 0) x).re) t := by
    have h := HasDerivAt.sum (u := Finset.univ) (fun i _ => hterm i)
    have hfun : (fun s : ℝ => ∑ i : Fin (KPCuspLogShape.dimension F),
          (W (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, s))) i 0).re)
        = (∑ i : Fin (KPCuspLogShape.dimension F), fun s : ℝ =>
          (W (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, s))) i 0).re) := by
      funext s
      simp [Finset.sum_apply]
    rw [hfun]
    exact h
  have hderiv : deriv (radialCoefficient F W c) t =
      (∑ i : Fin (KPCuspLogShape.dimension F), ∑ j : Fin (KPCuspLogShape.dimension F),
        (coordinateDerivative (KPCuspLogShape.dimension F) j 2 (fun q => W q i 0) x).re) /
        (KPCuspLogShape.dimension F : ℝ) := by
    have hrad : HasDerivAt (radialCoefficient F W c)
        ((∑ i : Fin (KPCuspLogShape.dimension F), ∑ j : Fin (KPCuspLogShape.dimension F),
          (coordinateDerivative (KPCuspLogShape.dimension F) j 2 (fun q => W q i 0) x).re) /
          (KPCuspLogShape.dimension F : ℝ)) t := by
      unfold radialCoefficient
      exact hsumderiv.div_const _
    exact hrad.deriv

  have hmain : (codifferential (KPCuspLogShape.dimension F) W x).re +
      tangentialDivergence F W c t =
      -deriv (radialCoefficient F W c) t +
        2 * (KPCuspLogShape.dimension F : ℝ) * radialCoefficient F W c t := by
    rw [hderiv, codiff_add_tang W c t]
    rw [radialCoefficient]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_div]
    field_simp
    ring
  linarith [hmain]

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical Topology
namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice
open KPMeanZeroWeightedEnergy HyperbolicChart

private theorem arch_real_for_radialCoefficient (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  ext i <;> simp [arch, real]

 def radialCoefficientRealification (d : ℕ) : KPArch.Space d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := real d
    map_add' := by
      intro x y; ext ⟨i,k⟩; fin_cases k <;> simp [real]
    map_smul' := by
      intro a x; ext ⟨i,k⟩; fin_cases k <;> simp [real, Complex.real_smul] }

 def radialCoefficientHeightVector (d : ℕ) : KPArch.Space d := fun _ => (0, 1)

private theorem hasDerivAt_toArch_for_radialCoefficient {F : Type} [Field F] [NumberField F]
    (c : KPCuspCharts.Cross F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => KPCuspCharts.toArch F (c, s)) (radialCoefficientHeightVector (KPCuspLogShape.dimension F)) t := by
  rw [hasDerivAt_pi]
  intro i
  have h1 : HasDerivAt (fun s : ℝ => s + (c.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i) 1 t :=
    (hasDerivAt_id t).add_const _
  have h2 := (hasDerivAt_const (x := t) (c := (c.1 i))).prodMk h1
  simpa [KPCuspCharts.toArch, radialCoefficientHeightVector] using h2

private theorem radialCoefficientRealification_heightVector (d : ℕ) :
    radialCoefficientRealification d (radialCoefficientHeightVector d) = ∑ j : Fin d, coordinateVector d j 2 := by
  ext ⟨i,k⟩
  fin_cases k <;> simp [radialCoefficientRealification, real, radialCoefficientHeightVector, coordinateVector, PiLp.toLp_apply,
    Finset.sum_apply, Finset.sum_ite, Finset.mem_univ, PiLp.proj_apply]

private theorem hasDerivAt_realChart_for_radialCoefficient {F : Type} [Field F] [NumberField F]
    (c : KPCuspCharts.Cross F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, s)))
      (∑ j : Fin (KPCuspLogShape.dimension F), coordinateVector (KPCuspLogShape.dimension F) j 2) t := by
  have h := (radialCoefficientRealification (KPCuspLogShape.dimension F)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_toArch_for_radialCoefficient (F := F) c t)
  rwa [radialCoefficientRealification_heightVector] at h

private theorem contDiff_arch_for_radialCoefficient (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (arch d) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).contDiff.prodMk
       (EuclideanSpace.proj (𝕜 := ℝ) (i, (1 : Fin 3))).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff

private theorem contDiff_meanHeight_for_radialCoefficient (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (KPCuspLogShape.meanHeight d) := by
  unfold KPCuspLogShape.meanHeight
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i hi
  exact contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)

private theorem radial_eq_slice_deriv
    {F : Type} [Field F] [NumberField F] {T : ℝ}
    (hd : 0 < KPCuspLogShape.dimension F)
    (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (a : ℝ → ℝ) (c : KPCuspCharts.Cross F) (t : ℝ) (ht : T < t) :
    radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t =
      a t * deriv (fun v => u (KPCuspCharts.toArch F (c,v))) t /
        (KPCuspLogShape.dimension F : ℝ) := by
  let d := KPCuspLogShape.dimension F
  let x := real d (KPCuspCharts.toArch F (c,t))
  let g : Space d → ℂ := fun q => (u (arch d q) : ℂ)
  have hx : T < KPCuspLogShape.meanHeight d (arch d x) := by
    rw [arch_real_for_radialCoefficient, KPCuspCharts.toArch_meanHeight F hd]; exact ht
  have hu' : ContDiffAt ℝ (⊤ : ℕ∞) g x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((hu.contDiffAt ((isOpen_lt continuous_const (contDiff_meanHeight_for_radialCoefficient d).continuous).mem_nhds hx)).comp x
        (contDiff_arch_for_radialCoefficient d).contDiffAt)
  have hγ := hasDerivAt_realChart_for_radialCoefficient (F := F) c t
  have hcomp := (hu'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  have hr' : HasDerivAt (fun v => u (KPCuspCharts.toArch F (c,v)))
      (∑ i : Fin d, (coordinateDerivative d i 2 g x).re) t := by
    simpa [Function.comp_def, g, d, arch_real_for_radialCoefficient, Complex.reCLM_apply, map_sum,
      coordinateDerivative] using hr
  unfold radialCoefficient
  simp only [cutoffScalarFlux, scalarDifferential, differential, Fin.isValue,
    arch_real_for_radialCoefficient, KPCuspCharts.toArch_meanHeight F hd, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hr'.deriv, Finset.mul_sum]
  simp [d, x, g]

theorem cutoff_tangentialDivergence_crossAction_invariant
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
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (t : ℝ)
    (s : S) (c : KPCuspCharts.Cross F) :
    tangentialDivergence F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a)
        (G.crossAction s c) t =
      tangentialDivergence F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t := by
  by_cases ht : T < t
  · have hact (v : ℝ) : KPCuspSiegel.action F s.val (KPCuspCharts.toArch F (c,v)) =
        KPCuspCharts.toArch F (G.crossAction s c,v) := by
      obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
      rw [G.actual_action s A hA hc, G.crossAction_formula s A hA hc]
      rfl
    have huEq (v : ℝ) (hv : T < v) :
        u (KPCuspCharts.toArch F (G.crossAction s c,v)) =
          u (KPCuspCharts.toArch F (c,v)) := by
      apply hinv ⟨(G.crossAction s c,v), hv⟩ ⟨(c,v), hv⟩
      exact ⟨s, hact v⟩
    have huEv : (fun v => u (KPCuspCharts.toArch F (G.crossAction s c,v))) =ᶠ[nhds t]
        (fun v => u (KPCuspCharts.toArch F (c,v))) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with v hv
      exact huEq v hv
    have hrEv : radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a)
        (G.crossAction s c) =ᶠ[nhds t]
        radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with v hv
      rw [radial_eq_slice_deriv G.positive_dimension u hu a _ v hv,
        radial_eq_slice_deriv G.positive_dimension u hu a _ v hv]
      have he : (fun w => u (KPCuspCharts.toArch F (G.crossAction s c,w))) =ᶠ[nhds v]
          (fun w => u (KPCuspCharts.toArch F (c,w))) := by
        filter_upwards [isOpen_Ioi.mem_nhds hv] with w hw
        exact huEq w hw
      rw [he.deriv_eq]
    have hd := cutoff_scalar_codifferential_high_orbit_invariant G u hu hinv a ha
      ⟨(G.crossAction s c,t), ht⟩ ⟨(c,t), ht⟩ ⟨s, hact t⟩
    rw [cutoff_scalar_codifferential_pointwise G.positive_dimension u hu a ha,
      cutoff_scalar_codifferential_pointwise G.positive_dimension u hu a ha,
      hrEv.deriv_eq, hrEv.eq_of_nhds] at hd
    linarith
  · have hnot : t ∉ tsupport a := fun hm => ht (ha.2.2 hm)
    rw [cutoff_tangentialDivergence_eq_zero_of_notMem_tsupport G.positive_dimension u a _ t hnot,
      cutoff_tangentialDivergence_eq_zero_of_notMem_tsupport G.positive_dimension u a _ t hnot]

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical Topology ENNReal

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice
open KPMeanZeroWeightedEnergy HyperbolicChart
open KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

theorem cutoff_tangentialDivergence_integrable_integral_zero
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
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (t : ℝ) :
    Integrable (fun c =>
      tangentialDivergence F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t)
      ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) ∧
    (∫ c : KPCuspCharts.Cross F,
      tangentialDivergence F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t
      ∂((volume.prod G.shapeMeasure).restrict G.fundamentalDomain)) = 0 := by
  let W := cutoffScalarFlux (KPCuspLogShape.dimension F) u a
  let f : KPCuspCharts.Cross F → ℝ := fun c => tangentialDivergence F W c t
  have hg := cutoff_tangentialDivergence_contDiff (F := F) u hu a ha
  have hf : Continuous f := by
    have hp : Continuous (fun c : KPCuspCharts.Cross F => (c,t)) :=
      continuous_id.prodMk continuous_const
    have hh := hg.continuous.comp hp
    exact hh
  have hfi : ∀ (s : S) (c : KPCuspCharts.Cross F), f (G.crossAction s c) = f c :=
    cutoff_tangentialDivergence_crossAction_invariant G u hu hinv a ha t
  have hi := continuous_invariant_cross_integrable G f hf hfi
  refine ⟨hi, ?_⟩
  obtain ⟨A, B, hAm, hAb, hBm, hBb, hA, hB⟩ := actual_exact_comparison_rectangle G
  letI := G.haar_shapeMeasure
  have hr : ContDiff ℝ (⊤ : ℕ∞) (real (KPCuspLogShape.dimension F)) := by
    apply (contDiff_piLp 2).mpr
    intro ⟨i,k⟩
    fin_cases k
    · simpa [real, Function.comp_def] using Complex.reCLM.contDiff.comp
        (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
    · simpa [real, Function.comp_def] using Complex.imCLM.contDiff.comp
        (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
    · simpa [real, Function.comp_def] using contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)
  have hp : Continuous (fun c : KPCuspCharts.Cross F => (c,t)) :=
    continuous_id.prodMk continuous_const
  have harch := (KPCuspCharts.toArch_contDiff F).continuous.comp hp
  have hx := hr.continuous.comp harch
  have hw (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :=
    cutoff_flux_component_contDiff (KPCuspLogShape.dimension F) u hu a ha i k
  have hc (i j : Fin (KPCuspLogShape.dimension F)) : ContDiff ℝ (⊤ : ℕ∞)
      (coordinateDerivative (KPCuspLogShape.dimension F) j 2 (fun x => W x i 0)) :=
    ((hw i 0).fderiv_right (by simp)).clm_apply contDiff_const
  have hshape : Continuous (fun c => shapeDivergence F W c t) := by
    unfold shapeDivergence
    apply continuous_finsetSum
    intro i hi
    exact ((Complex.reCLM.contDiff.comp (hc i i)).sub
      ((ContDiff.sum fun j _ => Complex.reCLM.contDiff.comp (hc i j)).div_const _)).continuous.comp hx
  have hhor : Continuous (fun c => horizontalDivergence F W c t) := by
    have he : (fun c => horizontalDivergence F W c t) =
        fun c => f c - shapeDivergence F W c t := by
      funext c
      dsimp [f]
      rw [tangentialDivergence_eq_horizontal_add_shape]
      ring
    rw [he]
    exact hf.sub hshape
  have hrectBound := hAb.prod hBb
  have hshapeInt : IntegrableOn (fun c => shapeDivergence F W c t)
      (A ×ˢ B) (volume.prod G.shapeMeasure) :=
    (hshape.continuousOn.integrableOn_compact hrectBound.isCompact_closure).mono_set
      subset_closure
  have hhorInt : IntegrableOn (fun c => horizontalDivergence F W c t)
      (A ×ˢ B) (volume.prod G.shapeMeasure) :=
    (hhor.continuousOn.integrableOn_compact hrectBound.isCompact_closure).mono_set
      subset_closure
  have hhorZero : (∫ c in A ×ˢ B, horizontalDivergence F W c t
      ∂volume.prod G.shapeMeasure) = 0 := by
    have hhi := hhorInt
    unfold IntegrableOn at hhi
    rw [← Measure.prod_restrict] at hhi ⊢
    rw [integral_prod_symm _ hhi]
    simp only [W, cutoff_horizontalDivergence_integral_zero G u hu hinv a ha t A hAm hAb hA,
      integral_zero]
  have hshapeZero := cutoff_shapeDivergence_rectangle_integral_zero G u hu hinv a ha t
    A B hAm hAb hBm hBb hA hB
  have hz : (∫ c in A ×ˢ B, f c ∂volume.prod G.shapeMeasure) = 0 := by
    simp only [f, tangentialDivergence_eq_horizontal_add_shape]
    rw [integral_add hhorInt hshapeInt, hhorZero, hshapeZero, add_zero]
  letI : Countable F := (Module.finBasis ℚ F).repr.injective.countable
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Units.val_injective.countable
  letI : Countable (KPCuspArithmetic.PGL2 F) := Matrix.ProjGenLinGroup.mk_surjective.countable
  letI : Countable S := inferInstance
  letI := KPCuspCharts.homeomorphAction G.crossAction
  letI : MeasurableConstSMul S (KPCuspCharts.Cross F) :=
    ⟨fun s => (G.crossAction s).measurable⟩
  letI : SMulInvariantMeasure S (KPCuspCharts.Cross F) (volume.prod G.shapeMeasure) := by
    constructor
    intro s Z hZ
    change (volume.prod G.shapeMeasure) ((G.crossAction s) ⁻¹' Z) = _
    rw [← Measure.map_apply (G.crossAction s).measurable hZ, G.measure_invariant s]
  letI := G.finite_isotropy
  apply OrbitMultiplicity.integral_eq_zero (volume.prod G.shapeMeasure)
    G.isFundamentalDomain (hAm.prod hBm)
    (ENat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits) : ℝ≥0∞)
    _ _ (Filter.Eventually.of_forall (rectangle_orbit_multiplicity G A hA B hB))
    f hfi hi ((hhorInt.add hshapeInt).congr_fun (fun c _ => by
      exact (tangentialDivergence_eq_horizontal_add_shape W c t).symm) (hAm.prod hBm)) hz
  · simp only [ENat.card_eq_coe_natCard, ENNReal.coe_natCast]
    exact_mod_cast Nat.card_pos.ne'
  · rw [ENat.card_eq_coe_natCard]
    exact ENNReal.coe_ne_top

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical Topology

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice
open KPMeanZeroWeightedEnergy HyperbolicChart

private theorem contDiff_arch_for_cutoffFlux (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (arch d) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).contDiff.prodMk
       (EuclideanSpace.proj (𝕜 := ℝ) (i, (1 : Fin 3))).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff

private theorem contDiff_meanHeight_for_cutoffFlux (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (KPCuspLogShape.meanHeight d) := by
  unfold KPCuspLogShape.meanHeight
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i hi
  exact contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)

private theorem smooth_real (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (real d) := by
  apply (contDiff_piLp 2).mpr
  intro j
  rcases j with ⟨i, k⟩
  fin_cases k
  · simpa [real, Function.comp_def] using
      Complex.reCLM.contDiff.comp (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
  · simpa [real, Function.comp_def] using
      Complex.imCLM.contDiff.comp (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
  · simpa [real, Function.comp_def] using contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)

private theorem coordinateDerivative_contDiffAt_for_cutoffFlux (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coordinateDerivative d i k g) x := by
  exact (hg.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem differential_contDiffAt_for_cutoffFlux (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q => differential d g q i k) x := by
  have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Space d => (Real.exp (q (i,2)) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.contDiffAt.exp)
  fin_cases k
  · simpa [differential] using coordinateDerivative_contDiffAt_for_cutoffFlux d g x hg i 2
  · simpa [differential] using he.mul (coordinateDerivative_contDiffAt_for_cutoffFlux d g x hg i 0)
  · simpa [differential] using he.mul (coordinateDerivative_contDiffAt_for_cutoffFlux d g x hg i 1)

private theorem cutoffScalarFlux_smooth (d : ℕ) (u : KPArch.Space d → ℝ) {T : ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u {z | T < KPCuspLogShape.meanHeight d z})
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffScalarFlux d u a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : KPCuspLogShape.meanHeight d (arch d x) ∈ tsupport a
  · have hv : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => (u (arch d q) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((hu.contDiffAt ((isOpen_lt continuous_const (contDiff_meanHeight_for_cutoffFlux d).continuous).mem_nhds
          (ha.2.2 hx))).comp x (contDiff_arch_for_cutoffFlux d).contDiffAt)
    have hc : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : Space d => (a (KPCuspLogShape.meanHeight d (arch d x)) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((ha.1.comp ((contDiff_meanHeight_for_cutoffFlux d).comp (contDiff_arch_for_cutoffFlux d))).contDiffAt)
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro k
    simpa only [cutoffScalarFlux, scalarDifferential] using
      hc.mul (differential_contDiffAt_for_cutoffFlux d _ x hv i k)
  · have hmhc : Continuous (fun q : Space d => KPCuspLogShape.meanHeight d (arch d q)) :=
      ((contDiff_meanHeight_for_cutoffFlux d).comp (contDiff_arch_for_cutoffFlux d)).continuous
    have hh := (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto hmhc.continuousAt
    have hWz : cutoffScalarFlux d u a =ᶠ[nhds x] 0 := by
      filter_upwards [hh] with q hq
      change a (KPCuspLogShape.meanHeight d (arch d q)) = 0 at hq
      funext i k
      simp [cutoffScalarFlux, scalarDifferential, hq]
    exact contDiffAt_const.congr_of_eventuallyEq hWz

private theorem chart_smooth {F : Type} [Field F] [NumberField F] :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : KPCuspCharts.Coordinates F =>
      real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p)) :=
  (smooth_real _).comp ((KPCuspCharts.toArch_contDiff F).of_le (by simp))

theorem cutoff_radialCoefficient_regular
    {F : Type} [Field F] [NumberField F]
    {T : ℝ} (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) :
    Continuous (fun p : KPCuspCharts.Coordinates F =>
      radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) p.1 p.2) ∧
    Continuous (fun p : KPCuspCharts.Coordinates F =>
      deriv (radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) p.1)
        p.2) ∧
    ∀ c : KPCuspCharts.Cross F,
      Differentiable ℝ
        (radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c) := by
  let W : Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F) :=
    cutoffScalarFlux (KPCuspLogShape.dimension F) u a
  change Continuous (fun p : KPCuspCharts.Coordinates F => radialCoefficient F W p.1 p.2) ∧
    Continuous (fun p : KPCuspCharts.Coordinates F => deriv (radialCoefficient F W p.1) p.2) ∧
    ∀ c : KPCuspCharts.Cross F, Differentiable ℝ (radialCoefficient F W c)
  set R : KPCuspCharts.Coordinates F → ℝ := fun p =>
    radialCoefficient F W p.1 p.2 with hRdef
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := cutoffScalarFlux_smooth _ u hu a ha
  have hWchart : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPCuspCharts.Coordinates F =>
      W (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))) :=
    hW.comp chart_smooth
  have hR : ContDiff ℝ (⊤ : ℕ∞) R := by
    have hfun : R = fun p : KPCuspCharts.Coordinates F =>
        (∑ i : Fin (KPCuspLogShape.dimension F),
          (W (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p)) i 0).re) /
          (KPCuspLogShape.dimension F : ℝ) := by
      rw [hRdef]
      funext p
      simp [radialCoefficient]
    rw [hfun]
    apply ContDiff.div_const
    apply ContDiff.sum
    intro i _
    exact Complex.reCLM.contDiff.comp (contDiff_pi.mp (contDiff_pi.mp hWchart i) 0)
  refine ⟨hR.continuous, ?_, ?_⟩
  · have hderiv : (fun p : KPCuspCharts.Coordinates F =>
        deriv (radialCoefficient F W p.1) p.2) =
        fun p => fderiv ℝ R p (ContinuousLinearMap.inr ℝ (KPCuspCharts.Cross F) ℝ 1) := by
      funext p
      have hg : HasFDerivAt (fun t : ℝ => (p.1, t))
          (ContinuousLinearMap.inr ℝ (KPCuspCharts.Cross F) ℝ) p.2 :=
        hasFDerivAt_prodMk_right p.1 p.2
      have hcomp : HasFDerivAt (R ∘ (fun t : ℝ => (p.1, t)))
          ((fderiv ℝ R p).comp (ContinuousLinearMap.inr ℝ (KPCuspCharts.Cross F) ℝ)) p.2 :=
        (hR.differentiable (by simp) p).hasFDerivAt.comp p.2 hg
      have hfun2 : (R ∘ (fun t : ℝ => (p.1, t))) =
          radialCoefficient F W p.1 := by
        funext t
        rw [Function.comp_apply, hRdef]
      have h1 : deriv (radialCoefficient F W p.1) p.2
          = (fderiv ℝ R p) (ContinuousLinearMap.inr ℝ (KPCuspCharts.Cross F) ℝ 1) := by
        rw [← fderiv_apply_one_eq_deriv, ← hfun2, hcomp.fderiv]
        rfl
      exact h1
    rw [hderiv]
    exact (hR.continuous_fderiv (by simp)).clm_apply continuous_const
  · intro c
    have hc : (radialCoefficient F W c) = R ∘ (fun t : ℝ => (c, t)) := by
      funext t
      rw [Function.comp_apply, hRdef]
    rw [hc]
    exact (hR.differentiable (by simp)).comp (by fun_prop)

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice

end

end

section

noncomputable section
open MeasureTheory
open scoped Topology

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice

theorem finite_measure_integrable_deriv_of_compact_bounds
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ → ℝ)
    (hf : ∀ t, AEStronglyMeasurable (fun x => f x t) μ)
    (hdf : ∀ t, AEStronglyMeasurable (fun x => deriv (f x) t) μ)
    (hdiff : ∀ x, Differentiable ℝ (f x))
    (hbound : ∀ r s : ℝ, ∃ C : ℝ, ∀ x t, t ∈ Set.Icc r s →
      ‖f x t‖ ≤ C ∧ ‖deriv (f x) t‖ ≤ C)
    (t : ℝ) :
    Integrable (fun x => f x t) μ ∧
    Integrable (fun x => deriv (f x) t) μ ∧
    (∫ x, deriv (f x) t ∂μ) = deriv (fun v => ∫ x, f x v ∂μ) t := by
  obtain ⟨C, hC⟩ := hbound (t - 1) (t + 1)
  have ht : t ∈ Set.Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hint_f : Integrable (fun x => f x t) μ :=
    Integrable.of_bound (hf t) C (Filter.Eventually.of_forall fun x => (hC x t ht).1)
  obtain ⟨hint_d, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun v (x : X) => f x v) (F' := fun v (x : X) => deriv (f x) v)
    (x₀ := t) (s := Set.Icc (t - 1) (t + 1)) (bound := fun _ => C)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun v => hf v)
    hint_f
    (hdf t)
    (Filter.Eventually.of_forall fun a => fun v hv => (hC a v hv).2)
    (integrable_const C)
    (Filter.Eventually.of_forall fun a => fun v _ => (hdiff a v).hasDerivAt)
  exact ⟨hint_f, hint_d, hderiv.deriv.symm⟩

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical Topology

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice
open KPMeanZeroWeightedEnergy HyperbolicChart

 def archL (d : ℕ) : Space d →L[ℝ] KPArch.Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := arch d
    map_add' := by intro x y; ext i <;> simp [arch, Complex.add_re, Complex.add_im]; rfl
    map_smul' := by intro a x; ext i : 1; apply Prod.ext <;> simp [arch, Complex.real_smul]; apply Complex.ext <;> simp }

private lemma arch_real' (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  ext i <;> simp [real, arch]

private lemma continuous_meanHeight (d : ℕ) : Continuous (KPCuspLogShape.meanHeight d) := by
  unfold KPCuspLogShape.meanHeight
  fun_prop

private lemma radialCoefficient_cutoff_eq
    {F : Type} [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ) (a : ℝ → ℝ)
    (c : KPCuspCharts.Cross F) (t : ℝ) :
    radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t =
      a t * radialCoefficient F (scalarDifferential (KPCuspLogShape.dimension F) u) c t := by
  simp only [radialCoefficient, cutoffScalarFlux, arch_real', KPCuspCharts.toArch_meanHeight F hd,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Finset.mul_sum]
  ring

set_option maxHeartbeats 600000 in
private lemma radialCoefficient_scalarDifferential_eq
    {F : Type} [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F) {T : ℝ}
    (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (c : KPCuspCharts.Cross F) (t : ℝ) (ht : T < t) :
    radialCoefficient F (scalarDifferential (KPCuspLogShape.dimension F) u) c t =
      (deriv (fun s => (u (KPCuspCharts.toArch F (c,s)) : ℂ)) t).re /
        (KPCuspLogShape.dimension F : ℝ) := by
  let d := KPCuspLogShape.dimension F
  let x := real d (KPCuspCharts.toArch F (c,t))
  let v : Space d := ∑ i : Fin d, coordinateVector d i 2
  have hv (j : Fin d × Fin 3) : v j = if j.2 = 2 then 1 else 0 := by
    simp only [v, map_sum, coordinateVector, WithLp.ofLp_toLp]
    by_cases h : j.2 = 2
    · simp [Prod.ext_iff, h, eq_comm]
    · simp [Prod.ext_iff, h]
  have hcurve : (fun s => real d (KPCuspCharts.toArch F (c,s))) =
      fun s => real d (KPCuspCharts.toArch F (c,0)) + s • v := by
    funext s
    ext j
    rcases j with ⟨i,k⟩
    fin_cases k <;> simp [real, KPCuspCharts.toArch, hv, PiLp.add_apply, PiLp.smul_apply, add_comm]
  have hc : HasDerivAt (fun s => real d (KPCuspCharts.toArch F (c,s))) v t := by
    rw [hcurve]
    simpa using ((hasDerivAt_id t).smul_const v).const_add
      (real d (KPCuspCharts.toArch F (c,0)))
  have huAt : ContDiffAt ℝ (⊤ : ℕ∞) u (KPCuspCharts.toArch F (c,t)) :=
    hu.contDiffAt ((isOpen_lt continuous_const (continuous_meanHeight d)).mem_nhds
      (by change T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) _; rwa [KPCuspCharts.toArch_meanHeight F hd]))
  have hf : HasFDerivAt (fun q => (u (arch d q) : ℂ))
      (fderiv ℝ (fun q => (u (arch d q) : ℂ)) x) x := by
    apply DifferentiableAt.hasFDerivAt
    apply (Complex.ofRealCLM.differentiableAt).comp
    have hdAt : DifferentiableAt ℝ u (arch d x) := by
      simpa only [x, arch_real'] using huAt.differentiableAt (by simp)
    exact hdAt.comp x (archL d).differentiableAt
  have hcomp := hf.comp_hasDerivAt t hc
  have heq : (fun s => (u (arch d (real d (KPCuspCharts.toArch F (c,s)))) : ℂ)) =
      (fun s => (u (KPCuspCharts.toArch F (c,s)) : ℂ)) := by
    funext s; rw [arch_real']
  change HasDerivAt (fun s => (u (arch d (real d (KPCuspCharts.toArch F (c,s)))) : ℂ))
    ((fderiv ℝ (fun q => (u (arch d q) : ℂ)) x) v) t at hcomp
  rw [heq] at hcomp
  rw [hcomp.deriv]
  simp only [radialCoefficient, scalarDifferential, differential, Matrix.cons_val_zero,
    coordinateDerivative, v, map_sum, x, d]
  simp only [← Complex.reCLM_apply, map_sum]

private lemma bounded_on_height_interval
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (f : KPCuspCharts.Coordinates F → ℝ) (hf : Continuous f)
    (hi : ∀ p q, KPCuspCharts.totalRelation F S p q → f p = f q)
    (r s : ℝ) : ∃ C : ℝ, ∀ c t, t ∈ Set.Icc r s → ‖f (c,t)‖ ≤ C := by
  let d : KPCuspCharts.TotalQuotient F S → ℝ := Quotient.lift f hi
  have hd : Continuous d := Continuous.quotient_lift hf hi
  let g : KPCuspCharts.CrossQuotient F S × Set.Icc r s → ℝ :=
    fun p => d (G.radialPresentation (p.1, p.2.val))
  have hg : Continuous g := hd.comp (G.radialPresentation.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  letI := G.compact_cross
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C, ?_⟩
  intro c t ht
  have hx := hC (Quotient.mk _ c, ⟨t,ht⟩) (Set.mem_univ _)
  simpa [g, G.radialPresentation_formula, d] using hx

theorem cutoff_radialCoefficient_compact_height_bound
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
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (r s : ℝ) :
    ∃ C : ℝ, ∀ (c : KPCuspCharts.Cross F) (v : ℝ), v ∈ Set.Icc r s →
      ‖radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c v‖ ≤ C ∧
      ‖deriv (radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c)
        v‖ ≤ C := by
  let d := KPCuspLogShape.dimension F
  let W := cutoffScalarFlux d u a
  let R : KPCuspCharts.Cross F → ℝ → ℝ := radialCoefficient F W
  have hcross : ∀ c₁ c₂, KPCuspCharts.crossRelation F S c₁ c₂ → R c₁ = R c₂ := by
    intro c₁ c₂ hrel
    funext t
    have hfactor := radialCoefficient_cutoff_eq G.positive_dimension u a
    change radialCoefficient F (cutoffScalarFlux d u a) c₁ t =
      radialCoefficient F (cutoffScalarFlux d u a) c₂ t
    rw [hfactor, hfactor]
    by_cases ht : T < t
    · have heq : (fun v => (u (KPCuspCharts.toArch F (c₁,v)) : ℂ)) =ᶠ[nhds t]
          (fun v => (u (KPCuspCharts.toArch F (c₂,v)) : ℂ)) := by
        filter_upwards [Ioi_mem_nhds ht] with v hv
        have he := hinv ⟨(c₁,v),hv⟩ ⟨(c₂,v),hv⟩
          ((KPCuspCharts.highRelation_product F hF S D T _ _).mpr ⟨hrel,rfl⟩)
        exact congrArg (fun x : ℝ => (x : ℂ)) he
      rw [radialCoefficient_scalarDifferential_eq G.positive_dimension u hu c₁ t ht,
        radialCoefficient_scalarDifferential_eq G.positive_dimension u hu c₂ t ht,
        heq.deriv_eq]
    · have ha0 : a t = 0 := by
        by_contra hn
        exact ht (ha.2.2 (subset_tsupport a hn))
      simp only [ha0, zero_mul]
  have hRi : ∀ p q, KPCuspCharts.totalRelation F S p q →
      R p.1 p.2 = R q.1 q.2 := by
    intro p q hpq
    obtain ⟨hc, ht⟩ := (KPCuspCharts.totalRelation_product F hF S D p q).mp hpq
    rw [hcross p.1 q.1 hc, ht]
  have hDi : ∀ p q, KPCuspCharts.totalRelation F S p q →
      deriv (R p.1) p.2 = deriv (R q.1) q.2 := by
    intro p q hpq
    obtain ⟨hc, ht⟩ := (KPCuspCharts.totalRelation_product F hF S D p q).mp hpq
    rw [hcross p.1 q.1 hc, ht]
  obtain ⟨hR, hD, _⟩ := cutoff_radialCoefficient_regular u hu a ha
  obtain ⟨C₁, hC₁⟩ := bounded_on_height_interval G (fun p => R p.1 p.2) hR hRi r s
  obtain ⟨C₂, hC₂⟩ := bounded_on_height_interval G (fun p => deriv (R p.1) p.2) hD hDi r s
  refine ⟨max C₁ C₂, ?_⟩
  intro c v hv
  exact ⟨(hC₁ c v hv).trans (le_max_left _ _), (hC₂ c v hv).trans (le_max_right _ _)⟩

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical Topology

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice
open KPMeanZeroWeightedEnergy HyperbolicChart

theorem cutoff_radialCoefficient_integrable_deriv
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
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (t : ℝ) :
    Integrable (fun c =>
      radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t)
      ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) ∧
    Integrable (fun c =>
      deriv (radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c) t)
      ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) ∧
    (∫ c : KPCuspCharts.Cross F,
      deriv (radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c) t
      ∂((volume.prod G.shapeMeasure).restrict G.fundamentalDomain)) =
      deriv (radialMean G (cutoffScalarFlux (KPCuspLogShape.dimension F) u a)) t := by
  let μ := (volume.prod G.shapeMeasure).restrict G.fundamentalDomain
  have hfinite : IsFiniteMeasure μ := by
    letI := G.finite_sectionMeasure
    constructor
    have h := measure_lt_top G.sectionMeasure Set.univ
    rw [G.sectionMeasure_formula,
      Measure.map_apply measurable_quotient_mk'' MeasurableSet.univ] at h
    simpa [μ] using h
  letI := hfinite
  obtain ⟨hc, hdc, hd⟩ := cutoff_radialCoefficient_regular (F := F) u hu a ha
  have hc_slice (v : ℝ) : Continuous (fun c : KPCuspCharts.Cross F =>
      radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c v) :=
    hc.comp (f := fun c : KPCuspCharts.Cross F => (c, v))
      (continuous_id.prodMk continuous_const)
  have hdc_slice (v : ℝ) : Continuous (fun c : KPCuspCharts.Cross F =>
      deriv (radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c)
        v) := hdc.comp (f := fun c : KPCuspCharts.Cross F => (c, v))
      (continuous_id.prodMk continuous_const)
  exact finite_measure_integrable_deriv_of_compact_bounds μ
      (radialCoefficient F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a))
      (fun v => (hc_slice v).aestronglyMeasurable)
      (fun v => (hdc_slice v).aestronglyMeasurable) hd
      (cutoff_radialCoefficient_compact_height_bound G u hu hinv a ha) t

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical Topology

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration
open KPMeanZeroWeightedEnergy HyperbolicChart

theorem cutoff_scalar_codifferential_slice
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
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (t : ℝ) :
    (∫ c : KPCuspCharts.Cross F,
      (codifferential (KPCuspLogShape.dimension F)
        (cutoffScalarFlux (KPCuspLogShape.dimension F) u a)
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, t)))).re
      ∂((volume.prod G.shapeMeasure).restrict G.fundamentalDomain)) =
    -deriv (radialMean G (cutoffScalarFlux (KPCuspLogShape.dimension F) u a)) t +
      2 * (KPCuspLogShape.dimension F : ℝ) *
        radialMean G (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) t := by
  obtain ⟨hR, hR', hderiv⟩ :=
    Slice.cutoff_radialCoefficient_integrable_deriv G u hu hinv a ha t
  obtain ⟨hTan, hzero⟩ :=
    Slice.cutoff_tangentialDivergence_integrable_integral_zero G u hu hinv a ha t
  calc
    _ = ∫ c : KPCuspCharts.Cross F,
        (-deriv (Slice.radialCoefficient F
          (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c) t +
          2 * (KPCuspLogShape.dimension F : ℝ) *
            Slice.radialCoefficient F
              (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t -
          Slice.tangentialDivergence F
            (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t)
        ∂((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) := by
      apply integral_congr_ae
      filter_upwards [] with c
      exact Slice.cutoff_scalar_codifferential_pointwise
        G.positive_dimension u hu a ha c t
    _ = _ := by
      have hneg : Integrable (fun c =>
          -deriv (Slice.radialCoefficient F
            (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c) t)
          ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) := hR'.neg
      have hmul : Integrable (fun c => 2 * (KPCuspLogShape.dimension F : ℝ) *
          Slice.radialCoefficient F
            (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t)
          ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) := hR.const_mul _
      have hadd : Integrable (fun c =>
          -deriv (Slice.radialCoefficient F
            (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c) t +
            2 * (KPCuspLogShape.dimension F : ℝ) *
              Slice.radialCoefficient F
                (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t)
          ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) := hneg.add hmul
      rw [integral_sub hadd hTan, integral_add hneg hmul, integral_neg,
        integral_const_mul, hderiv, hzero, sub_zero]
      rfl

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration

end

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ArchimedeanBorelAndWeylValues
section








noncomputable section
open scoped NumberField Classical NNReal
open NumberField
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.ArchValue
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open _root_.DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality renaming arch_center → arch_center

theorem source_arch_character (z : KPGlobalTorusFunctionData.TorusArch F) :
    ∃ r : KPGlobalCenterRationalCharacter.R F ζ hζ,
      r.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ z ∧
      KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r =
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.nu F ζ hζ r.val) := by
  obtain ⟨c, hc, hχ⟩ := arch_center F ζ hζ z
  let r : KPGlobalCenterRationalCharacter.R F ζ hζ :=
    ⟨c.val, Subgroup.mem_sup_right c.property⟩
  refine ⟨r, hc, ?_⟩
  rw [KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ r 1 c (by simp [r])]
  exact hχ

theorem actual_arch_single_diagonal (w : InfinitePlace F) (y : ℂˣ) :
    KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
      (Function.update (fun _ => (1 : ℂ)) w (y : ℂ)) =
      KPRationalAdelicSplitting.pglA F ζ hζ
        (KPRationalAdelicSplitting.localIdele F (Sum.inl w)
          (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toMonoidHom y)) := by
  unfold KPGlobalTorusFunctionData.archDiagonalLift KPRationalAdelicSplitting.pglA
    KPRationalAdelicSplitting.A
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inl u =>
    by_cases hu : u = w
    · subst u
      simp [KPGlobalTorusFunctionData.archDiagonalTuple, KPRationalAdelicSplitting.ATuple,
        KPRationalAdelicSplitting.ACoordinates, KPRationalAdelicSplitting.localIdele,
        KPAdelicCoverRestrictedProduct.adeleEval, y.ne_zero]
      congr 1
      apply Units.ext
      change (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm (y : ℂ) =
          Pi.mulSingle w ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm (y : ℂ)) w
      simp
    · simp [KPGlobalTorusFunctionData.archDiagonalTuple, KPRationalAdelicSplitting.ATuple,
        KPRationalAdelicSplitting.ACoordinates, KPRationalAdelicSplitting.localIdele,
        KPAdelicCoverRestrictedProduct.adeleEval, hu]
      rw [← KPStandardLocalRootLifts.A_one F ζ hζ (Sum.inl u)]
      congr 1
      apply Units.ext
      change 1 = Pi.mulSingle w ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm (y : ℂ)) u
      simp [hu]
  | inr q =>
    simp [KPGlobalTorusFunctionData.archDiagonalTuple, KPRationalAdelicSplitting.ATuple,
      KPRationalAdelicSplitting.ACoordinates, KPRationalAdelicSplitting.localIdele,
      KPAdelicCoverRestrictedProduct.adeleEval]
    rw [← KPStandardLocalRootLifts.A_one F ζ hζ (Sum.inr q)]
    congr 1

theorem literal_arch_borel_covariance
    (K : Subgroup (KPLiteralRaw.G F ζ hζ))
    (f : KPLiteralRaw.Flat F ζ hζ K) (s : ℂ)
    (z : KPGlobalTorusFunctionData.TorusArch F)
    (hz : z ∈ KPGlobalTorusFunctionData.torusArchDomain F)
    (x : KPAdeles F) (g : KPLiteralRaw.G F ζ hζ) :
    f.val s (((KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val *
      KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalExceptionalParameter.realLogPower
        (∏ w : InfinitePlace F, ‖z w‖ ^ 2) (2 / 3 + s) * f.val s g := by
  obtain ⟨r, hr, hχ⟩ := source_arch_character F ζ hζ z
  have hc := (f.property.1 s).2 r x g
  rw [hr] at hc
  rw [hc, hχ]
  have hd : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : ℝ≥0) : ℝ)) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hν : (KPGlobalCenterRationalCharacter.positiveComplex
      (KPGlobalCenterRationalCharacter.nu F ζ hζ r.val) : ℂ) =
      (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : ℝ≥0) : ℝ) ^ (1 / 6 : ℝ) : ℝ) := by
    simp [KPGlobalCenterRationalCharacter.positiveComplex, KPGlobalCenterRationalCharacter.nu,
      KPGlobalCenterRationalCharacter.sixthPower]
  rw [hν, Real.rpow_def_of_pos hd, Complex.ofReal_exp]
  have hδ := KPGlobalTorusBorelNormTwistTransport.AnalyticInputs.delta_chart_formula F ζ hζ z hz
  rw [← hr] at hδ
  rw [← hδ]
  unfold KPGlobalExceptionalParameter.realLogPower
  rw [← hr, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem literal_single_arch_borel_covariance
    (K : Subgroup (KPLiteralRaw.G F ζ hζ))
    (f : KPLiteralRaw.Flat F ζ hζ K) (s : ℂ)
    (w : InfinitePlace F) (y : ℂˣ) (g : KPLiteralRaw.G F ζ hζ) :
    f.val s (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
      (Function.update (fun _ => (1 : ℂ)) w (y : ℂ)) * g) =
      KPGlobalExceptionalParameter.realLogPower (‖(y : ℂ)‖ ^ 2) (2 / 3 + s) *
        f.val s g := by
  have hz : Function.update (fun _ => (1 : ℂ)) w (y : ℂ) ∈
      KPGlobalTorusFunctionData.torusArchDomain F := by
    intro u
    by_cases hu : u = w
    · subst u; simp [y.ne_zero]
    · simp [Function.update_of_ne hu]
  have hc := literal_arch_borel_covariance F ζ hζ K f s _ hz 0 g
  have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have hp : (∏ u : InfinitePlace F,
      ‖Function.update (fun _ => (1 : ℂ)) w (y : ℂ) u‖ ^ 2) = ‖(y : ℂ)‖ ^ 2 := by
    rw [Finset.prod_eq_single w]
    · simp
    · intro u _ hu
      simp [Function.update_of_ne hu]
    · simp
  simpa only [KPGlobalTorusFunctionData.torusArchChart, hn, mul_one, hp] using hc

theorem literal_single_arch_weyl_value
    (K : Subgroup (KPLiteralRaw.G F ζ hζ))
    (f : KPLiteralRaw.Flat F ζ hζ K) (s : ℂ)
    (w : InfinitePlace F) (y : ℂˣ) (x : KPAdeles F) (g : KPLiteralRaw.G F ζ hζ) :
    f.val s (KPRationalAdelicSplitting.pglW F ζ hζ *
      KPGlobalTorusFunctionData.N F ζ hζ x *
      (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
        (Function.update (fun _ => (1 : ℂ)) w (y : ℂ)) * g)) =
      KPGlobalExceptionalParameter.realLogPower (‖(y : ℂ)‖ ^ 2) (-2 / 3 - s) *
        f.val s (KPRationalAdelicSplitting.pglW F ζ hζ *
          KPGlobalTorusFunctionData.N F ζ hζ
            (x * (↑((KPRationalAdelicSplitting.localIdele F (Sum.inl w)
              (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
                (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toMonoidHom y))⁻¹) :
                KPAdeles F)) * g) := by
  let a := KPRationalAdelicSplitting.localIdele F (Sum.inl w)
    (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toMonoidHom y)
  have ha := actual_arch_single_diagonal F ζ hζ w y
  have hn := KPRationalAdelicSplitting.quotient_upper_diagonal F ζ hζ x a
  change KPGlobalTorusFunctionData.N F ζ hζ x * KPRationalAdelicSplitting.pglA F ζ hζ a =
    KPRationalAdelicSplitting.pglA F ζ hζ a *
      KPGlobalTorusFunctionData.N F ζ hζ (x * (↑a⁻¹ : KPAdeles F)) at hn
  have ht : KPRationalAdelicSplitting.pglW F ζ hζ *
      KPGlobalTorusFunctionData.N F ζ hζ x *
      KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
        (Function.update (fun _ => (1 : ℂ)) w (y : ℂ)) =
      KPRationalAdelicSplitting.pglA F ζ hζ a⁻¹ *
        (KPRationalAdelicSplitting.pglW F ζ hζ *
          KPGlobalTorusFunctionData.N F ζ hζ (x * (↑a⁻¹ : KPAdeles F))) := by
    rw [ha]
    change _ * _ * KPRationalAdelicSplitting.pglA F ζ hζ a = _
    rw [mul_assoc, hn, ← mul_assoc,
      KPRationalAdelicSplitting.quotient_weyl_diagonal, mul_assoc]
  rw [← mul_assoc, ht, mul_assoc]
  have hai : KPRationalAdelicSplitting.pglA F ζ hζ a⁻¹ =
      KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
        (Function.update (fun _ => (1 : ℂ)) w (↑(y⁻¹) : ℂ)) := by
    have hh := actual_arch_single_diagonal F ζ hζ w y⁻¹
    simpa only [a, KPRationalAdelicSplitting.localIdele, map_inv] using hh.symm
  rw [hai, literal_single_arch_borel_covariance]
  congr 1
  have hi : ‖((y⁻¹ : ℂˣ) : ℂ)‖ ^ 2 = (‖(y : ℂ)‖ ^ 2)⁻¹ := by
    simp [norm_inv, inv_pow]
  rw [hi]
  unfold KPGlobalExceptionalParameter.realLogPower
  rw [Real.log_inv]
  congr 1
  push_cast
  ring
end DedekindZetaZeroFree.CompactPeriodAnalyticity.ArchValue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Genuineness
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.ResidueAutomorphy
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem eisenstein_genuine (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ) (hs : (1 : ℝ) / 3 < s.re)
    (ε : rootsOfUnity 3 F) (g : G F ζ hζ) :
    eisenstein F ζ hζ K f s
        (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * g) =
      (KPGlobalTorusFunctionData.iota F ζ hζ ε : ℂ) *
        eisenstein F ζ hζ K f s g := by
  let z := KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε
  let r : R F ζ hζ := ⟨z.val, Subgroup.mem_sup_right z.property⟩
  have hr : r.val.val = KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε :=
    KPGlobalCenterRationalCharacter.centralRoot_formula F ζ hζ ε
  have hl : KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r =
      KPGlobalTorusFunctionData.iota F ζ hζ ε :=
    KPGlobalCenterRationalCharacter.lambdaR_genuine F ζ hζ ε r rfl
  have hp : KPGlobalTorusFunctionData.p F ζ hζ r.val = 1 := by
    have hker : KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε ∈
        (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).ker := by
      rw [← KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ]
      exact ⟨ε, rfl⟩
    have hproj : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ r.val.val = 1 := by
      rw [hr]
      exact MonoidHom.mem_ker.mp hker
    unfold KPGlobalTorusFunctionData.p
    have ht : ((KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).restrict
        (fun t ht => ht)) r.val =
          (1 : KPGlobalTorusFunctionData.ordinaryTorus F) := Subtype.ext hproj
    change KPGlobalTorusFunctionData.torusRatio F _ = 1
    rw [ht, map_one]
  have hd : KPGlobalTorusFunctionData.delta F ζ hζ r.val = 1 := by
    change KPGlobalTorusFunctionData.ideleAbs F (KPGlobalTorusFunctionData.p F ζ hζ r.val) = 1
    rw [hp, map_one]
  have hv (a : G F ζ hζ) : f.val s
      (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * a) =
      (KPGlobalTorusFunctionData.iota F ζ hζ ε : ℂ) * f.val s a := by
    have h := (f.property.1 s).2 r 0 a
    have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
      (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
    simpa [hr, hd, hl, hn, KPGlobalExceptionalParameter.realLogPower] using h
  unfold eisenstein
  rw [← tsum_mul_left]
  apply tsum_congr
  intro c
  have hcentral := Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩)
    (rationalLift F ζ hζ (Quotient.out c))
  rw [← mul_assoc, hcentral, mul_assoc, hv]

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.ResidueAutomorphy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Automorphy.RationalAndGenuineCovariance
section








noncomputable section
open scoped Topology
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.ResidueAutomorphy

theorem clearing_value_eq_on (A B a b : ℂ → ℂ) (c : ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (hconn : IsConnected U)
    (hV : IsOpen V) (hne : V.Nonempty) (hVU : V ⊆ U)
    (hA : MeromorphicOn A U) (hB : MeromorphicOn B U)
    (hagree : ∀ s ∈ V, A s = c * B s)
    (ra rb : ℝ) (hra : 0 < ra) (hrb : 0 < rb)
    (hball : Metric.ball (0 : ℂ) ra ⊆ U)
    (ha : AnalyticOnNhd ℂ a (Metric.ball (0 : ℂ) ra))
    (hb : AnalyticOnNhd ℂ b (Metric.ball (0 : ℂ) rb))
    (hca : ∀ s ∈ Metric.ball (0 : ℂ) ra, s ≠ 0 → a s = s * A s)
    (hcb : ∀ s ∈ Metric.ball (0 : ℂ) rb, s ≠ 0 → b s = s * B s) :
    a 0 = c * b 0 := by
  obtain ⟨z, hz⟩ := hne
  have hmul : MeromorphicOn (fun s => c * B s) U :=
    (MeromorphicOn.const c).mul hB
  have hzEq : A =ᶠ[𝓝[≠] z] (fun s => c * B s) :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hV.mem_nhds hz)).mono
      (fun s hs => hagree s hs)
  have hzTop : meromorphicOrderAt (A - fun s => c * B s) z = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hzEq] with s hs
    simpa using sub_eq_zero.mpr hs
  have h0U : (0 : ℂ) ∈ U := hball (by simpa using hra)
  have h0Top := (hA.sub hmul).meromorphicOrderAt_eq_top_of_isPreconnected
    hconn.isPreconnected (hVU hz) h0U hzTop
  have hEq : A =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => c * B s) := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp h0Top] with s hs
    exact sub_eq_zero.mp hs
  have hma : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ Metric.ball (0 : ℂ) ra :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.isOpen_ball.mem_nhds (by simpa using hra))
  have hmb : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ Metric.ball (0 : ℂ) rb :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.isOpen_ball.mem_nhds (by simpa using hrb))
  have hab : a =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => c * b s) := by
    filter_upwards [hEq, hma, hmb, self_mem_nhdsWithin] with s hs hsa hsb hs0
    have hne0 : s ≠ 0 := by simpa using hs0
    rw [hca s hsa hne0, hcb s hsb hne0, hs]
    ring
  exact (((ha 0 (by simpa using hra)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (continuousAt_const.mul (hb 0 (by simpa using hrb)).continuousAt)).mp hab).eq_of_nhds

open scoped NumberField Classical
open NumberField MeasureTheory ValuativeRel KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem residue_covariance (K : Subgroup (G F ζ hζ))
    (E cleared : Flat F ζ hζ K → ℂ → Functions F ζ hζ)
    (hGerm : ExceptionalGerm F ζ hζ K E cleared) (f : Flat F ζ hζ K)
    (g₁ g₂ : G F ζ hζ) (c : ℂ)
    (hchamber : ∀ s : ℂ, (1 : ℝ) / 3 < s.re →
      eisenstein F ζ hζ K f s g₁ = c * eisenstein F ζ hζ K f s g₂) :
    cleared f 0 g₁ = c * cleared f 0 g₂ := by
  obtain ⟨U, r, hU, hconn, hchamberU, hr, hball, hmer, hclear, hanal⟩ := hGerm.2 f
  refine clearing_value_eq_on (fun s => E f s g₁) (fun s => E f s g₂)
    (fun s => cleared f s g₁) (fun s => cleared f s g₂) c U
    {s : ℂ | (1 : ℝ) / 3 < s.re} hU hconn
    (isOpen_lt continuous_const Complex.continuous_re)
    ⟨1, by norm_num⟩ hchamberU (hmer g₁) (hmer g₂)
    ?_ r r hr hr hball (hanal g₁) (hanal g₂) ?_ ?_
  · intro s hs
    rw [hGerm.1 f s hs g₁, hGerm.1 f s hs g₂]
    exact hchamber s hs
  · intro s hs hne
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hclear s hs hne) g₁
  · intro s hs hne
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hclear s hs hne) g₂

theorem residue_rational (K : Subgroup (G F ζ hζ))
    (E cleared : Flat F ζ hζ K → ℂ → Functions F ζ hζ)
    (hGerm : ExceptionalGerm F ζ hζ K E cleared) (f : Flat F ζ hζ K)
    (γ : Matrix.ProjGenLinGroup (Fin 2) F) (g : G F ζ hζ) :
    cleared f 0 (rationalLift F ζ hζ γ * g) = cleared f 0 g := by
  simpa using residue_covariance F ζ hζ K E cleared hGerm f
    (rationalLift F ζ hζ γ * g) g 1 (by
      intro s hs
      simpa using eisenstein_rational F ζ hζ K f s hs γ g)

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.ResidueAutomorphy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Cusps.RadialCoercivity
section






namespace DedekindZetaZeroFree.KPRadialCoercivity

open MeasureTheory Filter
open scoped ContDiff

noncomputable section

def density (d t : ℝ) : ℝ := Real.exp (-2 * d * t)

def weightedMass (d : ℝ) (v : ℝ → ℂ) : ℝ :=
  ∫ t : ℝ, density d t * ‖v t‖ ^ 2

def mass (w : ℝ → ℂ) : ℝ := ∫ t : ℝ, ‖w t‖ ^ 2

def conjugate (d : ℝ) (v : ℝ → ℂ) (t : ℝ) : ℂ :=
  Real.exp (-d * t) • v t

def undoConjugation (d : ℝ) (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  Real.exp (d * t) • w t

def weightedEnergy (d : ℝ) (a e : ℝ → ℝ) (v : ℝ → ℂ) : ℝ :=
  ∫ t : ℝ, density d t *
    (d⁻¹ * ‖deriv v t‖ ^ 2 + (a t - e t) * ‖v t‖ ^ 2)

def conjugatedEnergy (d : ℝ) (a e : ℝ → ℝ) (w : ℝ → ℂ) : ℝ :=
  ∫ t : ℝ, d⁻¹ * ‖deriv w t‖ ^ 2 + (d + a t - e t) * ‖w t‖ ^ 2

private lemma density_mul_exp_sq (d t : ℝ) :
    density d t * (Real.exp (d * t)) ^ 2 = 1 := by
  have hc2 : (Real.exp (d * t)) ^ 2 = Real.exp (2 * (d * t)) := by
    rw [sq, ← Real.exp_add]
    rw [show d * t + d * t = 2 * (d * t) by ring]
  rw [density, hc2, ← Real.exp_add]
  rw [show -2 * d * t + 2 * (d * t) = 0 by ring, Real.exp_zero]

private lemma deriv_undoConjugation (d : ℝ) (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w) (t : ℝ) :
    deriv (undoConjugation d w) t = Real.exp (d * t) • (d • w t + deriv w t) := by
  have hlin : HasDerivAt (fun s : ℝ => Real.exp (d * s)) (Real.exp (d * t) * d) t :=
    (Real.hasDerivAt_exp (d * t)).comp t (hasDerivAt_const_mul (x := t) d)
  have hw' : HasDerivAt w (deriv w t) t := (hw.differentiable (by simp) t).hasDerivAt
  have hsmul := hlin.smul hw'
  change deriv ((fun s : ℝ => Real.exp (d * s)) • w) t =
    Real.exp (d * t) • (d • w t + deriv w t)
  rw [hsmul.deriv, smul_add, smul_smul, add_comm]

private lemma integrand_identity (d : ℝ) (hd : d ≠ 0) (a e : ℝ → ℝ)
    (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w) (t : ℝ) :
    density d t *
        (d⁻¹ * ‖deriv (undoConjugation d w) t‖ ^ 2 +
          (a t - e t) * ‖undoConjugation d w t‖ ^ 2) =
      (d⁻¹ * ‖deriv w t‖ ^ 2 + (d + a t - e t) * ‖w t‖ ^ 2) +
        2 * inner ℝ (w t) (deriv w t) := by
  have hderiv := deriv_undoConjugation d w hw t
  have hcpos : 0 < Real.exp (d * t) := Real.exp_pos _
  have hnorm1 : ‖deriv (undoConjugation d w) t‖ ^ 2 =
      (Real.exp (d * t)) ^ 2 * ‖d • w t + deriv w t‖ ^ 2 := by
    rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
    ring
  have hnorm2 : ‖undoConjugation d w t‖ ^ 2 = (Real.exp (d * t)) ^ 2 * ‖w t‖ ^ 2 := by
    rw [undoConjugation, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
    ring
  have hinner : ‖d • w t + deriv w t‖ ^ 2 =
      ‖deriv w t‖ ^ 2 + 2 * d * inner ℝ (w t) (deriv w t) + d ^ 2 * ‖w t‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [hnorm1, hnorm2, hinner]
  calc density d t *
        (d⁻¹ * ((Real.exp (d * t)) ^ 2 *
              (‖deriv w t‖ ^ 2 + 2 * d * inner ℝ (w t) (deriv w t) + d ^ 2 * ‖w t‖ ^ 2)) +
          (a t - e t) * ((Real.exp (d * t)) ^ 2 * ‖w t‖ ^ 2))
      = (density d t * (Real.exp (d * t)) ^ 2) *
          (d⁻¹ * (‖deriv w t‖ ^ 2 + 2 * d * inner ℝ (w t) (deriv w t) +
              d ^ 2 * ‖w t‖ ^ 2) + (a t - e t) * ‖w t‖ ^ 2) := by ring
    _ = d⁻¹ * (‖deriv w t‖ ^ 2 + 2 * d * inner ℝ (w t) (deriv w t) + d ^ 2 * ‖w t‖ ^ 2) +
          (a t - e t) * ‖w t‖ ^ 2 := by rw [density_mul_exp_sq, one_mul]
    _ = (d⁻¹ * ‖deriv w t‖ ^ 2 + (d + a t - e t) * ‖w t‖ ^ 2) +
          2 * inner ℝ (w t) (deriv w t) := by
        field_simp
        try ring

private lemma hasCompactSupport_mul_norm_sq (c : ℝ) (w : ℝ → ℂ)
    (hc : HasCompactSupport w) : HasCompactSupport (fun t => c * ‖w t‖ ^ 2) := by
  refine hc.mono' (fun x hx => ?_)
  rw [Function.mem_support] at hx
  exact subset_tsupport w (Function.mem_support.mpr (fun hv0 => hx (by simp [hv0])))

private lemma integral_inner_deriv_eq_zero (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) :
    ∫ t, 2 * inner ℝ (w t) (deriv w t) = 0 := by
  have hderiv : ∀ t, HasDerivAt (fun s => ‖w s‖ ^ 2)
      (2 * inner ℝ (w t) (deriv w t)) t := by
    intro t
    have h1 : HasDerivAt w (deriv w t) t := (hw.differentiable (by simp) t).hasDerivAt
    simpa using h1.norm_sq
  have hcont' : Continuous (fun t => 2 * inner ℝ (w t) (deriv w t)) :=
    continuous_const.mul (hw.continuous.inner (hw.continuous_deriv (by simp)))
  have hc' : HasCompactSupport (fun t => 2 * inner ℝ (w t) (deriv w t)) := by
    refine hc.mono' (fun x hx => ?_)
    rw [Function.mem_support] at hx
    exact subset_tsupport w (Function.mem_support.mpr (fun hv0 => hx (by simp [hv0])))
  have hcont_mass : Continuous (fun t => ‖w t‖ ^ 2) := hw.continuous.norm.pow 2
  have hc_mass : HasCompactSupport (fun t => ‖w t‖ ^ 2) := by
    simpa using hasCompactSupport_mul_norm_sq 1 w hc
  exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (hcont'.integrable_of_hasCompactSupport hc')
    (hcont_mass.integrable_of_hasCompactSupport hc_mass)

private lemma integrable_conj_integrand (d : ℝ) (a e : ℝ → ℝ) (ha : Continuous a)
    (he : Continuous e) (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    Integrable (fun t => d⁻¹ * ‖deriv w t‖ ^ 2 + (d + a t - e t) * ‖w t‖ ^ 2) := by
  have hcont : Continuous
      (fun t => d⁻¹ * ‖deriv w t‖ ^ 2 + (d + a t - e t) * ‖w t‖ ^ 2) :=
    (continuous_const.mul (((hw.continuous_deriv (by simp)).norm).pow 2)).add
      (((continuous_const.add ha).sub he).mul (hw.continuous.norm.pow 2))
  refine hcont.integrable_of_hasCompactSupport ?_
  refine hc.mono' (fun x hx => ?_)
  by_contra hx'
  rw [Function.mem_support] at hx
  exact hx (by simp [deriv_of_notMem_tsupport hx', image_eq_zero_of_notMem_tsupport hx'])

private lemma integrable_inner_deriv (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) :
    Integrable (fun t => 2 * inner ℝ (w t) (deriv w t)) := by
  have hcont : Continuous (fun t => 2 * inner ℝ (w t) (deriv w t)) :=
    continuous_const.mul (hw.continuous.inner (hw.continuous_deriv (by simp)))
  refine hcont.integrable_of_hasCompactSupport ?_
  refine hc.mono' (fun x hx => ?_)
  rw [Function.mem_support] at hx
  exact subset_tsupport w (Function.mem_support.mpr (fun hv0 => hx (by simp [hv0])))

theorem scalar_conjugation_identity (d : ℝ) (hd : 0 < d)
    (a e : ℝ → ℝ) (ha : Continuous a) (he : Continuous e)
    (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    weightedMass d (undoConjugation d w) = mass w ∧
      weightedEnergy d a e (undoConjugation d w) =
        conjugatedEnergy d a e w := by
  have hdne : d ≠ 0 := hd.ne'
  refine ⟨?_, ?_⟩
  · rw [weightedMass, mass]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show density d t * ‖undoConjugation d w t‖ ^ 2 = ‖w t‖ ^ 2
    have hnorm2 : ‖undoConjugation d w t‖ ^ 2 =
        (Real.exp (d * t)) ^ 2 * ‖w t‖ ^ 2 := by
      rw [undoConjugation, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      ring
    rw [hnorm2, ← mul_assoc, density_mul_exp_sq, one_mul]
  · rw [weightedEnergy, conjugatedEnergy]
    rw [show (∫ t, density d t *
          (d⁻¹ * ‖deriv (undoConjugation d w) t‖ ^ 2 +
            (a t - e t) * ‖undoConjugation d w t‖ ^ 2)) =
        ∫ t, ((d⁻¹ * ‖deriv w t‖ ^ 2 + (d + a t - e t) * ‖w t‖ ^ 2) +
          2 * inner ℝ (w t) (deriv w t)) from
      integral_congr_ae (Eventually.of_forall fun t => integrand_identity d hdne a e w hw t)]
    rw [integral_add (integrable_conj_integrand d a e ha he w hw hc)
      (integrable_inner_deriv w hw hc), integral_inner_deriv_eq_zero w hw hc, add_zero]

private lemma conj_energy_lower_bound (d : ℝ) (hd : 0 < d) (a : ℝ → ℝ)
    (ha : Continuous a) (hapos : ∀ t : ℝ, 0 ≤ a t)
    (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    d * mass w ≤ conjugatedEnergy d a (fun _ => 0) w := by
  rw [conjugatedEnergy, mass, ← integral_const_mul]
  refine integral_mono
    ((continuous_const.mul (hw.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_norm_sq d w hc))
    (integrable_conj_integrand d a (fun _ => 0) ha continuous_const w hw hc)
    (fun t => ?_)
  simp only [Pi.zero_apply, sub_zero]
  nlinarith [hapos t, sq_nonneg (‖w t‖), norm_nonneg (deriv w t), inv_pos.mpr hd]

theorem scalar_zero_mode_lower_bound (d : ℝ) (hd : 0 < d)
    (a : ℝ → ℝ) (ha : Continuous a) (hapos : ∀ t : ℝ, 0 ≤ a t)
    (v : ℝ → ℂ) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    d * weightedMass d v ≤ weightedEnergy d a (fun _ => 0) v := by
  have hfun : conjugate d v = fun t : ℝ => Real.exp (-d * t) • v t := rfl
  have hw_smooth : ContDiff ℝ ∞ (conjugate d v) := by
    rw [hfun]
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul hv
  have hw_compact : HasCompactSupport (conjugate d v) := by
    rw [hfun]
    refine hc.mono' (fun x hx => ?_)
    rw [Function.mem_support] at hx
    exact subset_tsupport v (Function.mem_support.mpr (fun hv0 => hx (by simp [hv0])))
  have hveq : ∀ t : ℝ, undoConjugation d (conjugate d v) t = v t := by
    intro t
    have hthis : undoConjugation d (conjugate d v) t =
        Real.exp (d * t) • (Real.exp (-d * t) • v t) := rfl
    rw [hthis, smul_smul, ← Real.exp_add]
    rw [show d * t + -d * t = 0 by ring, Real.exp_zero, one_smul]
  obtain ⟨h1, h2⟩ := scalar_conjugation_identity d hd a (fun _ => 0) ha
    continuous_const (conjugate d v) hw_smooth hw_compact
  have hveq_fun : undoConjugation d (conjugate d v) = v := funext hveq
  have hmass : weightedMass d v = mass (conjugate d v) := by
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show density d t * ‖v t‖ ^ 2 = density d t * ‖undoConjugation d (conjugate d v) t‖ ^ 2
    rw [hveq_fun]
  have henergy : weightedEnergy d a (fun _ => 0) v =
      conjugatedEnergy d a (fun _ => 0) (conjugate d v) := by
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show density d t * (d⁻¹ * ‖deriv v t‖ ^ 2 + (a t - (fun _ => 0) t) * ‖v t‖ ^ 2) =
      density d t * (d⁻¹ * ‖deriv (undoConjugation d (conjugate d v)) t‖ ^ 2 +
        (a t - (fun _ => 0) t) * ‖undoConjugation d (conjugate d v) t‖ ^ 2)
    rw [hveq_fun]
  rw [hmass, henergy]
  exact conj_energy_lower_bound d hd a ha hapos (conjugate d v) hw_smooth hw_compact

end
end DedekindZetaZeroFree.KPRadialCoercivity

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residual.RadialHaarAndCutoffIntegrals
section







noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace DedekindZetaZeroFree.KPCutoffSource
theorem radial_log_integral (k : ℝ) (hk : 0 < k) (f : ℝ → ℂ) :
    (∫ r : ℝ in Set.Ioi 0, (r : ℂ) * f (Real.log r / k)
      ∂KPMsFixedHaarDisintegration.radialMeasure) = k • ∫ t, f t := by
  unfold KPMsFixedHaarDisintegration.radialMeasure
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (show Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 2)⁻¹) by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioi]
  have he : (∫ r : ℝ in Set.Ioi 0,
      (ENNReal.ofReal (r ^ 2)⁻¹).toReal • ((r : ℂ) * f (Real.log r / k))) =
      ∫ r : ℝ in Set.Ioi 0, r⁻¹ • f (Real.log r / k) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg r))]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    field_simp
  rw [he, integral_comp_log_Ioi_zero (fun u => f (u / k))]
  simpa only [div_eq_mul_inv, mul_comm, abs_of_pos hk] using
    Measure.integral_comp_inv_mul_left f k
theorem incoming_commutator_radial (d : ℕ) (hd : 0 < d) {T : ℝ}
    (χ : SmoothCuspCutoff T) (s : ℂ) :
    (∫ r : ℝ in Set.Ioi 0, (r : ℂ) *
      incomingCommutatorMultiplier d χ.toFun s (Real.log r / (2*d))
      ∂KPMsFixedHaarDisintegration.radialMeasure) =
      (2*(d : ℂ)) * (-(2:ℂ)/3-4*s) := by
  rw [radial_log_integral (2*(d:ℝ)) (by positivity),
    incoming_commutator_integral_full]
  simp [Complex.real_smul]

theorem incoming_commutator_zero_below (d : ℕ) {T : ℝ} (χ : SmoothCuspCutoff T)
    (s : ℂ) (t : ℝ) (ht : t < T) :
    incomingCommutatorMultiplier d χ.toFun s t = 0 := by
  have he : χ.toFun =ᶠ[nhds t] (fun _ => (0:ℝ)) := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact χ.zero_below x hx.le
  have h1 : deriv χ.toFun t = 0 := by simpa only [deriv_const] using he.deriv_eq
  have h2 : deriv (deriv χ.toFun) t = 0 := by
    simpa only [deriv_const',deriv_const] using he.deriv.deriv_eq
  simp [incomingCommutatorMultiplier,h1,h2]

theorem incoming_commutator_radial_above (d : ℕ) (hd : 0 < d) {T : ℝ}
    (χ : SmoothCuspCutoff T) (s : ℂ) (τ : ℝ) (hτ : τ < T) :
    (∫ r : ℝ in Set.Ioi (Real.exp (2*d*τ)), (r : ℂ) *
      incomingCommutatorMultiplier d χ.toFun s (Real.log r / (2*d))
      ∂KPMsFixedHaarDisintegration.radialMeasure) =
      (2*(d : ℂ)) * (-(2:ℂ)/3-4*s) := by
  rw [← incoming_commutator_radial d hd χ s]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi (Real.exp_pos _).le)
  intro r hr
  have hle : r ≤ Real.exp (2*(d:ℝ)*τ) := le_of_not_gt hr.2
  have hlog := Real.log_le_log hr.1 hle
  rw [Real.log_exp] at hlog
  have hdiv : Real.log r / (2*(d:ℝ)) < T := by
    have hlediv : Real.log r / (2*(d:ℝ)) ≤ τ := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    exact lt_of_le_of_lt hlediv hτ
  rw [incoming_commutator_zero_below d χ s _ hdiv,mul_zero]

theorem incoming_outgoing_height_product (d : ℕ) (t : ℝ) :
    KPIncomingCasimir.heightFactor d 0 t *
      star (Complex.exp ((d:ℂ)*(2/3)*(t:ℂ))) = Complex.exp (2*(d:ℂ)*(t:ℂ)) := by
  unfold KPIncomingCasimir.heightFactor
  have he : Complex.exp ((d:ℂ)*(2/3)*(t:ℂ)) =
      (Real.exp ((d:ℝ)*(2/3)*t) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [he, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem incoming_outgoing_radial_density (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    KPIncomingCasimir.heightFactor d 0 (Real.log r / (2*d)) *
      star (Complex.exp ((d:ℂ)*(2/3)*((Real.log r / (2*d):ℝ):ℂ))) = (r:ℂ) := by
  rw [incoming_outgoing_height_product]
  have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
  have he : 2*(d:ℂ)*((Real.log r / (2*d):ℝ):ℂ) = (Real.log r : ℂ) := by
    push_cast
    field_simp
  rw [he, ← Complex.ofReal_exp, Real.exp_log hr]

end DedekindZetaZeroFree.KPCutoffSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residual.RadialIntegrabilityAndCuspCancellation
section






noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace DedekindZetaZeroFree.KPCutoffSource
theorem incoming_commutator_integrable (d : ℕ) {T : ℝ} (χ : SmoothCuspCutoff T) (s : ℂ) :
    Integrable (incomingCommutatorMultiplier d χ.toFun s) := by
  have hc : Continuous (incomingCommutatorMultiplier d χ.toFun s) := by
    unfold incomingCommutatorMultiplier
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv χ.toFun) := χ.smooth.deriv'
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv χ.toFun)) := h1.deriv'
    fun_prop
  have he : incomingCommutatorMultiplier d χ.toFun s =
      fun t => (incomingCommutatorMultiplier d χ.toFun s t *
        (KPIncomingCasimir.heightFactor d s t * 1)) *
        (KPIncomingCasimir.heightFactor d s t)⁻¹ := by
    funext t
    simp [KPIncomingCasimir.heightFactor, Complex.exp_ne_zero]
  apply hc.integrable_of_hasCompactSupport
  apply IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure
  rw [he]
  exact tsupport_mul_subset_left.trans (incoming_commutator_support d χ s 1)
theorem radial_log_integrable (k : ℝ) (hk : 0 < k) (f : ℝ → ℂ) (hf : Integrable f) :
    IntegrableOn (fun r : ℝ => (r:ℂ)*f (Real.log r / k)) (Set.Ioi 0)
      KPMsFixedHaarDisintegration.radialMeasure := by
  unfold IntegrableOn KPMsFixedHaarDisintegration.radialMeasure
  rw [restrict_withDensity measurableSet_Ioi]
  apply (integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun r : ℝ => ENNReal.ofReal (r^2)⁻¹) by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  have hs : Integrable (fun u : ℝ => f (u/k)) := by
    simpa only [div_eq_mul_inv,mul_comm] using hf.comp_mul_left' (inv_ne_zero hk.ne')
  have hl := (integrableOn_comp_log_Ioi_zero (fun u : ℝ => f (u/k))).mpr hs
  apply hl.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg r))]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  field_simp
theorem incoming_commutator_radial_integrable (d : ℕ) (hd : 0 < d) {T : ℝ}
    (χ : SmoothCuspCutoff T) (s : ℂ) (τ : ℝ) :
    IntegrableOn (fun r : ℝ => (r:ℂ)*
      incomingCommutatorMultiplier d χ.toFun s (Real.log r/(2*d)))
      (Set.Ioi (Real.exp (2*d*τ))) KPMsFixedHaarDisintegration.radialMeasure :=
  (radial_log_integrable (2*(d:ℝ)) (by positivity) _
    (incoming_commutator_integrable d χ s)).mono_set
      (Set.Ioi_subset_Ioi (Real.exp_pos _).le)

open scoped BigOperators
theorem finite_cusp_radial_cancellation {J : Type*} [Fintype J]
    (d : ℕ) (hd : 0 < d) {T : ℝ} (χ : J → SmoothCuspCutoff T)
    (τ : ℝ) (hτ : τ < T) (c : J → ℂ) :
    (∫ r : ℝ in Set.Ioi (Real.exp (2*d*τ)),
      ∑ j, c j * ((r:ℂ)*incomingCommutatorMultiplier d (χ j).toFun 0
        (Real.log r/(2*d))) ∂KPMsFixedHaarDisintegration.radialMeasure) =
      (-(4:ℂ)*(d:ℂ)/3) * ∑j,c j := by
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, incoming_commutator_radial_above d hd _ 0 τ hτ]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · intro j hj
    exact (incoming_commutator_radial_integrable d hd (χ j) 0 τ).const_mul (c j)

end DedekindZetaZeroFree.KPCutoffSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.AngularRadialCancellation
section






noncomputable section
open MeasureTheory
open scoped BigOperators
namespace DedekindZetaZeroFree.KPCutoffSource
theorem finite_angular_integral {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] [TopologicalSpace J] [DiscreteTopology J]
    [MeasurableSpace J] [BorelSpace J] (ν : Measure Ω) [IsFiniteMeasure ν]
    (p : Ω → J) (hp : Measurable p) (f : J → ℂ) :
    (∫ ω, f (p ω) ∂ν) = ∑j,(Measure.map p ν).real {j} • f j := by
  have hc : Continuous f := continuous_of_discreteTopology
  rw [← integral_map hp.aemeasurable hc.aestronglyMeasurable]
  exact integral_fintype (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
theorem angular_radial_cancellation {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] [TopologicalSpace J] [DiscreteTopology J]
    [MeasurableSpace J] [BorelSpace J] (ν : Measure Ω) [IsFiniteMeasure ν]
    (p : Ω → J) (hp : Measurable p) (d : ℕ) (hd : 0 < d)
    {T : ℝ} (χ : J → SmoothCuspCutoff T) (τ : ℝ) (hτ : τ < T) (c : J → ℂ) :
    (∫ r : ℝ in Set.Ioi (Real.exp (2*d*τ)),
      ∫ω, c (p ω) * ((r:ℂ)*incomingCommutatorMultiplier d (χ (p ω)).toFun 0
        (Real.log r/(2*d))) ∂ν ∂KPMsFixedHaarDisintegration.radialMeasure) =
      (-(4:ℂ)*(d:ℂ)/3) * ∫ω,c (p ω) ∂ν := by
  have hi (r : ℝ) :
      (∫ω, c (p ω) * ((r:ℂ)*incomingCommutatorMultiplier d (χ (p ω)).toFun 0
        (Real.log r/(2*d))) ∂ν) =
      ∑j, ((Measure.map p ν).real {j}:ℂ) *
        (c j * ((r:ℂ)*incomingCommutatorMultiplier d (χ j).toFun 0 (Real.log r/(2*d)))) := by
    simpa only [Complex.real_smul] using finite_angular_integral ν p hp
      (fun j => c j * ((r:ℂ)*incomingCommutatorMultiplier d (χ j).toFun 0 (Real.log r/(2*d))))
  simp_rw [hi]
  rw [finite_angular_integral ν p hp c]
  simp only [Complex.real_smul, ← mul_assoc]
  simpa only [← mul_assoc] using finite_cusp_radial_cancellation d hd χ τ hτ (fun j => ((Measure.map p ν).real {j}:ℂ)*c j)

end DedekindZetaZeroFree.KPCutoffSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.FiniteSourceCircleBounds
section






noncomputable section
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.KPActualReflectionData.CanonicalStageCircle
open KPGlobalEisensteinData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem seminorm_sum_bound {V K : Type*} [AddCommGroup V] [Module ℂ V]
    (p : Seminorm ℂ V) (I : Finset K) (u : K → V) : p (∑ k ∈ I, u k) ≤ ∑ k ∈ I, p (u k) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert k I hk ih =>
    simp only [Finset.sum_insert hk]
    exact (map_add_le_add _ _ _).trans (add_le_add le_rfl ih)

 theorem powerSeries_finset_sum {G V J K : Type*} [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (D : J → V →ₗ[ℂ] C(G, ℂ))
    (I : Finset K) (c : K → ℂ) (a : K → ℕ → V) (f : K → ℂ → V)
    (z₀ : ℂ) (ρ : ℝ) (h : ∀ k ∈ I, SmoothPowerSeriesOn D z₀ ρ (a k) (f k)) :
    SmoothPowerSeriesOn D z₀ ρ (fun n => ∑ k ∈ I, c k • a k n)
      (fun z => ∑ k ∈ I, c k • f k z) := by
  intro i r hr hrρ ε hε
  let B : ℝ := 1 + ∑ k ∈ I, ‖c k‖
  have hB : 0 < B := by dsimp [B]; positivity
  have he : 0 < ε / B := div_pos hε hB
  choose N hN using (fun k : {k // k ∈ I} => h k.val k.property i r hr hrρ (ε / B) he)
  refine ⟨I.sup (fun k => if hk : k ∈ I then N ⟨k,hk⟩ else 0), ?_⟩
  intro M hM z hz
  have heq : ((∑ n ∈ Finset.range M, (z-z₀)^n • ∑ k ∈ I, c k • a k n) -
      ∑ k ∈ I, c k • f k z) = ∑ k ∈ I, c k • ((∑ n ∈ Finset.range M, (z-z₀)^n • a k n) - f k z) := by
    simp_rw [Finset.smul_sum, smul_smul, mul_comm ((z-z₀)^_), ← smul_smul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.smul_sum, smul_sub]
  rw [heq]
  have hsum : smoothSeminorm D i (∑ k ∈ I, c k • ((∑ n ∈ Finset.range M, (z-z₀)^n • a k n) - f k z)) ≤
      ∑ k ∈ I, ‖c k‖ * (ε / B) := by
    calc
      _ ≤ ∑ k ∈ I, smoothSeminorm D i (c k • ((∑ n ∈ Finset.range M, (z-z₀)^n • a k n) - f k z)) :=
        seminorm_sum_bound _ _ _
      _ = ∑ k ∈ I, ‖c k‖ * smoothSeminorm D i ((∑ n ∈ Finset.range M, (z-z₀)^n • a k n) - f k z) := by
        simp only [map_smul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hkM : N ⟨k,hk⟩ ≤ M := by
          have hle := (Finset.le_sup (f := fun k => if hk : k ∈ I then N ⟨k,hk⟩ else 0) hk : (if hk : k ∈ I then N ⟨k,hk⟩ else 0) ≤ I.sup (fun k => if hk : k ∈ I then N ⟨k,hk⟩ else 0))
          simpa only [dite_eq_left hk] using hle.trans hM
        exact (hN ⟨k,hk⟩ M hkM z hz).le
  apply lt_of_le_of_lt hsum
  rw [← Finset.sum_mul]
  have hb : (∑ k ∈ I, ‖c k‖) < B := by dsimp [B]; linarith
  have hmul := mul_lt_mul_of_pos_right hb he
  have hc : B * (ε / B) = ε := by field_simp
  exact hmul.trans_eq hc

end DedekindZetaZeroFree.KPActualReflectionData.CanonicalStageCircle

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.ScalarRealizationClosure
section







noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Classical NumberField ENNReal NNReal Topology InnerProductSpace ComplexOrder
namespace DedekindZetaZeroFree.KPGlobalResidualKernel
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def rawSmoothCarrier : Set (KPMsFixedHaarDisintegration.X F ζ hζ → ℂ) :=
  {f | KPSmoothActualFlowData.SmoothAutomorphic F ζ hζ f ∧
    (∀ ε x, f (KPSmoothActualFlowData.rightTranslate F ζ hζ
      (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) x) =
        (KPSmoothLocalQuotientCharts.ordinaryGenuine F ζ hζ ε : ℂ) * f x) ∧
    ∃ U : KPMsRationalCompactCrossPairing.Level F ζ hζ,
      ∀ (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U) x,
        f (KPSmoothActualFlowData.rightTranslate F ζ hζ u.val x) = f x}

theorem rawSmoothCarrier_closed :
    (0 : KPMsFixedHaarDisintegration.X F ζ hζ → ℂ) ∈ rawSmoothCarrier F ζ hζ ∧
    (∀ f g, f ∈ rawSmoothCarrier F ζ hζ → g ∈ rawSmoothCarrier F ζ hζ →
      f + g ∈ rawSmoothCarrier F ζ hζ) ∧
    (∀ (z : ℂ) f, f ∈ rawSmoothCarrier F ζ hζ → z • f ∈ rawSmoothCarrier F ζ hζ) := by
  have hfinite : ActualFiniteFactor.finiteSubgroup F ζ hζ =
      KPGlobalTorusFunctionData.finitePart F ζ hζ := by
    rw [ActualFiniteFactor.finiteSubgroup_eq_tupleFactor]
    congr 1
    ext x
    simp [PGLComplex.AdelicSlicesRaw.finiteSubgroup,
      PGLComplex.AdelicSlicesRaw.finiteTuples,
      KPGlobalTorusFunctionData.finitePart, Subgroup.mem_iInf]
  have hlevel : Nonempty (KPMsRationalCompactCrossPairing.Level F ζ hζ) := by
    obtain ⟨J, _⟩ := ActualFiniteFactor.productLevels_cofinal F ζ hζ
      Set.univ (Filter.univ_mem)
    have h : Nonempty (CompactOpenLevel (ActualFiniteFactor.finiteSubgroup F ζ hζ)) :=
      ⟨⟨(ActualFiniteFactor.productLevel F ζ hζ J).subgroup,
        (ActualFiniteFactor.productLevel F ζ hζ J).compact⟩⟩
    rw [hfinite] at h
    exact h
  letI : IsTopologicalGroup (KPGlobalTorusFunctionData.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨continuous_const, fun _ => contDiff_const⟩, ?_, ?_⟩
    · intro ε x
      simp
    · obtain ⟨U⟩ := hlevel
      exact ⟨U, fun _ _ => rfl⟩
  · intro f g hf hg
    rcases hf with ⟨hf, hfg, U, hU⟩
    rcases hg with ⟨hg, hgg, V, hV⟩
    refine ⟨⟨hf.1.add hg.1, fun x => (hf.2 x).add (hg.2 x)⟩, ?_, ?_⟩
    · intro ε x
      change f _ + g _ = _ * (f x + g x)
      rw [hfg ε x, hgg ε x, mul_add]
    · let W : KPMsRationalCompactCrossPairing.Level F ζ hζ :=
        ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup,
          U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩
      have hWU : KPGlobalTorusFunctionData.globalLevel F ζ hζ W ≤
          KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
        Subgroup.map_mono inf_le_left
      have hWV : KPGlobalTorusFunctionData.globalLevel F ζ hζ W ≤
          KPGlobalTorusFunctionData.globalLevel F ζ hζ V :=
        Subgroup.map_mono inf_le_right
      refine ⟨W, ?_⟩
      intro u x
      change f _ + g _ = f x + g x
      rw [hU ⟨u.val, hWU u.property⟩ x, hV ⟨u.val, hWV u.property⟩ x]
  · intro z f hf
    rcases hf with ⟨hf, hfg, U, hU⟩
    refine ⟨⟨continuous_const.smul hf.1,
      fun x => contDiff_const.smul (hf.2 x)⟩, ?_, U, ?_⟩
    · intro ε x
      change z * f _ = _ * (z * f x)
      rw [hfg ε x]
      ring
    · intro u x
      change z * f _ = z * f x
      rw [hU u x]
end DedekindZetaZeroFree.KPGlobalResidualKernel

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.HarishChandraHeckeCore.UniformFiniteLevel
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ScatteringResidue
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem scalarSmooth_exists_right_level
    (P₀ : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (v : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ P₀)
    (hv : v ∈ KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ P₀) :
    ∃ U : KPMsRationalCompactCrossPairing.Level F ζ hζ,
      ∀ g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
        v.val (g * u.val) = v.val g := by
  obtain ⟨b, rfl⟩ := LinearMap.mem_range.mp hv
  let fixed := fun b : KPGlobalTorusBorelTwistCompatibility.InducedFunctions F ζ hζ P₀ =>
    ∃ U : KPMsRationalCompactCrossPairing.Level F ζ hζ,
      ∀ g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
        b.val (g * u.val) = b.val g
  have hb : fixed b.val := by
    apply Submodule.iSup_induction _ (motive := fixed) b.property
    · intro U b hb
      exact ⟨U, hb.2⟩
    · obtain ⟨U, hU⟩ := (rawSmoothCarrier_closed F ζ hζ).1.2.2
      exact ⟨U, fun _ _ => rfl⟩
    · intro b c hb hc
      obtain ⟨U, hU⟩ := hb
      obtain ⟨V, hV⟩ := hc
      let W : KPMsRationalCompactCrossPairing.Level F ζ hζ :=
        ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup,
          U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩
      have hWU : KPGlobalTorusFunctionData.globalLevel F ζ hζ W ≤
          KPGlobalTorusFunctionData.globalLevel F ζ hζ U := Subgroup.map_mono inf_le_left
      have hWV : KPGlobalTorusFunctionData.globalLevel F ζ hζ W ≤
          KPGlobalTorusFunctionData.globalLevel F ζ hζ V := Subgroup.map_mono inf_le_right
      refine ⟨W, ?_⟩
      intro g u
      change b.val _ + c.val _ = b.val g + c.val g
      rw [hU g ⟨u.val, hWU u.property⟩, hV g ⟨u.val, hWV u.property⟩]
  obtain ⟨U, hU⟩ := hb
  refine ⟨U, ?_⟩
  intro g u
  simp only [KPGlobalTorusBorelTwistCompatibility.scalarSection_formula, hU g u]

end DedekindZetaZeroFree.KPGlobalResidualKernel.ScatteringResidue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.AdelicChamberContinuationData
section






noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Classical NumberField ENNReal NNReal Topology InnerProductSpace ComplexOrder
namespace DedekindZetaZeroFree.KPGlobalResidualKernel
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev RawAdeles := KPGlobalTorusFunctionData.Adeles F
abbrev RawAdditiveQuotient := RawAdeles F ⧸ NumberField.AdeleRing.principalSubgroup (𝓞 F) F

end DedekindZetaZeroFree.KPGlobalResidualKernel

end

section

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Classical NumberField ENNReal NNReal Topology InnerProductSpace ComplexOrder
namespace DedekindZetaZeroFree.KPGlobalResidualKernel
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def rawRationalBorel : Subgroup (KPRationalAdelicSplitting.RationalPGL2 F) :=
  (KPGlobalTorusFunctionData.borel F ζ hζ).comap
    (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ)
abbrev RawRationalQuotient := Quotient (QuotientGroup.rightRel (rawRationalBorel F ζ hζ))

variable {F ζ hζ}
variable (T : KPMsRationalCompactCrossPairing.ModelData F ζ hζ)
variable (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (A : KPMsRationalCompactCrossPairing.RawCompactComparison F ζ hζ T D R P H)

structure RawResidueData (S : Submodule ℂ (KPMsFixedHaarDisintegration.X F ζ hζ → ℂ)) where
  additiveHaar : Measure (RawAdeles F)
  additive_isHaar : additiveHaar.IsAddHaarMeasure
  additiveQuotientHaar : Measure (RawAdditiveQuotient F)
  additive_probability : IsProbabilityMeasure additiveQuotientHaar
  additive_compatible : KPChamberAdditivePeriodization.CompatibleHaar F
    additiveHaar additiveQuotientHaar
  domain : Set ℂ
  domain_open : IsOpen domain
  domain_connected : IsConnected domain
  zero_mem : (0 : ℂ) ∈ domain
  chamber_subset : {s : ℂ | (1 : ℝ) / 3 < s.re} ⊆ domain
  E : ℂ → KPMsRationalCompactCrossPairing.Vplus F ζ hζ D →ₗ[ℂ]
    S
  M : ℂ → KPMsRationalCompactCrossPairing.Vplus F ζ hζ D →ₗ[ℂ] (KPMsRationalCompactCrossPairing.G F ζ hζ → ℂ)
  E_meromorphic : ∀ f x, MeromorphicOn (fun s => (E s f).val x) domain
  M_meromorphic : ∀ f g, MeromorphicOn (fun s => M s f g) domain
  E_summable : ∀ s, (1 : ℝ) / 3 < s.re → ∀ f g,
    KPGlobalEisensteinData.EisensteinSummable
      (fun q : RawRationalQuotient F ζ hζ =>
        KPRationalAdelicSplitting.rationalPGLHom F ζ hζ (Quotient.out q))
      (A.sourceFlat s f).val g
  E_chamber : ∀ s (hs : (1 : ℝ) / 3 < s.re) f g,
    (E s f).val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
      KPGlobalEisensteinData.eisenstein
        (fun q : RawRationalQuotient F ζ hζ =>
          KPRationalAdelicSplitting.rationalPGLHom F ζ hζ (Quotient.out q))
        (A.sourceFlat s f).val g (E_summable s hs f g)
  M_integrable : ∀ s, (1 : ℝ) / 3 < s.re → ∀ f g,
    KPGlobalEisensteinData.IntertwinerIntegrable additiveHaar
      (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPCubicCoverConstruction.adelicW F ζ hζ))
      (KPGlobalTorusFunctionData.N F ζ hζ) (A.sourceFlat s f).val g
  M_chamber : ∀ s (hs : (1 : ℝ) / 3 < s.re) f g,
    M s f g = KPGlobalEisensteinData.intertwiner additiveHaar
      (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPCubicCoverConstruction.adelicW F ζ hζ))
      (KPGlobalTorusFunctionData.N F ζ hζ) (A.sourceFlat s f).val g
      (M_integrable s hs f g)
  radius : ℝ
  radius_pos : 0 < radius
  ball_subset : Metric.ball (0 : ℂ) radius ⊆ domain
  clearedE : ℂ → KPMsRationalCompactCrossPairing.Vplus F ζ hζ D →ₗ[ℂ]
    S
  clearedM : ℂ → KPMsRationalCompactCrossPairing.Vplus F ζ hζ D →ₗ[ℂ]
    (KPMsRationalCompactCrossPairing.G F ζ hζ → ℂ)
  clears_E : ∀ s ∈ Metric.ball (0 : ℂ) radius, s ≠ 0 →
    clearedE s = s • E s
  clears_M : ∀ s ∈ Metric.ball (0 : ℂ) radius, s ≠ 0 →
    clearedM s = s • M s
  clearedE_holomorphic : ∀ f x,
    AnalyticOnNhd ℂ (fun s => (clearedE s f).val x) (Metric.ball 0 radius)
  clearedM_holomorphic : ∀ f g,
    AnalyticOnNhd ℂ (fun s => clearedM s f g) (Metric.ball 0 radius)

end DedekindZetaZeroFree.KPGlobalResidualKernel

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CompactOpenFiniteLevels
section







noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPCompactFiniteLevel
open KPAdelicCoverRestrictedProduct
attribute [local instance] KPAdelicCoverRestrictedProduct.pglLocalTopology
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def standardData : ActualFiniteFactor.ProductLevelData F ζ hζ :=
  ⟨fun q => ⟨⟨pglCompact F ζ hζ (Sum.inr q), (ActualFiniteFactor.pgl_standard_compact_open F ζ hζ q).2⟩,
    (ActualFiniteFactor.pgl_standard_compact_open F ζ hζ q).1⟩, Filter.Eventually.of_forall fun _ => rfl⟩

private theorem standard_mem_compact
    (u : ActualFiniteFactor.finiteSubgroup F ζ hζ)
    (hu : u ∈ (ActualFiniteFactor.productLevel F ζ hζ (standardData F ζ hζ)).subgroup) :
    u.val ∈ (KPContFlatSourceRecipe.D F ζ hζ).K := by
  obtain ⟨x, hx, hq, he⟩ := (ActualFiniteFactor.productLevel_rule F ζ hζ _ u).mp hu
  have hlift (q : HeightOneSpectrum (𝓞 F)) :
      ∃ y ∈ finiteCompact F ζ hζ q,
        KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) y =
          KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (x (Sum.inr q)) := by
    exact hq q
  choose y hy hyq using hlift
  let z : RestrictedCover F ζ hζ := ⟨fun v => match v with
    | Sum.inl _ => 1 | Sum.inr q => y q,
    Filter.Eventually.of_forall (fun v => by
      cases v with
      | inl w => exact Subgroup.one_mem _
      | inr q => exact hy q)⟩
  have hz : z ∈ PrincipalOfKP.fullCompactPreimage F ζ hζ := by
    intro v
    cases v with
    | inl w => exact Subgroup.one_mem _
    | inr q => exact hy q
  have hzx : restrictedPGLQuotient F ζ hζ z = restrictedPGLQuotient F ζ hζ x := by
    ext v
    cases v with
    | inl w =>
        change (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)) 1 =
          (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)) (x (Sum.inl w))
        rw [hx w]
    | inr q => exact hyq q
  obtain ⟨e, _, _, herule⟩ := scalar_quotient_commutes_with_amalgamation F ζ hζ
  have heq : scalarQuotient F ζ hζ (amalgamation F ζ hζ z) = u.val := by
    rw [← he]
    apply e.injective
    rw [herule, herule, hzx]
  exact Subgroup.mem_map.mpr ⟨z,
    PrincipalOfKP.fullCompactPreimage_le_max F ζ hζ hz, heq⟩

theorem exists_level :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤ (KPContFlatSourceRecipe.D F ζ hζ).K := by
  have hfinite : ActualFiniteFactor.finiteSubgroup F ζ hζ =
      KPGlobalTorusFunctionData.finitePart F ζ hζ := by
    rw [ActualFiniteFactor.finiteSubgroup_eq_tupleFactor]
    congr 1
    ext x
    simp [PGLComplex.AdelicSlicesRaw.finiteSubgroup,
      PGLComplex.AdelicSlicesRaw.finiteTuples,
      KPGlobalTorusFunctionData.finitePart, Subgroup.mem_iInf]
  have h : ∃ U : CompactOpenLevel (ActualFiniteFactor.finiteSubgroup F ζ hζ),
      U.toOpenSubgroup.toSubgroup.map (ActualFiniteFactor.finiteSubgroup F ζ hζ).subtype ≤
        (KPContFlatSourceRecipe.D F ζ hζ).K := by
    let P := ActualFiniteFactor.productLevel F ζ hζ (standardData F ζ hζ)
    refine ⟨⟨P.subgroup, P.compact⟩, ?_⟩
    rintro a ⟨u, hu, rfl⟩
    exact standard_mem_compact F ζ hζ u hu
  rw [hfinite] at h
  exact h
end DedekindZetaZeroFree.KPCompactFiniteLevel

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.BruhatTwoCellIntegral
section







section

noncomputable section
open MeasureTheory
open scoped NumberField ENNReal

namespace DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.Outgoing

namespace BruhatIntegral

variable (F : Type) [Field F] [NumberField F]

 abbrev A := NumberField.AdeleRing (𝓞 F) F
 abbrev Q := A F ⧸ NumberField.AdeleRing.principalSubgroup (𝓞 F) F

theorem integral_period_of_integrable
    (dx : Measure (A F)) (dq : Measure (Q F))
    [dx.IsAddHaarMeasure] [dq.IsAddHaarMeasure] [IsProbabilityMeasure dq]
    (hcompat : KPChamberAdditivePeriodization.CompatibleHaar F dx dq)
    (h : A F → ℂ) (hmeas : Measurable h) (hint : Integrable h dx) :
    Integrable (KPChamberAdditivePeriodization.complexPeriod F h) dq ∧
      (∫ q, KPChamberAdditivePeriodization.complexPeriod F h q ∂dq) =
        ∫ a, h a ∂dx := by
  have hnorm := KPChamberAdditivePeriodization.lintegral_nonnegativePeriod
    F dx dq hcompat (fun a => ENNReal.ofReal ‖h a‖) hmeas.norm.ennreal_ofReal
  have hfinite : ∫⁻ q, KPChamberAdditivePeriodization.normPeriod F h q ∂dq < ⊤ := by
    change (∫⁻ q, KPChamberAdditivePeriodization.nonnegativePeriod F
      (fun a => ENNReal.ofReal ‖h a‖) q ∂dq) < ⊤
    rw [hnorm]
    simpa only [ofReal_norm_eq_enorm, HasFiniteIntegral] using hint.hasFiniteIntegral
  exact (KPChamberAdditivePeriodization.integral_complexPeriod
    F dx dq hcompat h hmeas hfinite).2.2

theorem constantTerm_two_cells
    {G : Type*} [Group G]
    (s : Matrix.ProjGenLinGroup (Fin 2) F →* G)
    (n : Multiplicative (A F) →* G) (fR : G → ℂ)
    (hB : KPChamberBruhatTwoCells.ScalarRationalBorelInvariant F s fR)
    (hN : KPChamberBruhatTwoCells.ScalarUnipotentInvariant F n fR)
    (hlift : KPChamberBruhatTwoCells.CompatibleUnipotentLift F s n)
    (dx : Measure (A F)) (dq : Measure (Q F))
    [dx.IsAddHaarMeasure] [dq.IsAddHaarMeasure] [IsProbabilityMeasure dq]
    (hcompat : KPChamberAdditivePeriodization.CompatibleHaar F dx dq)
    (g : G)
    (hsum : ∀ q : Q F, KPGlobalEisensteinData.EisensteinSummable
      (fun c : KPChamberBruhatTwoCells.RationalQuotient F => s (Quotient.out c))
      fR (n (Multiplicative.ofAdd (Quotient.out q)) * g))
    (hmeas : Measurable (fun a : A F =>
      fR (s (KPChamberBruhatTwoCells.rationalWeyl F) * n (Multiplicative.ofAdd a) * g)))
    (hint : Integrable (fun a : A F =>
      fR (s (KPChamberBruhatTwoCells.rationalWeyl F) * n (Multiplicative.ofAdd a) * g)) dx) :
    (∫ q : Q F, KPGlobalEisensteinData.eisenstein
      (fun c : KPChamberBruhatTwoCells.RationalQuotient F => s (Quotient.out c))
      fR (n (Multiplicative.ofAdd (Quotient.out q)) * g) (hsum q) ∂dq) =
      fR g + ∫ a : A F,
        fR (s (KPChamberBruhatTwoCells.rationalWeyl F) * n (Multiplicative.ofAdd a) * g) ∂dx := by
  let h : A F → ℂ := fun a =>
    fR (s (KPChamberBruhatTwoCells.rationalWeyl F) * n (Multiplicative.ofAdd a) * g)
  have hperiod := integral_period_of_integrable F dx dq hcompat h hmeas hint
  have hformula : ∀ q : Q F, KPGlobalEisensteinData.eisenstein
      (fun c : KPChamberBruhatTwoCells.RationalQuotient F => s (Quotient.out c))
      fR (n (Multiplicative.ofAdd (Quotient.out q)) * g) (hsum q) =
        fR g + KPChamberAdditivePeriodization.complexPeriod F h q := by
    intro q
    rw [KPChamberBruhatTwoCells.eisenstein_two_cells F s fR hB]
    rw [hN]
    congr 1
    apply tsum_congr
    intro t
    simpa only [h, mul_assoc] using
      KPChamberBruhatTwoCells.open_cell_translate F s n hlift fR t (Quotient.out q) g
  simp_rw [hformula]
  rw [integral_add (integrable_const _) hperiod.1, integral_const, hperiod.2]
  simp [h]

end BruhatIntegral
end DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.Outgoing

end

end

section

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.Outgoing
namespace ActualBruhat

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev rational :=
  (KPGlobalResidualConstruction.ElementaryOutputs.rationalSplitting F ζ hζ).lift

theorem section_unipotent_invariant (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Source F ζ hζ s)
    (a : KPGlobalTorusFunctionData.Adeles F)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    v.val (KPGlobalTorusFunctionData.N F ζ hζ a * g) = v.val g := by
  have h := v.property 1 a g
  simpa [KPGlobalTorusFunctionData.deltaHalf] using h

theorem rational_unipotent (t : F) :
    rational F ζ hζ (KPChamberBruhatTwoCells.rationalUnipotent F t) =
      KPGlobalTorusFunctionData.Nhom F ζ hζ
        (Multiplicative.ofAdd (algebraMap F (KPGlobalTorusFunctionData.Adeles F) t)) := by
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ (KubotaRankTwo.n F t)) = _
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ _ =
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPRationalAdelicSplitting.N F ζ hζ _)
  exact congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ)
    (KPRationalAdelicSplitting.N_rational F ζ hζ t).symm

theorem compatible_unipotent :
    KPChamberBruhatTwoCells.CompatibleUnipotentLift F (rational F ζ hζ)
      (KPGlobalTorusFunctionData.Nhom F ζ hζ) := rational_unipotent F ζ hζ

theorem unsigned_weyl :
    rational F ζ hζ (Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap F)) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPCubicCoverConstruction.adelicW F ζ hζ) := by
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ _) = _
  exact congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ)
    (KPRationalAdelicSplitting.W_rational F ζ hζ).symm

theorem section_rational_diagonal_invariant (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Source F ζ hζ s)
    (y : Fˣ) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    v.val ((KPGlobalTorusFunctionData.s F ζ hζ y).val * g) = v.val g := by
  let t : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H :=
    KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y
  have h := v.property t 0 g
  have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have hchar : ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character t : ℂ) = 1 := by
    change ((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ
      (KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y) *
      KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
        (KPGlobalTorusFunctionData.s F ζ hζ y)) : ℂ) = 1
    rw [(KPGlobalTorusPeriodizationInverse.rational_representative_character F ζ hζ y).1,
      KPGlobalTorusBorelTwistCompatibility.normCharacter_rational]
    simp
  rw [hchar] at h
  simpa only [t, KPGlobalTorusPeriodizationInverse.rationalLift, hN, mul_one,
    KPGlobalTorusFunctionData.deltaHalf,
    KPGlobalTorusBorelTwistCompatibility.delta_rational, Units.val_one,
    NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one, hchar, one_mul] using h

theorem section_signed_weyl (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Source F ζ hζ s)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    v.val (rational F ζ hζ (KPChamberBruhatTwoCells.rationalWeyl F) * g) =
      v.val (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPCubicCoverConstruction.adelicW F ζ hζ) * g) := by
  have hmatrix : KPChamberBruhatTwoCells.rationalWeyl F =
      Matrix.ProjGenLinGroup.mk (KPGlobalTorusFunctionData.rationalDiagonal F (-1)) *
        Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap F) := by
    rw [← map_mul]
    unfold KPChamberBruhatTwoCells.rationalWeyl
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [KPChamberBruhatTwoCells.rationalWeyl,
        KPGlobalTorusFunctionData.rationalDiagonal, KPStandardLocalRootLifts.weylSwap,
        Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmatrix, map_mul, unsigned_weyl, mul_assoc]
  change v.val ((KPGlobalTorusFunctionData.s F ζ hζ (-1)).val * _) = _
  exact section_rational_diagonal_invariant F ζ hζ s v (-1) _

theorem scalar_unipotent_invariant (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Source F ζ hζ s) :
    KPChamberBruhatTwoCells.ScalarUnipotentInvariant F
      (KPGlobalTorusFunctionData.Nhom F ζ hζ) v.val :=
  section_unipotent_invariant F ζ hζ s v

private theorem upper_matrix_factorization
    (b : KPRationalFlag.borel F) :
    ∃ (y : Fˣ) (t : F), Matrix.ProjGenLinGroup.mk b.val =
      Matrix.ProjGenLinGroup.mk (KPGlobalTorusFunctionData.rationalDiagonal F y) *
        KPChamberBruhatTwoCells.rationalUnipotent F t := by
  have hb : b.val 1 0 = 0 := b.property
  have hdet : b.val 0 0 * b.val 1 1 ≠ 0 := by
    have h := Units.ne_zero (Matrix.GeneralLinearGroup.det b.val)
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb] using h
  have ha := (mul_ne_zero_iff.mp hdet).1
  have hd := (mul_ne_zero_iff.mp hdet).2
  let y : Fˣ := Units.mk0 (b.val 0 0 / b.val 1 1) (div_ne_zero ha hd)
  refine ⟨y, b.val 0 1 / b.val 0 0, ?_⟩
  unfold KPChamberBruhatTwoCells.rationalUnipotent
  rw [← map_mul]
  apply Eq.symm
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨Units.mk0 (b.val 1 1) hd, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPGlobalTorusFunctionData.rationalDiagonal, y,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.mul_apply, Fin.sum_univ_two, hb] <;> field_simp <;> ring

theorem scalar_rational_borel_invariant (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Source F ζ hζ s) :
    KPChamberBruhatTwoCells.ScalarRationalBorelInvariant F (rational F ζ hζ) v.val := by
  intro b g
  obtain ⟨B, hB, he⟩ := b.property
  obtain ⟨y, t, ht⟩ := upper_matrix_factorization F ⟨B, hB⟩
  rw [← he, ht, map_mul, rational_unipotent, mul_assoc]
  change v.val ((KPGlobalTorusFunctionData.s F ζ hζ y).val *
    (KPGlobalTorusFunctionData.N F ζ hζ _ * g)) = _
  rw [section_rational_diagonal_invariant, section_unipotent_invariant]

theorem integral_two_cells (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Source F ζ hζ s)
    (dx : MeasureTheory.Measure (KPGlobalTorusFunctionData.Adeles F))
    (dq : MeasureTheory.Measure (RawAdditiveQuotient F))
    [dx.IsAddHaarMeasure] [dq.IsAddHaarMeasure] [MeasureTheory.IsProbabilityMeasure dq]
    (hcompat : KPChamberAdditivePeriodization.CompatibleHaar F dx dq)
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (hsum : ∀ q : RawAdditiveQuotient F,
      KPGlobalEisensteinData.EisensteinSummable
        (fun c : KPChamberBruhatTwoCells.RationalQuotient F => rational F ζ hζ (Quotient.out c))
        v.val (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g))
    (hmeas : Measurable (fun a : KPGlobalTorusFunctionData.Adeles F =>
      v.val (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPCubicCoverConstruction.adelicW F ζ hζ) * KPGlobalTorusFunctionData.N F ζ hζ a * g)))
    (hint : MeasureTheory.Integrable (fun a : KPGlobalTorusFunctionData.Adeles F =>
      v.val (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPCubicCoverConstruction.adelicW F ζ hζ) * KPGlobalTorusFunctionData.N F ζ hζ a * g)) dx) :
    (∫ q : RawAdditiveQuotient F, KPGlobalEisensteinData.eisenstein
      (fun c : KPChamberBruhatTwoCells.RationalQuotient F => rational F ζ hζ (Quotient.out c))
      v.val (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) (hsum q) ∂dq) =
      v.val g + ∫ a : KPGlobalTorusFunctionData.Adeles F,
        v.val (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPCubicCoverConstruction.adelicW F ζ hζ) * KPGlobalTorusFunctionData.N F ζ hζ a * g) ∂dx := by
  have heq : (fun a : KPGlobalTorusFunctionData.Adeles F =>
      v.val (rational F ζ hζ (KPChamberBruhatTwoCells.rationalWeyl F) *
        KPGlobalTorusFunctionData.Nhom F ζ hζ (Multiplicative.ofAdd a) * g)) =
      (fun a : KPGlobalTorusFunctionData.Adeles F =>
      v.val (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPCubicCoverConstruction.adelicW F ζ hζ) * KPGlobalTorusFunctionData.N F ζ hζ a * g)) := by
    funext a
    change v.val (rational F ζ hζ (KPChamberBruhatTwoCells.rationalWeyl F) *
      KPGlobalTorusFunctionData.N F ζ hζ a * g) = _
    simpa only [mul_assoc] using section_signed_weyl F ζ hζ s v
      (KPGlobalTorusFunctionData.N F ζ hζ a * g)
  have h := BruhatIntegral.constantTerm_two_cells F (rational F ζ hζ)
    (KPGlobalTorusFunctionData.Nhom F ζ hζ) v.val
    (scalar_rational_borel_invariant F ζ hζ s v)
    (scalar_unipotent_invariant F ζ hζ s v) (compatible_unipotent F ζ hζ)
    dx dq hcompat g hsum (heq.symm ▸ hmeas) (heq.symm ▸ hint)
  rw [heq] at h
  exact h

end ActualBruhat
end DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.Outgoing

end

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.RationalBorel
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.KPGlobalResidualKernel
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def rationalBorel : Subgroup (KPRationalAdelicSplitting.RationalPGL2 F) :=
  (KPGlobalTorusFunctionData.borel F ζ hζ).comap
    (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ)

abbrev RationalQuotient := Quotient (QuotientGroup.rightRel (rationalBorel F ζ hζ))

end DedekindZetaZeroFree.KPGlobalResidualKernel

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.TwoCellFormulaAndOutgoingProfiles
section







noncomputable section
open MeasureTheory
open scoped NumberField Classical NNReal
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.Outgoing
namespace ChamberQuotient
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def rationalEquiv : Matrix.ProjGenLinGroup (Fin 2) F ≃* KPRationalAdelicSplitting.RationalPGL2 F :=
  QuotientGroup.quotientMulEquivOfEq Matrix.GeneralLinearGroup.center_eq_range_scalar
@[simp] theorem rationalEquiv_mk (m : Matrix.GeneralLinearGroup (Fin 2) F) :
    rationalEquiv F (Matrix.ProjGenLinGroup.mk m) = KPRationalAdelicSplitting.rationalPGLQuotient F m := by
  exact QuotientGroup.quotientMulEquivOfEq_mk _ m
@[simp] theorem rationalEquiv_lift (g : Matrix.ProjGenLinGroup (Fin 2) F) :
    KPRationalAdelicSplitting.rationalPGLHom F ζ hζ (rationalEquiv F g) = ActualBruhat.rational F ζ hζ g := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk m => rw [rationalEquiv_mk]; rfl

private theorem raw_borel_mk (m : Matrix.GeneralLinearGroup (Fin 2) F) :
    KPRationalAdelicSplitting.rationalPGLQuotient F m ∈ rawRationalBorel F ζ hζ ↔ m 1 0 = 0 := by
  have hp := DFunLike.congr_fun (KPRationalAdelicSplitting.rationalPGL_splitting F ζ hζ).2
    (KPRationalAdelicSplitting.rationalPGLQuotient F m)
  change (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)
    (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ (KPRationalAdelicSplitting.rationalPGLQuotient F m)) = _ at hp
  change (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)
    (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ (KPRationalAdelicSplitting.rationalPGLQuotient F m)) ∈ KPGlobalTorusFunctionData.ordinaryBorel F ↔ _
  rw [hp]
  change (∃ a : KPAdelicCoverRestrictedProduct.AdelicGL2 F,
    QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) a =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) (KPAdelicCoverRestrictedProduct.rationalBase F m) ∧ a 1 0 = 0) ↔ _
  constructor
  · rintro ⟨a, he, ha⟩
    obtain ⟨z, hz, hez⟩ := (QuotientGroup.mk'_eq_mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).mp he
    obtain ⟨u, rfl⟩ := hz
    have hent := congrArg (fun a : KPAdelicCoverRestrictedProduct.AdelicGL2 F => a 1 0) hez
    have hzero : algebraMap F (KPGlobalTorusFunctionData.Adeles F) (m 1 0) = 0 := by
      simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha,
        Matrix.GeneralLinearGroup.coe_scalar, KPAdelicCoverRestrictedProduct.rationalBase] using hent.symm
    exact (NumberField.AdeleRing.algebraMap_injective (𝓞 F) F) (by simpa using hzero)
  · intro hm
    exact ⟨_, rfl, by simpa [KPAdelicCoverRestrictedProduct.rationalBase] using congrArg (algebraMap F (KPGlobalTorusFunctionData.Adeles F)) hm⟩

private theorem matrix_borel_mk (m : Matrix.GeneralLinearGroup (Fin 2) F) :
    Matrix.ProjGenLinGroup.mk m ∈ KPChamberBruhatTwoCells.rationalBorel F ↔ m 1 0 = 0 := by
  constructor
  · rintro ⟨b, hb, he⟩
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
    have hc := congrArg (fun c : Matrix.GeneralLinearGroup (Fin 2) F => c 1 0) hu
    change b 1 0 = 0 at hb
    simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.mul_apply, Fin.sum_univ_two, hb] using hc.symm
  · intro hm
    exact ⟨m, hm, rfl⟩

theorem rationalEquiv_borel (g : Matrix.ProjGenLinGroup (Fin 2) F) :
    g ∈ KPChamberBruhatTwoCells.rationalBorel F ↔ rationalEquiv F g ∈ rawRationalBorel F ζ hζ := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk m => rw [matrix_borel_mk, rationalEquiv_mk, raw_borel_mk]

def cosetEquiv : KPChamberBruhatTwoCells.RationalQuotient F ≃ RawRationalQuotient F ζ hζ :=
  Quotient.congr (rationalEquiv F).toEquiv (by
    intro a b
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change b * a⁻¹ ∈ KPChamberBruhatTwoCells.rationalBorel F ↔
      (rationalEquiv F b) * (rationalEquiv F a)⁻¹ ∈ rawRationalBorel F ζ hζ
    rw [← map_inv, ← map_mul]
    exact rationalEquiv_borel F ζ hζ _)

end ChamberQuotient

end DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.Outgoing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Cubic.RationalBorelCovariance
section









noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPContFlatRationalCosetCovariance

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev L (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)) :
    KPGlobalTorusFunctionData.G F ζ hζ → ℂ :=
  (KPContFlatSourceRecipe.flatR F ζ hζ s v).val

private theorem rationalBorel_invariance (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (a : KPGlobalResidualKernel.rationalBorel F ζ hζ)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    L F ζ hζ s v (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ a.val * g) =
      L F ζ hζ s v g := by
  have hc : (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F).symm
      a.val ∈ KPChamberBruhatTwoCells.rationalBorel F := by
    rw [KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv_borel,
      MulEquiv.apply_symm_apply]
    exact a.property
  have h := KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.scalar_rational_borel_invariant
    F ζ hζ s (KPContFlatSourceRecipe.flatR F ζ hζ s v) ⟨_, hc⟩ g
  rw [← KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv_lift] at h
  simpa only [MulEquiv.apply_symm_apply] using h

theorem L_rationalBorel (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (a : KPGlobalResidualKernel.rationalBorel F ζ hζ)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    L F ζ hζ s v (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ a.val * g) =
      L F ζ hζ s v g :=
  rationalBorel_invariance F ζ hζ s v a g

theorem L_centre (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (ε : rootsOfUnity 3 F) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    L F ζ hζ s v (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) * L F ζ hζ s v g := by
  let t : KPGlobalTorusFunctionData.E F ζ hζ :=
    (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val
  let h : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H :=
    ⟨t, (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).contains_center
      (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).property⟩
  have hN : KPGlobalTorusFunctionData.N F ζ hζ (0 : KPGlobalTorusFunctionData.Adeles F) = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have hp' : KPGlobalTorusFunctionData.p F ζ hζ
      (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val = 1 := by
    unfold KPGlobalTorusFunctionData.p
    have hker : KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε ∈
        (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).ker := by
      rw [← KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ]
      exact ⟨ε, rfl⟩
    have hp : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
        (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val.val = 1 := by
      rw [KPGlobalCenterRationalCharacter.centralRoot_formula]
      exact MonoidHom.mem_ker.mp hker
    have ht : ((KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).restrict
        (fun t ht => ht)) (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val =
          (1 : KPGlobalTorusFunctionData.ordinaryTorus F) := Subtype.ext hp
    change KPGlobalTorusFunctionData.torusRatio F _ = 1
    rw [ht, map_one]
  have hdelta : KPGlobalTorusFunctionData.delta F ζ hζ (h : KPGlobalTorusFunctionData.E F ζ hζ) = 1 := by
    change KPGlobalTorusFunctionData.delta F ζ hζ
      (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val = 1
    simp only [KPGlobalTorusFunctionData.delta, MonoidHom.comp_apply, hp', map_one]
  have hdh : KPGlobalTorusFunctionData.deltaHalf F ζ hζ
      (h : KPGlobalTorusFunctionData.E F ζ hζ) = 1 := by
    simp only [KPGlobalTorusFunctionData.deltaHalf, hdelta, Units.val_one, NNReal.coe_one,
      Real.sqrt_one, Complex.ofReal_one]
  have hnc : ((KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
      (h : KPGlobalTorusFunctionData.E F ζ hζ) : ℂˣ) : ℂ) = 1 := by
    change KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s
      (h : KPGlobalTorusFunctionData.E F ζ hζ) = 1
    simp only [KPGlobalTorusBorelTwistCompatibility.normPower, hdelta, Units.val_one,
      NNReal.coe_one, Real.log_one, mul_zero, Complex.ofReal_zero, Complex.exp_zero]
  have hlam : (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character h =
      KPGlobalTorusFunctionData.iota F ζ hζ ε :=
    KPGlobalCenterRationalCharacter.lambdaR_genuine F ζ hζ ε h (by rfl)
  have hsplit : ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character h : ℂˣ) =
      (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character h *
        KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
          (h : KPGlobalTorusFunctionData.E F ζ hζ) := rfl
  have hcoef : KPGlobalTorusFunctionData.deltaHalf F ζ hζ
        (h : KPGlobalTorusFunctionData.E F ζ hζ) *
      ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character h : ℂ) =
      ((KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : Circle) : ℂ) := by
    have h1 : (((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character h : ℂˣ) : ℂ)
        = (KPGlobalTorusFunctionData.iota F ζ hζ ε : ℂ) := by
      rw [hsplit, hlam, Units.val_mul, hnc, mul_one]
    rw [hdh, one_mul, h1]
    rfl
  have htv : (h : KPGlobalTorusFunctionData.E F ζ hζ).val =
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε :=
    KPGlobalCenterRationalCharacter.centralRoot_formula F ζ hζ ε
  have hprop := (KPContFlatSourceRecipe.flatR F ζ hζ s v).property h 0 g
  rw [htv, hN, mul_one, hcoef] at hprop
  exact hprop

theorem rationalBorel_eq :
    (KPGlobalResidualKernel.rationalBorel F ζ hζ).comap
      (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F).toMonoidHom =
        KPChamberBruhatTwoCells.rationalBorel F := by
  ext g
  rw [Subgroup.mem_comap]
  exact (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv_borel
    F ζ hζ g).symm

abbrev cosetEquiv : KPChamberBruhatTwoCells.RationalQuotient F ≃
    KPGlobalResidualKernel.RationalQuotient F ζ hζ :=
  KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.cosetEquiv F ζ hζ

theorem cosetEquiv_mk (γ : Matrix.ProjGenLinGroup (Fin 2) F) :
    cosetEquiv F ζ hζ (KPChamberBruhatTwoCells.rationalCoset F γ) =
      Quotient.mk (QuotientGroup.rightRel (KPGlobalResidualKernel.rationalBorel F ζ hζ))
        (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F γ) := by
  show Quotient.congr
    (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F).toEquiv
    _ (Quotient.mk (QuotientGroup.rightRel (KPChamberBruhatTwoCells.rationalBorel F)) γ) = _
  rw [Quotient.congr_mk]
  rfl

abbrev matrixRationalHom : Matrix.ProjGenLinGroup (Fin 2) F →*
    KPGlobalTorusFunctionData.G F ζ hζ :=
  (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ).comp
    (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F).toMonoidHom

def rationalTerm (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (q : KPGlobalResidualKernel.RationalQuotient F ζ hζ) : ℂ :=
  L F ζ hζ s v (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ (Quotient.out q) * g)

theorem rationalTerm_eq (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (γ : KPRationalAdelicSplitting.RationalPGL2 F) :
    rationalTerm F ζ hζ s v g
        (Quotient.mk (QuotientGroup.rightRel (KPGlobalResidualKernel.rationalBorel F ζ hζ)) γ) =
      L F ζ hζ s v (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ γ * g) := by
  unfold rationalTerm
  have he : Quotient.mk (QuotientGroup.rightRel (KPGlobalResidualKernel.rationalBorel F ζ hζ))
      (Quotient.out (Quotient.mk (QuotientGroup.rightRel
        (KPGlobalResidualKernel.rationalBorel F ζ hζ)) γ)) =
      Quotient.mk (QuotientGroup.rightRel (KPGlobalResidualKernel.rationalBorel F ζ hζ)) γ :=
    Quotient.out_eq _
  have hb : γ * (Quotient.out (Quotient.mk (QuotientGroup.rightRel
      (KPGlobalResidualKernel.rationalBorel F ζ hζ)) γ))⁻¹ ∈
      KPGlobalResidualKernel.rationalBorel F ζ hζ :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  have hi := rationalBorel_invariance F ζ hζ s v ⟨_, hb⟩
    (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
      (Quotient.out (Quotient.mk (QuotientGroup.rightRel
        (KPGlobalResidualKernel.rationalBorel F ζ hζ)) γ)) * g)
  rw [map_mul, map_inv] at hi
  rw [show (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ γ *
      (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
        (Quotient.out (Quotient.mk (QuotientGroup.rightRel
          (KPGlobalResidualKernel.rationalBorel F ζ hζ)) γ)))⁻¹) *
      (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
        (Quotient.out (Quotient.mk (QuotientGroup.rightRel
          (KPGlobalResidualKernel.rationalBorel F ζ hζ)) γ)) * g) =
      KPRationalAdelicSplitting.rationalPGLHom F ζ hζ γ * g from by group] at hi
  exact hi.symm

theorem rationalTerm_transport (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (q : KPChamberBruhatTwoCells.RationalQuotient F) :
    rationalTerm F ζ hζ s v g (cosetEquiv F ζ hζ q) =
      KPChamberBruhatTwoCells.rationalTerm F (matrixRationalHom F ζ hζ)
        (L F ζ hζ s v) g q := by
  have hq : cosetEquiv F ζ hζ q =
      Quotient.mk (QuotientGroup.rightRel (KPGlobalResidualKernel.rationalBorel F ζ hζ))
        (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F
          (Quotient.out q)) := by
    conv_lhs => rw [← Quotient.out_eq q]
    exact cosetEquiv_mk F ζ hζ (Quotient.out q)
  rw [hq, rationalTerm_eq F ζ hζ s v g
    (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F
      (Quotient.out q))]
  rw [KPChamberBruhatTwoCells.rationalTerm]
  rfl

theorem rationalTerm_transport_mk (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (γ : Matrix.ProjGenLinGroup (Fin 2) F) :
    rationalTerm F ζ hζ s v g
        (cosetEquiv F ζ hζ (KPChamberBruhatTwoCells.rationalCoset F γ)) =
      L F ζ hζ s v (matrixRationalHom F ζ hζ γ * g) := by
  rw [cosetEquiv_mk F ζ hζ γ]
  rw [rationalTerm_eq F ζ hζ s v g
    (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F γ)]
  rfl

end DedekindZetaZeroFree.KPContFlatRationalCosetCovariance

namespace DedekindZetaZeroFree

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Cubic.SphericalLevelKernels
section









noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPContFlatCommonLevelKernel

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem exp_smul_eq_of_support (s : ℂ) (a b : ℝ) (c : ℂ)
    (h : ((a - b : ℝ) : ℂ) * c = 0) :
    Complex.exp (s * (a : ℂ)) * c = Complex.exp (s * (b : ℂ)) * c := by
  rcases mul_eq_zero.mp h with h | h
  · have hab : a = b := by
      have h' : (a - b : ℝ) = 0 := Complex.ofReal_injective h
      exact sub_eq_zero.mp h'
    rw [hab]
  · rw [h, mul_zero, mul_zero]

def CommonLevel (U : KPMsRationalCompactCrossPairing.Level F ζ hζ) :
    Submodule ℂ (KPMsRationalCompactCrossPairing.Vplus F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ)) where
  carrier := {f | ∀ (g : KPGlobalTorusFunctionData.G F ζ hζ)
      (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
    f.val.val (g * u.val) = f.val.val g ∧
      ((KPContFlatSourceRecipe.alpha F ζ hζ (g * u.val) -
        KPContFlatSourceRecipe.alpha F ζ hζ g : ℝ) : ℂ) * f.val.val g = 0}
  zero_mem' := by
    intro g u
    constructor <;> simp
  add_mem' := by
    intro f k hf hk g u
    obtain ⟨hf1, hf2⟩ := hf g u
    obtain ⟨hk1, hk2⟩ := hk g u
    constructor
    · simp only [Submodule.coe_add, Pi.add_apply, hf1, hk1]
    · simp only [Submodule.coe_add, Pi.add_apply, hf1, hk1, mul_add, hf2, hk2, add_zero]
  smul_mem' := by
    intro c f hf g u
    obtain ⟨hf1, hf2⟩ := hf g u
    constructor
    · simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hf1]
    · simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm, hf2, mul_zero]

def rightKInfinityFixed :
    Submodule ℂ (KPMsRationalCompactCrossPairing.Vplus F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ)) where
  carrier := {f | ∀ (g : KPGlobalTorusFunctionData.G F ζ hζ)
      (k : KPContSectorArchSphericalFibers.KInfinity F),
    f.val.val (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val) =
      f.val.val g}
  zero_mem' := by
    intro g k
    simp
  add_mem' := by
    intro f k hf hk g u
    simp only [Submodule.coe_add, Pi.add_apply, hf g u, hk g u]
  smul_mem' := by
    intro c f hf g u
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hf g u]

def CommonSphericalStage (U : KPMsRationalCompactCrossPairing.Level F ζ hζ) :=
  CommonLevel F ζ hζ U ⊓ rightKInfinityFixed F ζ hζ

def L {S : Type*} [AddCommGroup S] [Module ℂ S]
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (ι : S →ₗ[ℂ] CommonSphericalStage F ζ hζ U) (s : ℂ) :
    S →ₗ[ℂ] (KPGlobalTorusFunctionData.G F ζ hζ → ℂ) :=
  (KPMsRationalCompactCrossPairing.Source F ζ hζ s).subtype.comp
    ((KPContFlatSourceRecipe.flatR F ζ hζ s).comp
      ((CommonSphericalStage F ζ hζ U).subtype.comp ι))

theorem L_formula {S : Type*} [AddCommGroup S] [Module ℂ S]
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (ι : S →ₗ[ℂ] CommonSphericalStage F ζ hζ U) (s : ℂ) (v : S)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    L F ζ hζ U ι s v g =
      Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)) *
        (ι v).val.val.val g := by
  simp only [L, LinearMap.comp_apply, Submodule.coe_subtype]
  rw [KPContFlatSourceRecipe.flatR_formula]

theorem archimedeanInsertion_alpha_right
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (k : KPContSectorArchSphericalFibers.KInfinity F) :
    KPContFlatSourceRecipe.alpha F ζ hζ
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val) =
      KPContFlatSourceRecipe.alpha F ζ hζ g := by
  exact KPContinuation.ArchCompact.alpha_archimedeanInsertion_right F ζ hζ g k

theorem stage_properties {S : Type*} [AddCommGroup S] [Module ℂ S]
    [FiniteDimensional ℂ S]
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (ι : S →ₗ[ℂ] CommonSphericalStage F ζ hζ U)
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) :
    (∀ (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ)
      (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
      L F ζ hζ U ι s v (g * u.val) = L F ζ hζ U ι s v g) ∧
    (∀ (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ)
      (k : KPContSectorArchSphericalFibers.KInfinity F),
      L F ζ hζ U ι s v
        (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val) =
          L F ζ hζ U ι s v g) ∧
    (∀ (v : S) (ε : rootsOfUnity 3 F) (g : KPGlobalTorusFunctionData.G F ζ hζ),
      L F ζ hζ U ι s v (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) =
        (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
          L F ζ hζ U ι s v g) ∧
    (∀ (v : S) (y : Fˣ) (x : F) (g : KPGlobalTorusFunctionData.G F ζ hζ),
      L F ζ hζ U ι s v
        (((KPGlobalTorusFunctionData.s F ζ hζ y).val *
          KPGlobalTorusFunctionData.N F ζ hζ
            (algebraMap F (KPGlobalTorusFunctionData.Adeles F) x)) * g) =
        L F ζ hζ U ι s v g) ∧
    (∀ (v : S) (h : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H)
      (x : KPGlobalTorusFunctionData.Adeles F) (g : KPGlobalTorusFunctionData.G F ζ hζ),
      L F ζ hζ U ι s v ((h.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
        KPGlobalTorusFunctionData.deltaHalf F ζ hζ h.val *
          ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character h : ℂ) *
            L F ζ hζ U ι s v g) := by
  have hCL : ∀ v : S, (ι v).val ∈ CommonLevel F ζ hζ U := fun v => (ι v).property.1
  have hKI : ∀ v : S, (ι v).val ∈ rightKInfinityFixed F ζ hζ :=
    fun v => (ι v).property.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v g u
    rw [L_formula, L_formula]
    obtain ⟨h1, h2⟩ := hCL v g u
    rw [h1]
    exact exp_smul_eq_of_support s _ _ _ h2
  · intro v g k
    rw [L_formula, L_formula, hKI v g k, archimedeanInsertion_alpha_right F ζ hζ g k]
  · intro v ε g
    let t : KPGlobalTorusFunctionData.E F ζ hζ :=
      (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val
    let h : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H :=
      ⟨t, (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).contains_center
        (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).property⟩
    have hN : KPGlobalTorusFunctionData.N F ζ hζ (0 : KPGlobalTorusFunctionData.Adeles F) = 1 :=
      (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
    have hp' : KPGlobalTorusFunctionData.p F ζ hζ
        (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val = 1 := by
      unfold KPGlobalTorusFunctionData.p
      have hker : KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε ∈
          (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).ker := by
        rw [← KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ]
        exact ⟨ε, rfl⟩
      have hp : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
          (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val.val = 1 := by
        rw [KPGlobalCenterRationalCharacter.centralRoot_formula]
        exact MonoidHom.mem_ker.mp hker
      have ht : ((KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).restrict
          (fun t ht => ht)) (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val =
            (1 : KPGlobalTorusFunctionData.ordinaryTorus F) := Subtype.ext hp
      change KPGlobalTorusFunctionData.torusRatio F _ = 1
      rw [ht, map_one]
    have hdelta : KPGlobalTorusFunctionData.delta F ζ hζ (h : KPGlobalTorusFunctionData.E F ζ hζ) = 1 := by
      change KPGlobalTorusFunctionData.delta F ζ hζ
        (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val = 1
      simp only [KPGlobalTorusFunctionData.delta, MonoidHom.comp_apply, hp', map_one]
    have hdh : KPGlobalTorusFunctionData.deltaHalf F ζ hζ
        (h : KPGlobalTorusFunctionData.E F ζ hζ) = 1 := by
      simp only [KPGlobalTorusFunctionData.deltaHalf, hdelta, Units.val_one, NNReal.coe_one,
        Real.sqrt_one, Complex.ofReal_one]
    have hnc : ((KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
        (h : KPGlobalTorusFunctionData.E F ζ hζ) : ℂˣ) : ℂ) = 1 := by
      change KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s
        (h : KPGlobalTorusFunctionData.E F ζ hζ) = 1
      simp only [KPGlobalTorusBorelTwistCompatibility.normPower, hdelta, Units.val_one,
        NNReal.coe_one, Real.log_one, mul_zero, Complex.ofReal_zero, Complex.exp_zero]
    have hlam : (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character h =
        KPGlobalTorusFunctionData.iota F ζ hζ ε :=
      KPGlobalCenterRationalCharacter.lambdaR_genuine F ζ hζ ε h (by rfl)
    have hsplit : ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character h : ℂˣ) =
        (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character h *
          KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
            (h : KPGlobalTorusFunctionData.E F ζ hζ) := rfl
    have hcoef : KPGlobalTorusFunctionData.deltaHalf F ζ hζ
          (h : KPGlobalTorusFunctionData.E F ζ hζ) *
        ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character h : ℂ) =
        ((KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : Circle) : ℂ) := by
      have h1 : (((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character h : ℂˣ) : ℂ)
          = (KPGlobalTorusFunctionData.iota F ζ hζ ε : ℂ) := by
        rw [hsplit, hlam, Units.val_mul, hnc, mul_one]
      rw [hdh, one_mul, h1]
      rfl
    have htv : (h : KPGlobalTorusFunctionData.E F ζ hζ).val =
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε :=
      KPGlobalCenterRationalCharacter.centralRoot_formula F ζ hζ ε
    have hprop := (KPContFlatSourceRecipe.flatR F ζ hζ s (ι v).val).property h 0 g
    rw [htv, hN, mul_one, hcoef] at hprop
    rw [L_formula, L_formula]
    change (KPContFlatSourceRecipe.flatR F ζ hζ s (ι v).val).val
        (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        (KPContFlatSourceRecipe.flatR F ζ hζ s (ι v).val).val g
    exact hprop
  · intro v y x g
    have hs : (KPGlobalTorusFunctionData.s F ζ hζ y).val =
        KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ (KubotaRankTwo.d F y 1)) := rfl
    have hN : KPGlobalTorusFunctionData.N F ζ hζ
          (algebraMap F (KPGlobalTorusFunctionData.Adeles F) x) =
        KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ (KubotaRankTwo.n F x)) := by
      rw [show KPGlobalTorusFunctionData.N F ζ hζ
            (algebraMap F (KPGlobalTorusFunctionData.Adeles F) x) =
          KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
            (KPRationalAdelicSplitting.N F ζ hζ
              (algebraMap F (KPGlobalTorusFunctionData.Adeles F) x)) from rfl,
        KPRationalAdelicSplitting.N_rational F ζ hζ x]
    have hmat : KubotaRankTwo.d F y 1 * KubotaRankTwo.n F x =
        Matrix.GeneralLinearGroup.mkOfDetNeZero !![(y : F), (y : F) * x; 0, 1]
          (by simpa [Matrix.det_fin_two] using Units.ne_zero y) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [KubotaRankTwo.d, KubotaRankTwo.n, Matrix.mul_apply, Fin.sum_univ_two]
    have hm : (Matrix.GeneralLinearGroup.mkOfDetNeZero
        !![(y : F), (y : F) * x; 0, 1]
        (by simpa [Matrix.det_fin_two] using Units.ne_zero y)) ∈
        KPRationalFlag.borel F := by
      change (Matrix.GeneralLinearGroup.mkOfDetNeZero
        !![(y : F), (y : F) * x; 0, 1] _ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
      simp
    have hb : Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero
        !![(y : F), (y : F) * x; 0, 1]
        (by simpa [Matrix.det_fin_two] using Units.ne_zero y)) ∈
        KPChamberBruhatTwoCells.rationalBorel F :=
      ⟨_, hm, rfl⟩
    have hkey : (KPGlobalTorusFunctionData.s F ζ hζ y).val *
        KPGlobalTorusFunctionData.N F ζ hζ
          (algebraMap F (KPGlobalTorusFunctionData.Adeles F) x) =
        DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.rational
          F ζ hζ
          (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero
            !![(y : F), (y : F) * x; 0, 1]
            (by simpa [Matrix.det_fin_two] using Units.ne_zero y))) := by
      rw [hs, hN, ← map_mul, ← KPAdelicCoverRestrictedProduct.rationalSection_mul, hmat]
      rw [← DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv_lift
          F ζ hζ,
        DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv_mk]
      exact (KPRationalAdelicSplitting.rationalPGLHom_mk F ζ hζ _).symm
    rw [L_formula, L_formula, hkey]
    exact DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.scalar_rational_borel_invariant
      F ζ hζ s (KPContFlatSourceRecipe.flatR F ζ hζ s (ι v).val) ⟨_, hb⟩ g
  · intro v h x g
    rw [L_formula, L_formula]
    exact (KPContFlatSourceRecipe.flatR F ζ hζ s (ι v).val).property h x g

theorem commonLevel_eq_fixedPlus_of_le
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (hU : KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤
      (KPContFlatSourceRecipe.D F ζ hζ).K) :
    CommonLevel F ζ hζ U =
      KPMsRationalCompactCrossPairing.fixedPlus F ζ hζ
        (KPContFlatSourceRecipe.D F ζ hζ) U := by
  ext f
  constructor
  · intro hf g u
    exact (hf g u).1
  · intro hf g u
    refine ⟨hf g u, ?_⟩
    have hk : KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤
        (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K := hU
    have hmem : u.val ∈ (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K :=
      hk u.property
    have hα := KPContFlatFullProductIwasawa.alpha_mul_compact F ζ hζ g ⟨u.val, hmem⟩
    rw [sub_eq_zero.mpr hα, Complex.ofReal_zero, zero_mul]

end DedekindZetaZeroFree.KPContFlatCommonLevelKernel

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspFrames.CoherentLevelsAndNormInvariance
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.KPShift81CoherentLevel
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def compactBaseLevel : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
  Classical.choose (KPCompactFiniteLevel.exists_level F ζ hζ)

theorem compactBaseLevel_le :
    KPGlobalTorusFunctionData.globalLevel F ζ hζ (compactBaseLevel F ζ hζ) ≤
      (KPContFlatSourceRecipe.D F ζ hζ).K :=
  Classical.choose_spec (KPCompactFiniteLevel.exists_level F ζ hζ)

def level (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
  ⟨U.toOpenSubgroup ⊓ (compactBaseLevel F ζ hζ).toOpenSubgroup,
    U.isCompact.inter_right (compactBaseLevel F ζ hζ).toOpenSubgroup.isClosed⟩

theorem level_le (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    (level F ζ hζ U).toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup := inf_le_left

theorem level_le_compact (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    KPGlobalTorusFunctionData.globalLevel F ζ hζ (level F ζ hζ U) ≤
      (KPContFlatSourceRecipe.D F ζ hζ).K :=
  (Subgroup.map_mono (show (level F ζ hζ U).toOpenSubgroup.toSubgroup ≤
    (compactBaseLevel F ζ hζ).toOpenSubgroup.toSubgroup from inf_le_right)).trans
      (compactBaseLevel_le F ζ hζ)

theorem globalLevel_le (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    KPGlobalTorusFunctionData.globalLevel F ζ hζ (level F ζ hζ U) ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U := Subgroup.map_mono (level_le F ζ hζ U)

theorem norm_right_level
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (level F ζ hζ U)) :
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ) (g * u.val) =
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ) g :=
  KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_right_compact F ζ hζ
    (KPContFlatSourceRecipe.D F ζ hζ) g ⟨u.val, level_le_compact F ζ hζ U u.property⟩

end DedekindZetaZeroFree.KPShift81CoherentLevel

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Borel.TorusRetraction
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ActualBorelRetraction
open KPGlobalTorusFunctionData
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def upper (x : Adeles F) : KPAdelicCoverRestrictedProduct.AdelicGL2 F :=
  Matrix.GeneralLinearGroup.transvection 0 1 (by decide) x
theorem upper_entries (x : Adeles F) (i j : Fin 2) :
    upper F x i j = (!![1, x; 0, 1]) i j := by
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.transvection]

theorem projected_root (x : Adeles F) :
    KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (N F ζ hζ x) =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) (upper F x) := by
  change QuotientGroup.mk' _ (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
    (rootTuple F ζ hζ x)) = _
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have he : ∀ v, KPAdelicCoverRestrictedProduct.adeleEval F v
      ((KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
        (rootTuple F ζ hζ x)) i j) =
      KPAdelicCoverRestrictedProduct.adeleEval F v (upper F x i j) := by
    intro v
    have h := congrArg (fun A : KPLocalCover.LocalGL2 F v => A i j)
      (KPAdelicCoverRestrictedProduct.restrictedProjection_eval F ζ hζ (rootTuple F ζ hζ x) v)
    change KPAdelicCoverRestrictedProduct.adeleEval F v
      ((KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ (rootTuple F ζ hζ x)) i j) = _ at h
    rw [h]
    fin_cases i <;> fin_cases j <;>
      simp [rootTuple, KPStandardLocalRootLifts.N, KPLocalCover.projection_apply,
        KPLocalCover.sectionMap, KubotaRankTwo.n, upper_entries]
  apply Prod.ext
  · funext w; exact he (Sum.inl w)
  · apply Subtype.ext; funext q; exact he (Sum.inr q)

theorem root_mem_borel (x : Adeles F) : N F ζ hζ x ∈ borel F ζ hζ := by
  refine ⟨upper F x, (projected_root F ζ hζ x).symm, ?_⟩
  simp [upper_entries]

def torusInBorel : E F ζ hζ →* borel F ζ hζ :=
  Subgroup.inclusion (by
    intro g hg
    obtain ⟨A, hA, h10, _⟩ := hg
    exact ⟨A, hA, h10⟩)

def rootInBorel : Multiplicative (Adeles F) →* borel F ζ hζ :=
  (Nhom F ζ hζ).codRestrict _ (fun x => root_mem_borel F ζ hζ x.toAdd)

private theorem root_torus_zero (x : Adeles F) (hx : N F ζ hζ x ∈ E F ζ hζ) : x = 0 := by
  obtain ⟨A, hA, h10, h01⟩ := hx
  rw [projected_root] at hA
  obtain ⟨u, hu⟩ := QuotientGroup.eq.mp hA
  have he : upper F x = A * Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
    change Matrix.GeneralLinearGroup.scalar (Fin 2) u = A⁻¹ * upper F x at hu
    rw [hu]; group
  have h := congrArg (fun B : KPAdelicCoverRestrictedProduct.AdelicGL2 F => B 0 1) he
  simpa [upper_entries, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, h01] using h

private theorem correction_trivial {V : Type*} [AddCommGroup V] [Module ℚ V]
    {G₀ H : Type*} [Group G₀] [Group H] (π : G₀ →* H) [Finite π.ker]
    (hc : π.ker ≤ Subgroup.center G₀)
    (f g : Multiplicative V →* G₀) (he : ∀ x, π (f x) = π (g x)) (x : V) :
    f (Multiplicative.ofAdd x) = g (Multiplicative.ofAdd x) := by
  letI : CommGroup π.ker :=
    { (inferInstance : Group π.ker) with
      mul_comm := by
        intro a b
        apply Subtype.ext
        exact (Subgroup.mem_center_iff.mp (hc a.property) b.val).symm }
  have hk (y : Multiplicative V) : f y * (g y)⁻¹ ∈ π.ker := by simp [he y]
  let d : Multiplicative V →* π.ker :=
    { toFun := fun y => ⟨f y * (g y)⁻¹, hk y⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by
        intro a b
        apply Subtype.ext
        have hcomm := Subgroup.mem_center_iff.mp (hc (hk b)) (g a)⁻¹
        simp only [map_mul, mul_inv_rev]
        calc
          f a * f b * ((g b)⁻¹ * (g a)⁻¹) = f a * (f b * (g b)⁻¹) * (g a)⁻¹ := by group
          _ = f a * (g a)⁻¹ * (f b * (g b)⁻¹) := by
            rw [mul_assoc, ← hcomm, ← mul_assoc] }
  exact mul_inv_eq_one.mp (congrArg Subtype.val (FiniteCentralBorel.finite_character_trivial d x))

theorem torus_conjugates_root (t : E F ζ hζ) (x : Adeles F) :
    t.val * N F ζ hζ x * t.val⁻¹ = N F ζ hζ ((p F ζ hζ t : Adeles F) * x) := by
  letI : Module ℚ (Adeles F) := Module.compHom (Adeles F) (algebraMap ℚ F)
  let π := KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
  have hfin : Finite π.ker := by
    rw [← KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ]
    exact Set.finite_range _ |>.to_subtype
  letI := hfin
  have hc : π.ker ≤ Subgroup.center (G F ζ hζ) := by
    rw [← KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ]
    exact KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
  let f := (MulAut.conj t.val).toMonoidHom.comp (Nhom F ζ hζ)
  let g := (Nhom F ζ hζ).comp
    (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (p F ζ hζ t : Adeles F)))
  apply correction_trivial π hc f g
  intro y
  change π (t.val * N F ζ hζ y.toAdd * t.val⁻¹) =
    π (N F ζ hζ ((p F ζ hζ t : Adeles F) * y.toAdd))
  obtain ⟨A, hA, h10, h01⟩ := t.property
  have hr := ratio_formula F
    ⟨π t.val, t.property⟩ A hA h10 h01
  have he : A * upper F y.toAdd = upper F ((p F ζ hζ t : Adeles F) * y.toAdd) * A := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        upper_entries, h10, h01]
    have hratio : (p F ζ hζ t : Adeles F) =
        ((diagonal_entries_units F A h10 h01).1.unit : Adeles F) *
        ((diagonal_entries_units F A h10 h01).2.unit⁻¹ : (Adeles F)ˣ) := hr
    rw [hratio]
    have h00 := (diagonal_entries_units F A h10 h01).1.unit_spec
    have h11 := (diagonal_entries_units F A h10 h01).2.unit_spec
    calc
      A 0 0 * y.toAdd = ((diagonal_entries_units F A h10 h01).1.unit : Adeles F) * y.toAdd :=
        congrArg (fun a : Adeles F => a * y.toAdd) h00.symm
      _ = ((diagonal_entries_units F A h10 h01).1.unit : Adeles F) *
          ((diagonal_entries_units F A h10 h01).2.unit⁻¹ : (Adeles F)ˣ) * y.toAdd *
          ((diagonal_entries_units F A h10 h01).2.unit : Adeles F) := by
        let u := (diagonal_entries_units F A h10 h01).1.unit
        let v := (diagonal_entries_units F A h10 h01).2.unit
        change (u : Adeles F) * y.toAdd = (u : Adeles F) * (v⁻¹ : (Adeles F)ˣ) * y.toAdd * (v : Adeles F)
        symm
        calc
          (u : Adeles F) * (v⁻¹ : (Adeles F)ˣ) * y.toAdd * (v : Adeles F) =
              (u : Adeles F) * y.toAdd * ((v⁻¹ : (Adeles F)ˣ) * (v : Adeles F)) := by ring
          _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      _ = _ := congrArg (fun a : Adeles F => _ * _ * y.toAdd * a) h11
  dsimp only [π]
  simp only [map_mul, map_inv, projected_root, ← hA]
  have hh := congrArg (QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)) he
  simp only [map_mul] at hh
  rw [hh, mul_assoc, mul_inv_cancel, mul_one]

private theorem factor_unique (t u : E F ζ hζ) (x y : Adeles F)
    (h : t.val * N F ζ hζ x = u.val * N F ζ hζ y) : t = u := by
  have hn : N F ζ hζ (-y) = (N F ζ hζ y)⁻¹ :=
    (Nhom F ζ hζ).map_inv (Multiplicative.ofAdd y)
  have he : N F ζ hζ (x - y) = t.val⁻¹ * u.val := by
    rw [sub_eq_add_neg, N_add, hn]
    calc
      _ = t.val⁻¹ * (t.val * N F ζ hζ x) * (N F ζ hζ y)⁻¹ := by group
      _ = _ := by rw [h]; group
  have hx : x - y = 0 := root_torus_zero F ζ hζ _
    (he ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ t.property) u.property)
  have hxy : x = y := sub_eq_zero.mp hx
  rw [hxy] at h
  exact Subtype.ext (mul_right_cancel h)

def factor (b : borel F ζ hζ) : E F ζ hζ × Adeles F :=
  ⟨(KPGlobalTorusBorelTwistCompatibility.actual_borel_factorization F ζ hζ b).choose,
    (KPGlobalTorusBorelTwistCompatibility.actual_borel_factorization F ζ hζ b).choose_spec.choose⟩
 theorem factor_spec (b : borel F ζ hζ) :
    b.val = (factor F ζ hζ b).1.val * N F ζ hζ (factor F ζ hζ b).2 :=
  (KPGlobalTorusBorelTwistCompatibility.actual_borel_factorization F ζ hζ b).choose_spec.choose_spec
theorem factor_torus (b : borel F ζ hζ) (t : E F ζ hζ) (x : Adeles F)
    (h : b.val = t.val * N F ζ hζ x) : (factor F ζ hζ b).1 = t :=
  factor_unique F ζ hζ _ _ _ _ ((factor_spec F ζ hζ b).symm.trans h)

def retraction : borel F ζ hζ →* E F ζ hζ where
  toFun b := (factor F ζ hζ b).1
  map_one' := factor_torus F ζ hζ 1 1 0 (by
    change (1 : G F ζ hζ) = 1 * N F ζ hζ 0
    have h0 : N F ζ hζ 0 = 1 := (Nhom F ζ hζ).map_one
    rw [h0, mul_one])
  map_mul' b c := by
    let t := (factor F ζ hζ b).1
    let u := (factor F ζ hζ c).1
    let x := (factor F ζ hζ b).2
    let y := (factor F ζ hζ c).2
    let z : Adeles F := (p F ζ hζ u⁻¹ : Adeles F) * x
    apply factor_torus F ζ hζ (b * c) (t * u) (z + y)
    have hc : u.val⁻¹ * N F ζ hζ x * u.val = N F ζ hζ z :=
      by simpa only [Subgroup.coe_inv, inv_inv] using torus_conjugates_root F ζ hζ u⁻¹ x
    have hcomm : N F ζ hζ x * u.val = u.val * N F ζ hζ z := by
      rw [← hc]; group
    change b.val * c.val = (t.val * u.val) * N F ζ hζ (z + y)
    rw [factor_spec F ζ hζ b, factor_spec F ζ hζ c, N_add]
    change (t.val * N F ζ hζ x) * (u.val * N F ζ hζ y) = _
    calc
      _ = t.val * (N F ζ hζ x * u.val) * N F ζ hζ y := by group
      _ = _ := by rw [hcomm]; group

@[simp] theorem retraction_torus (t : E F ζ hζ) :
    retraction F ζ hζ (torusInBorel F ζ hζ t) = t := by
  apply factor_torus F ζ hζ _ t 0
  change t.val = t.val * N F ζ hζ 0
  have h0 : N F ζ hζ 0 = 1 := (Nhom F ζ hζ).map_one
  rw [h0, mul_one]

@[simp] theorem retraction_root (x : Multiplicative (Adeles F)) :
    retraction F ζ hζ (rootInBorel F ζ hζ x) = 1 := by
  apply factor_torus F ζ hζ _ 1 x.toAdd
  change N F ζ hζ x.toAdd = 1 * N F ζ hζ x.toAdd
  rw [one_mul]

end DedekindZetaZeroFree.ActualBorelRetraction

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.PolarizationSubgroupCharacters
section







noncomputable section
open scoped NumberField Classical NNReal
namespace DedekindZetaZeroFree.KPSpatialSmoothing
open KPGlobalTorusFunctionData
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev P0 := KPMsRationalCompactCrossPairing.targetPolarization F ζ hζ 0

def inBorel : Subgroup (borel F ζ hζ) :=
  (P0 F ζ hζ).H.comap (ActualBorelRetraction.retraction F ζ hζ)

def actualC : Subgroup (G F ζ hζ) :=
  (inBorel F ζ hζ).map (borel F ζ hζ).subtype

 theorem c_mem_borel (c : actualC F ζ hζ) : c.val ∈ borel F ζ hζ := by
  obtain ⟨b, _, hb⟩ := c.property
  exact hb ▸ b.property

def cToBorel : actualC F ζ hζ →* borel F ζ hζ :=
  (actualC F ζ hζ).subtype.codRestrict _ (c_mem_borel F ζ hζ)

 theorem c_retraction_mem (c : actualC F ζ hζ) :
    ActualBorelRetraction.retraction F ζ hζ (cToBorel F ζ hζ c) ∈ (P0 F ζ hζ).H := by
  obtain ⟨b, hb, he⟩ := c.property
  have hh : cToBorel F ζ hζ c = b := Subtype.ext he.symm
  rw [hh]
  exact hb

def actualHCoordinate : actualC F ζ hζ →* (P0 F ζ hζ).H :=
  ((ActualBorelRetraction.retraction F ζ hζ).comp (cToBorel F ζ hζ)).codRestrict _
    (c_retraction_mem F ζ hζ)

theorem mem_actualC_iff (g : G F ζ hζ) :
    g ∈ actualC F ζ hζ ↔ ∃ (h : (P0 F ζ hζ).H) (x : Adeles F),
      g = h.val.val * N F ζ hζ x := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨t, x, hx⟩ := KPGlobalTorusBorelTwistCompatibility.actual_borel_factorization F ζ hζ b
    have he : b = ActualBorelRetraction.torusInBorel F ζ hζ t *
        ActualBorelRetraction.rootInBorel F ζ hζ (Multiplicative.ofAdd x) := Subtype.ext hx
    have ht : ActualBorelRetraction.retraction F ζ hζ b = t := by
      rw [he, map_mul, ActualBorelRetraction.retraction_torus,
        ActualBorelRetraction.retraction_root, mul_one]
    exact ⟨⟨t, ht ▸ hb⟩, x, hx⟩
  · rintro ⟨h, x, rfl⟩
    let b := ActualBorelRetraction.torusInBorel F ζ hζ h.val *
      ActualBorelRetraction.rootInBorel F ζ hζ (Multiplicative.ofAdd x)
    refine ⟨b, ?_, rfl⟩
    change ActualBorelRetraction.retraction F ζ hζ b ∈ (P0 F ζ hζ).H
    simp only [b, map_mul, ActualBorelRetraction.retraction_torus,
      ActualBorelRetraction.retraction_root, mul_one]
    exact h.property

 theorem half_one : deltaHalf F ζ hζ 1 = 1 := by
  simp [deltaHalf]

 theorem half_mul (t u : E F ζ hζ) :
    deltaHalf F ζ hζ (t * u) = deltaHalf F ζ hζ t * deltaHalf F ζ hζ u := by
  simp only [deltaHalf, map_mul, Units.val_mul, NNReal.coe_mul]
  rw [Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul]

end DedekindZetaZeroFree.KPSpatialSmoothing

end

section

noncomputable section
open scoped NumberField Classical NNReal
namespace DedekindZetaZeroFree.KPSpatialSmoothing
open KPGlobalTorusFunctionData
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem half_ne_zero (t : E F ζ hζ) : deltaHalf F ζ hζ t ≠ 0 := by
  have hp : 0 < (((delta F ζ hζ t : ℝ≥0) : ℝ)) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  unfold deltaHalf
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hp))

def actualChi : actualC F ζ hζ →* ℂˣ where
  toFun c := Units.mk0
    (deltaHalf F ζ hζ (actualHCoordinate F ζ hζ c).val *
      ((P0 F ζ hζ).character (actualHCoordinate F ζ hζ c) : ℂ))
    (mul_ne_zero (half_ne_zero F ζ hζ _) (Units.ne_zero _))
  map_one' := by
    apply Units.ext
    simp only [Units.val_mk0, map_one, Subgroup.coe_one, half_one,
      Units.val_one, one_mul]
  map_mul' a b := by
    apply Units.ext
    simp only [Units.val_mk0, map_mul, Subgroup.coe_mul, half_mul, Units.val_mul]
    ring

end DedekindZetaZeroFree.KPSpatialSmoothing

end
end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.NormOneEvaluationAlgebra
section









noncomputable section
open scoped NumberField Classical NNReal
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.NormOneTorusAlgebra
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPMsRationalCompactCrossPairing.ActualWeylFibreProof renaming p_weyl → p_weyl
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local notation "W" => KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ (KPCubicCoverConstruction.adelicW F ζ hζ)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def rightEvaluation (t : KPGlobalTorusFunctionData.E F ζ hζ) : KPGlobalTorusFunctionData.G F ζ hζ :=
  (KPMsRationalCompactCrossPairing.weylTorusConjugation F ζ hζ t).val

private theorem W_squared : W * W = 1 := by
  rw [← map_mul]
  have he : KPCubicCoverConstruction.adelicW F ζ hζ * KPCubicCoverConstruction.adelicW F ζ hζ = 1 := by
    simpa only [KPCubicCoverConstruction.adelicW,pow_two] using KPRationalAdelicSplitting.W_sq F ζ hζ
  rw [he,map_one]

private theorem W_rightEvaluation (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    W * rightEvaluation F ζ hζ t = t.val * W := by
  change W * (W * t.val * W⁻¹) = t.val * W
  have hw : W⁻¹ = W := inv_eq_of_mul_eq_one_left (W_squared F ζ hζ)
  rw [hw]
  calc W * (W * t.val * W) = (W*W)*t.val*W := by group
       _ = t.val*W := by rw [W_squared,one_mul]

theorem chamber_rightEvaluation (t : KPGlobalTorusFunctionData.E F ζ hζ)
    (x : A F) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    W * KPGlobalTorusFunctionData.N F ζ hζ x * (rightEvaluation F ζ hζ t * g) =
      t.val * (W * KPGlobalTorusFunctionData.N F ζ hζ
        (x * (KPGlobalTorusFunctionData.p F ζ hζ
          (KPMsRationalCompactCrossPairing.weylTorusConjugation F ζ hζ t))⁻¹.val) * g) := by
  let u := KPMsRationalCompactCrossPairing.weylTorusConjugation F ζ hζ t
  have hn := ActualBorelRetraction.torus_conjugates_root F ζ hζ u
    (x * (KPGlobalTorusFunctionData.p F ζ hζ u)⁻¹.val)
  have hx : (KPGlobalTorusFunctionData.p F ζ hζ u : A F) *
      (x * (KPGlobalTorusFunctionData.p F ζ hζ u)⁻¹.val) = x := by
    calc _ = x * ((KPGlobalTorusFunctionData.p F ζ hζ u : A F) *
        (KPGlobalTorusFunctionData.p F ζ hζ u)⁻¹.val) := by ring
         _ = x := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
  rw [hx] at hn
  have hr : KPGlobalTorusFunctionData.N F ζ hζ x * u.val =
      u.val * KPGlobalTorusFunctionData.N F ζ hζ
        (x * (KPGlobalTorusFunctionData.p F ζ hζ u)⁻¹.val) := by
    rw [← hn]
    group
  change W * KPGlobalTorusFunctionData.N F ζ hζ x * (u.val*g) = _
  rw [← mul_assoc, mul_assoc W,hr,← mul_assoc W]
  have hw : W * u.val = t.val*W := W_rightEvaluation F ζ hζ t
  rw [hw]
  dsimp [u]
  group

theorem rightEvaluation_abs (t : KPGlobalTorusFunctionData.E F ζ hζ)
    (ht : KPGlobalTorusFunctionData.delta F ζ hζ t = 1) :
    KPGlobalTorusFunctionData.ideleAbs F
      (KPGlobalTorusFunctionData.p F ζ hζ
        (KPMsRationalCompactCrossPairing.weylTorusConjugation F ζ hζ t)) = 1 := by
  rw [p_weyl, map_inv]
  change (KPGlobalTorusFunctionData.delta F ζ hζ t)⁻¹ = 1
  rw [ht, inv_one]
end DedekindZetaZeroFree.FourierContinuation.NormOneTorusAlgebra

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Borel.TraceFrequencyReduction
section







noncomputable section
open scoped NumberField
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPWildBorelFrequencyReduction
open KPGlobalTorusFunctionData

open _root_.DedekindZetaZeroFree.KPWildIndependentGenericity.NonzeroPeriod renaming global_root_continuous → KPWildIndependentGenericity.NonzeroPeriod.global_root_continuous
open _root_.DedekindZetaZeroFree.KPWildIndependentGenericity.NonzeroPeriod renaming globalRoot_rationalDiagonal_conjugation → KPWildIndependentGenericity.NonzeroPeriod.globalRoot_rationalDiagonal_conjugation
open _root_.DedekindZetaZeroFree.KPCompactFourier renaming char_integral_zero → KPCompactFourier.char_integral_zero

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem rational_root_invariant
    (θ : G F ζ hζ → ℂ)
    (hθ : ∀ γ g, θ (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ γ * g) = θ g)
    (t : F) (g : G F ζ hζ) :
    θ (N F ζ hζ (algebraMap F (Adeles F) t) * g) = θ g := by
  have he : N F ζ hζ (algebraMap F (Adeles F) t) =
      KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
        (KPRationalAdelicSplitting.rationalPGLQuotient F (KubotaRankTwo.n F t)) := by
    change KPRationalAdelicSplitting.pglN F ζ hζ _ = _
    rw [KPRationalAdelicSplitting.rationalPGLHom_mk]
    unfold KPRationalAdelicSplitting.pglN
    rw [KPRationalAdelicSplitting.N_rational]
  rw [he]
  exact hθ _ g

theorem borel_nontrivial_fourier_zero_iff_standard_trace_zero
    (μ : Measure (KPCompactFourier.AdditiveQuotient F))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (θ : G F ζ hζ → ℂ) (hθcont : Continuous θ)
    (hθrat : ∀ γ g, θ (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ γ * g) = θ g) :
    (∀ (b : borel F ζ hζ) (χ : AddChar (KPCompactFourier.AdditiveQuotient F) Circle),
      Continuous χ → χ ≠ 1 →
        (∫ x, θ (N F ζ hζ (KPCompactFourier.representative F x) * b.val) *
          (χ x : ℂ) ∂μ) = 0) ↔
    (∀ b : borel F ζ hζ,
      (∫ x, θ (N F ζ hζ (KPCompactFourier.representative F x) * b.val) *
        (adelicTraceQuotientCharacter F x : ℂ) ∂μ) = 0) := by
  constructor
  · intro h b
    exact h b (adelicTraceQuotientCharacter F)
      (continuous_adelicTraceQuotientCharacter F) (adelicTraceQuotientCharacter_ne_one F)
  · intro hp
    let : IsTopologicalGroup (G F ζ hζ) :=
      (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
    let n : AddChar (Adeles F) (borel F ζ hζ) :=
      { toFun := fun x => ActualBorelRetraction.rootInBorel F ζ hζ (Multiplicative.ofAdd x)
        map_zero_eq_one' := (ActualBorelRetraction.rootInBorel F ζ hζ).map_one
        map_add_eq_mul' := (ActualBorelRetraction.rootInBorel F ζ hζ).map_mul }
    let a : Fˣ → borel F ζ hζ := fun t =>
      ActualBorelRetraction.torusInBorel F ζ hζ
        ⟨rationalDiagonalLift F ζ hζ t, rationalDiagonalLift_mem F ζ hζ t⟩
    let θB : borel F ζ hζ → ℂ := fun b => θ b.val
    have hncont : Continuous n :=
      (KPWildIndependentGenericity.NonzeroPeriod.global_root_continuous F ζ hζ).subtype_mk _
    have hconj (t : Fˣ) (x : Adeles F) :
        n x * a t = a t * n (algebraMap F (Adeles F) (↑t⁻¹ : F) * x) := by
      apply Subtype.ext
      exact KPWildIndependentGenericity.NonzeroPeriod.globalRoot_rationalDiagonal_conjugation
        F ζ hζ t x
    have hθn (t : F) (b : borel F ζ hζ) :
        θB (n (algebraMap F (Adeles F) t) * b) = θB b :=
      rational_root_invariant F ζ hζ θ hθrat t b.val
    have hθa (t : Fˣ) (b : borel F ζ hζ) : θB (a t * b) = θB b := by
      change θ (rationalDiagonalLift F ζ hζ t * b.val) = θ b.val
      exact hθrat (KPRationalAdelicSplitting.rationalPGLQuotient F (rationalDiagonal F t)) b.val
    have hperiod (b : borel F ζ hζ) :
        KPCompactFourier.fourierPeriod F μ (adelicTraceCharacter F) n θB b = 0 := by
      convert hp b using 1
      apply integral_congr_ae
      filter_upwards [] with x
      congr 1
      have he := adelicTraceQuotientCharacter_mk F (KPCompactFourier.representative F x)
      have hx : (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F))
          (KPCompactFourier.representative F x) = x := Quotient.out_eq' x
      rw [hx] at he
      exact congrArg (fun z : Circle => (z : ℂ)) he.symm
    have hconst := kp_right_translate_periods_force_constant F μ (adelicTraceCharacter F)
      (continuous_adelicTraceCharacter F) (adelicTraceCharacter_ne_one F)
      (adelicTraceCharacter_diagonal F) n hncont a hconj θB
      (hθcont.comp continuous_subtype_val) hθn hθa hperiod
    intro b χ _hχ hχne
    have hf (x : KPCompactFourier.AdditiveQuotient F) :
        θ (N F ζ hζ (KPCompactFourier.representative F x) * b.val) =
        ∫ y, θ (N F ζ hζ (KPCompactFourier.representative F y) * b.val) ∂μ :=
      hconst b x
    calc
      _ = ∫ x, (∫ y, θ (N F ζ hζ (KPCompactFourier.representative F y) * b.val) ∂μ) *
          (χ x : ℂ) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => congrArg (fun c : ℂ => c * (χ x : ℂ)) (hf x))
      _ = 0 := by
        rw [integral_const_mul, KPCompactFourier.char_integral_zero μ χ hχne, mul_zero]

end DedekindZetaZeroFree.KPWildBorelFrequencyReduction

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.IsolatedSpectralProjections
section






namespace DedekindZetaZeroFree.KPIsolatedProjection

open scoped InnerProductSpace

noncomputable section

def IsIsolatedSpectralPoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : H →L[ℂ] H) (β : ℝ) : Prop :=
  (β : ℂ) ∈ spectrum ℂ B ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ spectrum ℂ B, dist w (β : ℂ) < ε → w = (β : ℂ)

def eigenspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (β : ℝ) : Submodule ℂ H :=
  (B - (β : ℂ) • (1 : H →L[ℂ] H)).ker

instance eigenspace_completeSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) (β : ℝ) :
    CompleteSpace (eigenspace B β) := by
  unfold eigenspace
  infer_instance

end

end DedekindZetaZeroFree.KPIsolatedProjection

section

namespace DedekindZetaZeroFree.KPIsolatedProjection

open scoped InnerProductSpace

noncomputable section

def projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : H →L[ℂ] H) (β : ℝ) : H →L[ℂ] H :=
  (eigenspace B β).starProjection

private theorem continuousOn_isolated_ite
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (β : ℝ) (hiso : IsIsolatedSpectralPoint B β)
    (a : ℂ) (F : ℂ → ℂ)
    (hF : ∀ w ∈ spectrum ℂ B, w ≠ (β : ℂ) → ContinuousAt F w) :
    ContinuousOn (fun w => if w = (β : ℂ) then a else F w) (spectrum ℂ B) := by
  classical
  intro w hw
  by_cases he : w = (β : ℂ)
  · subst w
    obtain ⟨ε, hε, hi⟩ := hiso.2
    apply (continuousWithinAt_const (b := a)).congr_of_eventuallyEq _ (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (β : ℂ) hε),
      self_mem_nhdsWithin] with z hz hzs
    simp [hi z hzs hz]
  · apply (hF w hw he).continuousWithinAt.congr_of_eventuallyEq _ (by simp [he])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds he)] with z hz
    simp_all

theorem projection_eq_cfc
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (β : ℝ)
    (hβ : β ≠ 0) (hiso : IsIsolatedSpectralPoint B β) :
    projection B β = cfc (fun w : ℂ => if w = (β : ℂ) then (1 : ℂ) else 0) B := by
  classical
  let f : ℂ → ℂ := fun w => if w = (β : ℂ) then 1 else 0
  let g : ℂ → ℂ := fun w => if w = (β : ℂ) then 0 else (w - (β : ℂ))⁻¹
  have hn : IsStarNormal B := hB.isStarNormal
  have hf : ContinuousOn f (spectrum ℂ B) :=
    continuousOn_isolated_ite B β hiso 1 (fun _ => 0) (by intros; fun_prop)
  have hg : ContinuousOn g (spectrum ℂ B) :=
    continuousOn_isolated_ite B β hiso 0 _ (by
      intro w hw he
      exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr he))
  have hP : IsStarProjection (cfc f B) := by
    constructor
    · change cfc f B * cfc f B = cfc f B
      rw [← cfc_mul f f B hf hf]
      apply cfc_congr
      intro w hw
      simp [f]
    · change star (cfc f B) = cfc f B
      rw [← cfc_star]
      apply cfc_congr
      intro w hw
      simp [f]
  have hmul : (B - (β : ℂ) • 1) * cfc f B = 0 := by
    have hd : cfc (fun w : ℂ => w - (β : ℂ)) B = B - (β : ℂ) • 1 := by
      rw [cfc_sub (fun w : ℂ => w) (fun _ : ℂ => (β : ℂ)) B
        continuousOn_id continuousOn_const, cfc_id' ℂ B hn, cfc_const (β : ℂ) B hn]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [← hd, ← cfc_mul _ f B (by fun_prop) hf, ← cfc_const_zero ℂ B]
    apply cfc_congr
    intro w hw
    by_cases he : w = (β : ℂ) <;> simp [f, he]
  have hinv : cfc g B * (B - (β : ℂ) • 1) = 1 - cfc f B := by
    have hd : cfc (fun w : ℂ => w - (β : ℂ)) B = B - (β : ℂ) • 1 := by
      rw [cfc_sub (fun w : ℂ => w) (fun _ : ℂ => (β : ℂ)) B
        continuousOn_id continuousOn_const, cfc_id' ℂ B hn, cfc_const (β : ℂ) B hn]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [← hd, ← cfc_mul g _ B hg (by fun_prop), ← cfc_const_one ℂ B,
      ← cfc_sub _ f B continuousOn_const hf]
    apply cfc_congr
    intro w hw
    by_cases he : w = (β : ℂ)
    · simp [f, g, he]
    · simp [f, g, he, sub_ne_zero.mpr he]
  apply ContinuousLinearMap.IsStarProjection.ext
    (isStarProjection_starProjection (U := eigenspace B β)) hP
  change (eigenspace B β).starProjection.range = (cfc f B).range
  rw [Submodule.range_starProjection]
  apply le_antisymm
  · intro x hx
    refine ⟨x, ?_⟩
    have hz : (B - (β : ℂ) • 1) x = 0 := hx
    have ht := congrArg (fun T : H →L[ℂ] H => T x) hinv
    simp only [ContinuousLinearMap.mul_apply, hz, map_zero,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at ht
    exact (sub_eq_zero.mp ht.symm).symm
  · rintro x ⟨y, rfl⟩
    change (B - (β : ℂ) • 1) (cfc f B y) = 0
    exact congrArg (fun T : H →L[ℂ] H => T y) hmul

theorem projection_spec
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (β : ℝ)
    (hβ : β ≠ 0) (hiso : IsIsolatedSpectralPoint B β) :
    projection B β ≠ 0 ∧ IsSelfAdjoint (projection B β) ∧
    projection B β * projection B β = projection B β ∧
    (projection B β).range = eigenspace B β ∧
    B * projection B β = (β : ℂ) • projection B β ∧
    projection B β * B = (β : ℂ) • projection B β := by
  classical
  have hP : IsSelfAdjoint (projection B β) := isSelfAdjoint_starProjection _
  have hmul : B * projection B β = (β : ℂ) • projection B β := by
    ext x
    have hx := (eigenspace B β).starProjection_apply_mem x
    change B (projection B β x) - (β : ℂ) • projection B β x = 0 at hx
    exact sub_eq_zero.mp hx
  refine ⟨?_, hP, (eigenspace B β).isIdempotentElem_starProjection,
    Submodule.range_starProjection _, hmul, ?_⟩
  · rw [projection_eq_cfc B hB β hβ hiso]
    intro hz
    have hf : ContinuousOn (fun w : ℂ => if w = (β : ℂ) then (1 : ℂ) else 0)
        (spectrum ℂ B) :=
      continuousOn_isolated_ite B β hiso 1 (fun _ => 0) (by intros; fun_prop)
    have he := eqOn_of_cfc_eq_cfc (hz.trans (cfc_const_zero ℂ B).symm)
      hf continuousOn_const hB.isStarNormal hiso.1
    simpa using he
  · have he := congrArg star hmul
    simpa only [star_mul, hP.star_eq, hB.star_eq, star_smul, Complex.star_def,
      Complex.conj_ofReal] using he

theorem projection_finiteRank
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (β : ℝ) [FiniteDimensional ℂ (eigenspace B β)] :
    FiniteDimensional ℂ (projection B β).range := by
  rw [projection, Submodule.range_starProjection]
  infer_instance

theorem isUnit_gap_add_projection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (β : ℝ)
    (hβ : β ≠ 0) (hiso : IsIsolatedSpectralPoint B β) :
    IsUnit (1 - (β : ℂ)⁻¹ • B + projection B β) := by
  classical
  let f : ℂ → ℂ := fun w => if w = (β : ℂ) then 1 else 0
  have hn : IsStarNormal B := hB.isStarNormal
  have hf : ContinuousOn f (spectrum ℂ B) :=
    continuousOn_isolated_ite B β hiso 1 (fun _ => 0) (by intros; fun_prop)
  have he : cfc (fun w => 1 - (β : ℂ)⁻¹ * w + f w) B =
      1 - (β : ℂ)⁻¹ • B + projection B β := by
    rw [cfc_add B (fun w : ℂ => 1 - (β : ℂ)⁻¹ * w) f (by fun_prop) hf,
      cfc_sub (fun _ : ℂ => 1) (fun w : ℂ => (β : ℂ)⁻¹ * w) B
        continuousOn_const (by fun_prop), cfc_const_one ℂ B hn]
    rw [← projection_eq_cfc B hB β hβ hiso]
    congr 2
    exact cfc_smul_id (β : ℂ)⁻¹ B hn
  rw [← he]
  apply (isUnit_cfc_iff _ B ((by fun_prop : ContinuousOn
    (fun w : ℂ => 1 - (β : ℂ)⁻¹ * w) (spectrum ℂ B)).add hf) hn).mpr
  intro w hw
  change 1 - (β : ℂ)⁻¹ * w + f w ≠ 0
  have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  by_cases he : w = (β : ℂ)
  · simp [f, he, hb]
  · simp only [f, if_neg he, add_zero]
    intro hz
    apply he
    have hz' : (β : ℂ)⁻¹ * w = 1 := (sub_eq_zero.mp hz).symm
    have := congrArg (fun z : ℂ => (β : ℂ) * z) hz'
    simpa [← mul_assoc, hb] using this

end
end DedekindZetaZeroFree.KPIsolatedProjection

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.RegularSymmetriesAndUniformRightLevels
section









section

noncomputable section
open scoped Classical NumberField NNReal Topology Pointwise

namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ResidualChamberConstruction.RegularSymmetrySteps

private theorem invariant_level {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N K : Subgroup G) [N.Normal]
    (hK : IsCompact (K : Set G))
    (hb : ∀ W : Set N, W ∈ nhds 1 → ∃ U : CompactOpenLevel N,
      (U.toOpenSubgroup : Set N) ⊆ W) :
    ∃ U : CompactOpenLevel N, K ≤ Subgroup.normalizer (U.toOpenSubgroup.toSubgroup.map N.subtype) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨U₀, _⟩ := hb Set.univ (by simp)
  let c (k : K) : N →* N :=
    { toFun := fun n => ⟨k.val * n.val * k.val⁻¹, Subgroup.Normal.conj_mem n.val n.property k.val⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by intro a b; apply Subtype.ext; dsimp; group }
  let U : Subgroup N := ⨅ k : K, U₀.toOpenSubgroup.toSubgroup.comap (c k)
  have hUc : Continuous (fun p : K × N => c p.1 p.2) := by
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst).inv |>.subtype_mk _
  have hopen : IsOpen (U : Set N) := by
    have he : (U : Set N) = (Prod.snd '' ((fun p : K × N => c p.1 p.2) ⁻¹'
        (U₀.toOpenSubgroup : Set N)ᶜ))ᶜ := by
      ext n
      simp [U, Subgroup.mem_iInf, Subgroup.mem_comap, Set.mem_image]
    rw [he]
    exact (isClosedMap_snd_of_compactSpace _
      (U₀.toOpenSubgroup.isOpen.isClosed_compl.preimage hUc)).isOpen_compl
  have hsub : U ≤ U₀.toOpenSubgroup.toSubgroup := by
    intro n hn
    have h := Subgroup.mem_iInf.mp hn (1 : K)
    simpa [c] using h
  have hcompact : IsCompact (U : Set N) :=
    U₀.isCompact.of_isClosed_subset (OpenSubgroup.isClosed ⟨U, hopen⟩) hsub
  refine ⟨⟨⟨U, hopen⟩, hcompact⟩, ?_⟩
  intro k hk
  rw [Subgroup.mem_normalizer_iff]
  intro n
  constructor
  · intro hn
    obtain ⟨a, ha, rfl⟩ := hn
    refine ⟨⟨k * a.val * k⁻¹, Subgroup.Normal.conj_mem a.val a.property k⟩, ?_, rfl⟩
    apply Subgroup.mem_iInf.mpr
    intro l
    have h := Subgroup.mem_iInf.mp ha (l * ⟨k,hk⟩)
    change (c l ⟨k * a.val * k⁻¹, _⟩) ∈ U₀.toOpenSubgroup
    change (c (l * ⟨k,hk⟩) a) ∈ U₀.toOpenSubgroup at h
    convert h using 1
    apply Subtype.ext
    dsimp [c]
    group
  · intro hn
    obtain ⟨a, ha, he⟩ := hn
    change a.val = k * n * k⁻¹ at he
    have hna : n = k⁻¹ * a.val * k := by rw [he]; group
    refine ⟨⟨n, ?_⟩, ?_, rfl⟩
    · rw [hna]; simpa using Subgroup.Normal.conj_mem a.val a.property k⁻¹
    · apply Subgroup.mem_iInf.mpr
      intro l
      have h := Subgroup.mem_iInf.mp ha (l * ⟨k⁻¹, K.inv_mem hk⟩)
      change (c l ⟨n, _⟩) ∈ U₀.toOpenSubgroup
      change (c (l * ⟨k⁻¹, K.inv_mem hk⟩) a) ∈ U₀.toOpenSubgroup at h
      convert h using 1
      apply Subtype.ext
      dsimp [c]
      rw [hna]
      group

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
open KPGlobalTorusBorelNormTwistTransport
open KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent

 def raw (D : KPGlobalTorusBorelTwistCompatibility.IwasawaData F ζ hζ) :
    IwasawaData F ζ hζ := ⟨D.K, D.compact, D.decomposition, D.overlap⟩

private theorem norm_compact_supergroup
    (D : KPGlobalTorusBorelTwistCompatibility.IwasawaData F ζ hζ)
    (L : Subgroup (G F ζ hζ)) (hL : IsCompact (L : Set (G F ζ hζ))) (hKL : D.K ≤ L)
    (l : L) : iwasawaNorm F ζ hζ (raw D) l.val = 1 := by
  let f : G F ζ hζ → ℝ := fun g => ((iwasawaNorm F ζ hζ (raw D) g : ℝ≥0) : ℝ)
  have hc : Continuous f := fullCusp_iwasawaNorm_continuous F ζ hζ D
  have hp : ∀ g, 0 < f g := fun g => by
    exact_mod_cast pos_iff_ne_zero.mpr (Units.ne_zero (iwasawaNorm F ζ hζ (raw D) g))
  obtain ⟨m, hm, hmax⟩ := hL.exists_isMaxOn ⟨1,L.one_mem⟩ hc.continuousOn
  have hB : ∀ (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F),
      t.val * KPGlobalTorusFunctionData.N F ζ hζ x ∈ L →
      KPGlobalTorusFunctionData.delta F ζ hζ t = 1 := by
    intro t x hb
    let b := t.val * KPGlobalTorusFunctionData.N F ζ hζ x
    have hmul : ∀ g, f (b * g) =
        (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) * f g := by
      intro g
      dsimp [f,b]
      rw [iwasawaNorm_borel_mul F ζ hζ (raw D) t x g, Units.val_mul, NNReal.coe_mul]
    have h₁ : f (b * m) ≤ f m := hmax (L.mul_mem hb hm)
    rw [hmul] at h₁
    have h₂ : f (b⁻¹ * m) ≤ f m := hmax (L.mul_mem (L.inv_mem hb) hm)
    have h₃ := hmul (b⁻¹ * m)
    rw [mul_inv_cancel_left] at h₃
    have he : (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) = 1 := by
      have hd : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) := by
        exact_mod_cast pos_iff_ne_zero.mpr (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ t))
      have hmpos := hp m
      nlinarith
    apply Units.ext
    exact NNReal.coe_injective he
  obtain ⟨t,x,k,he⟩ := D.decomposition l.val
  have hb : t.val * KPGlobalTorusFunctionData.N F ζ hζ x ∈ L := by
    have hh : t.val * KPGlobalTorusFunctionData.N F ζ hζ x = l.val * k.val⁻¹ := by rw [he]; group
    rw [hh]
    exact L.mul_mem l.property (L.inv_mem (hKL k.property))
  rw [he, iwasawaNorm_formula F ζ hζ (raw D) t x k]
  exact hB t x hb

theorem exists_iwasawaNorm_right_level
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ) :
    ∃ U : KPMsRationalCompactCrossPairing.Level F ζ hζ,
      ∀ g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
        KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D (g * u.val) =
          KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g := by
  let N := KPGlobalTorusFunctionData.finitePart F ζ hζ
  have hn : N.Normal := by
    dsimp [N]
    rw [KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure F ζ hζ]
    exact ActualFiniteFactor.finiteSubgroup_normal F ζ hζ
  letI := hn
  obtain ⟨U, hU⟩ := invariant_level N D.K D.compact
    (KPGlobalTorusFiniteStagesCofinality.finitePart_compactOpen_basis F ζ hζ)
  let L := D.K ⊔ KPGlobalTorusFunctionData.globalLevel F ζ hζ U
  have hL : IsCompact (L : Set (G F ζ hζ)) := by
    dsimp [L]
    rw [Subgroup.coe_mul_of_left_le_normalizer_right D.K
      (KPGlobalTorusFunctionData.globalLevel F ζ hζ U) hU]
    exact D.compact.mul (globalLevel_isCompact F ζ hζ U)
  refine ⟨U, ?_⟩
  intro g u
  obtain ⟨t,x,k,rfl⟩ := D.decomposition g
  change iwasawaNorm F ζ hζ (raw D)
    (((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val) * u.val) =
    iwasawaNorm F ζ hζ (raw D) ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val)
  rw [mul_assoc, iwasawaNorm_borel_mul F ζ hζ (raw D) t x,
    iwasawaNorm_formula F ζ hζ (raw D) t x k]
  have hku : k.val * u.val ∈ L := L.mul_mem
    ((show D.K ≤ L from le_sup_left) k.property)
    ((show KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤ L from le_sup_right) u.property)
  rw [norm_compact_supergroup D L hL le_sup_left ⟨_,hku⟩, mul_one]

end DedekindZetaZeroFree.KPGlobalResidualKernel.ResidualChamberConstruction.RegularSymmetrySteps

end

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.FiniteNormTranslationRange
section







noncomputable section
open scoped Classical NumberField Topology NNReal
namespace DedekindZetaZeroFree.KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ}

theorem iwasawaNorm_finite_locallyConstant :
    IsLocallyConstant (fun n : KPGlobalTorusFunctionData.finitePart F ζ hζ =>
      KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D n.val) := by
  obtain ⟨J, hJ⟩ := KPGlobalResidualKernel.ResidualChamberConstruction.RegularSymmetrySteps.exists_iwasawaNorm_right_level D
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (J.toOpenSubgroup : Set _),
    J.toOpenSubgroup.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simp
  · intro y hy
    have h := hJ x.val ⟨(x⁻¹ * y).val, ⟨x⁻¹ * y, hy, rfl⟩⟩
    simpa using h

theorem logIncrement_finite_locallyConstant
    (u : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    IsLocallyConstant (fun k : D.K => logIncrement (D := D) k.val u.val) := by
  have hn : (KPGlobalTorusFunctionData.finitePart F ζ hζ).Normal := by
    rw [KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure F ζ hζ]
    exact ActualFiniteFactor.finiteSubgroup_normal F ζ hζ
  let c : D.K → KPGlobalTorusFunctionData.finitePart F ζ hζ := fun k =>
    ⟨k.val * u.val * k.val⁻¹, hn.conj_mem u.val u.property k.val⟩
  have hc : Continuous c :=
    ((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.inv).subtype_mk _
  have hl := (iwasawaNorm_finite_locallyConstant (D := D)).comp_continuous hc
  have hl' := hl.comp (fun n : (ℝ≥0)ˣ => Real.log ((n : ℝ≥0) : ℝ))
  convert hl' using 1
  funext k
  let d : KPGlobalTorusBorelNormTwistTransport.IwasawaData F ζ hζ :=
    ⟨D.K, D.compact, D.decomposition, D.overlap⟩
  have h₁ : KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
      (k.val * u.val) =
      KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D (c k).val := by
    have h := KPGlobalTorusBorelNormTwistTransport.iwasawaNorm_right_compact F ζ hζ d
      (c k).val k
    change KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
      ((c k).val * k.val) = KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D (c k).val at h
    simpa [c, mul_assoc] using h
  have h₂ : KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D k.val = 1 :=
    KPGlobalTorusBorelNormTwistTransport.iwasawaNorm_compact F ζ hζ d k
  simp [logIncrement, h₁, h₂]

theorem logIncrement_finite_range
    (u : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    (Set.range (fun g => logIncrement (D := D) g u.val)).Finite :=
  logIncrement_range_finite u.val (logIncrement_finite_locallyConstant u)

theorem logIncrement_finite_global_locallyConstant
    (u : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    IsLocallyConstant (fun g => logIncrement (D := D) g u.val) := by
  have hn := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_iwasawaNorm_continuous F ζ hζ D
  have hn0 (g : KPMsRationalCompactCrossPairing.G F ζ hζ) :
      (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (Units.ne_zero _)
  have hc : Continuous (fun g => logIncrement (D := D) g u.val) := by
    exact ((hn.comp (continuous_id.mul continuous_const)).log (fun g => hn0 (g * u.val))).sub
      (hn.log hn0)
  let B := Set.range (fun g => logIncrement (D := D) g u.val)
  letI : Finite B := (logIncrement_finite_range u).to_subtype
  have hb : Continuous (fun g => (⟨logIncrement (D := D) g u.val, Set.mem_range_self g⟩ : B)) :=
    hc.subtype_mk _
  exact ((IsLocallyConstant.iff_continuous _).mpr hb).comp Subtype.val

end DedekindZetaZeroFree.KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Convolution.UniformFiniteLevel
section









section

noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ActualSourceStage
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance sourceStageBorel (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance sourceStageBorelSpace (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩
local instance sourceStageTopGroup : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1

def alpha (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (g : G F ζ hζ) : ℂ :=
  (Real.log (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
    (KPLiteralChamber.literalIwasawa F ζ hζ K hK) g : NNReal) : ℝ)) : ℂ)

def source (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) (f : Flat F ζ hζ K) (a : G F ζ hζ) (s : ℂ)
    (h : C(K, ℂ)) : Functions F ζ hζ :=
  fun g => Complex.exp (-s * alpha F ζ hζ K hK g) *
    ∫ k : K, h k * f.val s (g * k.val * a) ∂μ

def kernelTranslate (K : Subgroup (G F ζ hζ)) (b : K) : C(K, ℂ) →ₗ[ℂ] C(K, ℂ) where
  toFun h := ⟨fun k => h (b⁻¹ * k), h.continuous.comp (continuous_const.mul continuous_id)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def kernelRepresentation (K : Subgroup (G F ζ hζ)) : Representation ℂ K C(K, ℂ) where
  toFun := kernelTranslate F ζ hζ K
  map_one' := by ext h k; simp [kernelTranslate]
  map_mul' b c := by
    ext h k
    change h ((b * c)⁻¹ * k) = h (c⁻¹ * (b⁻¹ * k))
    rw [mul_inv_rev, mul_assoc]

lemma alpha_right_compact (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (g : G F ζ hζ) (b : K) : alpha F ζ hζ K hK (g * b.val) = alpha F ζ hζ K hK g := by
  unfold alpha
  rw [KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_right_compact F ζ hζ
    (KPLiteralChamber.literalIwasawa F ζ hζ K hK) g b]

lemma source_intertwines (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] (f : Flat F ζ hζ K) (a : G F ζ hζ) (s : ℂ)
    (h : C(K, ℂ)) (b : K) :
    source F ζ hζ K hK μ f a s (kernelTranslate F ζ hζ K b h) =
      rightAction F ζ hζ b.val (source F ζ hζ K hK μ f a s h) := by
  ext g
  change Complex.exp (-s * alpha F ζ hζ K hK g) * (∫ k : K, h (b⁻¹ * k) * f.val s (g * k.val * a) ∂μ) =
    Complex.exp (-s * alpha F ζ hζ K hK (g * b.val)) * (∫ k : K, h k * f.val s ((g * b.val) * k.val * a) ∂μ)
  rw [alpha_right_compact]
  congr 1
  rw [← integral_mul_left_eq_self (fun k : K => h (b⁻¹ * k) * f.val s (g * k.val * a)) b]
  apply integral_congr_ae
  filter_upwards with k
  simp only [inv_mul_cancel_left, Subgroup.coe_mul, mul_assoc]

lemma source_integrable (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (f : Flat F ζ hζ K) (a : G F ζ hζ) (s : ℂ)
    (h : C(K, ℂ)) (g : G F ζ hζ) :
    Integrable (fun k : K => h k * f.val s (g * k.val * a)) μ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  exact (h.continuous.mul ((f.property.1 s).1.1.comp
    ((continuous_const.mul continuous_subtype_val).mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

def sourceMap (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (f : Flat F ζ hζ K) (a : G F ζ hζ) (s : ℂ) :
    C(K, ℂ) →ₗ[ℂ] Functions F ζ hζ where
  toFun := source F ζ hζ K hK μ f a s
  map_add' h l := by
    ext g
    simp only [source, ContinuousMap.add_apply, add_mul, Pi.add_apply]
    rw [integral_add (source_integrable F ζ hζ K hK μ f a s h g)
      (source_integrable F ζ hζ K hK μ f a s l g), mul_add]
  map_smul' c h := by
    ext g
    simp only [source, ContinuousMap.smul_apply, smul_eq_mul, Pi.smul_apply, mul_assoc]
    rw [integral_const_mul]
    simp only [RingHom.id_apply]
    ring

lemma source_continuous (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (f : Flat F ζ hζ K) (a : G F ζ hζ) (s : ℂ)
    (h : C(K, ℂ)) : Continuous (source F ζ hζ K hK μ f a s h) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  have hc : Continuous (fun p : G F ζ hζ × K => h p.2 * f.val s (p.1 * p.2.val * a)) :=
    (h.continuous.comp continuous_snd).mul ((f.property.1 s).1.1.comp
      ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_const))
  have hi : Continuous (fun g : G F ζ hζ => ∫ k : K, h k * f.val s (g * k.val * a) ∂μ) := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support (μ := μ) isCompact_univ
      hc.continuousOn (fun _ _ _ hk => (hk (Set.mem_univ _)).elim)
  apply Continuous.mul _ hi
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (KPLiteralChamber.JointProfile.literal_log_modulus_continuous F ζ hζ K hK))).cexp

lemma alpha_borel (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) (g : G F ζ hζ) :
    alpha F ζ hζ K hK ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      (Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) : ℂ) +
        alpha F ζ hζ K hK g := by
  unfold alpha
  rw [KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul F ζ hζ
    (KPLiteralChamber.literalIwasawa F ζ hζ K hK) t x g,
    Units.val_mul, NNReal.coe_mul, Real.log_mul
      (NNReal.coe_ne_zero.mpr (Units.ne_zero _))
      (NNReal.coe_ne_zero.mpr (Units.ne_zero _)), Complex.ofReal_add]

lemma source_covariance (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) (f : Flat F ζ hζ K) (a : G F ζ hζ) (s : ℂ) (h : C(K, ℂ))
    (r : R F ζ hζ) (x : KPAdeles F) (g : G F ζ hζ) :
    source F ζ hζ K hK μ f a s h ((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1 / 2) *
        (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) *
        source F ζ hζ K hK μ f a s h g := by
  let d : ℂ := (Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) : ℂ)
  simp only [source, alpha_borel]
  have hi : (∫ k : K, h k * f.val s
      (((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) * k.val * a) ∂μ) =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1 / 2 + s) *
          (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) *
            ∫ k : K, h k * f.val s (g * k.val * a) ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with k
    have hg : ((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) * k.val * a =
        (r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * (g * k.val * a) := by group
    rw [hg, (f.property.1 s).2 r x]
    ring
  rw [hi]
  simp only [KPGlobalExceptionalParameter.realLogPower]
  have he : Complex.exp (-s * (d + alpha F ζ hζ K hK g)) * Complex.exp ((1 / 2 + s) * d) =
      Complex.exp ((1 / 2) * d) * Complex.exp (-s * alpha F ζ hζ K hK g) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  change Complex.exp (-s * (d + alpha F ζ hζ K hK g)) *
    (Complex.exp ((1 / 2 + s) * d) * _ * _) = Complex.exp ((1 / 2) * d) * _ * (Complex.exp (-s * alpha F ζ hζ K hK g) * _)
  calc
    _ = (Complex.exp (-s * (d + alpha F ζ hζ K hK g)) * Complex.exp ((1 / 2 + s) * d)) *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) * (∫ k : K, h k * f.val s (g * k.val * a) ∂μ) := by ring
    _ = _ := by rw [he]; ring

def KernelFinite (K : Subgroup (G F ζ hζ)) (h : C(K, ℂ)) : Prop :=
  ∃ W : Submodule ℂ C(K, ℂ), Module.Finite ℂ W ∧ h ∈ W ∧
    ∀ b : K, ∀ l ∈ W, kernelTranslate F ζ hζ K b l ∈ W

lemma kernelFinite_matrixCoeff (K : Subgroup (G F ζ hζ))
    (n : ℕ) (π : ContRepresentation ℂ K (EuclideanSpace ℂ (Fin n)))
    (hπ : Continuous π) (v w : EuclideanSpace ℂ (Fin n)) :
    KernelFinite F ζ hζ K (TauCeti.ContRepresentation.matrixCoeff π hπ v w) := by
  let L := TauCeti.ContRepresentation.matrixCoeffₛₗ π hπ v
  refine ⟨L.range, Module.Finite.range L, ⟨w, rfl⟩, ?_⟩
  intro b l hl
  obtain ⟨w', rfl⟩ := hl
  refine ⟨(π b⁻¹).adjoint w', ?_⟩
  ext k
  change TauCeti.ContRepresentation.matrixCoeff π hπ v ((π b⁻¹).adjoint w') k =
    TauCeti.ContRepresentation.matrixCoeff π hπ v w' (b⁻¹ * k)
  simp only [TauCeti.ContRepresentation.matrixCoeff_apply, ContinuousLinearMap.adjoint_inner_right]
  congr 1
  rw [← mul_apply_eq_comp, ← map_mul]

private lemma kernelFinite_add (K : Subgroup (G F ζ hζ)) (h l : C(K, ℂ))
    (hh : KernelFinite F ζ hζ K h) (hl : KernelFinite F ζ hζ K l) :
    KernelFinite F ζ hζ K (h + l) := by
  obtain ⟨W, hW, hhW, hWi⟩ := hh
  obtain ⟨V, hV, hlV, hVi⟩ := hl
  let := hW
  let := hV
  refine ⟨W ⊔ V, inferInstance, Submodule.add_mem_sup hhW hlV, ?_⟩
  intro b w hw
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add]
  exact Submodule.add_mem_sup (hWi b x hx) (hVi b y hy)

private lemma kernelFinite_smul (K : Subgroup (G F ζ hζ)) (h : C(K, ℂ))
    (hh : KernelFinite F ζ hζ K h) (c : ℂ) :
    KernelFinite F ζ hζ K (c • h) := by
  obtain ⟨W, hW, hhW, hWi⟩ := hh
  exact ⟨W, hW, W.smul_mem c hhW, hWi⟩

lemma representative_kernelFinite (K : Subgroup (G F ζ hζ)) (h : C(K, ℂ))
    (hh : h ∈ TauCeti.representativeSubmodule ℂ K) : KernelFinite F ζ hζ K h := by
  rw [TauCeti.representativeSubmodule_eq_span] at hh
  induction hh using Submodule.span_induction with
  | mem h hh =>
      obtain ⟨n, π, hπ, v, w, rfl⟩ := TauCeti.isRepresentative_iff.mp hh
      exact kernelFinite_matrixCoeff F ζ hζ K n π hπ v w
  | zero =>
      refine ⟨⊥, inferInstance, Submodule.zero_mem _, ?_⟩
      intro b l hl
      rw [Submodule.mem_bot] at hl ⊢
      rw [hl, map_zero]
  | add h l _ _ ih₁ ih₂ => exact kernelFinite_add F ζ hζ K h l ih₁ ih₂
  | smul c h _ ih => exact kernelFinite_smul F ζ hζ K h ih c

lemma normalized_source_entire (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (h : C(K, ℂ)) (g : G F ζ hζ) :
    Differentiable ℂ (fun s => source F ζ hζ K hK μ f a s h g) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  let o : C(K, G F ζ hζ) :=
    ⟨fun k => g * k.val * a, (continuous_const.mul continuous_subtype_val).mul continuous_const⟩
  let L : C(K, ℂ) :=
    ⟨fun k => alpha F ζ hζ K hK (o k) - alpha F ζ hζ K hK g,
      (Complex.continuous_ofReal.comp
        ((KPLiteralChamber.JointProfile.literal_log_modulus_continuous F ζ hζ K hK).comp
          o.continuous)).sub continuous_const⟩
  let b : C(K, ℂ) := ⟨fun k => h k * f.val 0 (o k),
    h.continuous.mul ((f.property.1 0).1.1.comp o.continuous)⟩
  let j : ℂ → C(K, ℂ) := fun s => NormedSpace.exp (s • L) * b
  have hj : Differentiable ℂ j :=
    (differentiable_exp_smul_const ℂ L).mul (differentiable_const b)
  let A : C(K, ℂ) →L[ℂ] ℂ :=
    (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)
  have hA (v : C(K, ℂ)) : A v = ∫ k, v k ∂μ := by
    change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ v) = _
    rw [← L1.integral_eq', L1.integral_eq_integral]
    exact integral_congr_ae (ContinuousMap.coeFn_toLp μ v)
  have he (s : ℂ) : A (j s) = source F ζ hζ K hK μ f a s h g := by
    rw [hA]
    unfold source
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with k
    rw [KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK f s]
    simp only [j, ContinuousMap.mul_apply, NormedSpace.exp_continuousMap_eq,
      ContinuousMap.coe_mk, Function.comp_apply, ContinuousMap.smul_apply,
      smul_eq_mul, L, b, o]
    simp only [← Complex.exp_eq_exp_ℂ]
    have he : Complex.exp (s * (alpha F ζ hζ K hK (g * k.val * a) - alpha F ζ hζ K hK g)) =
        Complex.exp (-s * alpha F ζ hζ K hK g) *
          Complex.exp (s * alpha F ζ hζ K hK (g * k.val * a)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [he]
    dsimp only [alpha]
    ring
  have heq : (fun s => A (j s)) = (fun s => source F ζ hζ K hK μ f a s h g) := funext he
  rw [← heq]
  exact A.differentiable.comp hj

lemma normalized_source_kfinite (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ) (s : ℂ)
    (h : C(K, ℂ)) (hh : h ∈ TauCeti.representativeSubmodule ℂ K) :
    KFinite F ζ hζ K (source F ζ hζ K hK μ f a s h) := by
  obtain ⟨W, hW, hhW, hWi⟩ := representative_kernelFinite F ζ hζ K h hh
  let := hW
  let L := (sourceMap F ζ hζ K hK μ f a s).comp W.subtype
  refine ⟨L.range, Module.Finite.range L, ⟨⟨h, hhW⟩, rfl⟩, ?_⟩
  intro b u hu
  obtain ⟨l, rfl⟩ := hu
  refine ⟨⟨kernelTranslate F ζ hζ K b l.val, hWi b l.val l.property⟩, ?_⟩
  exact source_intertwines F ζ hζ K hK μ f a s l.val b

def kernelOn (K : Subgroup (G F ζ hζ)) (W : Submodule ℂ C(K, ℂ))
    (hi : ∀ b : K, ∀ h ∈ W, kernelTranslate F ζ hζ K b h ∈ W) :
    Representation ℂ K W where
  toFun b :=
    { toFun h := ⟨kernelTranslate F ζ hζ K b h.val, hi b h.val h.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext h k; simp [kernelTranslate]
  map_mul' b c := by
    ext h k
    change h.val ((b * c)⁻¹ * k) = h.val (c⁻¹ * (b⁻¹ * k))
    rw [mul_inv_rev, mul_assoc]

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ActualSourceStage

end

end

section

noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ActualSourceStage.CommonLevel
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance levelTopGroup : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance levelBorel (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance levelBorelSpace (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

 def meetLevel (U V : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
  ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup, U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩

private lemma meetLevel_le (U V : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    KPGlobalTorusFunctionData.globalLevel F ζ hζ (meetLevel F ζ hζ U V) ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U ∧
    KPGlobalTorusFunctionData.globalLevel F ζ hζ (meetLevel F ζ hζ U V) ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ V := by
  constructor
  · exact Subgroup.map_mono (by dsimp only [meetLevel]; rw [OpenSubgroup.toSubgroup_inf]; exact inf_le_left)
  · exact Subgroup.map_mono (by dsimp only [meetLevel]; rw [OpenSubgroup.toSubgroup_inf]; exact inf_le_right)

private lemma flat_uniform_level_of_norm (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K)
    (hlevel : ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
        KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
          (KPLiteralChamber.literalIwasawa F ζ hζ K hK) (g * u.val) =
        KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
          (KPLiteralChamber.literalIwasawa F ζ hζ K hK) g) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ s g u, u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
        f.val s (g * u) = f.val s g := by
  obtain ⟨U, hU⟩ := (f.property.1 0).1.2.2
  obtain ⟨V, hV⟩ := hlevel
  refine ⟨meetLevel F ζ hζ U V, ?_⟩
  intro s g u hu
  obtain ⟨hleU, hleV⟩ := meetLevel_le F ζ hζ U V
  rw [KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK f s (g*u),
    KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK f s g,
    hV g ⟨u, hleV hu⟩, hU g u (hleU hu)]

private lemma source_uniform_level_of_sources (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (hlevel : ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
        KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
          (KPLiteralChamber.literalIwasawa F ζ hζ K hK) (g * u.val) =
        KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
          (KPLiteralChamber.literalIwasawa F ζ hζ K hK) g)
    (hconj : ∀ (C : Set (G F ζ hζ)), IsCompact C →
      ∀ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
        ∃ V : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
          ∀ k ∈ C, ∀ u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ V,
            k⁻¹ * u * k ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ (μ : Measure K) (s : ℂ) (h : C(K, ℂ)) (g u : G F ζ hζ),
        u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
          source F ζ hζ K hK μ f a s h (g*u) = source F ζ hζ K hK μ f a s h g := by
  obtain ⟨U, hU⟩ := flat_uniform_level_of_norm F ζ hζ K hK f hlevel
  have hC : IsCompact ((fun k : G F ζ hζ => k * a) '' (K : Set (G F ζ hζ))) :=
    hK.1.image (continuous_id.mul continuous_const)
  obtain ⟨V, hV⟩ := hconj _ hC U
  obtain ⟨W, hW⟩ := hlevel
  refine ⟨meetLevel F ζ hζ V W, ?_⟩
  intro μ s h g u hu
  obtain ⟨hleV, hleW⟩ := meetLevel_le F ζ hζ V W
  have ha : alpha F ζ hζ K hK (g*u) = alpha F ζ hζ K hK g := by
    unfold alpha
    rw [hW g ⟨u, hleW hu⟩]
  simp only [source, ha]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  have hc : (k.val * a)⁻¹ * u * (k.val * a) ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
    hV (k.val*a) ⟨k.val,k.property,rfl⟩ u (hleV hu)
  have he : (g * u) * k.val * a = (g * k.val * a) * ((k.val * a)⁻¹ * u * (k.val * a)) := by group
  rw [he, hU s (g*k.val*a) _ hc]

theorem flat_uniform_level (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ s g u, u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
        f.val s (g * u) = f.val s g := by
  exact flat_uniform_level_of_norm F ζ hζ K hK f
    (KPGlobalResidualKernel.ResidualChamberConstruction.RegularSymmetrySteps.exists_iwasawaNorm_right_level
      (KPLiteralChamber.literalIwasawa F ζ hζ K hK))

theorem source_uniform_level (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (a : G F ζ hζ) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ (μ : Measure K) (s : ℂ) (h : C(K, ℂ)) (g u : G F ζ hζ),
        u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
          source F ζ hζ K hK μ f a s h (g*u) = source F ζ hζ K hK μ f a s h g := by
  exact source_uniform_level_of_sources F ζ hζ K hK f a
    (KPGlobalResidualKernel.ResidualChamberConstruction.RegularSymmetrySteps.exists_iwasawaNorm_right_level
      (KPLiteralChamber.literalIwasawa F ζ hζ K hK))
    (fun C hC U => compact_uniform_conjugated_finite_level F ζ hζ C hC U)

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ActualSourceStage.CommonLevel

end

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.SmoothIwasawaLogNorm
section







noncomputable section
open scoped NumberField Classical
open NumberField

namespace DedekindZetaZeroFree.KPContFlatLogNormSmooth

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def finiteComponent (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    KPGlobalTorusFunctionData.G F ζ hζ :=
  (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
    (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g))⁻¹ * g

private theorem finiteSubgroup_le_finitePart :
    PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ ≤
      KPGlobalTorusFunctionData.finitePart F ζ hζ := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
  refine Subgroup.mem_map.mpr ⟨y, ?_, hyx⟩
  rw [Subgroup.mem_iInf]
  intro w
  rw [MonoidHom.mem_ker, RestrictedProduct.evalMonoidHom_apply]
  exact hy w

theorem finiteComponent_mem (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    finiteComponent F ζ hζ g ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ := by
  apply finiteSubgroup_le_finitePart
  have hker : finiteComponent F ζ hζ g ∈ (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ).ker := by
    rw [MonoidHom.mem_ker]
    unfold finiteComponent
    rw [map_mul, map_inv, PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion]
    simp
  exact RepresentationTheory.ArchFiniteSplitting.arch_kernel_le_finite F ζ hζ hker

end DedekindZetaZeroFree.KPContFlatLogNormSmooth

end

section

noncomputable section
open scoped NumberField Classical BigOperators Matrix NNReal
open NumberField

namespace DedekindZetaZeroFree.KPContFlatLogNormSmooth

def complexMatrixLogNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.log ((‖A.det‖ / (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2)) ^ 2)

private def ratio (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖A.det‖ / (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2)

private lemma complexMatrixLogNorm_eq_ratio (A : Matrix (Fin 2) (Fin 2) ℂ) :
    complexMatrixLogNorm A = Real.log ((ratio A) ^ 2) := rfl

private lemma bottomRow_ne_zero_of_det_ne_zero (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.det ≠ 0) :
    A 1 0 ≠ 0 ∨ A 1 1 ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h0, h1⟩ := hc
  exact h (by rw [Matrix.det_fin_two]; simp [h0, h1])

private lemma ratio_denom_pos (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.det ≠ 0) :
    0 < ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 := by
  rcases bottomRow_ne_zero_of_det_ne_zero A h with h0 | h1
  · have : 0 < ‖A 1 0‖ := norm_pos_iff.mpr h0
    nlinarith [sq_nonneg ‖A 1 1‖, sq_nonneg ‖A 1 0‖]
  · have : 0 < ‖A 1 1‖ := norm_pos_iff.mpr h1
    nlinarith [sq_nonneg ‖A 1 1‖, sq_nonneg ‖A 1 0‖]

private lemma ratio_pos (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.det ≠ 0) : 0 < ratio A :=
  div_pos (norm_pos_iff.mpr h) (ratio_denom_pos A h)

theorem complexMatrixLogNorm_argument_pos
    (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    0 < (‖(A : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
      (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2)) ^ 2 := by
  have h : (A : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero A
  exact pow_pos (ratio_pos _ h) 2

private lemma ratio_scalar_mul (c : ℂ) (hc : c ≠ 0) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ratio (Matrix.scalar (Fin 2) c * A) = ratio A := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hent : ∀ i j, (Matrix.scalar (Fin 2) c * A) i j = c * A i j := by
    intro i j
    rw [Matrix.scalar_apply, Matrix.diagonal_mul]
  have hdet : (Matrix.scalar (Fin 2) c * A).det = c ^ 2 * A.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hent 0 0, hent 0 1, hent 1 0, hent 1 1]
    ring
  have hnum : ‖(Matrix.scalar (Fin 2) c * A).det‖ = ‖c‖ ^ 2 * ‖A.det‖ := by
    rw [hdet, norm_mul, norm_pow]
  have hden : ‖(Matrix.scalar (Fin 2) c * A) 1 0‖ ^ 2
      + ‖(Matrix.scalar (Fin 2) c * A) 1 1‖ ^ 2
      = ‖c‖ ^ 2 * (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) := by
    rw [hent 1 0, hent 1 1, norm_mul, norm_mul]; ring
  unfold ratio
  rw [hnum, hden]
  exact mul_div_mul_left _ _ hc2

private lemma ratio_mul_scalar (c : ℂ) (hc : c ≠ 0) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ratio (A * Matrix.scalar (Fin 2) c) = ratio A := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hent : ∀ i j, (A * Matrix.scalar (Fin 2) c) i j = A i j * c := by
    intro i j
    rw [Matrix.scalar_apply, Matrix.mul_diagonal]
  have hdet : (A * Matrix.scalar (Fin 2) c).det = A.det * c ^ 2 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hent 0 0, hent 0 1, hent 1 0, hent 1 1]
    ring
  have hnum : ‖(A * Matrix.scalar (Fin 2) c).det‖ = ‖A.det‖ * ‖c‖ ^ 2 := by
    rw [hdet, norm_mul, norm_pow]
  have hden : ‖(A * Matrix.scalar (Fin 2) c) 1 0‖ ^ 2
      + ‖(A * Matrix.scalar (Fin 2) c) 1 1‖ ^ 2
      = (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) * ‖c‖ ^ 2 := by
    rw [hent 1 0, hent 1 1, norm_mul, norm_mul]; ring
  unfold ratio
  rw [hnum, hden, mul_comm (‖A.det‖) (‖c‖ ^ 2),
    mul_comm (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) (‖c‖ ^ 2)]
  exact mul_div_mul_left _ _ hc2

theorem complexMatrixLogNorm_scalar
    (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) (c : ℂˣ) :
    complexMatrixLogNorm
      ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * A :
        Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      complexMatrixLogNorm (A : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hcoe : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * A :
        Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.scalar (Fin 2) (c : ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar]
  rw [hcoe, complexMatrixLogNorm_eq_ratio, complexMatrixLogNorm_eq_ratio,
    ratio_scalar_mul _ (Units.ne_zero c) _]

theorem complexMatrixLogNorm_eq_of_mk_eq
    (A B : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B) :
    complexMatrixLogNorm (A : Matrix (Fin 2) (Fin 2) ℂ) =
      complexMatrixLogNorm (B : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  have hcoe : (B : Matrix (Fin 2) (Fin 2) ℂ)
      = (A : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.scalar (Fin 2) (u : ℂ) := by
    rw [← hu, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar]
  rw [hcoe, complexMatrixLogNorm_eq_ratio, complexMatrixLogNorm_eq_ratio,
    ratio_mul_scalar _ (Units.ne_zero u) _]

def complexProjectiveLogNorm (a : Matrix.ProjGenLinGroup (Fin 2) ℂ) : ℝ :=
  complexMatrixLogNorm (a.out : Matrix (Fin 2) (Fin 2) ℂ)

theorem complexProjectiveLogNorm_mk
    (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    complexProjectiveLogNorm (Matrix.ProjGenLinGroup.mk A) =
      complexMatrixLogNorm (A : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold complexProjectiveLogNorm
  exact complexMatrixLogNorm_eq_of_mk_eq _ _ (Quotient.out_eq _)

theorem complexMatrixLogNorm_contDiffOn :
    ContDiffOn ℝ ⊤ complexMatrixLogNorm
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} := by
  have hdet : ContDiff ℝ ⊤ (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det) := by
    have h : (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det)
        = fun A => A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
      funext A; rw [Matrix.det_fin_two]
    rw [h]; fun_prop
  have hnum : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin 2) (Fin 2) ℂ => ‖A.det‖)
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} :=
    ContDiffOn.norm ℂ hdet.contDiffOn (fun A hA => hA)
  have hd0 : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0)
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} := by fun_prop
  have hd1 : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1)
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} := by fun_prop
  have hden : ContDiffOn ℝ ⊤
      (fun A : Matrix (Fin 2) (Fin 2) ℂ => ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2)
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} :=
    (ContDiffOn.norm_sq ℂ hd0).add (ContDiffOn.norm_sq ℂ hd1)
  have hden_ne : ∀ A ∈ {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0},
      ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 ≠ 0 :=
    fun A hA => ne_of_gt (ratio_denom_pos A hA)
  have hratio : ContDiffOn ℝ ⊤ (ratio)
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} := by
    unfold ratio
    exact hnum.div hden hden_ne
  have hsq : ContDiffOn ℝ ⊤ (fun A => (ratio A) ^ 2)
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} := hratio.pow 2
  have hpos : ∀ A ∈ {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0}, (ratio A) ^ 2 ≠ 0 :=
    fun A hA => pow_ne_zero 2 (ne_of_gt (ratio_pos A hA))
  have hlog := hsq.log hpos
  refine hlog.congr (fun A _ => ?_)
  exact complexMatrixLogNorm_eq_ratio A

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private def diagonalUnit (x : ℂ) : ℂˣ := if h : x = 0 then 1 else Units.mk0 x h

private def leftMatrix (x : Fin 3 → ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  KPStandardLocalRootLifts.lowerN ℂ (x 0) * KubotaRankTwo.d ℂ (diagonalUnit (x 1)) 1 *
    KubotaRankTwo.n ℂ (x 2)

 def sectionTuple (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ :=
  ⟨fun v => match v with
    | Sum.inl w => KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (Matrix.GeneralLinearGroup.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (r w))
    | Sum.inr _ => 1,
    Filter.Eventually.of_forall (by
      intro v; cases v <;> simp [KPAdelicCoverRestrictedProduct.compact])⟩

private theorem tuple_prod (a : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (ha : ∀ q, a (Sum.inr q) = 1) :
    a = ((Finset.univ : Finset (InfinitePlace F)).toList.map
      (fun w => KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ (Sum.inl w)
        (a (Sum.inl w)))).prod := by
  apply RestrictedProduct.ext
  intro v
  change a v = (RestrictedProduct.evalMonoidHom _ v) _
  rw [map_list_prod, List.map_map]
  cases v with
  | inl w =>
    simp only [Function.comp_def, KPAdelicCoverRestrictedProduct.localToRestricted,
      RestrictedProduct.mulSingleMonoidHom_apply]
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
    simp [ha, KPAdelicCoverRestrictedProduct.localToRestricted, Function.comp_def,
      RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_apply]

 theorem sectionTuple_insertion
    (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (sectionTuple F ζ hζ r)) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (r w)) := by
  rw [tuple_prod F ζ hζ (sectionTuple F ζ hζ r) (by intro q; rfl)]
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  exact (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2 r |>.symm

private def complexSectionHom (w : InfinitePlace F) :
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

private theorem sectionTuple_left (x : KPGlobalTorusBorelTwistCompatibility.GroupArch F) :
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
          (sectionTuple F ζ hζ (fun w => leftMatrix (x w)))) =
      KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ x := by
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q => rfl
  | inl w =>
    change complexSectionHom F ζ hζ w (leftMatrix (x w)) = _
    simp only [leftMatrix, map_mul]
    congr 1
    · congr 1
      · simp [complexSectionHom, KPStandardLocalRootLifts.LowerN, KPLocalCover.sectionMap]
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map, KPStandardLocalRootLifts.lowerN]
      · simp [complexSectionHom, KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
        rw [← mapped_diagonalUnit F ζ hζ w (x w 1)]
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]
    · simp [complexSectionHom, KPStandardLocalRootLifts.N, KPLocalCover.sectionMap]
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]

private theorem groupArchChart_eq_archimedeanInsertion
    (x : KPGlobalTorusBorelTwistCompatibility.GroupArch F) :
    KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ x =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (leftMatrix (x w))) := by
  rw [← sectionTuple_left F ζ hζ, sectionTuple_insertion]

private theorem leftMatrix_val (x : Fin 3 → ℂ) (hx : x 1 ≠ 0) :
    (leftMatrix x).val = !![x 1, x 1*x 2; x 0*x 1, 1+x 0*x 1*x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftMatrix, diagonalUnit, hx,
    KPStandardLocalRootLifts.lowerN, Matrix.mul_apply, Fin.sum_univ_two]
  ring

def finiteLogNorm (g : KPGlobalTorusFunctionData.G F ζ hζ) : ℝ :=
  KPContFlatFullProductIwasawa.alpha F ζ hζ (finiteComponent F ζ hζ g)

 lemma compact_insertion (u : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2) :
  PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (fun w => Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (u w))) ∈ (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K := by
  rw [show PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ from rfl,
   (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2]
  apply list_prod_mem
  intro k hk
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hk
  exact KPContFlatFullProductIwasawa.complexCompactLift_mem F ζ hζ w (u w)
private lemma finite_component_raw (g : KPGlobalTorusFunctionData.G F ζ hζ) :
  finiteComponent F ζ hζ g ∈ PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ := by
  apply RepresentationTheory.ArchFiniteSplitting.arch_kernel_le_finite F ζ hζ
  change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ (finiteComponent F ζ hζ g) = 1
  unfold finiteComponent
  rw [map_mul, map_inv, PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion]
  simp

theorem alpha_eq_arch_sum_add_finite
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    KPContFlatFullProductIwasawa.alpha F ζ hζ g =
      (∑ w : InfinitePlace F, complexProjectiveLogNorm
        (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w)) +
      finiteLogNorm F ζ hζ g := by
  let a := PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g
  obtain ⟨y, x, u, hfac, hy⟩ := KPContFlatArchProjectionNorm.archimedean_factorization F ζ hζ a
  let k := PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (fun w => Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (u w)))
  have hk : k ∈ (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K := compact_insertion F ζ hζ u
  have hc : Commute k (finiteComponent F ζ hζ g) :=
   RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ _ ⟨_, finite_component_raw F ζ hζ g⟩
  have hg : g = ((KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (y w : ℂ)) * KPGlobalTorusFunctionData.N F ζ hζ x) * finiteComponent F ζ hζ g) * k := by
   calc g = PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a * finiteComponent F ζ hζ g := by
         dsimp [a, finiteComponent]; group
        _ = _ := by rw [hfac]; dsimp [k] at hc ⊢; rw [mul_assoc, hc.eq, ← mul_assoc]
  have hn := KPContFlatFullProductIwasawa.alpha_borel_mul F ζ hζ (KPGlobalTorusFunctionData.torusArchChart F ζ hζ (fun w => (y w : ℂ))) x (finiteComponent F ζ hζ g)
  change KPContFlatFullProductIwasawa.alpha F ζ hζ ((KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (y w : ℂ)) * KPGlobalTorusFunctionData.N F ζ hζ x) * finiteComponent F ζ hζ g) = _ at hn
  rw [show KPContFlatFullProductIwasawa.alpha F ζ hζ g = _ from (congrArg (KPContFlatFullProductIwasawa.alpha F ζ hζ) hg).trans (KPContFlatFullProductIwasawa.alpha_mul_compact F ζ hζ _ ⟨k, hk⟩), hn]
  congr 1
  have hdelta := KPGlobalTorusBorelNormTwistTransport.AnalyticInputs.delta_chart_formula F ζ hζ (fun w => (y w : ℂ)) (fun w => (y w).ne_zero)
  rw [hdelta]
  rw [Real.log_prod (fun w _ => pow_ne_zero 2 (norm_ne_zero_iff.mpr (y w).ne_zero))]
  apply Finset.sum_congr rfl
  intro w _
  unfold complexProjectiveLogNorm complexMatrixLogNorm
  rw [hy w]

theorem finiteComponent_groupArchChart_mul
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (z : KPGlobalTorusBorelTwistCompatibility.GroupArch F)
    (hz : z ∈ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :
    finiteComponent F ζ hζ
      (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) =
      finiteComponent F ζ hζ g := by
  have hmult : ∀ (u v : PGLComplex.AdelicSlicesRaw.ArchGroup F),
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (u * v) =
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ u *
          PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ v :=
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
  have hχ : KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (leftMatrix (z w))) :=
    groupArchChart_eq_archimedeanInsertion F ζ hζ z
  have hprojχ : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z) =
      fun w => Matrix.ProjGenLinGroup.mk (leftMatrix (z w)) := by
    rw [hχ, PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion]
  unfold finiteComponent
  rw [map_mul (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ), hprojχ, hχ,
    hmult (fun w => Matrix.ProjGenLinGroup.mk (leftMatrix (z w)))
      (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g)]
  group

theorem alpha_groupArchChart_mul_matrix_formula
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (S : Set (KPGlobalTorusBorelTwistCompatibility.GroupArch F))
    (hS : S ⊆ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)
    (A : InfinitePlace F → KPGlobalTorusBorelTwistCompatibility.GroupArch F →
      Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hA : ∀ z ∈ S, ∀ w : InfinitePlace F,
      Matrix.ProjGenLinGroup.mk (A w z) =
        PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) w) :
    ∀ z ∈ S,
      KPContFlatFullProductIwasawa.alpha F ζ hζ
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) =
      (∑ w : InfinitePlace F,
        Real.log ((‖(A w z : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
          (‖A w z 1 0‖ ^ 2 + ‖A w z 1 1‖ ^ 2)) ^ 2)) +
        finiteLogNorm F ζ hζ g := by
  intro z hz
  rw [alpha_eq_arch_sum_add_finite F ζ hζ]
  have h1 : (∑ w : InfinitePlace F, complexProjectiveLogNorm
        (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) w)) =
      ∑ w : InfinitePlace F,
        Real.log ((‖(A w z : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
          (‖A w z 1 0‖ ^ 2 + ‖A w z 1 1‖ ^ 2)) ^ 2) := by
    apply Finset.sum_congr rfl
    intro w _
    rw [← hA z hz w]
    exact complexProjectiveLogNorm_mk (A w z)
  have h2 : finiteLogNorm F ζ hζ
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) =
      finiteLogNorm F ζ hζ g := by
    unfold finiteLogNorm
    rw [finiteComponent_groupArchChart_mul F ζ hζ g z (hS hz)]
  rw [h1, h2]

theorem alpha_continuous :
    Continuous (KPContFlatFullProductIwasawa.alpha F ζ hζ) := by
  have h := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_iwasawaNorm_continuous
    F ζ hζ (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ)
  exact h.log (fun g => NNReal.coe_ne_zero.mpr (Units.ne_zero _))

set_option maxHeartbeats 800000 in

theorem alpha_groupArchChart_mul_contDiffOn
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ContDiffOn ℝ ⊤
      (fun z => KPContFlatFullProductIwasawa.alpha F ζ hζ
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  let R : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    fun w => (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w).out
  let A : InfinitePlace F → KPGlobalTorusBorelTwistCompatibility.GroupArch F →
      Matrix.GeneralLinearGroup (Fin 2) ℂ := fun w z => leftMatrix (z w) * R w
  let B : InfinitePlace F → KPGlobalTorusBorelTwistCompatibility.GroupArch F →
      Matrix (Fin 2) (Fin 2) ℂ := fun w z =>
    !![z w 1, z w 1 * z w 2; z w 0 * z w 1, 1 + z w 0 * z w 1 * z w 2] *
      (R w : Matrix (Fin 2) (Fin 2) ℂ)
  have hBA : ∀ w z, z ∈ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F →
      B w z = (A w z : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro w z hz
    dsimp [B, A]
    rw [leftMatrix_val _ (hz w)]
  have hA : ∀ z ∈ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F,
      ∀ w : InfinitePlace F, Matrix.ProjGenLinGroup.mk (A w z) =
        PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) w := by
    intro z hz w
    have hχ : KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z =
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
          (fun w => Matrix.ProjGenLinGroup.mk (leftMatrix (z w))) :=
      groupArchChart_eq_archimedeanInsertion F ζ hζ z
    rw [hχ, map_mul (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ),
      PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion]
    dsimp [A, R]
    rw [map_mul]
    congr 1
    exact Quotient.out_eq _
  have hB : ∀ w, ContDiff ℝ ⊤ (B w) := by
    intro w
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> fun_prop
  have hlocal : ∀ w, ContDiffOn ℝ ⊤ (fun z => complexMatrixLogNorm (B w z))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
    intro w
    apply complexMatrixLogNorm_contDiffOn.comp (hB w).contDiffOn
    intro z hz
    rw [Set.mem_setOf_eq, hBA w z hz]
    exact Matrix.GeneralLinearGroup.det_ne_zero (A w z)
  have hsum : ContDiffOn ℝ ⊤ (fun z =>
      (∑ w : InfinitePlace F, complexMatrixLogNorm (B w z)) + finiteLogNorm F ζ hζ g)
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :=
    (ContDiffOn.sum (fun w _ => hlocal w)).add contDiffOn_const
  apply hsum.congr
  intro z hz
  have h := alpha_groupArchChart_mul_matrix_formula F ζ hζ g
    (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) (fun _ h => h) A hA z hz
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [hBA w z hz]
  rfl

end DedekindZetaZeroFree.KPContFlatLogNormSmooth

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.FiniteNormCutRegularity
section






noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ}

theorem logIncrement_compact_right_orbit_locallyConstant
    (u : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    IsLocallyConstant (fun k : D.K =>
      (fun g : KPMsRationalCompactCrossPairing.G F ζ hζ =>
        logIncrement (D := D) (g * k.val) u.val)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro k
  letI : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
  have he : ∀ᶠ l : D.K in 𝓝 k, ∀ v : D.K,
      logIncrement (D := D) (v.val * l.val) u.val =
        logIncrement (D := D) (v.val * k.val) u.val := by
    have he' : ∀ᶠ l : D.K in 𝓝 k, ∀ v ∈ (Set.univ : Set D.K),
        logIncrement (D := D) (v.val * l.val) u.val =
          logIncrement (D := D) (v.val * k.val) u.val := by
      apply IsCompact.eventually_forall_of_forall_eventually isCompact_univ
      intro v _
      have h := (logIncrement_finite_global_locallyConstant (D := D) u).eventually_eq
        (v.val * k.val)
      have hc₁ : Continuous (fun p : D.K × D.K => p.2.val * p.1.val) :=
        (continuous_subtype_val.comp continuous_snd).mul
          (continuous_subtype_val.comp continuous_fst)
      have hc₂ : Continuous (fun p : D.K × D.K => p.2.val * k.val) :=
        (continuous_subtype_val.comp continuous_snd).mul continuous_const
      filter_upwards [hc₁.continuousAt h, hc₂.continuousAt h] with p hp₁ hp₂
      exact hp₁.trans hp₂.symm
    simpa only [Set.mem_univ, forall_true_left] using he'
  filter_upwards [he] with l hl
  funext g
  obtain ⟨t, x, v, hg⟩ := D.decomposition g
  rw [hg, mul_assoc (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) v.val l.val,
    mul_assoc (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) v.val k.val,
    logIncrement_borel_mul, logIncrement_borel_mul]
  exact hl v

theorem logIncrement_compact_right_orbit_finite
    (u : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    (Set.range (fun k : D.K =>
      (fun g : KPMsRationalCompactCrossPairing.G F ζ hζ =>
        logIncrement (D := D) (g * k.val) u.val))).Finite := by
  letI : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
  exact (logIncrement_compact_right_orbit_locallyConstant (D := D) u).range_finite

end DedekindZetaZeroFree.KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Spherical.CompactJetHolomorphy
section







set_option maxHeartbeats 1000000

noncomputable section
open scoped Classical NumberField NNReal

namespace DedekindZetaZeroFree.KPContFlatStageJetHolomorphy

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev JetSpace (n : ℕ) :=
  ContinuousMultilinearMap ℝ
    (fun _ : Fin n => KPGlobalTorusBorelTwistCompatibility.GroupArch F) ℂ

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [hfd : FiniteDimensional ℂ S]
  (ι : S →ₗ[ℂ] KPMsRationalCompactCrossPairing.Vplus F ζ hζ
    (KPContFlatSourceRecipe.D F ζ hζ))

def L (s : ℂ) (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ) : ℂ :=
  (KPContFlatSourceRecipe.flatR F ζ hζ s (ι v)).val g

def spatialJet (g : KPGlobalTorusFunctionData.G F ζ hζ) (n : ℕ)
    (s : ℂ) (v : S) : KPGlobalTorusBorelTwistCompatibility.GroupArch F → JetSpace F n :=
  iteratedFDerivWithin ℝ n
    (fun z => L F ζ hζ ι s v
      (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
    (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)

def parameterSection (m : ℕ) (s : ℂ) (v : S)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) : ℂ :=
  (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ) ^ m * L F ζ hζ ι s v g

def parameterJet (g : KPGlobalTorusFunctionData.G F ζ hζ) (m n : ℕ)
    (s : ℂ) (v : S) : KPGlobalTorusBorelTwistCompatibility.GroupArch F → JetSpace F n :=
  iteratedFDerivWithin ℝ n
    (fun z => parameterSection F ζ hζ ι m s v
      (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
    (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)

section JointJets
open scoped Topology
variable {A E Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
set_option backward.isDefEq.respectTransparency.types false in
private lemma joint_jet {h : A → E → Y} {U : Set E} (hU : IsOpen U)
 (hh : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry h) (Set.univ ×ˢ U)) (n : ℕ) :
 ContDiffOn ℝ (⊤ : ℕ∞) (fun p : A × E => iteratedFDeriv ℝ n (h p.1) p.2) (Set.univ ×ˢ U) := by
 induction n with
 | zero =>
   simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, Function.uncurry] using
     (continuousMultilinearCurryFin0 ℝ E Y).symm.contDiff.comp_contDiffOn hh
 | succ n ih =>
   intro p hp
   have hio : IsOpen (Set.univ ×ˢ U : Set (A × E)) := isOpen_univ.prod hU
   have hlocal := ih.contDiffAt (hio.mem_nhds hp)
   have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
       (fun q : (A × E) × E => iteratedFDeriv ℝ n (h q.1.1) q.2) (p, p.2) :=
     hlocal.comp (p, p.2) (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
   have hd := ContDiffAt.fderiv (f := fun q : A × E => iteratedFDeriv ℝ n (h q.1))
     (g := fun q : A × E => q.2) (m := (⊤ : ℕ∞)) hcomp contDiff_snd.contDiffAt (by simp)
   have hc := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) Y).symm.contDiff.contDiffAt.comp p hd
   simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_def] using hc.contDiffWithinAt
set_option backward.isDefEq.respectTransparency.types false in
private lemma partial_eq (h : A → E → Y) (s : A) (z : E)
 (hh : DifferentiableAt ℝ (Function.uncurry h) (s,z)) :
 fderiv ℝ (h s) z = (fderiv ℝ (Function.uncurry h) (s,z)).comp (ContinuousLinearMap.inr ℝ A E) := by
 exact (hh.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).fderiv
set_option backward.isDefEq.respectTransparency.types false in
private lemma mixed_partial (h : A → E → Y) (s : A) (z : E)
 (hh : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry h) (s,z)) (v : A) (w : E) :
 (fderiv ℝ (fun t => fderiv ℝ (h t) z) s) v w =
 (fderiv ℝ (fun x => fderiv ℝ (fun t => h t x) s) z) w v := by
 let H := Function.uncurry h
 let D := fderiv ℝ H
 let L := ContinuousLinearMap.inl ℝ A E
 let R := ContinuousLinearMap.inr ℝ A E
 let CR := (ContinuousLinearMap.compL ℝ E (A × E) Y).flip R
 let CL := (ContinuousLinearMap.compL ℝ A (A × E) Y).flip L
 have hD : HasFDerivAt D (fderiv ℝ D (s,z)) (s,z) :=
   (hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp) |>.hasFDerivAt
 have hs : (fun t => fderiv ℝ (h t) z) =ᶠ[𝓝 s]
     (fun t => CR (D (t,z))) := by
   have hn := (hh.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)
   filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hn] with t ht
   exact partial_eq h t z (ht.differentiableAt (by simp))
 have hz : (fun x => fderiv ℝ (fun t => h t x) s) =ᶠ[𝓝 z]
     (fun x => CL (D (s,x))) := by
   have hn := (hh.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)
   filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hn] with x hx
   have hd : HasFDerivAt H (D (s,x)) (s,x) := (hx.differentiableAt (by simp)).hasFDerivAt
   have hleft : HasFDerivAt (fun t : A => H (t,x)) (CL (D (s,x))) s :=
     by convert hd.comp s (hasFDerivAt_prodMk_left (𝕜 := ℝ) s x) using 1 <;> rfl
   exact hleft.fderiv
 have hsd := CR.hasFDerivAt.comp s (hD.comp s (hasFDerivAt_prodMk_left s z))
 have hzd := CL.hasFDerivAt.comp z (hD.comp z (hasFDerivAt_prodMk_right s z))
 have hsde := hsd.fderiv
 have hzde := hzd.fderiv
 dsimp only [Function.comp_def] at hsde hzde
 rw [hs.fderiv_eq, hz.fderiv_eq, hsde, hzde]
 exact (hh.isSymmSndFDerivAt (by simp)).eq (v,0) (0,w)

section Complex
variable [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
set_option backward.isDefEq.respectTransparency.types false in
private lemma partial_snd_hasDeriv (h k : ℂ → E → Y) (U : Set E) (hU : IsOpen U)
 (hh : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry h) (Set.univ ×ˢ U))
 (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (Set.univ ×ˢ U))
 (hd : ∀ s z, z ∈ U → HasDerivAt (fun t => h t z) (k s z) s)
 (s : ℂ) (z : E) (hz : z ∈ U) :
 HasDerivAt (fun t => fderiv ℝ (h t) z) (fderiv ℝ (k s) z) s := by
 have hlocal := hh.contDiffAt ((isOpen_univ.prod hU).mem_nhds (show (s,z) ∈ Set.univ ×ˢ U from ⟨Set.mem_univ s,hz⟩))
 have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
     (fun q : ℂ × E => h q.1 q.2) (s,z) := hlocal
 have hder : DifferentiableAt ℝ (fun t => fderiv ℝ (h t) z) s := by
   have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
       (Function.uncurry (fun t x => h t x)) (s,z) := hlocal
   exact (h2.fderiv (g := fun _ : ℂ => z) (m := (⊤ : ℕ∞)) contDiffAt_const (by simp)).differentiableAt (by simp)
 have heq : (ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℝ (k s) z)).restrictScalars ℝ =
     fderiv ℝ (fun t => fderiv ℝ (h t) z) s := by
   ext d w
   rw [mixed_partial h s z hlocal d w]
   have ht : (fun x => (fderiv ℝ (fun t => h t x) s) d) =ᶠ[𝓝 z]
       (fun x => d • k s x) := by
     filter_upwards [hU.mem_nhds hz] with x hx
     rw [((hd s x hx).hasFDerivAt.restrictScalars ℝ).fderiv]
     rfl
   have hp := (hk.contDiffAt ((isOpen_univ.prod hU).mem_nhds (show (s,z) ∈ Set.univ ×ˢ U from ⟨Set.mem_univ s,hz⟩))).comp
     z (contDiffAt_const.prodMk contDiffAt_id)
   have hf := hp.differentiableAt (by simp)
   have hswap : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun x t => h t x)) (z,s) :=
     hlocal.comp (z,s) (contDiff_snd.prodMk contDiff_fst).contDiffAt
   have happ := (ContinuousLinearMap.apply ℝ Y d).hasFDerivAt.comp z
     ((hswap.fderiv (g := fun _ : E => s) (m := (⊤ : ℕ∞)) contDiffAt_const (by simp)).differentiableAt (by simp)).hasFDerivAt
   have he : (fderiv ℝ (fun x => (fderiv ℝ (fun t => h t x) s) d) z) w =
       ((fderiv ℝ (fun x => fderiv ℝ (fun t => h t x) s) z) w) d := by
     have he := happ.fderiv
     dsimp only [Function.comp_def] at he
     convert congrArg (fun T : E →L[ℝ] Y => T w) he using 1 <;> rfl
   rw [← he, ht.fderiv_eq]
   have hf' : DifferentiableAt ℝ (k s) z := hf
   change (d • fderiv ℝ (k s) z) w = (fderiv ℝ (d • k s) z) w
   rw [fderiv_const_smul hf' d]
 exact hasFDerivAt_of_restrictScalars ℝ hder.hasFDerivAt heq
end Complex

section ComplexJets
variable [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
 def complexCurry (n : ℕ) :
 (E →L[ℝ] E [×n]→L[ℝ] Y) →L[ℂ] E [×(n+1)]→L[ℝ] Y where
 toFun := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) Y).symm
 map_add' := map_add _
 map_smul' c v := by
   ext w
   simp only [continuousMultilinearCurryLeftEquiv_symm_apply,
     ContinuousLinearMap.smul_apply, ContinuousMultilinearMap.smul_apply, RingHom.id_apply]
 cont := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) Y).symm.continuous
set_option backward.isDefEq.respectTransparency.types false in
private lemma jets_hasDeriv (h k : ℂ → E → Y) (U : Set E) (hU : IsOpen U)
 (hh : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry h) (Set.univ ×ˢ U))
 (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (Set.univ ×ˢ U))
 (hd : ∀ s z, z ∈ U → HasDerivAt (fun t => h t z) (k s z) s)
 (n : ℕ) (s : ℂ) (z : E) (hz : z ∈ U) :
 HasDerivAt (fun t => iteratedFDeriv ℝ n (h t) z) (iteratedFDeriv ℝ n (k s) z) s := by
 induction n generalizing s z with
 | zero =>
   let T : Y →L[ℂ] E [×0]→L[ℝ] Y :=
     { toFun := (continuousMultilinearCurryFin0 ℝ E Y).symm
       map_add' := map_add _
       map_smul' := by intro c v; ext w; simp
       cont := (continuousMultilinearCurryFin0 ℝ E Y).symm.continuous }
   have H := T.hasFDerivAt.comp s (hd s z hz).hasFDerivAt
   change HasFDerivAt _ (ContinuousLinearMap.toSpanSingleton ℂ _) s
   convert H using 1 <;> simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def, ContinuousLinearMap.comp_toSpanSingleton] <;> rfl
 | succ n ih =>
   have hp := partial_snd_hasDeriv (fun t x => iteratedFDeriv ℝ n (h t) x)
     (fun t x => iteratedFDeriv ℝ n (k t) x) U hU
     (joint_jet hU hh n) (joint_jet hU hk n) (fun t x hx => ih t x hx) s z hz
   have H := (complexCurry (E := E) (Y := Y) n).hasFDerivAt.comp s hp.hasFDerivAt
   change HasFDerivAt _ (ContinuousLinearMap.toSpanSingleton ℂ _) s
   convert H using 1 <;> simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def, ContinuousLinearMap.comp_toSpanSingleton] <;> rfl
end ComplexJets
end JointJets

section CompactDifferentiation
open scoped Topology
open Filter
variable {X Y : Type*} [UniformSpace X] [CompactSpace X]
 [NormedAddCommGroup Y] [NormedSpace ℂ Y]
set_option backward.isDefEq.respectTransparency.types false in
private lemma compact_hasDeriv (h k : ℂ → C(X,Y))
 (hk : Continuous (Function.uncurry (fun t x => k t x)))
 (hd : ∀ t x, HasDerivAt (fun r => h r x) (k t x) t) (s : ℂ) :
 HasDerivAt h (k s) s := by
 apply HasDerivAt.of_isLittleO
 rw [Asymptotics.isLittleO_iff]
 intro c hc
 have hu := Metric.tendstoUniformly_iff.mp (hk.tendstoUniformly (fun t x => k t x) s) c hc
 have hseg : ∀ᶠ t in 𝓝 s, ∀ r ∈ segment ℝ s t, ∀ x : X, ‖k r x - k s x‖ ≤ c := by
   have hs : ∀ᶠ t in 𝓝[Set.univ] s, ∀ x : X, ‖k t x - k s x‖ ≤ c := by
     simpa only [nhdsWithin_univ, dist_eq_norm_sub, norm_sub_rev] using hu.mono (fun t ht x => (ht x).le)
   simpa only [nhdsWithin_univ] using (convex_univ : Convex ℝ (Set.univ : Set ℂ)).eventually_nhdsWithin_segment (Set.mem_univ s) hs
 filter_upwards [hseg] with t ht
 apply (ContinuousMap.norm_le (h t - h s - (t-s) • k s) (mul_nonneg hc.le (norm_nonneg _))).mpr
 intro x
 have H := (convex_segment s t).norm_image_sub_le_of_norm_hasFDerivWithin_le'
   (f := fun r => h r x) (f' := fun r => ContinuousLinearMap.toSpanSingleton ℂ (k r x))
   (φ := ContinuousLinearMap.toSpanSingleton ℂ (k s x)) (C := c)
   (fun r _ => (hd r x).hasFDerivAt.hasFDerivWithinAt)
   (fun r hr => by
     have he : ContinuousLinearMap.toSpanSingleton ℂ (k r x) - ContinuousLinearMap.toSpanSingleton ℂ (k s x) =
       ContinuousLinearMap.toSpanSingleton ℂ (k r x - k s x) := by ext a; simp [smul_sub]
     rw [he, ContinuousLinearMap.norm_toSpanSingleton]
     exact ht r hr x)
   (left_mem_segment ℝ s t) (right_mem_segment ℝ s t)
 simpa using H

end CompactDifferentiation
 lemma L_formula (s : ℂ) (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    L F ζ hζ ι s v g =
      Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)) * (ι v).val.val g := by
  unfold L
  rw [KPContFlatSourceRecipe.flatR_formula]

private lemma induced_chart_contDiffOn (P : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (f : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ P)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (f.val.val
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)).val.val 1)
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  have hf := f.property
  change f.val ∈ ⨆ J, KPGlobalTorusBorelTwistCompatibility.InducedLevel F ζ hζ P J at hf
  exact Submodule.iSup_induction
    (motive := fun x : KPGlobalTorusBorelTwistCompatibility.InducedFunctions F ζ hζ P =>
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => (x.val
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)).val.val 1)
        (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F))
    (fun J => KPGlobalTorusBorelTwistCompatibility.InducedLevel F ζ hζ P J) hf
    (fun J x hx => hx.1 g) contDiffOn_const (fun x y hx hy => hx.add hy)

private lemma scalarSection_chart_contDiffOn
    (hSmooth : ∀ v : S, (ι v).val ∈
      KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (ι v).val.val
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  obtain ⟨f, hf⟩ := hSmooth v
  have hfun : (fun z => (ι v).val.val
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)) =
      (fun z => (f.val.val
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)).val.val 1) := by
    funext z
    rw [← hf, KPGlobalTorusBorelTwistCompatibility.scalarSection_formula]
  rw [hfun]
  exact induced_chart_contDiffOn F ζ hζ
    (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) f g

private lemma alpha_chart_contDiffOn (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (KPContFlatSourceRecipe.alpha F ζ hζ
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) : ℂ))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (KPContFlatLogNormSmooth.alpha_groupArchChart_mul_contDiffOn F ζ hζ g)).of_le le_top

private lemma exp_alpha_chart_contDiffOn (s : ℂ) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) : ℂ)))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :=
  ((contDiffOn_const (c := s)).mul (alpha_chart_contDiffOn F ζ hζ g)).cexp

private lemma L_chart_contDiffOn
    (hSmooth : ∀ v : S, (ι v).val ∈
      KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (v : S) (s : ℂ) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => L F ζ hζ ι s v
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  have hfun : (fun z => L F ζ hζ ι s v
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)) =
      (fun z => Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) : ℂ)) *
        ((ι v).val.val
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))) := by
    funext z
    rw [L_formula]
  rw [hfun]
  exact (exp_alpha_chart_contDiffOn F ζ hζ s g).mul
    (scalarSection_chart_contDiffOn F ζ hζ ι hSmooth v g)

private lemma L_chart_varying_contDiffOn
    (hSmooth : ∀ v : S, (ι v).val ∈
      KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (f : ℂ → S) (s : ℂ) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => L F ζ hζ ι s (f s)
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  have hfun : (fun z => L F ζ hζ ι s (f s)
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)) =
      (fun z => Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) : ℂ)) *
        ((ι (f s)).val.val
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))) := by
    funext z
    rw [L_formula]
  rw [hfun]
  exact (exp_alpha_chart_contDiffOn F ζ hζ s g).mul
    (scalarSection_chart_contDiffOn F ζ hζ ι hSmooth (f s) g)

 lemma parameterSection_chart_contDiffOn
    (hSmooth : ∀ v : S, (ι v).val ∈
      KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (m : ℕ) (s : ℂ) (v : S) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => parameterSection F ζ hζ ι m s v
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  have hfun : (fun z => parameterSection F ζ hζ ι m s v
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)) =
      (fun z => ((KPContFlatSourceRecipe.alpha F ζ hζ
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) : ℂ) ^ m) *
        (Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) : ℂ)) *
        ((ι v).val.val
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)))) := by
    funext z
    unfold parameterSection
    rw [L_formula]
  rw [hfun]
  exact ((alpha_chart_contDiffOn F ζ hζ g).pow m).mul
    ((exp_alpha_chart_contDiffOn F ζ hζ s g).mul
      (scalarSection_chart_contDiffOn F ζ hζ ι hSmooth v g))

variable (hSmooth : ∀ v : S, (ι v).val ∈
  KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
    (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))

include hSmooth hfd

set_option backward.isDefEq.respectTransparency.types false in
private lemma parameterJet_joint_continuousOn
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (m n : ℕ) (v : S) :
    ContinuousOn (fun p : ℂ × KPGlobalTorusBorelTwistCompatibility.GroupArch F =>
      parameterJet F ζ hζ ι g m n p.1 v p.2)
      (Set.univ ×ˢ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  let U := KPGlobalTorusBorelTwistCompatibility.groupArchDomain F
  let a := fun z => (KPContFlatSourceRecipe.alpha F ζ hζ
    (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) : ℂ)
  let b := fun z => (ι v).val.val
    (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℂ ×
      KPGlobalTorusBorelTwistCompatibility.GroupArch F => a p.2) (Set.univ ×ˢ U) :=
    (alpha_chart_contDiffOn F ζ hζ g).comp contDiffOn_snd (fun p hp => hp.2)
  have hb : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℂ ×
      KPGlobalTorusBorelTwistCompatibility.GroupArch F => b p.2) (Set.univ ×ˢ U) :=
    (scalarSection_chart_contDiffOn F ζ hζ ι hSmooth v g).comp
      contDiffOn_snd (fun p hp => hp.2)
  have hh := (ha.pow m).mul ((contDiffOn_fst.mul ha).cexp.mul hb)
  have hj := (joint_jet (KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F)
    (h := fun s z => a z ^ m * (Complex.exp (s * a z) * b z)) hh n).continuousOn
  apply hj.congr
  intro p hp
  dsimp only [parameterJet]
  rw [iteratedFDerivWithin_of_isOpen n
    (KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F) hp.2]
  congr 1

set_option backward.isDefEq.respectTransparency.types false in
 def parameterJet_linearMap
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (m n : ℕ) (s : ℂ)
    (z : KPGlobalTorusBorelTwistCompatibility.GroupArch F)
    (hz : z ∈ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :
    S →ₗ[ℂ] JetSpace F n where
  toFun v := parameterJet F ζ hζ ι g m n s v z
  map_add' v w := by
    have hv := (parameterSection_chart_contDiffOn F ζ hζ ι hSmooth g m s v).of_le
      (show (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
    have hw := (parameterSection_chart_contDiffOn F ζ hζ ι hSmooth g m s w).of_le
      (show (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
    unfold parameterJet
    have he : (fun x => parameterSection F ζ hζ ι m s (v+w)
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ x * g)) =
        (fun x => parameterSection F ζ hζ ι m s v
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ x * g)) +
        (fun x => parameterSection F ζ hζ ι m s w
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ x * g)) := by
      funext x
      simp [parameterSection, L_formula, map_add, mul_add]
    rw [he]
    exact iteratedFDerivWithin_add_apply (hv z hz) (hw z hz)
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F).uniqueDiffOn hz
  map_smul' c v := by
    have hv := (parameterSection_chart_contDiffOn F ζ hζ ι hSmooth g m s v).of_le
      (show (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
    unfold parameterJet
    have he : (fun x => parameterSection F ζ hζ ι m s (c • v)
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ x * g)) =
        c • (fun x => parameterSection F ζ hζ ι m s v
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ x * g)) := by
      funext x
      simp [parameterSection, L_formula, map_smul, mul_left_comm]
    rw [he]
    exact iteratedFDerivWithin_const_smul_apply (hv z hz)
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F).uniqueDiffOn hz

 def levelInter (U V : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
  ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup, U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩

omit hSmooth hfd in
private lemma induced_uniform_level
    (P : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (f : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ P) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
        f.val.val (g * j.val) = f.val.val g := by
  obtain ⟨U, _⟩ := KPCompactFiniteLevel.exists_level F ζ hζ
  have hf := f.property
  change f.val ∈ ⨆ J, KPGlobalTorusBorelTwistCompatibility.InducedLevel F ζ hζ P J at hf
  exact Submodule.iSup_induction
    (motive := fun x : KPGlobalTorusBorelTwistCompatibility.InducedFunctions F ζ hζ P =>
      ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
        ∀ g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
          x.val (g * j.val) = x.val g)
    (fun J => KPGlobalTorusBorelTwistCompatibility.InducedLevel F ζ hζ P J) hf
    (fun J x hx => ⟨J, hx.2⟩) ⟨U, fun _ _ => rfl⟩ (by
      intro x y hx hy
      obtain ⟨J, hJ⟩ := hx
      obtain ⟨K, hK⟩ := hy
      refine ⟨levelInter F ζ hζ J K, ?_⟩
      intro g j
      have hleft : KPGlobalTorusFunctionData.globalLevel F ζ hζ (levelInter F ζ hζ J K) ≤
          KPGlobalTorusFunctionData.globalLevel F ζ hζ J := Subgroup.map_mono inf_le_left
      have hright : KPGlobalTorusFunctionData.globalLevel F ζ hζ (levelInter F ζ hζ J K) ≤
          KPGlobalTorusFunctionData.globalLevel F ζ hζ K := Subgroup.map_mono inf_le_right
      change x.val (g * j.val) + y.val (g * j.val) = _
      rw [hJ g ⟨j.val, hleft j.property⟩, hK g ⟨j.val, hright j.property⟩]
      rfl)

private lemma scalar_uniform_level (v : S) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
        (ι v).val.val (g * j.val) = (ι v).val.val g := by
  obtain ⟨f, hf⟩ := hSmooth v
  obtain ⟨J, hJ⟩ := induced_uniform_level F ζ hζ
    (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) f
  refine ⟨J, ?_⟩
  intro g j
  rw [← hf, KPGlobalTorusBorelTwistCompatibility.scalarSection_formula,
    KPGlobalTorusBorelTwistCompatibility.scalarSection_formula, hJ g j]

theorem stage_uniform_right_level :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ (s : ℂ) (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ)
        (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
        L F ζ hζ ι s v (g * j.val) = L F ζ hζ ι s v g := by
  let e := Module.finBasis ℂ S
  obtain ⟨U, hU⟩ := KPCompactFiniteLevel.exists_level F ζ hζ
  have hfinite (A : Finset (Fin (Module.finrank ℂ S))) :
      ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
        KPGlobalTorusFunctionData.globalLevel F ζ hζ J ≤ (KPContFlatSourceRecipe.D F ζ hζ).K ∧
        ∀ i ∈ A, ∀ g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
          (ι (e i)).val.val (g * j.val) = (ι (e i)).val.val g := by
    induction A using Finset.induction_on with
    | empty => exact ⟨U, hU, by simp⟩
    | @insert i A hi ih =>
      obtain ⟨J, hJK, hJ⟩ := ih
      obtain ⟨K, hK⟩ := scalar_uniform_level F ζ hζ ι hSmooth (e i)
      let W := levelInter F ζ hζ J K
      have hWJ : KPGlobalTorusFunctionData.globalLevel F ζ hζ W ≤
          KPGlobalTorusFunctionData.globalLevel F ζ hζ J := Subgroup.map_mono inf_le_left
      have hWK : KPGlobalTorusFunctionData.globalLevel F ζ hζ W ≤
          KPGlobalTorusFunctionData.globalLevel F ζ hζ K := Subgroup.map_mono inf_le_right
      refine ⟨W, hWJ.trans hJK, ?_⟩
      intro k hk g j
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hK g ⟨j.val, hWK j.property⟩
      · exact hJ k hk g ⟨j.val, hWJ j.property⟩
  obtain ⟨J, hJK, hJ⟩ := hfinite Finset.univ
  refine ⟨J, ?_⟩
  intro s v g j
  have hscalar : (ι v).val.val (g * j.val) = (ι v).val.val g := by
    conv_lhs => rw [← e.sum_repr v]
    conv_rhs => rw [← e.sum_repr v]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Finset.sum_fn, Pi.smul_apply, smul_eq_mul]
    change (∑ i, e.repr v i * (ι (e i)).val.val (g * j.val)) =
      ∑ i, e.repr v i * (ι (e i)).val.val g
    apply Finset.sum_congr rfl
    intro i hi
    rw [hJ i hi g j]
  have ha := KPContFlatFullProductIwasawa.alpha_mul_compact F ζ hζ g ⟨j.val, hJK j.property⟩
  rw [L_formula, L_formula, hscalar]
  exact congrArg (fun a : ℝ => Complex.exp (s * (a : ℂ)) * (ι v).val.val g) ha

theorem parameterSection_contDiffOn
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (m : ℕ) (s : ℂ) (v : S) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => parameterSection F ζ hζ ι m s v
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :=
  parameterSection_chart_contDiffOn F ζ hζ ι hSmooth g m s v

theorem L_contDiffOn (f : ℂ → S) (s : ℂ)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => L F ζ hζ ι s (f s)
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :=
  L_chart_varying_contDiffOn F ζ hζ ι hSmooth f s g

theorem parameterJet_continuousOn
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (m n : ℕ)
    (C : KPGlobalTorusFunctionData.JetCompact
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)) (s : ℂ) (v : S) :
    ContinuousOn (parameterJet F ζ hζ ι g m n s v) C.set :=
  ((parameterSection_chart_contDiffOn F ζ hζ ι hSmooth g m s v).continuousOn_iteratedFDerivWithin
    (m := n) (by simp)
    (KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F).uniqueDiffOn).mono C.inside

theorem spatialJet_continuousOn
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (n : ℕ)
    (C : KPGlobalTorusFunctionData.JetCompact
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)) (s : ℂ) (v : S) :
    ContinuousOn (spatialJet F ζ hζ ι g n s v) C.set :=
  ((L_chart_contDiffOn F ζ hζ ι hSmooth v s g).continuousOn_iteratedFDerivWithin
    (m := n) (by simp)
    (KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F).uniqueDiffOn).mono C.inside

def compactJet (g : KPGlobalTorusFunctionData.G F ζ hζ) (n : ℕ)
    (C : KPGlobalTorusFunctionData.JetCompact
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)) (s : ℂ) (v : S) :
    C(C.set, JetSpace F n) :=
  ⟨fun z => spatialJet F ζ hζ ι g n s v z.val,
    (spatialJet_continuousOn F ζ hζ ι hSmooth g n C s v).restrict⟩

def compactParameterJet (g : KPGlobalTorusFunctionData.G F ζ hζ) (m n : ℕ)
    (C : KPGlobalTorusFunctionData.JetCompact
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)) (s : ℂ) (v : S) :
    C(C.set, JetSpace F n) :=
  ⟨fun z => parameterJet F ζ hζ ι g m n s v z.val,
    (parameterJet_continuousOn F ζ hζ ι hSmooth g m n C s v).restrict⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3000000 in

theorem compactParameterJet_hasDerivWithinAt
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (m n : ℕ)
    (C : KPGlobalTorusFunctionData.JetCompact
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F))
    (v : S) (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) :
    letI : CompactSpace C.set := isCompact_iff_compactSpace.mp C.compact
    HasDerivWithinAt
      (fun t => compactParameterJet F ζ hζ ι hSmooth g m n C t v)
      (compactParameterJet F ζ hζ ι hSmooth g (m + 1) n C s v)
      KPContinuation.spectralDomain s := by
  letI : CompactSpace C.set := isCompact_iff_compactSpace.mp C.compact
  let H := fun l t z => parameterSection F ζ hζ ι l t v
    (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)
  have hH (l : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (H l))
      (Set.univ ×ˢ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
    have ha : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℂ × KPGlobalTorusBorelTwistCompatibility.GroupArch F =>
          (KPContFlatSourceRecipe.alpha F ζ hζ
            (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ p.2 * g) : ℂ))
        (Set.univ ×ˢ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :=
      (alpha_chart_contDiffOn F ζ hζ g).comp
      (contDiffOn_snd (s := Set.univ ×ˢ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F))
      (fun p hp => hp.2)
    have hb : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℂ × KPGlobalTorusBorelTwistCompatibility.GroupArch F =>
          (ι v).val.val (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ p.2 * g))
        (Set.univ ×ˢ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :=
      (scalarSection_chart_contDiffOn F ζ hζ ι hSmooth v g).comp
      (contDiffOn_snd (s := Set.univ ×ˢ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F))
      (fun p hp => hp.2)
    exact (ha.pow l).mul ((contDiffOn_fst.mul ha).cexp.mul hb)
  have hd (t : ℂ) (z : KPGlobalTorusBorelTwistCompatibility.GroupArch F)
      (_hz : z ∈ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :
      HasDerivAt (fun r => H m r z) (H (m+1) t z) t := by
    let a : ℂ := (KPContFlatSourceRecipe.alpha F ζ hζ
      (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) : ℂ)
    let b : ℂ := (ι v).val.val
      (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)
    have he := (((hasDerivAt_id t).mul_const a).cexp.mul_const b).const_mul (a^m)
    convert he using 1 <;> simp only [H, parameterSection, L_formula, pow_succ, a, b, id_eq] <;>
      first | (funext r; ring) | ring
  let h := fun t => compactParameterJet F ζ hζ ι hSmooth g m n C t v
  let k := fun t => compactParameterJet F ζ hζ ι hSmooth g (m+1) n C t v
  have hk : Continuous (Function.uncurry (fun t z => k t z)) := by
    have hc := parameterJet_joint_continuousOn F ζ hζ ι hSmooth g (m+1) n v
    exact hc.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun p => ⟨Set.mem_univ _, C.inside p.2.property⟩)
  have hp (t : ℂ) (z : C.set) : HasDerivAt (fun r => h r z) (k t z) t := by
    have hj := jets_hasDeriv (H m) (H (m+1))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F)
      (hH m) (hH (m+1)) hd n t z.val (C.inside z.property)
    have he (r : ℂ) (l : ℕ) : parameterJet F ζ hζ ι g l n r v z.val =
        iteratedFDeriv ℝ n (H l r) z.val :=
      iteratedFDerivWithin_of_isOpen n
        (KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F) (C.inside z.property)
    change HasDerivAt (fun r => parameterJet F ζ hζ ι g m n r v z.val)
      (parameterJet F ζ hζ ι g (m+1) n t v z.val) t
    simp_rw [he]
    exact hj
  exact (compact_hasDeriv h k hk hp s).hasDerivWithinAt

 lemma compactParameterJet_zero
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (n : ℕ)
    (C : KPGlobalTorusFunctionData.JetCompact
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)) (s : ℂ) (v : S) :
    compactParameterJet F ζ hζ ι hSmooth g 0 n C s v =
      compactJet F ζ hζ ι hSmooth g n C s v := by
  ext z
  simp [compactParameterJet, compactJet, parameterJet, spatialJet, parameterSection]

set_option backward.isDefEq.respectTransparency.types false in
 def compactJet_linearMap
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (n : ℕ)
    (C : KPGlobalTorusFunctionData.JetCompact
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)) (s : ℂ) :
    S →ₗ[ℂ] C(C.set, JetSpace F n) where
  toFun v := compactJet F ζ hζ ι hSmooth g n C s v
  map_add' v w := by
    simp only [← compactParameterJet_zero F ζ hζ ι hSmooth g n C]
    apply ContinuousMap.ext
    intro z
    exact (parameterJet_linearMap F ζ hζ ι hSmooth g 0 n s z.val
      (C.inside z.property)).map_add v w
  map_smul' c v := by
    simp only [← compactParameterJet_zero F ζ hζ ι hSmooth g n C]
    apply ContinuousMap.ext
    intro z
    exact (parameterJet_linearMap F ζ hζ ι hSmooth g 0 n s z.val
      (C.inside z.property)).map_smul c v

theorem compactJet_holomorphic
    (_hι : Function.Injective ι) (f : ℂ → S)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (n : ℕ)
    (C : KPGlobalTorusFunctionData.JetCompact
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)) :
    letI : CompactSpace C.set := isCompact_iff_compactSpace.mp C.compact
    DifferentiableOn ℂ
      (fun s => compactJet F ζ hζ ι hSmooth g n C s (f s))
      KPContinuation.spectralDomain := by
  letI : CompactSpace C.set := isCompact_iff_compactSpace.mp C.compact
  letI : AddCommGroup C(C.set, JetSpace F n) :=
    (inferInstance : NormedAddCommGroup C(C.set, JetSpace F n)).toAddCommGroup
  letI : Module ℂ C(C.set, JetSpace F n) :=
    (inferInstance : NormedSpace ℂ C(C.set, JetSpace F n)).toModule
  letI : TopologicalSpace C(C.set, JetSpace F n) :=
    (inferInstance : MetricSpace C(C.set, JetSpace F n)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let e := Module.finBasis ℂ S
  have hfix (v : S) : DifferentiableOn ℂ
      (fun s => compactJet F ζ hζ ι hSmooth g n C s v) KPContinuation.spectralDomain := by
    intro s hs
    have hd := compactParameterJet_hasDerivWithinAt F ζ hζ ι hSmooth g 0 n C v s hs
    simp only [compactParameterJet_zero F ζ hζ ι hSmooth g n C] at hd
    exact ⟨_, hd.hasFDerivWithinAt⟩
  have hcoeff (i : Fin (Module.finrank ℂ S)) :
      DifferentiableOn ℂ (fun s => e.equivFunL (f s) i) KPContinuation.spectralDomain :=
    ((ContinuousLinearMap.proj i).comp e.equivFunL.toContinuousLinearMap).differentiable.comp_differentiableOn hf
  have heq (s : ℂ) : compactJet F ζ hζ ι hSmooth g n C s (f s) =
      ∑ i, e.equivFunL (f s) i • compactJet F ζ hζ ι hSmooth g n C s (e i) := by
    change compactJet_linearMap F ζ hζ ι hSmooth g n C s (f s) =
      ∑ i, e.equivFunL (f s) i • compactJet_linearMap F ζ hζ ι hSmooth g n C s (e i)
    simp_rw [← (compactJet_linearMap F ζ hζ ι hSmooth g n C s).map_smul]
    rw [← map_sum]
    congr 1
    exact (e.sum_equivFun (f s)).symm
  apply DifferentiableOn.congr (f := fun s =>
    ∑ i, e.equivFunL (f s) i • compactJet F ζ hζ ι hSmooth g n C s (e i))
  · convert (DifferentiableOn.sum (u := Finset.univ)
      (fun i _ => (hcoeff i).smul (hfix (e i)))) using 1 <;>
      simp only [Finset.sum_apply, Finset.sum_fn, Pi.smul_apply]
    funext s
    rfl
  · intro s hs
    exact heq s

end DedekindZetaZeroFree.KPContFlatStageJetHolomorphy

end

end
