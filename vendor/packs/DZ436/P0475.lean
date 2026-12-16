-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0336
public import DZ436.P0471
public import DZ436.P0470
public import DZ436.P0427

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.DifferentialOperators.MetricCodifferentialDescent
section







section

noncomputable section
open scoped Classical NumberField BigOperators
open Topology Filter

namespace DedekindZetaZeroFree.KPContActualSectorTestDifferentialDescentCalculus

open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
open KPContCotangentRealOrthogonalComplexification

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem phase_eventually_constant {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) i}
    (e : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.domain) :
    e.phase =ᶠ[𝓝 x] fun _ => e.phase x := by
  have he := (unitary_phase e).1.eventually_eq ⟨x,hx⟩
  rw [← map_nhds_subtype_coe_eq_nhds hx (e.isOpen_domain.mem_nhds hx)]
  exact he
private theorem codifferential_smul_const (d : ℕ) (W : HyperbolicChart.Space d → HyperbolicChart.Cotangent d)
    (x : HyperbolicChart.Space d) (hW : DifferentiableAt ℝ W x) (c : ℂ) :
    HyperbolicChart.codifferential d (fun y => c • W y) x =
      c * HyperbolicChart.codifferential d W x := by
  unfold HyperbolicChart.codifferential HyperbolicChart.coordinateDerivative
  have hc (i : Fin d) (k : Fin 3) : DifferentiableAt ℝ (fun y => W y i k) x := by
    exact (differentiableAt_pi.mp ((differentiableAt_pi.mp hW) i)) k
  simp only [Pi.smul_apply, smul_eq_mul]
  change (∑ i : Fin d, (-(fderiv ℝ (fun y => c * W y i 0) x) (HyperbolicChart.coordinateVector d i 2) +
      2 * (c * W x i 0) - (Real.exp (x (i, 2)) : ℂ) * (fderiv ℝ (fun y => c * W y i 1) x) (HyperbolicChart.coordinateVector d i 0) -
      (Real.exp (x (i, 2)) : ℂ) * (fderiv ℝ (fun y => c * W y i 2) x) (HyperbolicChart.coordinateVector d i 1))) = _
  simp only [fderiv_const_mul (hc _ _) c, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
 def part (d : ℕ) (f : ℂ →L[ℝ] ℝ) (v : EuclideanSpace ℂ (Fin d × Fin 3)) :
    EuclideanSpace ℝ (Fin d × Fin 3) := WithLp.toLp 2 (fun k => f (v k))
private theorem part_complexification (d : ℕ) (f : ℂ →L[ℝ] ℝ)
    (A : EuclideanSpace ℝ (Fin d × Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin d × Fin 3))
    (v : EuclideanSpace ℂ (Fin d × Fin 3)) :
    part d f (operatorComplexification _ A v) = A (part d f v) := by
  have hre : (∑ j, (part d f v) j • EuclideanSpace.basisFun _ ℝ j) = part d f v :=
    (EuclideanSpace.basisFun _ ℝ).sum_repr _
  ext k
  rw [← hre, map_sum]
  simp only [part, WithLp.ofLp_toLp, operatorComplexification_apply, map_sum,
    WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (((A (EuclideanSpace.basisFun _ ℝ j)) k : ℝ) : ℂ) * v j =
      ((A (EuclideanSpace.basisFun _ ℝ j)) k : ℝ) • v j by simp [Complex.real_smul]]
  rw [map_smul]
  simp only [smul_eq_mul]
  ring
private theorem part_contDiffAt (d : ℕ) (f : ℂ →L[ℝ] ℝ)
    (V : HyperbolicChart.Space d → EuclideanSpace ℂ (Fin d × Fin 3))
    (x : HyperbolicChart.Space d) (hV : ContDiffAt ℝ (⊤ : ℕ∞) V x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => part d f (V y)) x := by
  apply (contDiffAt_piLp 2).mpr
  intro k
  exact f.contDiff.contDiffAt.comp x (((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).contDiff.contDiffAt.comp x hV)
private theorem scalar_fderiv_map (d : ℕ) (f : ℂ →L[ℝ] ℝ)
    (g : HyperbolicChart.Space d → ℂ) (x v : HyperbolicChart.Space d)
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f (g y)) x v = f (fderiv ℝ g x v) := by
  rw [show (fun y => f (g y)) = f ∘ g from rfl, fderiv_comp x f.differentiableAt hg,
    f.fderiv, ContinuousLinearMap.comp_apply]
private theorem part_codifferential (d : ℕ) (f : ℂ →L[ℝ] ℝ)
    (V : HyperbolicChart.Space d → EuclideanSpace ℂ (Fin d × Fin 3))
    (x : HyperbolicChart.Space d) (hV : ContDiffAt ℝ (⊤ : ℕ∞) V x) :
    f (HyperbolicChart.codifferential d ((CotangentLogCoframe.j d).symm ∘ V) x) =
      ∑ i : Fin d, (-(fderiv ℝ (fun y => (CotangentLogCoframe.H d y (part d f (V y))) (i, 2)) x
        (HyperbolicChart.coordinateVector d i 2)) + 2 * (CotangentLogCoframe.H d x (part d f (V x))) (i, 2) -
        fderiv ℝ (fun y => (CotangentLogCoframe.H d y (part d f (V y))) (i, 0)) x (HyperbolicChart.coordinateVector d i 0) -
        fderiv ℝ (fun y => (CotangentLogCoframe.H d y (part d f (V y))) (i, 1)) x (HyperbolicChart.coordinateVector d i 1)) := by
  have hv (k : Fin d × Fin 3) : DifferentiableAt ℝ (fun y => V y k) x :=
    (((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).differentiableAt.comp x (hV.differentiableAt (by simp)))
  have h_exp (i : Fin d) (k : Fin 3) (hk : k ≠ 2) :
      fderiv ℝ (fun y : HyperbolicChart.Space d => Real.exp (y (i,2))) x
        (HyperbolicChart.coordinateVector d i k) = 0 := by
    have hcoord : HasFDerivAt (fun y : HyperbolicChart.Space d => y (i,2)) (EuclideanSpace.proj (𝕜 := ℝ) (i,2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (i,2)).hasFDerivAt
    rw [hcoord.exp.fderiv]
    simp [HyperbolicChart.coordinateVector, hk, Ne.symm hk]
  have hprod (i : Fin d) (k l : Fin 3) (hk : k ≠ 2) :
      fderiv ℝ (fun y : HyperbolicChart.Space d => Real.exp (y (i,2)) * f (V y (i,l))) x
        (HyperbolicChart.coordinateVector d i k) =
      Real.exp (x (i,2)) * f (fderiv ℝ (fun y => V y (i,l)) x (HyperbolicChart.coordinateVector d i k)) := by
    have hexp : DifferentiableAt ℝ (fun y : HyperbolicChart.Space d => Real.exp (y (i,2))) x := by fun_prop
    have hf : DifferentiableAt ℝ (fun y => f (V y (i,l))) x := f.differentiableAt.comp x (hv (i,l))
    rw [fderiv_fun_mul hexp hf]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      h_exp i k hk, mul_zero, add_zero, scalar_fderiv_map d f _ x _ (hv (i,l))]
  unfold HyperbolicChart.codifferential HyperbolicChart.coordinateDerivative
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, CotangentLogCoframe.j, LinearEquiv.coe_mk, LinearEquiv.symm_mk,
    map_sub, map_add, map_neg]
  have h0 : (fun y => (CotangentLogCoframe.H d y (part d f (V y))) (i,0)) =
      fun y => Real.exp (y (i,2)) * f (V y (i,1)) := by funext y; rfl
  have h1 : (fun y => (CotangentLogCoframe.H d y (part d f (V y))) (i,1)) =
      fun y => Real.exp (y (i,2)) * f (V y (i,2)) := by funext y; rfl
  have h2 : (fun y => (CotangentLogCoframe.H d y (part d f (V y))) (i,2)) =
      fun y => f (V y (i,0)) := by funext y; rfl
  rw [h0, h1, h2, hprod i 0 1 (by decide), hprod i 1 2 (by decide),
    scalar_fderiv_map d f _ x _ (hv (i,0))]
  change -f ((fderiv ℝ (fun y => V y (i,0)) x) (HyperbolicChart.coordinateVector d i 2)) +
      f (2 * V x (i,0)) - f ((Real.exp (x (i,2)) : ℂ) * (fderiv ℝ (fun y => V y (i,1)) x) (HyperbolicChart.coordinateVector d i 0)) -
      f ((Real.exp (x (i,2)) : ℂ) * (fderiv ℝ (fun y => V y (i,2)) x) (HyperbolicChart.coordinateVector d i 1)) = _
  simp only [show 2 * V x (i,0) = (2 : ℝ) • V x (i,0) by simp [Complex.real_smul], map_smul, smul_eq_mul]
  have hmul (z : ℂ) : f ((Real.exp (x (i,2)) : ℂ) * z) = Real.exp (x (i,2)) * f z := by
    rw [show (Real.exp (x (i,2)) : ℂ) * z = Real.exp (x (i,2)) • z by simp [Complex.real_smul], map_smul]
    rfl
  rw [hmul, hmul]
  rfl
set_option maxHeartbeats 1000000 in
private theorem untwisted_codifferential {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) i}
    (e : Arrow a b) (V W : KPContCotangentActualOverlap.M F → E F) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.domain)
    (hV : ContDiffAt ℝ (⊤ : ℕ∞) V x) (hW : ContDiffAt ℝ (⊤ : ℕ∞) W (e.psi x))
    (hVW : (fun y => W (e.psi y)) =ᶠ[𝓝 x]
      (fun y => operatorComplexification _ (Q e y) (V y))) :
    HyperbolicChart.codifferential (d F) ((CotangentLogCoframe.j (d F)).symm ∘ W) (e.psi x) =
      HyperbolicChart.codifferential (d F) ((CotangentLogCoframe.j (d F)).symm ∘ V) x := by
  have hψ : ContDiffAt ℝ 2 e.psi x :=
    ((smooth_metric e).1.contDiffAt (e.isOpen_domain.mem_nhds hx)).of_le (by simp)
  have hm : ∀ᶠ y in 𝓝 x, ∀ u v : KPContCotangentActualOverlap.M F,
      HyperbolicChart.metric (d F) (e.psi y) (fderiv ℝ e.psi y u) (fderiv ℝ e.psi y v) =
        HyperbolicChart.metric (d F) y u v := by
    filter_upwards [e.isOpen_domain.mem_nhds hx] with y hy
    exact (smooth_metric e).2 y hy
  have hr (f : ℂ →L[ℝ] ℝ) :
      f (HyperbolicChart.codifferential (d F) ((CotangentLogCoframe.j (d F)).symm ∘ W) (e.psi x)) =
        f (HyperbolicChart.codifferential (d F) ((CotangentLogCoframe.j (d F)).symm ∘ V) x) := by
    let A : KPContCotangentActualOverlap.M F → KPContCotangentActualOverlap.M F := fun y => CotangentLogCoframe.H (d F) y (part (d F) f (V y))
    let B : KPContCotangentActualOverlap.M F → KPContCotangentActualOverlap.M F := fun y => CotangentLogCoframe.H (d F) y (part (d F) f (W y))
    have ha : ContDiffAt ℝ 1 A x := by
      exact ((CotangentLogCoframe.contDiff_H (d F)).contDiffAt.clm_apply
        (part_contDiffAt (d F) f V x hV)).of_le (by simp)
    have hb : ContDiffAt ℝ 1 B (e.psi x) := by
      exact ((CotangentLogCoframe.contDiff_H (d F)).contDiffAt.clm_apply
        (part_contDiffAt (d F) f W (e.psi x) hW)).of_le (by simp)
    have hpush : (B ∘ e.psi) =ᶠ[𝓝 x] fun y => fderiv ℝ e.psi y (A y) := by
      filter_upwards [hVW] with y hy
      dsimp only [B, A, Function.comp_apply]
      rw [hy, part_complexification]
      simp [Q, ContinuousLinearMap.comp_apply, CotangentLogCoframe.H]
    rw [part_codifferential (d F) f W (e.psi x) hW, part_codifferential (d F) f V x hV]
    exact HyperbolicChart.real_divergence_isometry (d F) e.psi A B x hψ ha hb hm hpush
  exact Complex.ext (hr Complex.reCLM) (hr Complex.imCLM)

set_option maxHeartbeats 1000000 in

theorem actual_codifferential_arrow {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) i}
    (e : Arrow a b) (V W : KPContCotangentActualOverlap.M F → E F) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.domain)
    (hV : ContDiffAt ℝ (⊤ : ℕ∞) V x)
    (hW : ContDiffAt ℝ (⊤ : ℕ∞) W (e.psi x))
    (hVW : (fun y => W (e.psi y)) =ᶠ[𝓝 x]
      (fun y => twistedOperator e y (V y))) :
    HyperbolicChart.codifferential (d F) ((CotangentLogCoframe.j (d F)).symm ∘ W)
        (e.psi x) =
      e.phase x *
        HyperbolicChart.codifferential (d F) ((CotangentLogCoframe.j (d F)).symm ∘ V) x := by
  let c : ℂ := e.phase x
  have hc : c ≠ 0 := by
    have hn := (unitary_phase e).2.2.1 x hx
    intro h
    simp [c, show e.phase x = 0 from h] at hn
  let W' : KPContCotangentActualOverlap.M F → E F := fun y => c⁻¹ • W y
  have hW' : ContDiffAt ℝ (⊤ : ℕ∞) W' (e.psi x) := by
    exact (contDiffAt_const (c := c⁻¹)).smul hW
  have hp : (fun y => W' (e.psi y)) =ᶠ[𝓝 x]
      (fun y => operatorComplexification _ (Q e y) (V y)) := by
    filter_upwards [hVW, phase_eventually_constant e x hx] with y hy hphase
    dsimp only [W']
    rw [hy]
    simp only [twistedOperator, ContinuousLinearMap.smul_apply, hphase, smul_smul]
    change (c⁻¹ * c) • _ = _
    rw [inv_mul_cancel₀ hc, one_smul]
  have ht := untwisted_codifferential e V W' x hx hV hW' hp
  have hw : ((CotangentLogCoframe.j (d F)).symm ∘ W') =
      fun y => c⁻¹ • ((CotangentLogCoframe.j (d F)).symm ∘ W) y := by
    funext y
    exact map_smul _ _ _
  rw [hw, codifferential_smul_const] at ht
  · apply (mul_left_cancel₀ (inv_ne_zero hc))
    simpa [mul_assoc, c, hc] using ht
  · exact (((CotangentLogCoframe.j (d F)).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp _
      (hW.differentiableAt (by simp)))

end DedekindZetaZeroFree.KPContActualSectorTestDifferentialDescentCalculus

end

end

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

private theorem continuous_labeledA_self :
    Continuous (labeledA (placeEquiv F ζ hζ) : KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) := by
  apply continuous_pi
  intro k
  exact (continuous_apply (placeEquiv F ζ hζ |>.symm k)).comp (CotangentLogCoframe.A (d F)).continuous

private theorem isOpen_omega (a : ActualChart (U := U) (H := H)) : IsOpen (omega a) :=
  a.domain_open.preimage continuous_labeledA_self

private theorem continuous_proj (a : ActualChart (U := U) (H := H)) :
    Continuous (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)) := by
  show Continuous (Quotient.mk _)
  exact continuous_quotient_mk'

private theorem continuous_componentMap (a : ActualChart (U := U) (H := H)) :
    Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative a.component)) := by
  have hh := (H.atlas U).components.continuous.comp (continuous_sigmaMk (i := a.component))
  simpa only [Function.comp_def, (H.atlas U).components_formula] using hh

private theorem continuous_q (a : ActualChart (U := U) (H := H)) : Continuous (q a) :=
  (continuous_componentMap a).comp ((continuous_proj a).comp continuous_labeledA_self)

private theorem coordinateDerivative_congr {d : ℕ} {i : Fin d} {k : Fin 3}
    {f g : HyperbolicChart.Space d → ℂ} {p : HyperbolicChart.Space d}
    (h : f =ᶠ[nhds p] g) :
    HyperbolicChart.coordinateDerivative d i k f p =
      HyperbolicChart.coordinateDerivative d i k g p := by
  unfold HyperbolicChart.coordinateDerivative
  rw [h.fderiv_eq]

private theorem codifferential_congr {d : ℕ}
    {W W' : HyperbolicChart.Space d → HyperbolicChart.Cotangent d}
    {p : HyperbolicChart.Space d} (h : W =ᶠ[nhds p] W') :
    HyperbolicChart.codifferential d W p = HyperbolicChart.codifferential d W' p := by
  simp only [HyperbolicChart.codifferential]
  apply Finset.sum_congr rfl
  intro i _
  have h0 : (fun q => W q i 0) =ᶠ[nhds p] (fun q => W' q i 0) := h.fun_comp (fun v => v i 0)
  have h1 : (fun q => W q i 1) =ᶠ[nhds p] (fun q => W' q i 1) := h.fun_comp (fun v => v i 1)
  have h2 : (fun q => W q i 2) =ᶠ[nhds p] (fun q => W' q i 2) := h.fun_comp (fun v => v i 2)
  rw [coordinateDerivative_congr (i := i) (k := 2) h0,
    coordinateDerivative_congr (i := i) (k := 0) h1,
    coordinateDerivative_congr (i := i) (k := 1) h2, h0.eq_of_nhds]

private theorem codifferential_zero {d : ℕ}
    {W : HyperbolicChart.Space d → HyperbolicChart.Cotangent d}
    {p : HyperbolicChart.Space d} (h : W =ᶠ[nhds p] 0) :
    HyperbolicChart.codifferential d W p = 0 := by
  rw [codifferential_congr h]
  simp [HyperbolicChart.codifferential, HyperbolicChart.coordinateDerivative]

private theorem codifferential_support_subset (W : T_U F ζ hζ U R P H) :
    scalarSupport (fun a x => HyperbolicChart.codifferential (d F)
      (fun y => (CotangentLogCoframe.j (d F)).symm
        (if hy : y ∈ omega a then (coefficient W.val a) ⟨y, hy⟩ else 0)) x.val) ⊆
      cotangentSupport W.val := by
  apply closure_minimal _ isClosed_closure
  rintro x ⟨a, y₀, hq, hne⟩
  rw [← hq]
  set A : Set (KPContCotangentActualOverlap.M F) :=
    {z | ∃ (hz : z ∈ omega a), (coefficient W.val a) ⟨z, hz⟩ ≠ 0} with hAdef
  have hyA : y₀.val ∈ closure A := by
    by_contra hcon
    have hg : (fun y => (CotangentLogCoframe.j (d F)).symm
        (if hy : y ∈ omega a then (coefficient W.val a) ⟨y, hy⟩ else 0)) =ᶠ[nhds y₀.val] 0 := by
      refine Filter.eventually_of_mem
        ((isClosed_closure.isOpen_compl.inter (isOpen_omega a)).mem_nhds ⟨hcon, y₀.property⟩) ?_
      intro y hy
      have hyA' : y ∉ A := fun hmem => hy.1 (subset_closure hmem)
      change (CotangentLogCoframe.j (d F)).symm
        (if hy : y ∈ omega a then (coefficient W.val a) ⟨y, hy⟩ else 0) = 0
      rw [dif_pos hy.2]
      have hzero : (coefficient W.val a) ⟨y, hy.2⟩ = 0 := by
        by_contra hc
        exact hyA' ⟨hy.2, hc⟩
      rw [hzero, map_zero]
    exact hne (codifferential_zero hg)
  have himg : q a '' closure A ⊆ closure (q a '' A) :=
    image_closure_subset_closure_image (continuous_q a)
  have hsub : q a '' A ⊆ {x | ∃ (a' : ActualChart (U := U) (H := H)) (y : omega a'),
      q a' y.val = x ∧ coefficient W.val a' y ≠ 0} := by
    rintro x ⟨z, ⟨hz, hc⟩, rfl⟩
    exact ⟨a, ⟨z, hz⟩, rfl, hc⟩
  exact closure_mono hsub (himg (Set.mem_image_of_mem (q a) hyA))

private theorem smooth_codifferential {a : ActualChart (U := U) (H := H)}
    {W : omega a → E F} (hW : SmoothOnLift a W) :
    SmoothOnLift a (fun x => HyperbolicChart.codifferential (d F)
      (fun y => (CotangentLogCoframe.j (d F)).symm
        (if hy : y ∈ omega a then W ⟨y, hy⟩ else 0)) x.val) := by
  let Z : KPContCotangentActualOverlap.M F → HyperbolicChart.Cotangent (d F) := fun y =>
    (CotangentLogCoframe.j (d F)).symm
      (if hy : y ∈ omega a then W ⟨y, hy⟩ else 0)
  have hs (i : Fin (d F)) (k : Fin 3) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y i k) (omega a) := by
    obtain ⟨V, hV, he⟩ := hW
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => V y (i, k)) (omega a) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (i, k)).restrictScalars ℝ).contDiff.comp_contDiffOn hV
    refine hcomp.congr ?_
    intro y hy
    simp only [Z, dif_pos hy]
    change W ⟨y, hy⟩ (i,k) = V y (i,k)
    rw [he ⟨y, hy⟩]
  have hcd (i : Fin (d F)) (k l : Fin 3) :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (HyperbolicChart.coordinateDerivative (d F) i k (fun y => Z y i l)) (omega a) :=
    ((hs i l).fderiv_of_isOpen (isOpen_omega a) (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiffOn_const
  have hexp (i : Fin (d F)) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : KPContCotangentActualOverlap.M F => (Real.exp (y (i, 2)) : ℂ)) (omega a) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.exp.contDiffOn)
  refine ⟨fun y => HyperbolicChart.codifferential (d F) Z y, ?_, fun _ => rfl⟩
  apply ContDiffOn.sum
  intro i _
  exact ((((hcd i 2 0).neg.add (contDiffOn_const.mul (hs i 0))).sub
    ((hexp i).mul (hcd i 0 1))).sub ((hexp i).mul (hcd i 1 2)))

private theorem compact_cotangentSupport (W : T_U F ζ hζ U R P H) :
    IsCompact (cotangentSupport W.val) := by
  let g : KPFiniteCuspAtlas.rawXU F ζ hζ U → NNReal :=
    fun x => if x ∈ cotangentSupport W.val then normSquare W.val x else 0
  have hg : Measurable g := (measurable_normSquare W.val).piecewise
    isClosed_closure.measurableSet measurable_const
  have he : g = normSquare W.val :=
    (Classical.choose_spec (normSquare_descends W.val)).2 g ⟨hg, by
      intro a x
      by_cases hx : q a x.val ∈ cotangentSupport W.val
      · simp [g, hx, normSquare_chart]
      · have hz : coefficient W.val a x = 0 := by
          by_contra hn
          exact hx (subset_closure ⟨a, x, rfl, hn⟩)
        simp [g, hx, hz]⟩
  apply W.property.2.of_isClosed_subset isClosed_closure
  apply closure_mono
  rintro x ⟨a, y, hq, hn⟩
  rw [← hq, Function.mem_support, normSquare_chart]
  simpa using hn

 def tensorExtension (a : ActualChart (U := U) (H := H))
    (W : omega a → E F) : KPContCotangentActualOverlap.M F → E F :=
  fun y => if hy : y ∈ omega a then W ⟨y, hy⟩ else 0

 def positiveC (a : ActualChart (U := U) (H := H))
    (W : omega a → E F) : omega a → ℂ :=
  fun x => HyperbolicChart.codifferential (d F)
    ((CotangentLogCoframe.j (d F)).symm ∘ tensorExtension a W) x.val

private theorem smooth_tensorExtension {a : ActualChart (U := U) (H := H)}
    {W : omega a → E F} (hW : SmoothOnLift a W) (x : omega a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (tensorExtension a W) x.val := by
  obtain ⟨V, hV, he⟩ := hW
  have hmem := (isOpen_omega a).mem_nhds x.property
  have heq : tensorExtension a W =ᶠ[𝓝 x.val] V := by
    filter_upwards [hmem] with y hy
    simp only [tensorExtension, dif_pos hy]
    exact (he ⟨y, hy⟩).symm
  exact (hV.contDiffAt hmem).congr_of_eventuallyEq heq

private theorem codifferential_compatible (W : T_U F ζ hζ U R P H) :
    ScalarCompatible (fun a => positiveC a (coefficient W.val a)) := by
  refine ⟨?_, ?_⟩
  · intro a γ x hx
    exact actual_codifferential_arrow (isotropyArrow a γ)
      (tensorExtension a (coefficient W.val a)) (tensorExtension a (coefficient W.val a))
      x (omega_subset_larger a hx)
      (smooth_tensorExtension (W.property.1 a) ⟨x, hx⟩)
      (smooth_tensorExtension (W.property.1 a) ⟨_, isotropy_mem a γ x hx⟩)
      (by
        filter_upwards [(isOpen_omega a).mem_nhds hx] with y hy
        simp only [tensorExtension, dif_pos hy, dif_pos (isotropy_mem a γ y hy)]
        exact W.val.property.2.1 a γ y hy)
  · intro a b e x hx
    exact actual_codifferential_arrow e.arrow
      (tensorExtension a (coefficient W.val a)) (tensorExtension b (coefficient W.val b)) x hx
      (smooth_tensorExtension (W.property.1 a) ⟨x, e.source_shrinking hx⟩)
      (smooth_tensorExtension (W.property.1 b) ⟨_, e.target_shrinking hx⟩)
      (by
        filter_upwards [e.arrow.isOpen_domain.mem_nhds hx] with y hy
        simp only [tensorExtension, dif_pos (e.source_shrinking hy), dif_pos (e.target_shrinking hy)]
        exact W.val.property.2.2 a b e y hy)

private theorem codifferential_closed (W : T_U F ζ hζ U R P H) :
    (fun a => positiveC a (coefficient W.val a)) ∈ scalarTests := by
  refine ⟨fun a => smooth_codifferential (W.property.1 a), codifferential_compatible W, ?_⟩
  exact (compact_cotangentSupport W).of_isClosed_subset isClosed_closure
    (codifferential_support_subset W)

private theorem codifferential_cutoff_product
    (a : ActualChart (U := U) (H := H)) (η : omega a → ℝ) (W : omega a → E F)
    (hη : SmoothOnLift a η) (hW : SmoothOnLift a W) (x : omega a) :
    positiveC a (fun y => (η y : ℂ) • W y) x =
      (η x : ℂ) * positiveC a W x -
        ∑ i : Fin (d F), ∑ k : Fin 3,
          (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F)
            (fun y => if hy : y ∈ omega a then (η ⟨y, hy⟩ : ℂ) else 0) x.val)) (i,k) *
          W x (i,k) := by
  let f : KPContCotangentActualOverlap.M F → ℂ := fun y => if hy : y ∈ omega a then (η ⟨y, hy⟩ : ℂ) else 0
  let Z : KPContCotangentActualOverlap.M F → HyperbolicChart.Cotangent (d F) :=
    (CotangentLogCoframe.j (d F)).symm ∘ tensorExtension a W
  have hf : DifferentiableAt ℝ f x.val := by
    obtain ⟨g, hg, he⟩ := hη
    have heq : f =ᶠ[𝓝 x.val] fun y => (g y : ℂ) := by
      filter_upwards [(isOpen_omega a).mem_nhds x.property] with y hy
      simp only [f, dif_pos hy]
      rw [he ⟨y, hy⟩]
    exact (Complex.ofRealCLM.differentiableAt.comp x.val
      ((hg.contDiffAt ((isOpen_omega a).mem_nhds x.property)).differentiableAt (by simp))).congr_of_eventuallyEq heq
  have hZ (i : Fin (d F)) (k : Fin 3) : DifferentiableAt ℝ (fun y => Z y i k) x.val :=
    (((EuclideanSpace.proj (𝕜 := ℂ) (i,k)).restrictScalars ℝ).differentiableAt.comp x.val
      ((smooth_tensorExtension hW x).differentiableAt (by simp)))
  have hArg : ((CotangentLogCoframe.j (d F)).symm ∘
      tensorExtension a (fun y => (η y : ℂ) • W y)) =
      fun y i k => f y * Z y i k := by
    funext y i k
    by_cases hy : y ∈ omega a
    · simp only [tensorExtension, dif_pos hy, Function.comp_apply, map_smul, f, Z,
        Pi.smul_apply, smul_eq_mul]
    · simp [tensorExtension, hy, f, Z, Function.comp_def]
  have hcd (i : Fin (d F)) (k l : Fin 3) :
      HyperbolicChart.coordinateDerivative (d F) i k (fun y => f y * Z y i l) x.val =
        f x.val * HyperbolicChart.coordinateDerivative (d F) i k (fun y => Z y i l) x.val +
        Z x.val i l * HyperbolicChart.coordinateDerivative (d F) i k f x.val := by
    have hd := (hf.hasFDerivAt.mul (hZ i l).hasFDerivAt).fderiv
    change fderiv ℝ (f * fun y => Z y i l) x.val _ = _
    rw [hd]
    simp only [HyperbolicChart.coordinateDerivative,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hfx : f x.val = (η x : ℂ) := by simp [f, x.property]
  have hZx (i : Fin (d F)) (k : Fin 3) : Z x.val i k = W x (i,k) := by
    simp only [Z, Function.comp_apply, tensorExtension, dif_pos x.property]
    rfl
  simp only [positiveC, hArg, HyperbolicChart.codifferential, hcd, hfx, hZx,
    CotangentLogCoframe.j_apply, HyperbolicChart.differential, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, ← Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Z, f, hZx, Matrix.vecTail, Matrix.vecHead]
  ring

theorem metric_codifferential_descent :
  let L : (a : ActualChart (U := U) (H := H)) → (omega a → ℂ) → KPContCotangentActualOverlap.M F → ℂ :=
    fun a f x => if hx : x ∈ omega a then f ⟨x, hx⟩ else 0
  let D : (a : ActualChart (U := U) (H := H)) → (omega a → ℂ) → omega a → E F :=
    fun a f x => CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (L a f) x.val)
  let C : (a : ActualChart (U := U) (H := H)) → (omega a → E F) → omega a → ℂ :=
    fun a W x => HyperbolicChart.codifferential (d F)
      (fun y => (CotangentLogCoframe.j (d F)).symm
        (if hy : y ∈ omega a then W ⟨y, hy⟩ else 0)) x.val
  let lift : (KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ) →
      (a : ActualChart (U := U) (H := H)) → omega a → ℂ :=
    fun η a x => (η (q a x.val) : ℂ)
  let contract : E F → E F → ℂ :=
    fun v W => ∑ i : Fin (d F), ∑ k : Fin 3, v (i, k) * W (i, k)
  (∀ W : T_U F ζ hζ U R P H,
    (fun a => C a (coefficient W.val a)) ∈ scalarTests ∧
    scalarSupport (fun a => C a (coefficient W.val a)) ⊆ cotangentSupport W.val) ∧
  (∀ (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
      (hη : ∀ a : ActualChart (U := U) (H := H),
        SmoothOnLift a (fun x => η (q a x.val))) (W : T_U F ζ hζ U R P H),
    (fun a x => contract (D a (lift η a) x) (coefficient W.val a x)) ∈ scalarTests) := by
  constructor
  · intro W
    refine ⟨codifferential_closed W, ?_⟩
    exact codifferential_support_subset W
  · intro η hη W
    obtain ⟨hs, ht, _⟩ := scalar_differential_descent (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) |>.2 η hη
    obtain ⟨hv, hvmem⟩ := ht W
    let V : T_U F ζ hζ U R P H := ⟨⟨_, hv⟩, hvmem hv⟩
    let c : S_U F ζ hζ U R P H := ⟨_, codifferential_closed W⟩
    have hprod := hs c
    have hsub := scalarTests.sub_mem hprod (codifferential_closed V)
    have heq : (fun a x => (η (q a x.val) : ℂ) * positiveC a (coefficient W.val a) x -
        positiveC a (coefficient V.val a) x) =
        (fun a x => (∑ i : Fin (d F), ∑ k : Fin 3,
          (CotangentLogCoframe.j (d F)
            (HyperbolicChart.differential (d F)
              (fun y => if hy : y ∈ omega a then (η (q a y) : ℂ) else 0) x.val)) (i,k) *
          coefficient W.val a x (i,k))) := by
      funext a x
      have h := codifferential_cutoff_product a (fun y => η (q a y.val))
        (coefficient W.val a) (hη a) (W.property.1 a) x
      change positiveC a (coefficient V.val a) x =
        (η (q a x.val) : ℂ) * positiveC a (coefficient W.val a) x - _ at h
      rw [h]
      ring
    exact heq ▸ hsub

end DedekindZetaZeroFree.KPContActualSectorTestDifferentialDescentCalculus

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.GenuineSector.DifferentialAndCodifferential
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorTestDifferentialDescent

open KPContActualSectorSmoothTestModules KPContActualCotangentCountableShrinking
open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
open KPContCotangentOverlapRationalBranches KPContActualCotangentMeasurableFamilies

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

def liftExtension {W : Type*} [Zero W] (a : ActualChart (U := U) (H := H))
    (f : omega a → W) (x : KPContCotangentActualOverlap.M F) : W :=
  if hx : x ∈ omega a then f ⟨x, hx⟩ else 0

def chartDifferential (a : ActualChart (U := U) (H := H)) (f : omega a → ℂ)
    (x : omega a) : E F :=
  CotangentLogCoframe.j (d F)
    (HyperbolicChart.differential (d F) (liftExtension a f) x.val)

def chartCodifferential (a : ActualChart (U := U) (H := H)) (W : omega a → E F)
    (x : omega a) : ℂ :=
  HyperbolicChart.codifferential (d F)
    (fun y => (CotangentLogCoframe.j (d F)).symm (liftExtension a W y)) x.val

 theorem differential_descent (f : S_U F ζ hζ U R P H) :
    IsMeasurableCotangentFamily (fun a => chartDifferential a (f.val a)) ∧
    ∀ hv : IsMeasurableCotangentFamily (fun a => chartDifferential a (f.val a)),
      (⟨fun a => chartDifferential a (f.val a), hv⟩ : Family (U := U) (H := H)) ∈
        cotangentTests ∧
      cotangentSupport ⟨fun a => chartDifferential a (f.val a), hv⟩ ⊆
        scalarSupport f.val := by
  exact KPContActualSectorTestDifferentialDescentCalculus.scalar_differential_descent.1 f

 theorem chart_differential_add (a : ActualChart (U := U) (H := H))
    (f g : omega a → ℂ) (hf : SmoothOnLift a f) (hg : SmoothOnLift a g) :
    chartDifferential a (f + g) = chartDifferential a f + chartDifferential a g := by
  exact KPContActualSectorTestDifferentialDescentCalculus.coframe_calculus.1 a f g hf hg

 theorem chart_differential_smul (a : ActualChart (U := U) (H := H))
    (c : ℂ) (f : omega a → ℂ) (hf : SmoothOnLift a f) :
    chartDifferential a (c • f) = c • chartDifferential a f := by
  exact KPContActualSectorTestDifferentialDescentCalculus.coframe_calculus.2.1 a c f hf

def D_U : S_U F ζ hζ U R P H →ₗ[ℂ] T_U F ζ hζ U R P H where
  toFun f := ⟨⟨fun a => chartDifferential a (f.val a), (differential_descent f).1⟩,
    ((differential_descent f).2 _).1⟩
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext a
    exact chart_differential_add a (f.val a) (g.val a) (f.property.1 a) (g.property.1 a)
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    funext a
    exact chart_differential_smul a c (f.val a) (f.property.1 a)

 theorem codifferential_descent (W : T_U F ζ hζ U R P H) :
    (fun a => chartCodifferential a (coefficient W.val a)) ∈ scalarTests ∧
    scalarSupport (fun a => chartCodifferential a (coefficient W.val a)) ⊆
      cotangentSupport W.val := by
  exact KPContActualSectorTestDifferentialDescentCalculus.metric_codifferential_descent.1 W

 theorem chart_codifferential_add (a : ActualChart (U := U) (H := H))
    (V W : omega a → E F) (hV : SmoothOnLift a V) (hW : SmoothOnLift a W) :
    chartCodifferential a (V + W) = chartCodifferential a V + chartCodifferential a W := by
  exact KPContActualSectorTestDifferentialDescentCalculus.coframe_calculus.2.2.1 a V W hV hW

 theorem chart_codifferential_smul (a : ActualChart (U := U) (H := H))
    (c : ℂ) (W : omega a → E F) (hW : SmoothOnLift a W) :
    chartCodifferential a (c • W) = c • chartCodifferential a W := by
  exact KPContActualSectorTestDifferentialDescentCalculus.coframe_calculus.2.2.2.1 a c W hW

def δ_U : T_U F ζ hζ U R P H →ₗ[ℂ] S_U F ζ hζ U R P H where
  toFun W := ⟨fun a => chartCodifferential a (coefficient W.val a),
    (codifferential_descent W).1⟩
  map_add' V W := by
    apply Subtype.ext
    funext a
    exact chart_codifferential_add a (coefficient V.val a) (coefficient W.val a)
      (V.property.1 a) (W.property.1 a)
  map_smul' c W := by
    apply Subtype.ext
    funext a
    exact chart_codifferential_smul a c (coefficient W.val a) (W.property.1 a)

structure RealSmoothCutoff (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ 12) (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) where
  val : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ
  smooth : ∀ a : ActualChart (U := U) (H := H),
    SmoothOnLift a (fun x => val (q a x.val))

def cutoffLift (η : RealSmoothCutoff F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) : ℂ :=
  (η.val (q a x.val) : ℂ)

def cutoffDifferential (η : RealSmoothCutoff F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) : E F :=
  chartDifferential a (cutoffLift η a) x

 theorem cutoff_scalar_mem (η : RealSmoothCutoff F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) :
    (fun a x => cutoffLift η a x * f.val a x) ∈ scalarTests := by
  exact (KPContActualSectorTestDifferentialDescentCalculus.scalar_differential_descent.2
    η.val η.smooth).1 f

 theorem cutoff_tensor_mem (η : RealSmoothCutoff F ζ hζ U R P H)
    (W : T_U F ζ hζ U R P H) :
    IsMeasurableCotangentFamily (fun a x => cutoffLift η a x • coefficient W.val a x) ∧
    ∀ hv : IsMeasurableCotangentFamily (fun a x => cutoffLift η a x • coefficient W.val a x),
      (⟨fun a x => cutoffLift η a x • coefficient W.val a x, hv⟩ :
        Family (U := U) (H := H)) ∈ cotangentTests := by
  exact (KPContActualSectorTestDifferentialDescentCalculus.scalar_differential_descent.2
    η.val η.smooth).2.1 W

 theorem cutoff_gradient_mem (η : RealSmoothCutoff F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) :
    IsMeasurableCotangentFamily (fun a x => f.val a x • cutoffDifferential η a x) ∧
    ∀ hv : IsMeasurableCotangentFamily (fun a x => f.val a x • cutoffDifferential η a x),
      (⟨fun a x => f.val a x • cutoffDifferential η a x, hv⟩ :
        Family (U := U) (H := H)) ∈ cotangentTests := by
  exact (KPContActualSectorTestDifferentialDescentCalculus.scalar_differential_descent.2
    η.val η.smooth).2.2 f

def scalarMultiply (η : RealSmoothCutoff F ζ hζ U R P H) :
    S_U F ζ hζ U R P H →ₗ[ℂ] S_U F ζ hζ U R P H where
  toFun f := ⟨fun a x => cutoffLift η a x * f.val a x, cutoff_scalar_mem η f⟩
  map_add' f g := by
    apply Subtype.ext
    funext a x
    exact mul_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    funext a x
    change cutoffLift η a x * (c * f.val a x) = c * (cutoffLift η a x * f.val a x)
    ring

def cotangentMultiply (η : RealSmoothCutoff F ζ hζ U R P H) :
    T_U F ζ hζ U R P H →ₗ[ℂ] T_U F ζ hζ U R P H where
  toFun W := ⟨⟨fun a x => cutoffLift η a x • coefficient W.val a x,
    (cutoff_tensor_mem η W).1⟩, (cutoff_tensor_mem η W).2 _⟩
  map_add' V W := by
    apply Subtype.ext
    apply Subtype.ext
    funext a x
    exact smul_add _ _ _
  map_smul' c W := by
    apply Subtype.ext
    apply Subtype.ext
    funext a x
    exact smul_comm (cutoffLift η a x) c (coefficient W.val a x)

def cutoffGradientTimes (η : RealSmoothCutoff F ζ hζ U R P H) :
    S_U F ζ hζ U R P H →ₗ[ℂ] T_U F ζ hζ U R P H where
  toFun f := ⟨⟨fun a x => f.val a x • cutoffDifferential η a x,
    (cutoff_gradient_mem η f).1⟩, (cutoff_gradient_mem η f).2 _⟩
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext a x
    exact add_smul _ _ _
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    funext a x
    exact mul_smul _ _ _

def contraction (v W : E F) : ℂ :=
  ∑ i : Fin (d F), ∑ k : Fin 3, v (i, k) * W (i, k)

def cutoffContraction (η : RealSmoothCutoff F ζ hζ U R P H) :
    T_U F ζ hζ U R P H →ₗ[ℂ] S_U F ζ hζ U R P H where
  toFun W := ⟨fun a x => contraction (cutoffDifferential η a x) (coefficient W.val a x),
    KPContActualSectorTestDifferentialDescentCalculus.metric_codifferential_descent.2
      η.val η.smooth W⟩
  map_add' V W := by
    apply Subtype.ext
    funext a x
    simp [contraction, coefficient, mul_add, Finset.sum_add_distrib]
  map_smul' c W := by
    apply Subtype.ext
    funext a x
    simp [contraction, coefficient, Finset.mul_sum, mul_left_comm]

structure Properties : Prop where
  differential_chart : ∀ (f : S_U F ζ hζ U R P H)
      (a : ActualChart (U := U) (H := H)) (x : omega a),
    coefficient (D_U f).val a x = chartDifferential a (f.val a) x
  codifferential_chart : ∀ (W : T_U F ζ hζ U R P H)
      (a : ActualChart (U := U) (H := H)) (x : omega a),
    (δ_U W).val a x = chartCodifferential a (coefficient W.val a) x
  differential_isotropy : ∀ (f : S_U F ζ hζ U R P H)
      (a : ActualChart (U := U) (H := H)) (γ : Gamma a) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ omega a),
    coefficient (D_U f).val a ⟨(isotropyArrow a γ).psi x, isotropy_mem a γ x hx⟩ =
      T (isotropyArrow a γ) x (omega_subset_larger a hx)
        (coefficient (D_U f).val a ⟨x, hx⟩)
  differential_overlap : ∀ (f : S_U F ζ hζ U R P H)
      (a b : ActualChart (U := U) (H := H)) (e : ActualBranch a b)
      (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.arrow.domain),
    coefficient (D_U f).val b ⟨e.arrow.psi x, e.target_shrinking hx⟩ =
      T e.arrow x hx (coefficient (D_U f).val a ⟨x, e.source_shrinking hx⟩)
  codifferential_isotropy : ∀ (W : T_U F ζ hζ U R P H)
      (a : ActualChart (U := U) (H := H)) (γ : Gamma a) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ omega a),
    (δ_U W).val a ⟨(isotropyArrow a γ).psi x, isotropy_mem a γ x hx⟩ =
      (isotropyArrow a γ).phase x * (δ_U W).val a ⟨x, hx⟩
  codifferential_overlap : ∀ (W : T_U F ζ hζ U R P H)
      (a b : ActualChart (U := U) (H := H)) (e : ActualBranch a b)
      (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.arrow.domain),
    (δ_U W).val b ⟨e.arrow.psi x, e.target_shrinking hx⟩ =
      e.arrow.phase x * (δ_U W).val a ⟨x, e.source_shrinking hx⟩
  differential_support : ∀ f : S_U F ζ hζ U R P H,
    cotangentSupport (D_U f).val ⊆ scalarSupport f.val
  codifferential_support : ∀ W : T_U F ζ hζ U R P H,
    scalarSupport (δ_U W).val ⊆ cotangentSupport W.val
  laplacian_chart : ∀ (f : S_U F ζ hζ U R P H)
      (a : ActualChart (U := U) (H := H)) (x : omega a),
    (δ_U (D_U f)).val a x =
      HyperbolicChart.laplacian (d F) (liftExtension a (f.val a)) x.val
  cutoff_real : ∀ (η : RealSmoothCutoff F ζ hζ U R P H)
      (a : ActualChart (U := U) (H := H)) (x : omega a)
      (i : Fin (d F)) (k : Fin 3),
    (cutoffDifferential η a x (i, k)).im = 0
  differential_product : ∀ (η : RealSmoothCutoff F ζ hζ U R P H)
      (f : S_U F ζ hζ U R P H),
    D_U (scalarMultiply η f) = cotangentMultiply η (D_U f) + cutoffGradientTimes η f
  codifferential_product : ∀ (η : RealSmoothCutoff F ζ hζ U R P H)
      (W : T_U F ζ hζ U R P H),
    δ_U (cotangentMultiply η W) = scalarMultiply η (δ_U W) - cutoffContraction η W

end DedekindZetaZeroFree.KPContActualSectorTestDifferentialDescent

namespace DedekindZetaZeroFree

open KPContActualSectorTestDifferentialDescent KPContActualSectorSmoothTestModules
open KPContActualCotangentMeasurableFamilies

theorem kp_cont_actual_sector_test_differential_descent
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualSectorTestDifferentialDescent.Properties (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) := by
  refine {
    differential_chart := ?_
    codifferential_chart := ?_
    differential_isotropy := ?_
    differential_overlap := ?_
    codifferential_isotropy := ?_
    codifferential_overlap := ?_
    differential_support := ?_
    codifferential_support := ?_
    laplacian_chart := ?_
    cutoff_real := ?_
    differential_product := ?_
    codifferential_product := ?_
  }
  · intros; rfl
  · intros; rfl
  · intro f a γ x hx
    exact (D_U f).val.property.2.1 a γ x hx
  · intro f a b e x hx
    exact (D_U f).val.property.2.2 a b e x hx
  · intro W a γ x hx
    exact (δ_U W).property.2.1.1 a γ x hx
  · intro W a b e x hx
    exact (δ_U W).property.2.1.2 a b e x hx
  · intro f
    exact ((differential_descent f).2 _).2
  · intro W
    exact (codifferential_descent W).2
  · intro f a x
    exact KPContActualSectorTestDifferentialDescentCalculus.coframe_calculus.2.2.2.2.1
      a (f.val a) (f.property.1 a) x
  · intro η a x i k
    exact KPContActualSectorTestDifferentialDescentCalculus.coframe_calculus.2.2.2.2.2.1
      a (fun y => η.val (KPContCotangentOverlapRationalBranches.q a y.val))
      (η.smooth a) x i k
  · intro η f
    apply Subtype.ext
    apply Subtype.ext
    funext a x
    exact KPContActualSectorTestDifferentialDescentCalculus.coframe_calculus.2.2.2.2.2.2.1
      a (fun y => η.val (KPContCotangentOverlapRationalBranches.q a y.val))
      (f.val a) (η.smooth a) (f.property.1 a) x
  · intro η W
    apply Subtype.ext
    funext a x
    exact KPContActualSectorTestDifferentialDescentCalculus.coframe_calculus.2.2.2.2.2.2.2
      a (fun y => η.val (KPContCotangentOverlapRationalBranches.q a y.val))
      (coefficient W.val a) (η.smooth a) (W.property.1 a) x

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.SectionSpaces.BoundedLiftingAndDescent
section






noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

 instance subsingletonLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*}
    [NormedAddCommGroup E] [Subsingleton E] {p : ℝ≥0∞} : Subsingleton (Lp E p μ) :=
  ⟨fun f g => Lp.ext (Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _)⟩

private theorem bounded_local_operators_rank_zero
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (hK : MeasurableSet K) (C : FiniteCutoffs F ζ hζ hF U A K)
    (P : FrameComparison F ζ hζ hF U A M C) (hV : V F ζ hζ U = ⊥) :
    Nonempty (LocalOperators F ζ hζ hF U A M C P) := by
  haveI : Subsingleton (V F ζ hζ U) := by rw [hV]; infer_instance
  haveI : Subsingleton (H F ζ hζ hF U A) := inferInstance
  haveI : Subsingleton (HK F ζ hζ hF U A K) := inferInstance
  exact ⟨{
    T := fun _ => 0
    T_formula := fun i v => by
      rw [ContinuousLinearMap.zero_apply]
      refine (Lp.coeFn_zero ℂ 2
        (volume.restrict (cube (C.chart i).n (C.chart i).a))).trans ?_
      filter_upwards with x
      have hv : v ((C.chart i).toBase F ζ hζ hF U x) = 0 := Subsingleton.elim _ _
      by_cases hxb : x ∈ Metric.ball 0 (C.chart i).radius
      · rw [Set.indicator_of_mem hxb, hv]; simp
      · rw [Set.indicator_of_notMem hxb]; rfl
    R := fun _ => 0
    R_formula := fun i f => by
      filter_upwards with x _
      exact Subsingleton.elim _ _
    R_zero_extension := fun i f => by
      filter_upwards with x _
      exact Subsingleton.elim _ _
    smooth_core_image := fun i _ _ =>
      ⟨0, contDiff_const, HasCompactSupport.zero, by simp [tsupport], by
        rw [ContinuousLinearMap.zero_apply]
        exact Lp.coeFn_zero ℂ 2
          (volume.restrict (cube (C.chart i).n (C.chart i).a))⟩ }⟩

theorem chartMeasure_pullback_ae (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    {K : Set (X F ζ hζ U)} (C : FiniteCutoffs F ζ hζ hF U A K) (i : Fin C.count)
    {p : X F ζ hζ U → Prop}
    (hp : ∀ᵐ x ∂quotientMeasure F ζ hζ hF U A, p x) :
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 (C.chart i).radius),
      p ((C.chart i).toBase F ζ hζ hF U x) := by
  letI : BorelSpace (X F ζ hζ U) := ⟨rfl⟩
  have hc : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      (A.representative (C.chart i).component)) := by
    have hh := A.components.continuous.comp (continuous_sigmaMk (i := (C.chart i).component))
    simpa only [Function.comp_def, A.components_formula] using hh
  have hproj : Continuous (KPCuspSiegel.projection F
      (KPCuspGenuineMonodromy.Component F ζ hζ U
        (A.representative (C.chart i).component))) :=
    continuous_quot_mk
  have hb := ((hc.comp hproj).comp_continuousOn
    ((C.chart i).smooth_coordinates.continuousOn.mono
      (Set.Subset.trans subset_closure (C.chart i).closed_ball_in_extension))).aemeasurable
        Metric.isOpen_ball.measurableSet (μ := volume)
  have hw := ((C.chart i).smooth_weight.continuousOn.mono
    (Set.Subset.trans subset_closure (C.chart i).closed_ball_in_extension)).aemeasurable
      Metric.isOpen_ball.measurableSet (μ := volume)
  have hd := hb.mono_ac (withDensity_absolutelyContinuous _
    (fun x => ENNReal.ofReal ((C.chart i).weight x)))
  have hmap := ae_restrict_of_ae hp (s := (C.chart i).O F ζ hζ hF U)
  rw [← C.chart_measure i] at hmap
  have hpull := ae_of_ae_map (hd.smul_measure _) hmap
  have hn : (Fintype.card ((C.chart i).G F ζ hζ hF U) : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  have hh := (Measure.ae_ennreal_smul_measure_iff hn).mp hpull
  have hpos := (ae_withDensity_iff' (hw.ennreal_ofReal)).mp hh
  filter_upwards [hpos, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hball
  apply hx
  exact ne_of_gt (ENNReal.ofReal_pos.mpr
    (lt_of_lt_of_le (C.chart i).positive_lower
      ((C.chart i).finite_bounds x (subset_closure hball)).1))

theorem chartMeasure_volume_le (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A) :
    volume.restrict (Metric.ball 0 D.radius) ≤
      ((Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞) * (ENNReal.ofReal D.lower)⁻¹) •
      ((Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞)⁻¹ •
        (volume.restrict (Metric.ball 0 D.radius)).withDensity
          (fun x => ENNReal.ofReal (D.weight x))) := by
  have hl : ENNReal.ofReal D.lower ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr D.positive_lower)
  have h : (ENNReal.ofReal D.lower) • volume.restrict (Metric.ball 0 D.radius) ≤
      (volume.restrict (Metric.ball 0 D.radius)).withDensity
          (fun x => ENNReal.ofReal (D.weight x)) := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (D.finite_bounds x (subset_closure hx)).1
  have h' := smul_le_smul_left ((ENNReal.ofReal D.lower)⁻¹) h
  rw [smul_smul, ENNReal.inv_mul_cancel hl ENNReal.ofReal_ne_top, one_smul] at h'
  rw [smul_smul, mul_right_comm, ENNReal.mul_inv_cancel
    (by simp : (Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞) ≠ 0) (by simp), one_mul]
  exact h'

private theorem chart_toBase_aemeasurable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A) :
    AEMeasurable (D.toBase F ζ hζ hF U) (volume.restrict (Metric.ball 0 D.radius)) := by
  letI : BorelSpace (X F ζ hζ U) := ⟨rfl⟩
  have hc : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      (A.representative D.component)) := by
    have hh := A.components.continuous.comp (continuous_sigmaMk (i := D.component))
    simpa only [Function.comp_def, A.components_formula] using hh
  have hproj : Continuous (KPCuspSiegel.projection F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative D.component))) :=
    continuous_quot_mk
  exact ((hc.comp hproj).comp_continuousOn
    (D.smooth_coordinates.continuousOn.mono
      (Set.Subset.trans subset_closure D.closed_ball_in_extension))).aemeasurable
        Metric.isOpen_ball.measurableSet (μ := volume)

theorem chart_pullback_memLp (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    {K : Set (X F ζ hζ U)} (C : FiniteCutoffs F ζ hζ hF U A K) (i : Fin C.count)
    (v : H F ζ hζ hF U A) :
    MemLp (fun x => (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ)) 2
      (volume.restrict (Metric.ball 0 (C.chart i).radius)) := by
  let D := C.chart i
  let ν := (Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞)⁻¹ •
    (volume.restrict (Metric.ball 0 D.radius)).withDensity
      (fun x => ENNReal.ofReal (D.weight x))
  have hb : AEMeasurable (D.toBase F ζ hζ hF U) ν :=
    ((chart_toBase_aemeasurable F ζ hζ hF U A D).mono_ac
      (withDensity_absolutelyContinuous _ _)).smul_measure _
  have hv : MemLp (fun x => (v x : ℂ)) 2 (quotientMeasure F ζ hζ hF U A) :=
    (V F ζ hζ U).subtypeL.comp_memLp' (Lp.memLp v)
  have hp : MemLp (fun x => (v (D.toBase F ζ hζ hF U x) : ℂ)) 2 ν := by
    have hh := hv.restrict (s := D.O F ζ hζ hF U)
    rw [← C.chart_measure i] at hh
    exact hh.comp_of_map hb
  exact hp.of_measure_le_smul
    (ENNReal.mul_ne_top (by simp)
      (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr D.positive_lower))))
    (chartMeasure_volume_le F ζ hζ hF U A D)

 def cutoffLiftFunction (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (v : H F ζ hζ hF U A) : E (C.chart i).n → ℂ :=
  (Metric.ball 0 (C.chart i).radius).indicator (fun x =>
    (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) * (P.phase i x : ℂ) *
      (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ))

 theorem cutoffLiftFunction_memLp (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (v : H F ζ hζ hF U A) :
    MemLp (cutoffLiftFunction F ζ hζ hF U A M C P i v) 2
      (volume.restrict (cube (C.chart i).n (C.chart i).a)) := by
  let D := C.chart i
  have hball : Metric.ball (0 : E D.n) D.radius ⊆ cube D.n D.a :=
    Set.Subset.trans subset_closure (Set.Subset.trans D.closed_ball_in_cube interior_subset)
  apply (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).mpr
  rw [Measure.restrict_restrict_of_subset hball]
  have hv := chart_pullback_memLp F ζ hζ hF U A C i v
  have hc : AEStronglyMeasurable (fun x => (C.cutoff i x : ℂ))
      (volume.restrict (Metric.ball 0 D.radius)) :=
    (Complex.continuous_ofReal.comp (C.smooth_cutoff i).continuous).aestronglyMeasurable
  have hphase : AEStronglyMeasurable (fun x => (P.phase i x : ℂ))
      (volume.restrict (Metric.ball 0 D.radius)) :=
    ((comap_measurable _ : Measurable (Units.val : ℂˣ → ℂ)).comp
      (P.measurable_phase i)).aestronglyMeasurable
  obtain ⟨B, hB⟩ := (C.compact_cutoff i).exists_bound_of_continuous (C.smooth_cutoff i).continuous
  have hh : MemLp (fun x => (C.cutoff i x : ℂ) * (P.phase i x : ℂ) *
      (v (D.toBase F ζ hζ hF U x) : ℂ)) 2 (volume.restrict (Metric.ball 0 D.radius)) := by
    apply hv.of_le_mul (c := B) ((hc.mul hphase).mul hv.aestronglyMeasurable)
    filter_upwards with x
    simpa only [Pi.mul_apply, norm_mul, P.unitary_phase, Complex.norm_real, Real.norm_eq_abs, mul_one] using
      mul_le_mul_of_nonneg_right (hB x) (norm_nonneg (v (D.toBase F ζ hζ hF U x) : ℂ))
  apply hh.ae_eq
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  rw [C.cutoff_formula, Set.indicator_of_mem hx]

theorem chart_pullback_eLpNorm_le (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    {K : Set (X F ζ hζ U)} (C : FiniteCutoffs F ζ hζ hF U A K) (i : Fin C.count)
    (v : H F ζ hζ hF U A) :
    eLpNorm (fun x => (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ)) 2
      (volume.restrict (Metric.ball 0 (C.chart i).radius)) ≤
      ((Fintype.card ((C.chart i).G F ζ hζ hF U) : ℝ≥0∞) *
        (ENNReal.ofReal (C.chart i).lower)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal *
          eLpNorm v 2 (quotientMeasure F ζ hζ hF U A) := by
  let D := C.chart i
  let ν := (Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞)⁻¹ •
    (volume.restrict (Metric.ball 0 D.radius)).withDensity
      (fun x => ENNReal.ofReal (D.weight x))
  have hb : AEMeasurable (D.toBase F ζ hζ hF U) ν :=
    ((chart_toBase_aemeasurable F ζ hζ hF U A D).mono_ac
      (withDensity_absolutelyContinuous _ _)).smul_measure _
  have hv : MemLp (fun x => (v x : ℂ)) 2 (quotientMeasure F ζ hζ hF U A) :=
    (V F ζ hζ U).subtypeL.comp_memLp' (Lp.memLp v)
  have hm : AEStronglyMeasurable (fun x => (v x : ℂ))
      (Measure.map (D.toBase F ζ hζ hF U) ν) := by
    rw [C.chart_measure i]
    exact hv.aestronglyMeasurable.restrict
  have h := eLpNorm_le_of_measure_le_smul (f := fun x => (v (D.toBase F ζ hζ hF U x) : ℂ))
    (p := 2) (chartMeasure_volume_le F ζ hζ hF U A D)
  change eLpNorm (fun x => (v (D.toBase F ζ hζ hF U x) : ℂ)) 2
    (volume.restrict (Metric.ball 0 D.radius)) ≤
    ((Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞) * (ENNReal.ofReal D.lower)⁻¹) ^
      (1 / (2 : ℝ≥0∞)).toReal *
      eLpNorm (fun x => (v (D.toBase F ζ hζ hF U x) : ℂ)) 2 ν at h
  have heq := eLpNorm_map_measure (p := 2) hm hb
  simp only [Function.comp_def] at heq
  rw [← heq] at h
  rw [C.chart_measure i] at h
  refine h.trans (mul_le_mul_right ?_ _)
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
  exact eLpNorm_congr_norm_ae hv.aestronglyMeasurable (Lp.aestronglyMeasurable v)
    (Filter.Eventually.of_forall fun x => rfl)

private theorem cutoffLiftFunction_eLpNorm_le (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) {B : ℝ} (hB : ∀ x, ‖C.cutoff i x‖ ≤ B) (v : H F ζ hζ hF U A) :
    eLpNorm (cutoffLiftFunction F ζ hζ hF U A M C P i v) 2
      (volume.restrict (cube (C.chart i).n (C.chart i).a)) ≤
    (ENNReal.ofReal B * ((Fintype.card ((C.chart i).G F ζ hζ hF U) : ℝ≥0∞) *
        (ENNReal.ofReal (C.chart i).lower)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal) *
      eLpNorm v 2 (quotientMeasure F ζ hζ hF U A) := by
  let D := C.chart i
  have hball : Metric.ball (0 : E D.n) D.radius ⊆ cube D.n D.a :=
    Set.Subset.trans subset_closure (Set.Subset.trans D.closed_ball_in_cube interior_subset)
  have hl := (cutoffLiftFunction_memLp F ζ hζ hF U A M C P i v).aestronglyMeasurable
  have hh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := B) hl
    (g := (Metric.ball 0 D.radius).indicator (fun x => (v (D.toBase F ζ hζ hF U x) : ℂ))) ?_ 2
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict_of_subset hball] at hh
    refine hh.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right (chart_pullback_eLpNorm_le F ζ hζ hF U A C i v) _
  · filter_upwards with x
    dsimp [cutoffLiftFunction, D]
    by_cases hx : x ∈ Metric.ball 0 (C.chart i).radius
    · simp only [cutoffLiftFunction, Set.indicator_of_mem hx, norm_mul, P.unitary_phase, mul_one]
      have hc : C.cutoff i x = C.phi i (D.toBase F ζ hζ hF U x) := by
        rw [C.cutoff_formula, Set.indicator_of_mem hx]
      rw [← hc]
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_right (hB x) (norm_nonneg (v (D.toBase F ζ hζ hF U x) : ℂ))
    · simp [cutoffLiftFunction, Set.indicator_of_notMem hx]

 def cutoffLiftLinear (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) : H F ζ hζ hF U A →ₗ[ℂ]
      Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a)) where
  toFun v := (cutoffLiftFunction_memLp F ζ hζ hF U A M C P i v).toLp _
  map_add' v w := by
    apply Lp.ext
    refine ((cutoffLiftFunction_memLp F ζ hζ hF U A M C P i (v + w)).coeFn_toLp).trans ?_
    apply Filter.EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    have hp := chartMeasure_pullback_ae F ζ hζ hF U A C i (Lp.coeFn_add v w)
    have hi : (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius).indicator
        (fun x => ((v + w) ((C.chart i).toBase F ζ hζ hF U x))) =ᵐ[
        volume.restrict (cube (C.chart i).n (C.chart i).a)]
        (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius).indicator
        (fun x => v ((C.chart i).toBase F ζ hζ hF U x) + w ((C.chart i).toBase F ζ hζ hF U x)) :=
      (ae_eq_restrict_iff_indicator_ae_eq Metric.isOpen_ball.measurableSet).mp (by
        rw [Measure.restrict_restrict_of_subset
          (Set.Subset.trans subset_closure (Set.Subset.trans (C.chart i).closed_ball_in_cube interior_subset))]
        exact hp)
    filter_upwards [hi,
      (cutoffLiftFunction_memLp F ζ hζ hF U A M C P i v).coeFn_toLp,
      (cutoffLiftFunction_memLp F ζ hζ hF U A M C P i w).coeFn_toLp] with x hx hv hw
    simp only [Pi.add_apply]
    rw [hv, hw]
    by_cases hxb : x ∈ Metric.ball 0 (C.chart i).radius
    · simp only [Set.indicator_of_mem hxb] at hx
      simp only [cutoffLiftFunction, Set.indicator_of_mem hxb]
      rw [hx]
      simp only [Submodule.coe_add, mul_add]
    · simp [cutoffLiftFunction, Set.indicator_of_notMem hxb]
  map_smul' c v := by
    apply Lp.ext
    refine ((cutoffLiftFunction_memLp F ζ hζ hF U A M C P i (c • v)).coeFn_toLp).trans ?_
    apply Filter.EventuallyEq.trans _ (Lp.coeFn_smul _ _).symm
    have hp := chartMeasure_pullback_ae F ζ hζ hF U A C i (Lp.coeFn_smul c v)
    have hi : (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius).indicator
        (fun x => ((c • v) ((C.chart i).toBase F ζ hζ hF U x))) =ᵐ[
        volume.restrict (cube (C.chart i).n (C.chart i).a)]
        (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius).indicator
        (fun x => c • v ((C.chart i).toBase F ζ hζ hF U x)) :=
      (ae_eq_restrict_iff_indicator_ae_eq Metric.isOpen_ball.measurableSet).mp (by
        rw [Measure.restrict_restrict_of_subset
          (Set.Subset.trans subset_closure (Set.Subset.trans (C.chart i).closed_ball_in_cube interior_subset))]
        exact hp)
    filter_upwards [hi, (cutoffLiftFunction_memLp F ζ hζ hF U A M C P i v).coeFn_toLp] with x hx hv
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [hv]
    by_cases hxb : x ∈ Metric.ball 0 (C.chart i).radius
    · simp only [Set.indicator_of_mem hxb] at hx
      simp [cutoffLiftFunction, Set.indicator_of_mem hxb, hx, mul_left_comm]
    · simp [cutoffLiftFunction, Set.indicator_of_notMem hxb]

 theorem cutoffLiftLinear_bound (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) {B : ℝ} (hB : ∀ x, ‖C.cutoff i x‖ ≤ B) (v : H F ζ hζ hF U A) :
    ‖cutoffLiftLinear F ζ hζ hF U A M C P i v‖ ≤
      (B * ((Fintype.card ((C.chart i).G F ζ hζ hF U) : ℝ≥0∞) *
        (ENNReal.ofReal (C.chart i).lower)⁻¹).toReal ^ (1 / (2 : ℝ≥0∞)).toReal) * ‖v‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg (C.cutoff i 0)).trans (hB 0)
  change ‖(cutoffLiftFunction_memLp F ζ hζ hF U A M C P i v).toLp _‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae (cutoffLiftFunction_memLp F ζ hζ hF U A M C P i v).coeFn_toLp]
  have hh := ENNReal.toReal_mono (b :=
    (ENNReal.ofReal B * ((Fintype.card ((C.chart i).G F ζ hζ hF U) : ℝ≥0∞) *
      (ENNReal.ofReal (C.chart i).lower)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal) *
    eLpNorm v 2 (quotientMeasure F ζ hζ hF U A)) ?_ (cutoffLiftFunction_eLpNorm_le F ζ hζ hF U A M C P i hB v)
  · simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hB0, Lp.norm_def] using hh
  · apply ENNReal.mul_ne_top _ (Lp.eLpNorm_ne_top v)
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    exact ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr
      (ne_of_gt (ENNReal.ofReal_pos.mpr (C.chart i).positive_lower)))

 def cutoffLiftMap (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) : H F ζ hζ hF U A →L[ℂ]
      Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a)) := by
  let h := (C.compact_cutoff i).exists_bound_of_continuous (C.smooth_cutoff i).continuous
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ)
    (E := H F ζ hζ hF U A)
    (F := Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a))) (cutoffLiftLinear F ζ hζ hF U A M C P i)
    (h.choose * ((Fintype.card ((C.chart i).G F ζ hζ hF U) : ℝ≥0∞) *
      (ENNReal.ofReal (C.chart i).lower)⁻¹).toReal ^ (1 / (2 : ℝ≥0∞)).toReal) ?_
  exact cutoffLiftLinear_bound F ζ hζ hF U A M C P i h.choose_spec

private theorem cutoffLiftMap_formula (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (v : H F ζ hζ hF U A) :
    cutoffLiftMap F ζ hζ hF U A M C P i v =ᵐ[
      volume.restrict (cube (C.chart i).n (C.chart i).a)]
      cutoffLiftFunction F ζ hζ hF U A M C P i v :=
  (cutoffLiftFunction_memLp F ζ hζ hF U A M C P i v).coeFn_toLp

private theorem cutoffLiftMap_smooth_core (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (v : H F ζ hζ hF U A) (hv : v ∈ core F ζ hζ hF U A M) :
    ∃ f : E (C.chart i).n → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ interior (cube (C.chart i).n (C.chart i).a) ∧
      cutoffLiftMap F ζ hζ hF U A M C P i v =ᵐ[
        volume.restrict (cube (C.chart i).n (C.chart i).a)] f := by
  obtain ⟨s, hs, hcomp, hvs⟩ := hv
  let D := C.chart i
  let f : E D.n → ℂ := fun x => (C.cutoff i x : ℂ) *
    s.val (D.coordinates x, A.representative D.component)
  have hcut : ContDiff ℝ (⊤ : ℕ∞) (fun x => (C.cutoff i x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (C.smooth_cutoff i)
  have hsupport : tsupport f ⊆ tsupport (C.cutoff i) :=
    Set.Subset.trans tsupport_mul_subset_left (by
      apply tsupport_comp_subset (g := fun x : ℝ => (x : ℂ))
      rfl)
  refine ⟨f, ?_, ?_, Set.Subset.trans hsupport
    (Set.Subset.trans (C.support_cutoff i)
      (Set.Subset.trans subset_closure D.closed_ball_in_cube)), ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (C.cutoff i)
    · have hxe : x ∈ D.extendedDomain := D.closed_ball_in_extension
        (subset_closure (C.support_cutoff i hx))
      exact hcut.contDiffAt.mul ((hs D.component).contDiffAt.comp x
        (D.smooth_coordinates.contDiffAt (D.open_extendedDomain.mem_nhds hxe)))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [f, hy]
  · exact (C.compact_cutoff i).of_isClosed_subset (isClosed_tsupport f) hsupport
  · refine (cutoffLiftMap_formula F ζ hζ hF U A M C P i v).trans ?_
    have hp := chartMeasure_pullback_ae F ζ hζ hF U A C i hvs
    have hf := P.frame_comparison i s
    have hball := Set.Subset.trans subset_closure
      (Set.Subset.trans D.closed_ball_in_cube interior_subset)
    have heq : cutoffLiftFunction F ζ hζ hF U A M C P i v =ᵐ[
        volume.restrict (Metric.ball 0 D.radius)] f := by
      filter_upwards [hp, hf, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hfx hxb
      change x ∈ Metric.ball 0 (C.chart i).radius at hxb
      simp only [cutoffLiftFunction, Set.indicator_of_mem hxb]
      dsimp only [f]
      rw [C.cutoff_formula, Set.indicator_of_mem hxb, hfx, hx, mul_assoc]
    have heq' : cutoffLiftFunction F ζ hζ hF U A M C P i v =ᵐ[
        (volume.restrict (cube D.n D.a)).restrict (Metric.ball 0 D.radius)] f := by
      rw [Measure.restrict_restrict_of_subset hball]
      exact heq
    have hh := (ae_eq_restrict_iff_indicator_ae_eq Metric.isOpen_ball.measurableSet).mp heq'
    have hsupp : Function.support f ⊆ Metric.ball 0 (C.chart i).radius :=
      Set.Subset.trans (subset_tsupport f) (Set.Subset.trans hsupport (C.support_cutoff i))
    dsimp only [D] at hh
    simpa only [cutoffLiftFunction, Set.indicator_indicator, Set.inter_self,
      Set.indicator_eq_self.mpr hsupp] using hh

theorem bounded_cutoff_lifting
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K)
    (P : FrameComparison F ζ hζ hF U A M C) :
    ∃ T : ∀ i, H F ζ hζ hF U A →L[ℂ]
        Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a)),
      (∀ i v, T i v =ᵐ[volume.restrict (cube (C.chart i).n (C.chart i).a)]
        (Metric.ball 0 (C.chart i).radius).indicator (fun x =>
          (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) * (P.phase i x : ℂ) *
            (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ))) ∧
      (∀ i v, v ∈ core F ζ hζ hF U A M →
        ∃ f : E (C.chart i).n → ℂ,
          ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ interior (cube (C.chart i).n (C.chart i).a) ∧
          T i v =ᵐ[volume.restrict (cube (C.chart i).n (C.chart i).a)] f) :=
  ⟨cutoffLiftMap F ζ hζ hF U A M C P,
    cutoffLiftMap_formula F ζ hζ hF U A M C P,
    cutoffLiftMap_smooth_core F ζ hζ hF U A M C P⟩

theorem chart_orthogonal_measurePreserving (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A) (g : D.G F ζ hζ hF U) :
    MeasurePreserving (D.orthogonal g)
      (volume.restrict (Metric.ball (0 : E D.n) D.radius))
      (volume.restrict (Metric.ball (0 : E D.n) D.radius)) := by
  have he : (D.orthogonal g) ⁻¹' Metric.ball (0 : E D.n) D.radius = Metric.ball (0 : E D.n) D.radius := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map]
  have hr := (LinearIsometryEquiv.measurePreserving (D.orthogonal g)).restrict_preimage
    (s := Metric.ball (0 : E D.n) D.radius) Metric.isOpen_ball.measurableSet
  rw [he] at hr
  exact hr

private theorem chart_rho_norm (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A) (g : D.G F ζ hζ hF U) :
    ‖(D.rho F ζ hζ hF U g : ℂ)‖ = 1 := by
  exact (((Units.coeHom ℂ).comp (D.rho F ζ hζ hF U)).isOfFinOrder
    (isOfFinOrder_of_finite g)).norm_eq_one

 def chartAverageBall (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A) :
    Lp ℂ 2 (volume.restrict (Metric.ball (0 : E D.n) D.radius)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Metric.ball (0 : E D.n) D.radius)) :=
  (Fintype.card (D.G F ζ hζ hF U) : ℂ)⁻¹ •
    ∑ g : D.G F ζ hζ hF U, (((D.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) •
      (Lp.compMeasurePreservingₗᵢ ℂ (D.orthogonal g)
        (chart_orthogonal_measurePreserving F ζ hζ hF U A D g)).toContinuousLinearMap

private theorem chartAverageBall_formula (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A)
    (f : Lp ℂ 2 (volume.restrict (Metric.ball (0 : E D.n) D.radius))) :
    chartAverageBall F ζ hζ hF U A D f =ᵐ[volume.restrict (Metric.ball (0 : E D.n) D.radius)]
      D.average F ζ hζ hF U f := by
  let c : ℂ := (Fintype.card (D.G F ζ hζ hF U) : ℂ)⁻¹
  let t : D.G F ζ hζ hF U → Lp ℂ 2 (volume.restrict (Metric.ball (0 : E D.n) D.radius)) := fun g =>
    (((D.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) •
      Lp.compMeasurePreserving (D.orthogonal g)
        (chart_orthogonal_measurePreserving F ζ hζ hF U A D g) f
  have ht : ∀ g, t g =ᵐ[volume.restrict (Metric.ball (0 : E D.n) D.radius)] fun x =>
      (((D.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) * f (D.orthogonal g x) := by
    intro g
    filter_upwards [Lp.coeFn_smul (((D.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ)
      (Lp.compMeasurePreserving (D.orthogonal g)
        (chart_orthogonal_measurePreserving F ζ hζ hF U A D g) f),
      Lp.coeFn_compMeasurePreserving f
        (chart_orthogonal_measurePreserving F ζ hζ hF U A D g)] with x h₁ h₂
    simp only [t, h₁, Pi.smul_apply, smul_eq_mul, Function.comp_apply, h₂]
  simp only [chartAverageBall, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  change (c • ∑ g, t g) =ᵐ[volume.restrict (Metric.ball (0 : E D.n) D.radius)] _
  filter_upwards [Lp.coeFn_smul c (∑ g, t g), Lp.coeFn_finsetSum Finset.univ t,
    Filter.eventually_all.mpr ht, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with x hc hs hx hxb
  rw [hc]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Chart.average,
    Set.indicator_of_mem hxb]
  congr 1
  exact Finset.sum_congr rfl (fun g _ => hx g)

private theorem chartAverageBall_bound (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A)
    (f : Lp ℂ 2 (volume.restrict (Metric.ball (0 : E D.n) D.radius))) :
    ‖chartAverageBall F ζ hζ hF U A D f‖ ≤ ‖f‖ := by
  have hn : (Fintype.card (D.G F ζ hζ hF U) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hg : ∀ g : D.G F ζ hζ hF U,
      ‖((((D.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) •
        Lp.compMeasurePreserving (D.orthogonal g)
          (chart_orthogonal_measurePreserving F ζ hζ hF U A D g) f)‖ = ‖f‖ := by
    intro g
    rw [norm_smul, Lp.norm_compMeasurePreserving]
    simp only [Units.val_inv_eq_inv_val, norm_inv,
      chart_rho_norm F ζ hζ hF U A D g, inv_one, one_mul]
  simp only [chartAverageBall, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  change ‖(Fintype.card (D.G F ζ hζ hF U) : ℂ)⁻¹ •
    ∑ g, (((D.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) •
      Lp.compMeasurePreserving (D.orthogonal g)
        (chart_orthogonal_measurePreserving F ζ hζ hF U A D g) f‖ ≤ ‖f‖
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    norm_inv, Complex.norm_natCast]
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

 def chartRestrictBall (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A) :
    Lp ℂ 2 (volume.restrict (cube D.n D.a)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Metric.ball (0 : E D.n) D.radius)) := by
  let L : Lp ℂ 2 (volume.restrict (cube D.n D.a)) →ₗ[ℂ]
      Lp ℂ 2 (volume.restrict (Metric.ball (0 : E D.n) D.radius)) := {
    toFun f := ((Lp.memLp f).mono_measure (Measure.restrict_mono
      (Set.Subset.trans subset_closure
        (Set.Subset.trans D.closed_ball_in_cube interior_subset)) le_rfl)).toLp f
    map_add' f g := by
      apply Lp.ext
      grw [MemLp.coeFn_toLp, Lp.coeFn_add, MemLp.coeFn_toLp, MemLp.coeFn_toLp]
      exact ae_mono (Measure.restrict_mono (Set.Subset.trans subset_closure
        (Set.Subset.trans D.closed_ball_in_cube interior_subset)) le_rfl) (Lp.coeFn_add f g)
    map_smul' c f := by
      apply Lp.ext
      grw [MemLp.coeFn_toLp, Lp.coeFn_smul, MemLp.coeFn_toLp]
      exact ae_mono (Measure.restrict_mono (Set.Subset.trans subset_closure
        (Set.Subset.trans D.closed_ball_in_cube interior_subset)) le_rfl) (Lp.coeFn_smul c f) }
  refine L.mkContinuous 1 ?_
  intro f
  simp only [one_mul]
  change ‖((Lp.memLp f).mono_measure (Measure.restrict_mono
      (Set.Subset.trans subset_closure
        (Set.Subset.trans D.closed_ball_in_cube interior_subset)) le_rfl)).toLp f‖ ≤ ‖f‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _
      (Measure.restrict_mono (Set.Subset.trans subset_closure
        (Set.Subset.trans D.closed_ball_in_cube interior_subset)) le_rfl))

theorem bounded_character_averaging (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A) :
    ∃ Q : Lp ℂ 2 (volume.restrict (cube D.n D.a)) →L[ℂ]
        Lp ℂ 2 (volume.restrict (Metric.ball (0 : E D.n) D.radius)),
      (∀ f, Q f =ᵐ[volume.restrict (Metric.ball (0 : E D.n) D.radius)]
        D.average F ζ hζ hF U f) ∧ (∀ f, ‖Q f‖ ≤ ‖f‖) := by
  let Q := (chartAverageBall F ζ hζ hF U A D).comp (chartRestrictBall F ζ hζ hF U A D)
  refine ⟨Q, ?_, ?_⟩
  · intro f
    refine (chartAverageBall_formula F ζ hζ hF U A D _).trans ?_
    have ht := (show (chartRestrictBall F ζ hζ hF U A D f) =ᵐ[
      volume.restrict (Metric.ball (0 : E D.n) D.radius) ] f from MemLp.coeFn_toLp ((Lp.memLp f).mono_measure (Measure.restrict_mono
        (Set.Subset.trans subset_closure
          (Set.Subset.trans D.closed_ball_in_cube interior_subset)) le_rfl)))
    have hg := fun g : D.G F ζ hζ hF U =>
      (chart_orthogonal_measurePreserving F ζ hζ hF U A D g).quasiMeasurePreserving.ae_eq_comp ht
    filter_upwards [Filter.eventually_all.mpr hg] with x hx
    by_cases hxb : x ∈ Metric.ball (0 : E D.n) D.radius
    · simp only [Chart.average, Set.indicator_of_mem hxb]
      congr 1
      exact Finset.sum_congr rfl (fun g _ => congrArg (fun z : ℂ => (((D.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) * z) (hx g))
    · simp only [Chart.average, Set.indicator_of_notMem hxb]
  · intro f
    refine (chartAverageBall_bound F ζ hζ hF U A D _).trans ?_
    change ‖((Lp.memLp f).mono_measure (Measure.restrict_mono
      (Set.Subset.trans subset_closure
        (Set.Subset.trans D.closed_ball_in_cube interior_subset)) le_rfl)).toLp f‖ ≤ ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _
      (Measure.restrict_mono (Set.Subset.trans subset_closure
        (Set.Subset.trans D.closed_ball_in_cube interior_subset)) le_rfl))

 theorem inversePhase_memLp (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (f : Lp ℂ 2 (volume.restrict (Metric.ball (0 : E (C.chart i).n)
      (C.chart i).radius))) :
    MemLp (fun x => (((P.phase i x)⁻¹ : ℂˣ) : ℂ) * f x) 2
      (volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)) := by
  have hm : AEStronglyMeasurable (fun x => (((P.phase i x)⁻¹ : ℂˣ) : ℂ))
      (volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)) := by
    simp only [Units.val_inv_eq_inv_val]
    exact (((comap_measurable _ : Measurable (Units.val : ℂˣ → ℂ)).comp
      (P.measurable_phase i)).inv).aestronglyMeasurable
  refine (Lp.memLp f).of_le (hm.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with x
  simp only [norm_mul, Units.val_inv_eq_inv_val, norm_inv, P.unitary_phase,
    inv_one, one_mul, le_refl]

 def inversePhaseLinear (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) :
    Lp ℂ 2 (volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)) →ₗ[ℂ]
      Lp ℂ 2 (volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)) where
  toFun f := (inversePhase_memLp F ζ hζ hF U A M C P i f).toLp _
  map_add' f g := by
    apply Lp.ext
    grw [MemLp.coeFn_toLp, Lp.coeFn_add, MemLp.coeFn_toLp, MemLp.coeFn_toLp]
    filter_upwards [Lp.coeFn_add f g] with x hx
    simp only [hx, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    grw [MemLp.coeFn_toLp, Lp.coeFn_smul, MemLp.coeFn_toLp]
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp only [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm, RingHom.id_apply]

 theorem inversePhaseLinear_norm (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (f : Lp ℂ 2 (volume.restrict (Metric.ball (0 : E (C.chart i).n)
      (C.chart i).radius))) :
    ‖inversePhaseLinear F ζ hζ hF U A M C P i f‖ = ‖f‖ := by
  change ‖(inversePhase_memLp F ζ hζ hF U A M C P i f).toLp _‖ = ‖f‖
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (inversePhase_memLp F ζ hζ hF U A M C P i f).coeFn_toLp]
  congr 1
  apply eLpNorm_congr_norm_ae
    (inversePhase_memLp F ζ hζ hF U A M C P i f).aestronglyMeasurable
    (Lp.aestronglyMeasurable f)
  filter_upwards with x
  simp only [norm_mul, Units.val_inv_eq_inv_val, norm_inv, P.unitary_phase,
    inv_one, one_mul]

 def inversePhaseMap (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) :
    Lp ℂ 2 (volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)) :=
  (inversePhaseLinear F ζ hζ hF U A M C P i).mkContinuous 1 (fun f => by
    rw [one_mul, inversePhaseLinear_norm])

theorem bounded_untwisted_averaging (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) :
    ∃ S : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a)) →L[ℂ]
        Lp ℂ 2 (volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)),
      (∀ f, S f =ᵐ[volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)]
        fun x => (((P.phase i x)⁻¹ : ℂˣ) : ℂ) *
          (C.chart i).average F ζ hζ hF U f x) ∧ (∀ f, ‖S f‖ ≤ ‖f‖) := by
  obtain ⟨Q, hQ, hQnorm⟩ := bounded_character_averaging F ζ hζ hF U A (C.chart i)
  refine ⟨(inversePhaseMap F ζ hζ hF U A M C P i).comp Q, ?_, ?_⟩
  · intro f
    refine (inversePhase_memLp F ζ hζ hF U A M C P i (Q f)).coeFn_toLp.trans ?_
    filter_upwards [hQ f] with x hx
    rw [hx]
  · intro f
    change ‖inversePhaseLinear F ζ hζ hF U A M C P i (Q f)‖ ≤ ‖f‖
    rw [inversePhaseLinear_norm]
    exact hQnorm f

theorem chart_average_equivariance (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A) (f : E D.n → ℂ)
    (h : D.G F ζ hζ hF U) (x : E D.n) :
    D.average F ζ hζ hF U f (D.orthogonal h x) =
      (D.rho F ζ hζ hF U h : ℂ) * D.average F ζ hζ hF U f x := by
  have hb : D.orthogonal h x ∈ Metric.ball (0 : E D.n) D.radius ↔
      x ∈ Metric.ball (0 : E D.n) D.radius := by
    simp only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  by_cases hx : x ∈ Metric.ball (0 : E D.n) D.radius
  · simp only [Chart.average, Set.indicator_of_mem hx, Set.indicator_of_mem (hb.mpr hx)]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.mulRight h)
    intro g
    have ho : D.orthogonal (g * h) x = D.orthogonal g (D.orthogonal h x) := by
      rw [map_mul]
      rfl
    change _ = (D.rho F ζ hζ hF U h : ℂ) *
      ((((D.rho F ζ hζ hF U (g * h))⁻¹ : ℂˣ) : ℂ) * f (D.orthogonal (g * h) x))
    rw [ho, map_mul, mul_inv_rev, Units.val_mul]
    have hc : (D.rho F ζ hζ hF U h : ℂ) *
        (((D.rho F ζ hζ hF U h)⁻¹ : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]
      rfl
    rw [← mul_assoc, ← mul_assoc, hc, one_mul]
  · simp only [Chart.average, Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (mt hb.mp hx), mul_zero]

theorem untwisted_average_invariant_ae (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (f : E (C.chart i).n → ℂ) (g : (C.chart i).G F ζ hζ hF U) :
    ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius),
      (((P.phase i ((C.chart i).orthogonal g x))⁻¹ : ℂˣ) : ℂ) *
        (C.chart i).average F ζ hζ hF U f ((C.chart i).orthogonal g x) =
      (((P.phase i x)⁻¹ : ℂˣ) : ℂ) * (C.chart i).average F ζ hζ hF U f x := by
  filter_upwards [P.phase_equivariance i g] with x hx
  rw [chart_average_equivariance]
  simp only [Units.val_inv_eq_inv_val]
  rw [hx, mul_inv_rev]
  have hc : ((C.chart i).rho F ζ hζ hF U g : ℂ)⁻¹ *
      ((C.chart i).rho F ζ hζ hF U g : ℂ) = 1 := by
    exact inv_mul_cancel₀ (Units.ne_zero _)
  rw [mul_assoc, ← mul_assoc ((↑((C.chart i).rho F ζ hζ hF U g) : ℂ)⁻¹), hc, one_mul]

theorem chartMeasure_le_volume (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A) :
    (Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞)⁻¹ •
      (volume.restrict (Metric.ball (0 : E D.n) D.radius)).withDensity
        (fun x => ENNReal.ofReal (D.weight x)) ≤
      ((Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞)⁻¹ * ENNReal.ofReal D.upper) •
        volume.restrict (Metric.ball (0 : E D.n) D.radius) := by
  have h : (volume.restrict (Metric.ball (0 : E D.n) D.radius)).withDensity
      (fun x => ENNReal.ofReal (D.weight x)) ≤
      ENNReal.ofReal D.upper • volume.restrict (Metric.ball (0 : E D.n) D.radius) := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (D.finite_bounds x (subset_closure hx)).2
  simpa only [smul_smul] using
    smul_le_smul_left ((Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞)⁻¹) h

theorem untwisted_average_memLp_weighted (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (f : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a))) :
    MemLp (fun x => (((P.phase i x)⁻¹ : ℂˣ) : ℂ) *
      (C.chart i).average F ζ hζ hF U f x) 2
      ((Fintype.card ((C.chart i).G F ζ hζ hF U) : ℝ≥0∞)⁻¹ •
        (volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)).withDensity
          (fun x => ENNReal.ofReal ((C.chart i).weight x))) := by
  obtain ⟨S, hS, _⟩ := bounded_untwisted_averaging F ζ hζ hF U A M C P i
  have hmem := (Lp.memLp (S f)).ae_eq (hS f)
  exact hmem.of_measure_le_smul
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp)) ENNReal.ofReal_ne_top)
    (chartMeasure_le_volume F ζ hζ hF U A (C.chart i))

theorem chart_quotient_secondCountable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    SecondCountableTopology (X F ζ hζ U) := by
  letI (i : Fin A.componentCount) : SecondCountableTopology
      (KPCuspSiegel.OrbitQuotient F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))) :=
    (show IsOpenQuotientMap (KPCuspSiegel.projection F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))) from
      ⟨Quotient.mk_surjective, continuous_quot_mk,
        KPCuspSiegel.isOpenMap_projection F _⟩).secondCountableTopology
  exact A.components.symm.isEmbedding.secondCountableTopology

private theorem chart_toBase_continuous_ball (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A) :
    Continuous (Set.restrict (Metric.ball (0 : E D.n) D.radius)
      (D.toBase F ζ hζ hF U)) := by
  have hc : Continuous (fun z : KPFiniteCuspAtlas.SymmetricSpace F =>
      A.components ⟨D.component, KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative D.component)) z⟩) :=
    A.components.continuous.comp (continuous_sigmaMk.comp continuous_quot_mk)
  have hh := continuousOn_iff_continuous_restrict.mp
    (hc.comp_continuousOn (D.smooth_coordinates.continuousOn.mono
      (Set.Subset.trans subset_closure D.closed_ball_in_extension)))
  convert hh using 1
  funext x
  simp only [Set.restrict, Set.domRestrict_apply, Function.comp_apply, Chart.toBase]
  exact (A.components_formula D.component _).symm

theorem chart_measurable_descent (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A) (b : E D.n → ℂ) (hb : Measurable b)
    (hi : ∀ (g : D.G F ζ hζ hF U) x,
      x ∈ Metric.ball (0 : E D.n) D.radius → b (D.orthogonal g x) = b x) :
    ∃ f : X F ζ hζ U → ℂ, Measurable f ∧
      (∀ x ∈ Metric.ball (0 : E D.n) D.radius,
        f (D.toBase F ζ hζ hF U x) = b x) ∧
      (∀ x, x ∉ D.O F ζ hζ hF U → f x = 0) := by
  letI := quotient_hausdorff F ζ hζ hF U A
  letI := chart_quotient_secondCountable F ζ hζ hF U A
  letI : BorelSpace (X F ζ hζ U) := ⟨rfl⟩
  let B := Metric.ball (0 : E D.n) D.radius
  letI : PolishSpace B := Metric.isOpen_ball.polishSpace
  let O := D.O F ζ hζ hF U
  have hO : IsOpen O := by
    have h := CutoffConstruction.chart_ball_toBase_isOpenMap F ζ hζ hF U A D
      Set.univ isOpen_univ
    convert h using 1
    ext x
    change (∃ y ∈ B, D.toBase F ζ hζ hF U y = x) ↔
      (∃ y : B, y ∈ Set.univ ∧ D.toBase F ζ hζ hF U y.val = x)
    simp only [Set.mem_univ, true_and]
    exact ⟨fun ⟨y, hy, he⟩ => ⟨⟨y, hy⟩, he⟩,
      fun ⟨y, he⟩ => ⟨y.val, y.property, he⟩⟩
  let lift : O → E D.n := fun x => x.property.choose
  have hl : ∀ x : O, lift x ∈ B ∧ D.toBase F ζ hζ hF U (lift x) = x :=
    fun x => x.property.choose_spec
  let f : X F ζ hζ U → ℂ := fun x => if hx : x ∈ O then b (lift ⟨x, hx⟩) else 0
  have hf : ∀ x ∈ B, f (D.toBase F ζ hζ hF U x) = b x := by
    intro x hx
    have hpx : D.toBase F ζ hζ hF U x ∈ O := ⟨x, hx, rfl⟩
    rw [show f (D.toBase F ζ hζ hF U x) = b (lift ⟨_, hpx⟩) by simp [f, hpx]]
    obtain ⟨g, hg⟩ := (CutoffConstruction.chart_base_fibers F ζ hζ hF U A D
      (D.closed_ball_in_extension (subset_closure (hl ⟨_, hpx⟩).1))
      (D.closed_ball_in_extension (subset_closure hx))).mp (hl ⟨_, hpx⟩).2
    exact (hi g _ (hl ⟨_, hpx⟩).1).symm.trans (congrArg b hg)
  have hmeas : Measurable (Set.restrict O f) := by
    let p : B → O := fun x => ⟨D.toBase F ζ hζ hF U x, x.val, x.property, rfl⟩
    have hp : Measurable p := by
      exact Measurable.subtype_mk
        (chart_toBase_continuous_ball F ζ hζ hF U A D).measurable
    have hs : Function.Surjective p := by
      intro x
      refine ⟨⟨lift x, (hl x).1⟩, ?_⟩
      exact Subtype.ext (hl x).2
    apply (hp.measurable_comp_iff_of_surjective hs).mp
    have he : (Set.restrict O f) ∘ p = b ∘ Subtype.val := by
      funext x
      exact hf x x.property
    rw [he]
    exact hb.comp measurable_subtype_coe
  refine ⟨f, ?_, hf, ?_⟩
  · have hh := Measurable.dite hmeas (measurable_const (a := (0 : ℂ))) hO.measurableSet
    convert hh using 1
    funext x
    by_cases hx : x ∈ O <;> simp [Set.restrict, f, hx]
  · intro x hx
    have hxO : x ∉ O := hx
    simp [f, hxO]

theorem untwisted_average_measurable_invariant (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (f : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a))) :
    ∃ b : E (C.chart i).n → ℂ, Measurable b ∧
      (∀ (g : (C.chart i).G F ζ hζ hF U) x, b ((C.chart i).orthogonal g x) = b x) ∧
      b =ᵐ[volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)]
        (fun x => (((P.phase i x)⁻¹ : ℂˣ) : ℂ) *
          (C.chart i).average F ζ hζ hF U f x) := by
  let D := C.chart i
  let μ := volume.restrict (Metric.ball (0 : E D.n) D.radius)
  let t : E D.n → ℂ := fun x => (((P.phase i x)⁻¹ : ℂˣ) : ℂ) * D.average F ζ hζ hF U f x
  obtain ⟨S, hS, _⟩ := bounded_untwisted_averaging F ζ hζ hF U A M C P i
  have hm : AEStronglyMeasurable t μ := ((Lp.memLp (S f)).ae_eq (hS f)).aestronglyMeasurable
  let m := hm.mk t
  let b : E D.n → ℂ := fun x => (Fintype.card (D.G F ζ hζ hF U) : ℂ)⁻¹ *
    ∑ g : D.G F ζ hζ hF U, m (D.orthogonal g x)
  have he : ∀ g : D.G F ζ hζ hF U, (fun x => m (D.orthogonal g x)) =ᵐ[μ] t := by
    intro g
    have hmk : (fun x => m (D.orthogonal g x)) =ᵐ[μ] (fun x => t (D.orthogonal g x)) :=
      (chart_orthogonal_measurePreserving F ζ hζ hF U A D g).quasiMeasurePreserving.ae_eq_comp
        (hm.ae_eq_mk.symm)
    exact hmk.trans (untwisted_average_invariant_ae F ζ hζ hF U A M C P i f g)
  refine ⟨b, ?_, ?_, ?_⟩
  · exact measurable_const.mul (Finset.measurable_sum _ (fun g _ =>
      hm.measurable_mk.comp (D.orthogonal g).continuous.measurable))
  · intro g x
    apply congrArg ((Fintype.card (D.G F ζ hζ hF U) : ℂ)⁻¹ * ·)
    apply Fintype.sum_bijective (fun h : D.G F ζ hζ hF U => h * g)
      (Group.mulRight_bijective g)
    intro h
    rw [map_mul]
    rfl
  · have hall : ∀ᵐ x ∂μ, ∀ g : D.G F ζ hζ hF U, m (D.orthogonal g x) = t x :=
      (ae_all_iff.mpr he)
    filter_upwards [hall] with x hx
    change (Fintype.card (D.G F ζ hζ hF U) : ℂ)⁻¹ * ∑ g, m (D.orthogonal g x) = t x
    rw [Finset.sum_congr rfl (fun g _ => hx g)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

theorem untwisted_average_measurable_descent (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (f : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a))) :
    ∃ r : X F ζ hζ U → ℂ, Measurable r ∧
      (fun x => r ((C.chart i).toBase F ζ hζ hF U x)) =ᵐ[
        volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)]
        (fun x => (((P.phase i x)⁻¹ : ℂˣ) : ℂ) *
          (C.chart i).average F ζ hζ hF U f x) ∧
      (∀ x, x ∉ (C.chart i).O F ζ hζ hF U → r x = 0) := by
  obtain ⟨b, hb, hi, he⟩ := untwisted_average_measurable_invariant F ζ hζ hF U A M C P i f
  obtain ⟨r, hr, hf, hz⟩ := chart_measurable_descent F ζ hζ hF U A (C.chart i) b hb
    (fun g x _ => hi g x)
  refine ⟨r, hr, ?_, hz⟩
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, he] with x hx hxe
  exact (hf x hx).trans hxe

private theorem chart_image_measurable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (D : Chart F ζ hζ hF U A) : MeasurableSet (D.O F ζ hζ hF U) := by
  letI : BorelSpace (X F ζ hζ U) := ⟨rfl⟩
  have h := CutoffConstruction.chart_ball_toBase_isOpenMap F ζ hζ hF U A D Set.univ isOpen_univ
  have he : Set.restrict (Metric.ball (0 : E D.n) D.radius) (D.toBase F ζ hζ hF U) '' Set.univ =
      D.O F ζ hζ hF U := by
    ext x
    simp only [Chart.O, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  exact (he ▸ h).measurableSet

theorem untwisted_average_global_memLp (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (f : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a)))
    (r : X F ζ hζ U → ℂ) (hr : Measurable r)
    (he : (fun x => r ((C.chart i).toBase F ζ hζ hF U x)) =ᵐ[
        volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)]
        (fun x => (((P.phase i x)⁻¹ : ℂˣ) : ℂ) * (C.chart i).average F ζ hζ hF U f x))
    (hz : ∀ x, x ∉ (C.chart i).O F ζ hζ hF U → r x = 0) :
    MemLp r 2 (quotientMeasure F ζ hζ hF U A) := by
  let D := C.chart i
  let ν := (Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞)⁻¹ •
    (volume.restrict (Metric.ball (0 : E D.n) D.radius)).withDensity
      (fun x => ENNReal.ofReal (D.weight x))
  have hac : ν ≪ volume.restrict (Metric.ball (0 : E D.n) D.radius) :=
    (withDensity_absolutelyContinuous _ _).smul_left _
  have hb : AEMeasurable (D.toBase F ζ hζ hF U) ν :=
    (chart_toBase_aemeasurable F ζ hζ hF U A D).mono_ac hac
  have hmem : MemLp (r ∘ D.toBase F ζ hζ hF U) 2 ν :=
    (untwisted_average_memLp_weighted F ζ hζ hF U A M C P i f).ae_eq (he.symm.filter_mono hac.ae_le)
  have hp : MemLp r 2 ((quotientMeasure F ζ hζ hF U A).restrict (D.O F ζ hζ hF U)) := by
    rw [← C.chart_measure i]
    exact (memLp_map_measure_iff hr.aestronglyMeasurable hb).mpr hmem
  have hs : (D.O F ζ hζ hF U).indicator r = r :=
    Set.indicator_eq_self.mpr (by intro x hx; by_contra hn; exact hx (hz x hn))
  rw [← hs]
  exact (memLp_indicator_iff_restrict (chart_image_measurable F ζ hζ hF U A D).nullMeasurableSet).mpr hp

 theorem chart_descent_ae_unique (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    {K : Set (X F ζ hζ U)} (C : FiniteCutoffs F ζ hζ hF U A K) (i : Fin C.count)
    {r s : X F ζ hζ U → ℂ} (hr : Measurable r) (hs : Measurable s)
    (he : (r ∘ (C.chart i).toBase F ζ hζ hF U) =ᵐ[
      volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)]
      (s ∘ (C.chart i).toBase F ζ hζ hF U))
    (hzr : ∀ x, x ∉ (C.chart i).O F ζ hζ hF U → r x = 0)
    (hzs : ∀ x, x ∉ (C.chart i).O F ζ hζ hF U → s x = 0) :
    r =ᵐ[quotientMeasure F ζ hζ hF U A] s := by
  let D := C.chart i
  let ν := (Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞)⁻¹ •
    (volume.restrict (Metric.ball (0 : E D.n) D.radius)).withDensity
      (fun x => ENNReal.ofReal (D.weight x))
  have hac : ν ≪ volume.restrict (Metric.ball (0 : E D.n) D.radius) :=
    (withDensity_absolutelyContinuous _ _).smul_left _
  have hb : AEMeasurable (D.toBase F ζ hζ hF U) ν :=
    (chart_toBase_aemeasurable F ζ hζ hF U A D).mono_ac hac
  have hp : r =ᵐ[(quotientMeasure F ζ hζ hF U A).restrict (D.O F ζ hζ hF U)] s := by
    rw [← C.chart_measure i]
    exact (ae_map_iff hb (measurableSet_eq_fun hr hs)).mpr (he.filter_mono hac.ae_le)
  have hh := (ae_restrict_iff' (chart_image_measurable F ζ hζ hF U A D)).mp hp
  filter_upwards [hh] with x hx
  by_cases hxO : x ∈ D.O F ζ hζ hF U
  · exact hx hxO
  · rw [hzr x hxO, hzs x hxO]

 def scalarDescent (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (f : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a))) :
    X F ζ hζ U → ℂ :=
  (untwisted_average_measurable_descent F ζ hζ hF U A M C P i f).choose

 theorem scalarDescent_spec (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (f : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a))) :
    Measurable (scalarDescent F ζ hζ hF U A M C P i f) ∧
    (fun x => scalarDescent F ζ hζ hF U A M C P i f ((C.chart i).toBase F ζ hζ hF U x)) =ᵐ[
      volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)]
      (fun x => (((P.phase i x)⁻¹ : ℂˣ) : ℂ) * (C.chart i).average F ζ hζ hF U f x) ∧
    (∀ x, x ∉ (C.chart i).O F ζ hζ hF U → scalarDescent F ζ hζ hF U A M C P i f x = 0) :=
  (untwisted_average_measurable_descent F ζ hζ hF U A M C P i f).choose_spec

 theorem scalarDescent_memLp (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (f : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a))) :
    MemLp (scalarDescent F ζ hζ hF U A M C P i f) 2 (quotientMeasure F ζ hζ hF U A) := by
  have h := scalarDescent_spec F ζ hζ hF U A M C P i f
  exact untwisted_average_global_memLp F ζ hζ hF U A M C P i f _ h.1 h.2.1 h.2.2

 theorem scalarDescent_comp_S (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count)
    (S : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)))
    (hS : ∀ f, S f =ᵐ[volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)]
      (fun x => (((P.phase i x)⁻¹ : ℂˣ) : ℂ) * (C.chart i).average F ζ hζ hF U f x))
    (f : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a))) :
    (scalarDescent F ζ hζ hF U A M C P i f ∘ (C.chart i).toBase F ζ hζ hF U) =ᵐ[
      volume.restrict (Metric.ball (0 : E (C.chart i).n) (C.chart i).radius)] S f :=
  (scalarDescent_spec F ζ hζ hF U A M C P i f).2.1.trans (hS f).symm

 def scalarDescentLinear (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a)) →ₗ[ℂ]
      Lp ℂ 2 (quotientMeasure F ζ hζ hF U A) where
  toFun f := (scalarDescent_memLp F ζ hζ hF U A M C P i f).toLp _
  map_add' f g := by
    apply Lp.ext
    grw [MemLp.coeFn_toLp, Lp.coeFn_add, MemLp.coeFn_toLp, MemLp.coeFn_toLp]
    obtain ⟨S, hS, _⟩ := bounded_untwisted_averaging F ζ hζ hF U A M C P i
    have hc := scalarDescent_comp_S F ζ hζ hF U A M C P i S hS
    have hr := scalarDescent_spec F ζ hζ hF U A M C P i
    apply chart_descent_ae_unique F ζ hζ hF U A C i (hr (f + g)).1 ((hr f).1.add (hr g).1)
    · filter_upwards [hc (f + g), hc f, hc g, Lp.coeFn_add (S f) (S g)] with x hfg hf hg hh
      simp only [Function.comp_apply, Pi.add_apply] at *
      rw [hfg, hf, hg, map_add, hh]
    · exact (hr (f + g)).2.2
    · intro x hx
      simp [(hr f).2.2 x hx, (hr g).2.2 x hx]
  map_smul' c f := by
    apply Lp.ext
    grw [MemLp.coeFn_toLp, Lp.coeFn_smul, MemLp.coeFn_toLp]
    obtain ⟨S, hS, _⟩ := bounded_untwisted_averaging F ζ hζ hF U A M C P i
    have hc := scalarDescent_comp_S F ζ hζ hF U A M C P i S hS
    have hr := scalarDescent_spec F ζ hζ hF U A M C P i
    apply chart_descent_ae_unique F ζ hζ hF U A C i (hr (c • f)).1 ((hr f).1.const_smul c)
    · filter_upwards [hc (c • f), hc f, Lp.coeFn_smul c (S f)] with x hcf hf hh
      simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply] at *
      rw [hcf, hf, map_smul, hh]
    · exact (hr (c • f)).2.2
    · intro x hx
      simp [(hr f).2.2 x hx]

 theorem scalarDescentLinear_bound (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (f : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a))) :
    ‖scalarDescentLinear F ζ hζ hF U A M C P i f‖ ≤
      (((Fintype.card ((C.chart i).G F ζ hζ hF U) : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (C.chart i).upper) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * ‖f‖ := by
  let D := C.chart i
  let r := scalarDescent F ζ hζ hF U A M C P i f
  let ν := (Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞)⁻¹ •
    (volume.restrict (Metric.ball (0 : E D.n) D.radius)).withDensity
      (fun x => ENNReal.ofReal (D.weight x))
  let c := (Fintype.card (D.G F ζ hζ hF U) : ℝ≥0∞)⁻¹ * ENNReal.ofReal D.upper
  have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp)) ENNReal.ofReal_ne_top
  have hac : ν ≪ volume.restrict (Metric.ball (0 : E D.n) D.radius) :=
    (withDensity_absolutelyContinuous _ _).smul_left _
  have hb : AEMeasurable (D.toBase F ζ hζ hF U) ν :=
    (chart_toBase_aemeasurable F ζ hζ hF U A D).mono_ac hac
  obtain ⟨S, hS, hSnorm⟩ := bounded_untwisted_averaging F ζ hζ hF U A M C P i
  have he : eLpNorm r 2 (quotientMeasure F ζ hζ hF U A) = eLpNorm (S f) 2 ν := by
    have hr := scalarDescent_spec F ζ hζ hF U A M C P i f
    have hind : (D.O F ζ hζ hF U).indicator r = r := Set.indicator_eq_self.mpr
      (by intro x hx; by_contra hn; exact hx (hr.2.2 x hn))
    calc
      eLpNorm r 2 (quotientMeasure F ζ hζ hF U A) =
          eLpNorm r 2 ((quotientMeasure F ζ hζ hF U A).restrict (D.O F ζ hζ hF U)) := by
        conv_lhs => rw [← hind]
        rw [eLpNorm_indicator_eq_eLpNorm_restrict (chart_image_measurable F ζ hζ hF U A D).nullMeasurableSet]
      _ = eLpNorm (r ∘ D.toBase F ζ hζ hF U) 2 ν := by
        rw [← C.chart_measure i]
        exact eLpNorm_map_measure hr.1.aestronglyMeasurable hb
      _ = eLpNorm (S f) 2 ν := eLpNorm_congr_ae
        ((scalarDescent_comp_S F ζ hζ hF U A M C P i S hS f).filter_mono hac.ae_le)
  have hle : eLpNorm r 2 (quotientMeasure F ζ hζ hF U A) ≤
      c ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (S f) 2
        (volume.restrict (Metric.ball (0 : E D.n) D.radius)) := by
    rw [he]
    exact (eLpNorm_mono_measure _ (chartMeasure_le_volume F ζ hζ hF U A D)).trans
      (eLpNorm_smul_measure_le c _ _ _)
  have hfin : c ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (S f) 2
      (volume.restrict (Metric.ball (0 : E D.n) D.radius)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hc) (Lp.eLpNorm_ne_top _)
  change ‖(scalarDescent_memLp F ζ hζ hF U A M C P i f).toLp _‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  exact (ENNReal.toReal_mono hfin hle).trans (by
    rw [ENNReal.toReal_mul]
    exact mul_le_mul_of_nonneg_left (hSnorm f) ENNReal.toReal_nonneg)

 def scalarDescentMap (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a)) →L[ℂ]
      Lp ℂ 2 (quotientMeasure F ζ hζ hF U A) :=
  (scalarDescentLinear F ζ hζ hF U A M C P i).mkContinuous _
    (scalarDescentLinear_bound F ζ hζ hF U A M C P i)

 def restrictGlobalMap (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (K : Set (X F ζ hζ U)) : H F ζ hζ hF U A →L[ℂ] HK F ζ hζ hF U A K := by
  let L : H F ζ hζ hF U A →ₗ[ℂ] HK F ζ hζ hF U A K := {
    toFun v := ((Lp.memLp v).restrict K).toLp v
    map_add' v w := by
      apply Lp.ext
      grw [MemLp.coeFn_toLp, Lp.coeFn_add, MemLp.coeFn_toLp, MemLp.coeFn_toLp]
      exact ae_mono Measure.restrict_le_self (Lp.coeFn_add v w)
    map_smul' c v := by
      apply Lp.ext
      grw [MemLp.coeFn_toLp, Lp.coeFn_smul, MemLp.coeFn_toLp]
      exact ae_mono Measure.restrict_le_self (Lp.coeFn_smul c v) }
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ)
    (E := H F ζ hζ hF U A) (F := HK F ζ hζ hF U A K) L 1 ?_
  intro v
  change ‖((Lp.memLp v).restrict K).toLp v‖ ≤ 1 * ‖v‖
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ Measure.restrict_le_self)

 def descentMap (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a)) →L[ℂ]
      HK F ζ hζ hF U A K :=
  (restrictGlobalMap F ζ hζ hF U A K).comp
    (((V F ζ hζ U).orthogonalProjectionOnto.compLpL 2 (quotientMeasure F ζ hζ hF U A)).comp
      (scalarDescentMap F ζ hζ hF U A M C P i))

private theorem descentMap_formula_global (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (P : FrameComparison F ζ hζ hF U A M C)
    (i : Fin C.count) (f : Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a))) :
    descentMap F ζ hζ hF U A M C P i f =ᵐ[(quotientMeasure F ζ hζ hF U A).restrict K]
      (fun x => (V F ζ hζ U).orthogonalProjectionOnto
        (scalarDescent F ζ hζ hF U A M C P i f x)) := by
  have hp := (V F ζ hζ U).orthogonalProjectionOnto.coeFn_compLpL
    (scalarDescentMap F ζ hζ hF U A M C P i f)
  have hs : scalarDescentMap F ζ hζ hF U A M C P i f =ᵐ[quotientMeasure F ζ hζ hF U A]
      scalarDescent F ζ hζ hF U A M C P i f :=
    MemLp.coeFn_toLp (scalarDescent_memLp F ζ hζ hF U A M C P i f)
  have hres : descentMap F ζ hζ hF U A M C P i f =ᵐ[
      (quotientMeasure F ζ hζ hF U A).restrict K]
      ((V F ζ hζ U).orthogonalProjectionOnto.compLpL 2 (quotientMeasure F ζ hζ hF U A)
        (scalarDescentMap F ζ hζ hF U A M C P i f)) := by
    exact MemLp.coeFn_toLp ((Lp.memLp
      ((V F ζ hζ U).orthogonalProjectionOnto.compLpL 2 (quotientMeasure F ζ hζ hF U A)
        (scalarDescentMap F ζ hζ hF U A M C P i f))).restrict K)
  filter_upwards [hres, ae_mono Measure.restrict_le_self hp, ae_mono Measure.restrict_le_self hs]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

private theorem bounded_local_operators_rank_one
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (hK : MeasurableSet K) (C : FiniteCutoffs F ζ hζ hF U A K)
    (P : FrameComparison F ζ hζ hF U A M C) (hV : V F ζ hζ U = ⊤) :
    Nonempty (LocalOperators F ζ hζ hF U A M C P) := by
  obtain ⟨T, hT, hTsmooth⟩ := bounded_cutoff_lifting F ζ hζ hF U A M C P

  have hR : ∃ R : ∀ i,
      Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a)) →L[ℂ]
        HK F ζ hζ hF U A K,
      (∀ i f, ∀ᵐ x ∂volume.restrict (Metric.ball 0 (C.chart i).radius),
        (C.chart i).toBase F ζ hζ hF U x ∈ K →
        R i f ((C.chart i).toBase F ζ hζ hF U x) =
          (V F ζ hζ U).orthogonalProjectionOnto
            (((P.phase i x)⁻¹ : ℂˣ) * (C.chart i).average F ζ hζ hF U f x)) ∧
      (∀ i f, ∀ᵐ x ∂(quotientMeasure F ζ hζ hF U A).restrict K,
        x ∉ (C.chart i).O F ζ hζ hF U → R i f x = 0) := by
    refine ⟨descentMap F ζ hζ hF U A M C P, ?_, ?_⟩
    · intro i f
      have hg := (ae_restrict_iff' hK).mp
        (descentMap_formula_global F ζ hζ hF U A M C P i f)
      have hp := chartMeasure_pullback_ae F ζ hζ hF U A C i hg
      have hs := (scalarDescent_spec F ζ hζ hF U A M C P i f).2.1
      filter_upwards [hp, hs] with x hx hsx
      intro hxK
      rw [hx hxK, hsx]
    · intro i f
      filter_upwards [descentMap_formula_global F ζ hζ hF U A M C P i f] with x hx
      intro hxO
      rw [hx, (scalarDescent_spec F ζ hζ hF U A M C P i f).2.2 x hxO, map_zero]
  obtain ⟨R, hRformula, hRzero⟩ := hR
  exact ⟨⟨T, hT, R, hRformula, hRzero, hTsmooth⟩⟩

theorem bounded_local_operators (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (hK : MeasurableSet K) (C : FiniteCutoffs F ζ hζ hF U A K)
    (P : FrameComparison F ζ hζ hF U A M C) :
    Nonempty (LocalOperators F ζ hζ hF U A M C P) := by
  rcases IsSimpleOrder.eq_bot_or_eq_top (V F ζ hζ U) with hV | hV
  · exact bounded_local_operators_rank_zero F ζ hζ hF U A M hK C P hV
  · exact bounded_local_operators_rank_one F ζ hζ hF U A M hK C P hV

end DedekindZetaZeroFree.CoreChartLocalizers

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.LineBundles.UnitaryFrameComparison
section






noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

private theorem chart_component_eq (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (i : Fin C.count) :
    ∀ x : E (C.chart i).n,
      M.component ((C.chart i).toBase F ζ hζ hF U x) = (C.chart i).component := by
  intro x
  have h1 : A.components ⟨M.component ((C.chart i).toBase F ζ hζ hF U x),
      KPCuspSiegel.projection F _ (M.lift ((C.chart i).toBase F ζ hζ hF U x))⟩ =
      (C.chart i).toBase F ζ hζ hF U x := by
    rw [A.components_formula]
    exact M.lift_formula _
  have h2 : A.components ⟨(C.chart i).component,
      KPCuspSiegel.projection F _ ((C.chart i).coordinates x)⟩ =
      (C.chart i).toBase F ζ hζ hF U x := by
    rw [A.components_formula]
    rfl
  have := A.components.injective (h1.trans h2.symm)
  exact congrArg Sigma.fst this

private theorem phase_value (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (i : Fin C.count) (x : E (C.chart i).n)
    (s : KPFiniteCuspAtlas.genuineScalars F ζ hζ U)
    (γ : KPCuspArithmetic.PGL2 F) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (h1 : M.lift ((C.chart i).toBase F ζ hζ hF U x) = γ • (C.chart i).coordinates x)
    (h2 : A.representative (C.chart i).component =
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
        KPCuspGenuineMonodromy.central F ζ hζ ε *
          A.representative (C.chart i).component * (u : KPFiniteCuspAtlas.FiniteCover F ζ hζ)) :
    s.val ((C.chart i).coordinates x, A.representative (C.chart i).component) =
      ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂˣ) : ℂ)⁻¹ *
        (M.representative s ((C.chart i).toBase F ζ hζ hF U x) : ℂ) := by
  have hc := chart_component_eq F ζ hζ hF U A M C i x
  have hsec : (M.representative s ((C.chart i).toBase F ζ hζ hF U x) : ℂ) =
      s.val (M.lift ((C.chart i).toBase F ζ hζ hF U x),
        A.representative (C.chart i).component) := by
    have := M.section_formula s ((C.chart i).toBase F ζ hζ hF U x)
    rw [hc] at this
    exact this
  have hs1 := s.property.1
  have hs2 := s.property.2.1
  have hs3 := s.property.2.2
  have key : s.val (γ • (C.chart i).coordinates x,
        A.representative (C.chart i).component) =
      ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂˣ) : ℂ) *
        s.val ((C.chart i).coordinates x, A.representative (C.chart i).component) := by
    have e1 : s.val (γ • (C.chart i).coordinates x,
        A.representative (C.chart i).component) =
        s.val (γ • (C.chart i).coordinates x,
          KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
            (KPCuspGenuineMonodromy.central F ζ hζ ε *
              (A.representative (C.chart i).component *
                (u : KPFiniteCuspAtlas.FiniteCover F ζ hζ)))) := by
      conv_lhs => rw [h2]
      simp only [mul_assoc]
    rw [e1, hs1]
    rw [hs2, hs3]
  rw [hsec, h1, key, ← mul_assoc,
    inv_mul_cancel₀ (Units.ne_zero ((KPCuspGenuineMonodromy.chi F ζ hζ) ε)), one_mul]

private theorem transition_exists (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (i : Fin C.count) (x : E (C.chart i).n) :
    ∃ γ : KPCuspGenuineMonodromy.Component F ζ hζ U
      (A.representative (C.chart i).component),
      (γ : KPCuspArithmetic.PGL2 F) • (C.chart i).coordinates x =
        M.lift ((C.chart i).toBase F ζ hζ hF U x) := by
  have hc := chart_component_eq F ζ hζ hF U A M C i x
  have h := M.lift_formula ((C.chart i).toBase F ζ hζ hF U x)
  rw [hc] at h
  have he : A.components ⟨(C.chart i).component,
      KPCuspSiegel.projection F _ (M.lift ((C.chart i).toBase F ζ hζ hF U x))⟩ =
      A.components ⟨(C.chart i).component,
      KPCuspSiegel.projection F _ ((C.chart i).coordinates x)⟩ := by
    simpa only [A.components_formula, Chart.toBase] using h
  have hp := (Sigma.mk.inj (A.components.injective he)).2
  have hq : KPCuspSiegel.projection F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative (C.chart i).component))
      (M.lift ((C.chart i).toBase F ζ hζ hF U x)) =
      KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative (C.chart i).component))
        ((C.chart i).coordinates x) := by
    simpa using hp
  exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hq))

private theorem transition_finite (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (j : Fin A.componentCount)
    (γ : KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j)) :
    ∃ u : U.toOpenSubgroup, A.representative j =
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
        KPCuspGenuineMonodromy.central F ζ hζ ((A.line j).rho γ) *
          A.representative j * (u : KPFiniteCuspAtlas.FiniteCover F ζ hζ) := by
  obtain ⟨u, hu⟩ := (A.line j).finite_comparison γ⁻¹
  simp only [Subgroup.coe_inv, map_inv, inv_inv] at hu
  refine ⟨u, ?_⟩
  have hh := congrArg (fun t => KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * t) hu
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hh

private theorem arithmetic_smul_continuous (γ : KPCuspArithmetic.PGL2 F) :
    Continuous (fun z : KPCuspGenuineMonodromy.SymmetricSpace F => γ • z) := by
  obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  change Continuous (fun z => KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk g) z)
  simp only [KPCuspSiegel.action_mk]
  exact (KPArch.productAction_contDiff _ _).continuous

private theorem measurable_transition (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) (i : Fin C.count) :
    ∃ γ : E (C.chart i).n → KPCuspGenuineMonodromy.Component F ζ hζ U
        (A.representative (C.chart i).component),
      (∀ f : KPCuspGenuineMonodromy.Component F ζ hζ U
        (A.representative (C.chart i).component) → ℂˣ, Measurable (f ∘ γ)) ∧
      ∀ x ∈ (C.chart i).extendedDomain,
        (γ x : KPCuspArithmetic.PGL2 F) • (C.chart i).coordinates x =
          M.lift ((C.chart i).toBase F ζ hζ hF U x) := by
  letI : BorelSpace (X F ζ hζ U) := ⟨rfl⟩
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := by unfold Matrix; infer_instance
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Function.Injective.countable Units.val_injective
  letI : Countable (KPCuspArithmetic.PGL2 F) := Matrix.ProjGenLinGroup.mk_surjective.countable
  let S := KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative (C.chart i).component)
  obtain ⟨e, he⟩ := exists_surjective_nat S
  let D := (C.chart i).extendedDomain
  have hd : MeasurableSet D := (C.chart i).open_extendedDomain.measurableSet
  have hz : Continuous (fun x : D => (C.chart i).coordinates x) :=
    (C.chart i).smooth_coordinates.continuousOn.restrict
  have hb : Measurable (fun x : D => (C.chart i).toBase F ζ hζ hF U x) := by
    have hh := A.components.continuous.comp (continuous_sigmaMk (i := (C.chart i).component))
    have hm : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
        (A.representative (C.chart i).component)) := by
      simpa only [Function.comp_def, A.components_formula] using hh
    exact (hm.comp (continuous_quot_mk.comp hz)).measurable
  let p (x : D) (n : ℕ) := (e n : KPCuspArithmetic.PGL2 F) • (C.chart i).coordinates x =
    M.lift ((C.chart i).toBase F ζ hζ hF U x)
  have hp : ∀ x, ∃ n, p x n := by
    intro x
    obtain ⟨g, hg⟩ := transition_exists F ζ hζ hF U A M C i x
    obtain ⟨n, rfl⟩ := he g
    exact ⟨n, hg⟩
  have hm : ∀ n, MeasurableSet {x : D | p x n} := fun n =>
    measurableSet_eq_fun ((arithmetic_smul_continuous F (e n)).comp hz).measurable
      (M.measurable_lift.comp hb)
  let g : D → S := fun x => e (Nat.find (hp x))
  let γ : E (C.chart i).n → S := fun x => if hx : x ∈ D then g ⟨x, hx⟩ else 1
  refine ⟨γ, ?_, ?_⟩
  · intro f
    apply measurable_of_restrict_of_restrict_compl hd
    · have hg : Measurable (fun x : D => f (g x)) :=
        (measurable_of_countable (fun n => f (e n))).comp (measurable_find hp hm)
      have hh : D.domRestrict (f ∘ γ) = (fun x : D => f (g x)) := by
        funext x
        simp only [Set.domRestrict, Function.comp_def, γ, dif_pos x.property]
      rw [hh]; exact hg
    · have hh : (Dᶜ.domRestrict (f ∘ γ)) = fun _ => f 1 := by
        funext x
        simp only [Set.domRestrict, Function.comp_def, γ, dif_neg x.property]
      rw [hh]; exact measurable_const
  · intro x hx
    change (γ x : KPCuspArithmetic.PGL2 F) • (C.chart i).coordinates x = _
    dsimp only [γ]
    rw [dif_pos hx]
    exact Nat.find_spec (hp ⟨x, hx⟩)

theorem frame_comparison (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) :
    Nonempty (FrameComparison F ζ hζ hF U A M C) := by
  choose γ hmeas hγ using measurable_transition F ζ hζ hF U A M C
  let phase : ∀ i, E (C.chart i).n → ℂˣ := fun i x =>
    ((KPCuspGenuineMonodromy.chi F ζ hζ) ((A.line (C.chart i).component).rho (γ i x)))⁻¹
  have hframe : ∀ i x, x ∈ (C.chart i).extendedDomain → ∀ a : V F ζ hζ U,
      (C.chart i).toLine F ζ hζ hF U x ((phase i x : ℂ) • a) =
        M.frame ((C.chart i).toBase F ζ hζ hF U x) a := by
    intro i x hx a
    rw [M.frame_formula, chart_component_eq F ζ hζ hF U A M C i x]
    unfold Chart.toLine
    apply congrArg (Sigma.mk (C.chart i).component)
    apply Quotient.sound
    refine ⟨γ i x, (hγ i x hx).symm, ?_⟩
    change (a : ℂ) = _ * ((phase i x : ℂ) * (a : ℂ))
    simp [phase, ← mul_assoc]
  refine ⟨{
    phase := phase
    measurable_phase := fun i => hmeas i (fun g =>
      ((KPCuspGenuineMonodromy.chi F ζ hζ) ((A.line (C.chart i).component).rho g))⁻¹)
    unitary_phase := fun i x => by
      simp only [phase, Units.val_inv_eq_inv_val, norm_inv,
        (A.line (C.chart i).component).unitary, inv_one]
    frame_comparison := ?_
    phase_equivariance := ?_
    phase_frame := ?_ }⟩
  · intro i s
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hd := (C.chart i).closed_ball_in_extension (subset_closure hx)
    obtain ⟨u, hu⟩ := transition_finite F ζ hζ hF U A (C.chart i).component (γ i x)
    simpa only [phase, Units.val_inv_eq_inv_val] using
      phase_value F ζ hζ hF U A M C i x s (γ i x)
        ((A.line (C.chart i).component).rho (γ i x)) u (hγ i x hd).symm hu
  · intro i g
    have hf := chartMeasure_pullback_ae F ζ hζ hF U A C i M.free_ae
    filter_upwards [hf, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hfree hx
    have hxd := (C.chart i).closed_ball_in_extension (subset_closure hx)
    have hyd : (C.chart i).orthogonal g x ∈ (C.chart i).extendedDomain := by
      rw [← (C.chart i).invariant_extension g]
      exact ⟨x, hxd, rfl⟩
    have hb : (C.chart i).toBase F ζ hζ hF U ((C.chart i).orthogonal g x) =
        (C.chart i).toBase F ζ hζ hF U x := by
      unfold Chart.toBase
      apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U _)
      rw [(C.chart i).equivariance g x hxd]
      apply Quotient.sound
      apply MulAction.orbitRel_apply.mpr
      exact MulAction.mem_orbit_iff.mpr ⟨g.val, rfl⟩
    rw [chart_component_eq F ζ hζ hF U A M C i x] at hfree
    let δ := γ i ((C.chart i).orthogonal g x) * g.val * (γ i x)⁻¹
    have hfix : (δ : KPCuspArithmetic.PGL2 F) •
        M.lift ((C.chart i).toBase F ζ hζ hF U x) =
          M.lift ((C.chart i).toBase F ζ hζ hF U x) := by
      rw [← hγ i x hxd]
      simp only [δ, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
      rw [← (C.chart i).equivariance g x hxd, hγ i _ hyd, hb]
      exact (hγ i x hxd).symm
    have hd := hfree δ hfix
    have he : γ i ((C.chart i).orthogonal g x) * g.val = γ i x := by
      have hh := congrArg (fun t => t * γ i x) hd
      simpa [δ, mul_assoc] using hh
    have hm : (KPCuspGenuineMonodromy.chi F ζ hζ)
        ((A.line (C.chart i).component).rho (γ i ((C.chart i).orthogonal g x))) *
        ((C.chart i).rho F ζ hζ hF U g) =
      (KPCuspGenuineMonodromy.chi F ζ hζ)
        ((A.line (C.chart i).component).rho (γ i x)) := by
      simpa only [Chart.rho, MonoidHom.comp_apply, Subgroup.subtype_apply, ← map_mul] using
        congrArg (fun t => (KPCuspGenuineMonodromy.chi F ζ hζ)
          ((A.line (C.chart i).component).rho t)) he
    have hh := congrArg (fun t : ℂˣ => ((C.chart i).rho F ζ hζ hF U g) * t⁻¹) hm
    have hh' : phase i ((C.chart i).orthogonal g x) =
        (C.chart i).rho F ζ hζ hF U g * phase i x := by
      simpa [phase, mul_inv_rev, mul_assoc] using hh
    exact congrArg (fun t : ℂˣ => (t : ℂ)) hh'
  · intro i
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hframe i x ((C.chart i).closed_ball_in_extension (subset_closure hx))

end DedekindZetaZeroFree.CoreChartLocalizers

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.SectionSpaces.PartitionReconstruction
section






section
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers.Reconstruction

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

theorem average_local_lift (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K)
    (P : FrameComparison F ζ hζ hF U A M C)
    (B : LocalOperators F ζ hζ hF U A M C P)
    (v : H F ζ hζ hF U A) (i : Fin C.count) :
    (C.chart i).average F ζ hζ hF U (B.T i v) =ᵐ[
      volume.restrict (Metric.ball 0 (C.chart i).radius)]
      fun x => (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) *
        (P.phase i x : ℂ) * (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ) := by

  have hball_mem : ∀ (g : (C.chart i).G F ζ hζ hF U) (x : E (C.chart i).n),
      (C.chart i).orthogonal g x ∈ Metric.ball 0 (C.chart i).radius ↔
        x ∈ Metric.ball 0 (C.chart i).radius := by
    intro g x
    simp only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]

  have hbase : ∀ (g : (C.chart i).G F ζ hζ hF U) (x : E (C.chart i).n),
      x ∈ (C.chart i).extendedDomain →
      (C.chart i).toBase F ζ hζ hF U ((C.chart i).orthogonal g x) =
        (C.chart i).toBase F ζ hζ hF U x := by
    intro g x hx
    unfold Chart.toBase
    rw [(C.chart i).equivariance g x hx]
    apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative (C.chart i).component))
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    exact MulAction.mem_orbit_iff.mpr ⟨g.val, rfl⟩

  have hmp : ∀ g : (C.chart i).G F ζ hζ hF U,
      MeasurePreserving ((C.chart i).orthogonal g)
        (volume.restrict (Metric.ball 0 (C.chart i).radius))
        (volume.restrict (Metric.ball 0 (C.chart i).radius)) := by
    intro g
    have he : ((C.chart i).orthogonal g) ⁻¹' Metric.ball 0 (C.chart i).radius =
        Metric.ball 0 (C.chart i).radius := by
      ext x
      exact hball_mem g x
    have hm : MeasurePreserving ((C.chart i).orthogonal g)
        (volume : Measure (E (C.chart i).n)) volume :=
      LinearIsometryEquiv.measurePreserving ((C.chart i).orthogonal g)
    have hr := hm.restrict_preimage (s := Metric.ball 0 (C.chart i).radius)
      Metric.isOpen_ball.measurableSet
    rw [he] at hr
    exact hr

  have havg_congr : ∀ {f k : E (C.chart i).n → ℂ},
      f =ᵐ[volume.restrict (Metric.ball 0 (C.chart i).radius)] k →
      (C.chart i).average F ζ hζ hF U f =ᵐ[volume.restrict (Metric.ball 0 (C.chart i).radius)]
        (C.chart i).average F ζ hζ hF U k := by
    intro f k hfk
    have hg : ∀ g : (C.chart i).G F ζ hζ hF U,
        (fun x => f ((C.chart i).orthogonal g x)) =ᵐ[
          volume.restrict (Metric.ball 0 (C.chart i).radius)]
          fun x => k ((C.chart i).orthogonal g x) := fun g =>
      (hmp g).quasiMeasurePreserving.ae_eq_comp hfk
    filter_upwards [Filter.eventually_all.mpr hg] with x hx
    by_cases hball : x ∈ Metric.ball (0 : E (C.chart i).n) (C.chart i).radius
    · simp only [Chart.average, Set.indicator_of_mem hball]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      rw [hx g]
    · simp only [Chart.average, Set.indicator_of_notMem hball]

  have hsub : Metric.ball (0 : E (C.chart i).n) (C.chart i).radius ⊆
      cube (C.chart i).n (C.chart i).a :=
    (subset_closure).trans ((C.chart i).closed_ball_in_cube.trans interior_subset)
  have hle : volume.restrict (Metric.ball 0 (C.chart i).radius) ≤
      volume.restrict (cube (C.chart i).n (C.chart i).a) :=
    Measure.restrict_mono hsub le_rfl
  have hcube : (fun x => B.T i v x) =ᵐ[volume.restrict (cube (C.chart i).n (C.chart i).a)]
      (Metric.ball 0 (C.chart i).radius).indicator
        (fun x => (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) *
          (P.phase i x : ℂ) * (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ)) :=
    B.T_formula i v
  have h1 : (fun x => B.T i v x) =ᵐ[volume.restrict (Metric.ball 0 (C.chart i).radius)]
      (Metric.ball 0 (C.chart i).radius).indicator
        (fun x => (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) *
          (P.phase i x : ℂ) * (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ)) :=
    (MeasureTheory.ae_mono hle) hcube
  have h2 : (Metric.ball 0 (C.chart i).radius).indicator
        (fun x => (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) *
          (P.phase i x : ℂ) * (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ))
      =ᵐ[volume.restrict (Metric.ball 0 (C.chart i).radius)]
        (fun x => (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) *
          (P.phase i x : ℂ) * (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ)) :=
    (MeasureTheory.ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
      (fun x hx => Set.indicator_of_mem hx _)
  refine (havg_congr (h1.trans h2)).trans ?_

  have hphase : ∀ᵐ x ∂volume.restrict (Metric.ball 0 (C.chart i).radius),
      ∀ g : (C.chart i).G F ζ hζ hF U,
        (P.phase i ((C.chart i).orthogonal g x) : ℂ) =
          ((C.chart i).rho F ζ hζ hF U g : ℂ) * (P.phase i x : ℂ) :=
    Filter.eventually_all.mpr (fun g => P.phase_equivariance i g)
  filter_upwards [hphase, MeasureTheory.ae_restrict_mem Metric.isOpen_ball.measurableSet]
    with x hphx hxball
  rw [Chart.average, Set.indicator_of_mem hxball]
  have hxext : x ∈ (C.chart i).extendedDomain :=
    (C.chart i).closed_ball_in_extension (subset_closure hxball)
  have hterm : ∀ g : (C.chart i).G F ζ hζ hF U,
      (↑(((C.chart i).rho F ζ hζ hF U g)⁻¹) : ℂ) *
          ((fun x => (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) *
            (P.phase i x : ℂ) * (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ))
              ((C.chart i).orthogonal g x)) =
        (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) * (P.phase i x : ℂ) *
          (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ) := by
    intro g
    have hb := hbase g x hxext
    show (↑(((C.chart i).rho F ζ hζ hF U g)⁻¹) : ℂ) *
        ((C.phi i ((C.chart i).toBase F ζ hζ hF U ((C.chart i).orthogonal g x)) : ℂ) *
          (P.phase i ((C.chart i).orthogonal g x) : ℂ) *
          (v ((C.chart i).toBase F ζ hζ hF U ((C.chart i).orthogonal g x)) : ℂ)) =
        (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) * (P.phase i x : ℂ) *
          (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ)
    rw [hb, hphx g, Units.val_inv_eq_inv_val]
    have hg : ((C.chart i).rho F ζ hζ hF U g : ℂ) ≠ 0 := Units.ne_zero _
    field_simp
  have hsum : (∑ g : (C.chart i).G F ζ hζ hF U,
      (↑(((C.chart i).rho F ζ hζ hF U g)⁻¹) : ℂ) *
        ((fun x => (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) *
          (P.phase i x : ℂ) * (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ))
            ((C.chart i).orthogonal g x))) =
      (Fintype.card ((C.chart i).G F ζ hζ hF U) : ℂ) *
        ((C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) * (P.phase i x : ℂ) *
          (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ)) := by
    rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end DedekindZetaZeroFree.CoreChartLocalizers.Reconstruction

end

end

section
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers.Reconstruction

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

theorem extend_local_lift (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K)
    (P : FrameComparison F ζ hζ hF U A M C)
    (B : LocalOperators F ζ hζ hF U A M C P)
    (v : H F ζ hζ hF U A) (i : Fin C.count)
    (hlocal : ∀ᵐ x ∂(quotientMeasure F ζ hζ hF U A).restrict K,
      x ∈ (C.chart i).O F ζ hζ hF U →
        B.R i (B.T i v) x = (C.phi i x : ℂ) • v x) :
    B.R i (B.T i v) =ᵐ[(quotientMeasure F ζ hζ hF U A).restrict K]
      fun x => (C.phi i x : ℂ) • v x := by
  filter_upwards [hlocal, B.R_zero_extension i (B.T i v)] with x hx hz
  by_cases hxO : x ∈ (C.chart i).O F ζ hζ hF U
  · exact hx hxO
  · have hphi : C.phi i x = 0 := by
      by_contra h
      exact hxO (C.support_phi i (subset_tsupport (C.phi i) h))
    rw [hz hxO, hphi]
    simp

end DedekindZetaZeroFree.CoreChartLocalizers.Reconstruction

end

end

section
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers.Reconstruction

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

set_option maxHeartbeats 800000 in
theorem descend_local_lift (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (hK : MeasurableSet K) (C : FiniteCutoffs F ζ hζ hF U A K)
    (P : FrameComparison F ζ hζ hF U A M C)
    (B : LocalOperators F ζ hζ hF U A M C P)
    (v : H F ζ hζ hF U A) (i : Fin C.count)
    (haverage : (C.chart i).average F ζ hζ hF U (B.T i v) =ᵐ[
      volume.restrict (Metric.ball 0 (C.chart i).radius)]
      fun x => (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) *
        (P.phase i x : ℂ) * (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ)) :
    ∀ᵐ x ∂(quotientMeasure F ζ hζ hF U A).restrict K,
      x ∈ (C.chart i).O F ζ hζ hF U →
        B.R i (B.T i v) x = (C.phi i x : ℂ) • v x := by
  let base : E (C.chart i).n → X F ζ hζ U := (C.chart i).toBase F ζ hζ hF U
  let ball : Set (E (C.chart i).n) := Metric.ball 0 (C.chart i).radius
  let O : Set (X F ζ hζ U) := (C.chart i).O F ζ hζ hF U
  let ν : Measure (E (C.chart i).n) :=
    (Fintype.card ((C.chart i).G F ζ hζ hF U) : ℝ≥0∞)⁻¹ •
      (volume.restrict ball).withDensity (fun x => ENNReal.ofReal ((C.chart i).weight x))
  have hAvg_ae : ∀ᵐ x ∂volume.restrict ball,
      (C.chart i).average F ζ hζ hF U (B.T i v) x =
        (C.phi i (base x) : ℂ) * (P.phase i x : ℂ) * (v (base x) : ℂ) := haverage
  have hball_ae : ∀ᵐ x ∂volume.restrict ball, base x ∈ K →
      B.R i (B.T i v) (base x) = (C.phi i (base x) : ℂ) • v (base x) := by
    filter_upwards [B.R_formula i (B.T i v), hAvg_ae] with x hR hAvg
    intro hxK
    rw [hR hxK, hAvg]
    have hz : ((P.phase i x)⁻¹ : ℂˣ) *
        ((C.phi i (base x) : ℂ) * (P.phase i x : ℂ) * (v (base x) : ℂ))
        = (C.phi i (base x) : ℂ) * (v (base x) : ℂ) := by
      rw [Units.val_inv_eq_inv_val]
      rw [show (C.phi i (base x) : ℂ) * ↑(P.phase i x) * ↑(v (base x))
          = ↑(P.phase i x) * ((C.phi i (base x) : ℂ) * ↑(v (base x))) by ring]
      rw [inv_mul_cancel_left₀ (Units.ne_zero (P.phase i x))]
    have hmem : (C.phi i (base x) : ℂ) * (v (base x) : ℂ) ∈ V F ζ hζ U := by
      have h := (V F ζ hζ U).smul_mem (C.phi i (base x) : ℂ) (v (base x)).2
      simpa using h
    rw [hz, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := V F ζ hζ U)
      (v := ⟨(C.phi i (base x) : ℂ) * (v (base x) : ℂ), hmem⟩)]
    apply Subtype.ext
    simp

  have hνac : ν ≪ volume.restrict ball :=
    (Measure.smul_absolutelyContinuous (μ := (volume.restrict ball).withDensity
        (fun x => ENNReal.ofReal ((C.chart i).weight x)))
      (c := (Fintype.card ((C.chart i).G F ζ hζ hF U) : ℝ≥0∞)⁻¹)).trans
      (withDensity_absolutelyContinuous (volume.restrict ball) _)
  have hν_ae : ∀ᵐ x ∂ν, base x ∈ K →
      B.R i (B.T i v) (base x) = (C.phi i (base x) : ℂ) • v (base x) :=
    hball_ae.filter_mono hνac.ae_le
  have hbase_aemeas : AEMeasurable base ν := by
    letI : BorelSpace (X F ζ hζ U) := ⟨rfl⟩
    have hc : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
        (A.representative (C.chart i).component)) := by
      have hh := A.components.continuous.comp (continuous_sigmaMk (i := (C.chart i).component))
      simpa only [Function.comp_def, A.components_formula] using hh
    have hproj : Continuous (KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U
          (A.representative (C.chart i).component))) := continuous_quot_mk
    have hb : AEMeasurable base (volume.restrict ball) := by
      have h := ((hc.comp hproj).comp_continuousOn
        ((C.chart i).smooth_coordinates.continuousOn.mono
          (Set.Subset.trans subset_closure (C.chart i).closed_ball_in_extension))).aemeasurable
            Metric.isOpen_ball.measurableSet (μ := volume)
      exact h
    exact (hb.mono_ac (withDensity_absolutelyContinuous (volume.restrict ball) _)).smul_measure _
  have hO_ae : ∀ᵐ x ∂(quotientMeasure F ζ hζ hF U A).restrict O, x ∈ K →
      B.R i (B.T i v) x = (C.phi i x : ℂ) • v x := by
    have hphi : Measurable (C.phi i) := by
      have hs : Measurable (fun p : Fin A.componentCount × KPFiniteCuspAtlas.SymmetricSpace F =>
          C.phi i (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative p.1)
            (KPCuspSiegel.projection F _ p.2))) :=
        measurable_from_prod_countable_right (fun j => (C.smooth_phi i j).continuous.measurable)
      have hh := hs.comp (M.measurable_component.prodMk M.measurable_lift)
      simpa only [Function.comp_def, M.lift_formula] using hh
    let μ := quotientMeasure F ζ hζ hF U A
    let bad : Set (X F ζ hζ U) :=
      {x | ¬ (B.R i (B.T i v) x = (C.phi i x : ℂ) • v x)}
    have hbad : NullMeasurableSet bad (μ.restrict K) := by
      have hr := Lp.aestronglyMeasurable (B.R i (B.T i v))
      have hv := (Lp.aestronglyMeasurable v).restrict (s := K)
      have hp : AEStronglyMeasurable (fun x => (C.phi i x : ℂ)) (μ.restrict K) :=
        (Complex.measurable_ofReal.comp hphi).aestronglyMeasurable
      exact (hr.nullMeasurableSet_eq_fun (hp.smul hv)).compl
    have hbadK : NullMeasurableSet (bad ∩ K) μ :=
      (nullMeasurableSet_restrict hK.nullMeasurableSet).mp hbad
    have hmap : Measure.map base ν = μ.restrict O := C.chart_measure i
    have hnull : ν (base ⁻¹' (bad ∩ K)) = 0 := by
      have hh := ae_iff.mp hν_ae
      simpa only [not_imp, Set.preimage_setOf_eq, Set.inter_def, bad,
        Set.mem_setOf_eq, and_comm] using hh
    have hzero : (μ.restrict O) (bad ∩ K) = 0 := by
      rw [← hmap, Measure.map_apply₀ hbase_aemeas]
      · exact hnull
      · rw [hmap]
        exact hbadK.mono Measure.restrict_le_self
    apply ae_iff.mpr
    simpa only [not_imp, Set.inter_def, bad, Set.mem_setOf_eq, and_comm] using hzero
  rw [ae_restrict_iff' hK]
  refine ae_iff.mpr ?_
  have hset : {x : X F ζ hζ U |
        ¬ (x ∈ K → x ∈ O → B.R i (B.T i v) x = (C.phi i x : ℂ) • v x)}
      = {x | x ∈ K ∧ x ∈ O ∧ ¬ (B.R i (B.T i v) x = (C.phi i x : ℂ) • v x)} := by
    ext x; simp only [Set.mem_setOf_eq, not_imp]
  rw [hset]
  have h0 : ((quotientMeasure F ζ hζ hF U A).restrict O)
      {x | ¬ (x ∈ K → B.R i (B.T i v) x = (C.phi i x : ℂ) • v x)} = 0 := ae_iff.mp hO_ae
  refine nonpos_iff_eq_zero.mp ?_
  calc (quotientMeasure F ζ hζ hF U A)
        {x | x ∈ K ∧ x ∈ O ∧ ¬ (B.R i (B.T i v) x = (C.phi i x : ℂ) • v x)}
      = (quotientMeasure F ζ hζ hF U A)
          ({x | x ∈ K ∧ ¬ (B.R i (B.T i v) x = (C.phi i x : ℂ) • v x)} ∩ O) := by
        congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
    _ ≤ ((quotientMeasure F ζ hζ hF U A).restrict O)
          {x | x ∈ K ∧ ¬ (B.R i (B.T i v) x = (C.phi i x : ℂ) • v x)} :=
        Measure.le_restrict_apply _ _
    _ ≤ ((quotientMeasure F ζ hζ hF U A).restrict O)
          {x | ¬ (x ∈ K → B.R i (B.T i v) x = (C.phi i x : ℂ) • v x)} :=
        measure_mono (fun x hx => by simp only [Set.mem_setOf_eq] at hx ⊢; tauto)
    _ = 0 := h0

end DedekindZetaZeroFree.CoreChartLocalizers.Reconstruction

end

end

section
noncomputable section
open scoped Classical ENNReal
open MeasureTheory

namespace DedekindZetaZeroFree.CoreChartLocalizers.Reconstruction

theorem finite_partition_restriction {Y : Type*} [MeasurableSpace Y]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [MeasurableSpace W] [BorelSpace W]
    {ι : Type*} [Fintype ι] (μ : Measure Y) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : Set Y} (hK : MeasurableSet K) (phi : ι → Y → ℂ)
    (hpartition : ∀ x ∈ K, ∑ i, phi i x = 1)
    (v : Lp W p μ) (w : ι → Lp W p (μ.restrict K))
    (hw : ∀ i, w i =ᵐ[μ.restrict K] fun x => phi i x • v x) :
    LpToLpRestrictCLM Y W ℂ μ p K v = ∑ i, w i := by
  rw [Lp.ext_iff]

  have hrestrict : LpToLpRestrictCLM Y W ℂ μ p K v =ᵐ[μ.restrict K] ⇑v :=
    LpToLpRestrictCLM_coeFn ℂ K v

  have hsum : ⇑(∑ i, w i) =ᵐ[μ.restrict K] fun x => ∑ i, phi i x • v x := by
    refine (Lp.coeFn_finsetSum (Finset.univ : Finset ι) w).trans ?_
    refine (eventuallyEq_sum fun i _ => hw i).trans ?_
    exact Filter.EventuallyEq.of_eq (by funext x; rw [Finset.sum_apply])

  have hone : (fun x => ∑ i, phi i x • v x) =ᵐ[μ.restrict K] ⇑v := by
    filter_upwards [ae_restrict_mem hK] with x hx
    rw [← Finset.sum_smul, hpartition x hx, one_smul]
  exact hrestrict.trans (hone.symm.trans hsum.symm)

end DedekindZetaZeroFree.CoreChartLocalizers.Reconstruction

end

end

section
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

theorem local_reconstruction (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (hK : MeasurableSet K) (C : FiniteCutoffs F ζ hζ hF U A K)
    (P : FrameComparison F ζ hζ hF U A M C)
    (B : LocalOperators F ζ hζ hF U A M C P) (v : H F ζ hζ hF U A) :
    LpToLpRestrictCLM (X F ζ hζ U) (V F ζ hζ U) ℂ
      (quotientMeasure F ζ hζ hF U A) 2 K v =
        ∑ i, B.R i (B.T i v) := by
  refine Reconstruction.finite_partition_restriction
    (quotientMeasure F ζ hζ hF U A) 2 hK
    (fun i x => (C.phi i x : ℂ)) ?_ v (fun i => B.R i (B.T i v)) ?_
  · intro x hx
    have hp := C.partition x (C.covers_compact hx)
    exact_mod_cast hp
  · intro i
    apply Reconstruction.extend_local_lift F ζ hζ hF U A M C P B v i
    apply Reconstruction.descend_local_lift F ζ hζ hF U A M hK C P B v i
    exact Reconstruction.average_local_lift F ζ hζ hF U A M C P B v i

end DedekindZetaZeroFree.CoreChartLocalizers

end

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.LocalCharts.EllipticityAndCutoffs
section








section
noncomputable section
open scoped Classical ENNReal InnerProductSpace Matrix
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers.CutoffConstruction

open HyperbolicChart

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

 def scaleTFun (d : ℕ) (z : KPArch.Space d) (v : KPArch.Space d) :
    HyperbolicChart.Space d :=
  WithLp.toLp 2 (fun ik : Fin d × Fin 3 =>
    if ik.2 = 2 then (v ik.1).2
    else (KPArch.height (z ik.1))⁻¹ *
      (if ik.2 = 0 then (v ik.1).1.re else (v ik.1).1.im))

 def scaleTLin (d : ℕ) (z : KPArch.Space d) :
    KPArch.Space d →ₗ[ℝ] HyperbolicChart.Space d where
  toFun := scaleTFun d z
  map_add' := by
    intro a b
    ext ik
    simp only [scaleTFun, PiLp.toLp_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add,
      Complex.add_re, Complex.add_im]
    by_cases h2 : ik.2 = 2
    · simp [h2]
    · by_cases h0 : ik.2 = 0
      · simp [h2, h0, mul_add]
      · simp [h2, h0, mul_add]
  map_smul' := by
    intro c a
    ext ik
    simp only [scaleTFun, PiLp.toLp_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      Complex.smul_re, Complex.smul_im]
    by_cases h2 : ik.2 = 2
    · simp [h2]
    · by_cases h0 : ik.2 = 0
      · simp [h2, h0, mul_comm, mul_left_comm, mul_assoc]
      · simp [h2, h0, mul_comm, mul_left_comm, mul_assoc]

 def scaleT (d : ℕ) (z : KPArch.Space d) :
    KPArch.Space d →L[ℝ] HyperbolicChart.Space d :=
  (scaleTLin d z).toContinuousLinearMap

private lemma scaleT_apply (d : ℕ) (z : KPArch.Space d) (v : KPArch.Space d) :
    scaleT d z v = scaleTFun d z v := rfl

private lemma scaleT_norm_sq (d : ℕ) (z : KPArch.Space d) (v : KPArch.Space d) :
    ‖scaleT d z v‖ ^ 2 = KPArch.metric d z v := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, KPArch.metric]
  simp only [scaleT_apply, scaleTFun, PiLp.toLp_apply, Fin.sum_univ_three]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num
  ring

private lemma gram_quadform {n d : ℕ}
    (S : EuclideanSpace ℝ (Fin n) →L[ℝ] HyperbolicChart.Space d)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ j, ∑ k, ((‖S (EuclideanSpace.single j 1 + EuclideanSpace.single k 1)‖ ^ 2 -
        ‖S (EuclideanSpace.single j 1)‖ ^ 2 - ‖S (EuclideanSpace.single k 1)‖ ^ 2) / 2)
        * ξ j * ξ k) = ‖S ξ‖ ^ 2 := by
  have hinner : ∀ j k, ((‖S (EuclideanSpace.single j 1 + EuclideanSpace.single k 1)‖ ^ 2 -
        ‖S (EuclideanSpace.single j 1)‖ ^ 2 - ‖S (EuclideanSpace.single k 1)‖ ^ 2) / 2)
        = ⟪S (EuclideanSpace.single j 1), S (EuclideanSpace.single k 1)⟫_ℝ := by
    intro j k
    rw [map_add, norm_add_sq_real]
    ring
  simp only [hinner]
  have hξ : ξ = ∑ j, ξ j • EuclideanSpace.single j 1 := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr ξ]
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  have hS : S ξ = ∑ j, ξ j • S (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hξ]
    rw [map_sum]
    simp only [map_smul]
  rw [hS, ← real_inner_self_eq_norm_sq]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

private lemma inv_quadform_lower {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hbound : ∀ v : Fin n → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ Λ * (v ⬝ᵥ v)) :
    ∀ v : Fin n → ℝ, (v ⬝ᵥ v) / Λ ≤ v ⬝ᵥ (M⁻¹ *ᵥ v) := by
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hMinv : M⁻¹.PosDef := hM.inv
  have hQ : 0 ≤ v ⬝ᵥ (M⁻¹ *ᵥ v) := hMinv.posSemidef.dotProduct_mulVec_nonneg v
  have hA : 0 < v ⬝ᵥ v := by
    have hne : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.mp h)
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (Ne.symm hne)
  have hCS := hMinv.star_dotProduct_mulVec_mul_le v (M *ᵥ v)
  simp only [star_trivial] at hCS
  have hMM : M⁻¹ *ᵥ (M *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit),
      Matrix.one_mulVec]
  rw [hMM] at hCS
  have hBB : (M *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (M *ᵥ v) := dotProduct_comm _ _
  rw [hBB] at hCS
  have hb := hbound v
  have hstep : (v ⬝ᵥ v) * (v ⬝ᵥ v) ≤ (v ⬝ᵥ (M⁻¹ *ᵥ v) * Λ) * (v ⬝ᵥ v) := by
    calc (v ⬝ᵥ v) * (v ⬝ᵥ v) ≤ (v ⬝ᵥ (M⁻¹ *ᵥ v)) * (Λ * (v ⬝ᵥ v)) :=
          le_trans hCS (mul_le_mul_of_nonneg_left hb hQ)
      _ = (v ⬝ᵥ (M⁻¹ *ᵥ v) * Λ) * (v ⬝ᵥ v) := by ring
  have hfin : v ⬝ᵥ v ≤ v ⬝ᵥ (M⁻¹ *ᵥ v) * Λ := le_of_mul_le_mul_right hstep hA
  rw [div_le_iff₀ hΛ]
  linarith [hfin]

theorem chart_uniform_ellipticity (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) :
    ∃ e : ℝ, 0 < e ∧
      ∀ x, x ∈ closure (Metric.ball (0 : E C.n) C.radius) →
        ∀ ξ : E C.n,
          e * ‖ξ‖ ^ 2 ≤
            ∑ j, ∑ k, C.energyMatrix F ζ hζ hF U x j k * ξ j * ξ k := by
  let d := KPCuspLogShape.dimension F
  have hscale : ∀ z : KPArch.Space d, Function.Injective (scaleT d z) := by
    intro z v w h
    have heq : ∀ i k, scaleTFun d z v (i, k) = scaleTFun d z w (i, k) :=
      fun i k => congrArg (fun a : HyperbolicChart.Space d => a (i, k)) h
    ext i : 1
    apply Prod.ext
    · apply Complex.ext
      · have hh := heq i 0
        simpa [scaleTFun, KPArch.height, Real.exp_ne_zero] using hh
      · have hh := heq i 1
        simpa [scaleTFun, KPArch.height, Real.exp_ne_zero] using hh
    · have hh := heq i 2
      simpa [scaleTFun] using hh
  have hinj : ∀ x ∈ C.extendedDomain, Function.Injective (fderiv ℝ C.coordinates x) := by
    obtain ⟨g, hg, hleft⟩ := C.smooth_inverse
    intro x hx
    have hc := (C.smooth_coordinates.contDiffAt (C.open_extendedDomain.mem_nhds hx)).differentiableAt (by simp)
    have hg' := (hg.contDiffAt (C.coordinates_open.mem_nhds ⟨x, hx, rfl⟩)).differentiableAt (by simp)
    have heq : (g ∘ C.coordinates) =ᶠ[𝓝 x] id := by
      filter_upwards [C.open_extendedDomain.mem_nhds hx] with y hy
      exact hleft y hy
    have hder : (fderiv ℝ g (C.coordinates x)).comp (fderiv ℝ C.coordinates x) =
        ContinuousLinearMap.id ℝ (E C.n) := by
      rw [← fderiv_comp x hg' hc, heq.fderiv_eq]
      exact fderiv_id
    intro v w hvw
    have := congrArg (fun T : E C.n →L[ℝ] E C.n => T v) hder
    have := congrArg (fun T : E C.n →L[ℝ] E C.n => T w) hder
    have hv : fderiv ℝ g (C.coordinates x) (fderiv ℝ C.coordinates x v) = v :=
      congrArg (fun T : E C.n →L[ℝ] E C.n => T v) hder
    have hw : fderiv ℝ g (C.coordinates x) (fderiv ℝ C.coordinates x w) = w :=
      congrArg (fun T : E C.n →L[ℝ] E C.n => T w) hder
    rw [hvw, hw] at hv
    exact hv.symm
  let Sx : E C.n → (E C.n →L[ℝ] HyperbolicChart.Space d) :=
    fun x => (scaleT d (C.coordinates x)).comp (fderiv ℝ C.coordinates x)
  have hmetric : ∀ x w, KPArch.metric d (C.coordinates x) (fderiv ℝ C.coordinates x w) = ‖Sx x w‖ ^ 2 := by
    intro x w
    exact (scaleT_norm_sq d _ _).symm
  dsimp only [d] at hmetric
  have hMentry : ∀ x j k, C.metricMatrix F ζ hζ hF U x j k =
      ⟪Sx x (EuclideanSpace.single j 1), Sx x (EuclideanSpace.single k 1)⟫_ℝ := by
    intro x j k
    unfold Chart.metricMatrix
    rw [hmetric, hmetric, hmetric, map_add, norm_add_sq_real]
    ring
  have hquad : ∀ x (v : Fin C.n → ℝ),
      v ⬝ᵥ (C.metricMatrix F ζ hζ hF U x *ᵥ v) = ‖Sx x (WithLp.toLp 2 v)‖ ^ 2 := by
    intro x v
    rw [← gram_quadform (Sx x) (WithLp.toLp 2 v)]
    simp only [Chart.metricMatrix, hmetric, dotProduct, Matrix.mulVec, Finset.mul_sum,
      PiLp.toLp_apply]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hposdef : ∀ x ∈ C.extendedDomain, (C.metricMatrix F ζ hζ hF U x).PosDef := by
    intro x hx
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    constructor
    · ext j k
      simp only [Matrix.conjTranspose_apply, star_trivial, hMentry]
      exact real_inner_comm _ _
    · intro v hv
      simp only [star_trivial, hquad]
      apply sq_pos_of_pos
      apply norm_pos_iff.mpr
      intro heq
      have hh : Sx x (WithLp.toLp 2 v) = Sx x 0 := by simpa using heq
      have hz := hinj x hx ((hscale (C.coordinates x)) hh)
      apply hv
      exact congrArg WithLp.ofLp hz
  let B : E C.n → ℝ := fun x => ∑ i : Fin d, ((Real.exp (-(C.coordinates x i).2)) ^ 2 + 1)
  let L : E C.n → ℝ := fun x => B x * ‖fderiv ℝ C.coordinates x‖ ^ 2 + 1
  have hB : ∀ x, 0 ≤ B x := fun x => Finset.sum_nonneg (fun i _ => by positivity)
  have hL : ∀ x, 0 < L x := by
    intro x
    dsimp only [L]
    have := mul_nonneg (hB x) (sq_nonneg ‖fderiv ℝ C.coordinates x‖)
    linarith
  have hbound : ∀ x (v : Fin C.n → ℝ),
      v ⬝ᵥ (C.metricMatrix F ζ hζ hF U x *ᵥ v) ≤ L x * (v ⬝ᵥ v) := by
    intro x v
    let w : E C.n := WithLp.toLp 2 v
    have hnorm : ‖w‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [w, PiLp.toLp_apply, dotProduct, pow_two]
    have hm : KPArch.metric d (C.coordinates x) (fderiv ℝ C.coordinates x w) ≤
        B x * ‖fderiv ℝ C.coordinates x w‖ ^ 2 := by
      unfold KPArch.metric
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have hf : ‖(fderiv ℝ C.coordinates x w i).1‖ ≤ ‖fderiv ℝ C.coordinates x w‖ :=
        (norm_fst_le _).trans (norm_le_pi_norm _ i)
      have hs : ‖(fderiv ℝ C.coordinates x w i).2‖ ≤ ‖fderiv ℝ C.coordinates x w‖ :=
        (norm_snd_le _).trans (norm_le_pi_norm _ i)
      have hf2 : ‖(fderiv ℝ C.coordinates x w i).1‖ ^ 2 ≤ ‖fderiv ℝ C.coordinates x w‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hf 2
      have hs2 : (fderiv ℝ C.coordinates x w i).2 ^ 2 ≤ ‖fderiv ℝ C.coordinates x w‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hs 2
      simp only [KPArch.height, ← Real.exp_neg]
      nlinarith [mul_le_mul_of_nonneg_left hf2 (sq_nonneg (Real.exp (-(C.coordinates x i).2)))]
    have hop := (fderiv ℝ C.coordinates x).le_opNorm w
    have hop2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rw [hquad]
    change ‖Sx x w‖ ^ 2 ≤ L x * (v ⬝ᵥ v)
    rw [← hmetric]
    calc
      KPArch.metric d (C.coordinates x) (fderiv ℝ C.coordinates x w) ≤
          B x * ‖fderiv ℝ C.coordinates x w‖ ^ 2 := hm
      _ ≤ B x * (‖fderiv ℝ C.coordinates x‖ * ‖w‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hop2 (hB x)
      _ ≤ L x * (v ⬝ᵥ v) := by
        rw [← hnorm]
        dsimp only [L]
        nlinarith [sq_nonneg ‖w‖]
  have hLcont : ContinuousOn L C.extendedDomain := by
    have hc := C.smooth_coordinates.continuousOn
    have hD := C.smooth_coordinates.continuousOn_fderiv_of_isOpen C.open_extendedDomain (by simp)
    have hBc : ContinuousOn B C.extendedDomain := by
      apply continuousOn_finsetSum
      intro i _
      have hi : ContinuousOn (fun x => (C.coordinates x i).2) C.extendedDomain :=
        ((continuous_apply i : Continuous (fun z : KPArch.Space d => z i)).comp_continuousOn hc).snd
      exact ((Real.continuous_exp.comp_continuousOn hi.neg).pow 2).add continuousOn_const
    exact (hBc.mul (hD.norm.pow 2)).add continuousOn_const
  let K := closure (Metric.ball (0 : E C.n) C.radius)
  have hK : IsCompact K := by
    rw [show K = Metric.closedBall (0 : E C.n) C.radius from closure_ball _ (ne_of_gt C.positive_radius)]
    exact isCompact_closedBall _ _
  have h0 : (0 : E C.n) ∈ K := subset_closure (Metric.mem_ball_self C.positive_radius)
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn ⟨0, h0⟩ (hLcont.mono C.closed_ball_in_extension)
  refine ⟨1 / L x₀, by positivity, ?_⟩
  intro x hx ξ
  have hupper : ∀ v : Fin C.n → ℝ,
      v ⬝ᵥ (C.metricMatrix F ζ hζ hF U x *ᵥ v) ≤ L x₀ * (v ⬝ᵥ v) := by
    intro v
    exact (hbound x v).trans (mul_le_mul_of_nonneg_right (hmax hx)
      (Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))))
  have hfin := inv_quadform_lower (C.metricMatrix F ζ hζ hF U x)
    (hposdef x (C.closed_ball_in_extension hx)) (L x₀) (hL x₀) hupper (WithLp.ofLp ξ)
  have hnorm : (WithLp.ofLp ξ) ⬝ᵥ (WithLp.ofLp ξ) = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
  rw [hnorm] at hfin
  convert hfin using 1
  · ring
  · simp only [Chart.energyMatrix, dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

end DedekindZetaZeroFree.CoreChartLocalizers.CutoffConstruction

end

end

section
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers.CutoffConstruction

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

private theorem toBase_continuousOn (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) :
    ContinuousOn (C.toBase F ζ hζ hF U) C.extendedDomain := by
  have h1 : Continuous (fun z : KPFiniteCuspAtlas.SymmetricSpace F =>
      A.components ⟨C.component, KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component)) z⟩) :=
    A.components.continuous.comp (continuous_sigmaMk.comp continuous_quot_mk)
  have hfun : (fun z : KPFiniteCuspAtlas.SymmetricSpace F =>
      A.components ⟨C.component, KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component)) z⟩)
      ∘ C.coordinates = C.toBase F ζ hζ hF U := by
    funext y
    simp only [Function.comp_apply, A.components_formula, Chart.toBase]
  rw [← hfun]
  exact h1.comp_continuousOn C.smooth_coordinates.continuousOn

private theorem toBase_orthogonal (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) (g : C.G F ζ hζ hF U) (x : E C.n)
    (hx : x ∈ C.extendedDomain) :
    C.toBase F ζ hζ hF U (C.orthogonal g x) = C.toBase F ζ hζ hF U x := by
  unfold Chart.toBase
  rw [C.equivariance g x hx]
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative C.component))
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  exact MulAction.mem_orbit_iff.mpr ⟨g.val, rfl⟩

private theorem mem_ball_of_toBase_mem_O (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) {x : E C.n} (hx : x ∈ C.extendedDomain)
    (hO : C.toBase F ζ hζ hF U x ∈ C.O F ζ hζ hF U) :
    x ∈ Metric.ball 0 C.radius := by
  obtain ⟨y, hy, hyx⟩ := hO
  have hy_ext : y ∈ C.extendedDomain := C.closed_ball_in_extension (subset_closure hy)
  have h : C.toBase F ζ hζ hF U x = C.toBase F ζ hζ hF U y := hyx.symm
  have hb : KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component))
        (C.coordinates x) =
      KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component))
        (C.coordinates y) := by
    have he := A.components.injective
      ((A.components_formula C.component (KPCuspSiegel.projection F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component))
          (C.coordinates x))).trans
        (h.trans (A.components_formula C.component (KPCuspSiegel.projection F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component))
          (C.coordinates y))).symm))
    exact eq_of_heq (Sigma.mk.inj he).2
  have ho := MulAction.orbitRel_apply.mp (Quotient.exact hb)
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp ho
  have hγ' : ((γ⁻¹ : KPCuspGenuineMonodromy.Component F ζ hζ U
      (A.representative C.component)) : KPCuspArithmetic.PGL2 F) •
      C.coordinates x = C.coordinates y := by
    change γ⁻¹ • C.coordinates x = C.coordinates y
    rw [← hγ]
    simp
  have hstab : γ⁻¹ ∈ MulAction.stabilizer _ C.center :=
    C.separated γ⁻¹ x y hx hy_ext hγ'
  let g : C.G F ζ hζ hF U := ⟨γ⁻¹, hstab⟩
  have hgx : C.orthogonal g x ∈ C.extendedDomain := by
    rw [← C.invariant_extension g]
    exact ⟨x, hx, rfl⟩
  have hgy : C.orthogonal g x = y := by
    apply congrArg Subtype.val
      (C.coordinates_embedding.injective (a₁ := ⟨C.orthogonal g x, hgx⟩)
        (a₂ := ⟨y, hy_ext⟩) ?_)
    change C.coordinates (C.orthogonal g x) = C.coordinates y
    rw [C.equivariance g x hx]
    exact hγ'
  have hnorm : ‖x‖ = ‖y‖ := by
    rw [← hgy, LinearIsometryEquiv.norm_map]
  rw [Metric.mem_ball, dist_zero_right] at hy ⊢
  rw [hnorm]
  exact hy

theorem chart_lifted_cutoff (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) (f : X F ζ hζ U → ℝ)
    (hcompact : HasCompactSupport f)
    (hsupport : tsupport f ⊆ C.O F ζ hζ hF U)
    (hsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞)
      (fun z => f (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j)
        (KPCuspSiegel.projection F _ z)))) :
    let cutoff : E C.n → ℝ :=
      (Metric.ball 0 C.radius).indicator (fun x => f (C.toBase F ζ hζ hF U x))
    ContDiff ℝ (⊤ : ℕ∞) cutoff ∧ HasCompactSupport cutoff ∧
      tsupport cutoff ⊆ Metric.ball 0 C.radius ∧
      ∀ (g : C.G F ζ hζ hF U) x, cutoff (C.orthogonal g x) = cutoff x := by
  let cutoff : E C.n → ℝ :=
    (Metric.ball 0 C.radius).indicator (fun x => f (C.toBase F ζ hζ hF U x))
  change ContDiff ℝ (⊤ : ℕ∞) cutoff ∧ HasCompactSupport cutoff ∧
    tsupport cutoff ⊆ Metric.ball 0 C.radius ∧
    ∀ (g : C.G F ζ hζ hF U) x, cutoff (C.orthogonal g x) = cutoff x
  have hcontOn := toBase_continuousOn F ζ hζ hF U A C

  have hW_open : IsOpen
      {y : E C.n | y ∈ C.extendedDomain ∧ C.toBase F ζ hζ hF U y ∉ tsupport f} := by
    have h1 := hcontOn.isOpen_inter_preimage C.open_extendedDomain
      (isClosed_tsupport f).isOpen_compl
    convert h1 using 1
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]

  have hkey : ∀ y ∈ C.extendedDomain, C.toBase F ζ hζ hF U y ∈ C.O F ζ hζ hF U →
      y ∈ Metric.ball 0 C.radius :=
    fun y hy hyO => mem_ball_of_toBase_mem_O F ζ hζ hF U A C hy hyO

  have hcut_W : ∀ y, y ∈ C.extendedDomain → C.toBase F ζ hζ hF U y ∉ tsupport f →
      cutoff y = 0 := by
    intro y hyext hyts
    have hg0 : f (C.toBase F ζ hζ hF U y) = 0 := by
      by_contra hne
      exact hyts (subset_tsupport f (Function.mem_support.mpr hne))
    by_cases hyb : y ∈ Metric.ball 0 C.radius
    · simp only [cutoff, Set.indicator_of_mem hyb, hg0]
    · simp only [cutoff, Set.indicator_of_notMem hyb]

  have hU_open : IsOpen
      ({y : E C.n | y ∈ C.extendedDomain ∧ C.toBase F ζ hζ hF U y ∉ tsupport f}
        ∪ {y : E C.n | C.radius < ‖y‖}) :=
    hW_open.union (isOpen_lt continuous_const continuous_norm)
  have hcutU : ∀ y ∈
      ({y : E C.n | y ∈ C.extendedDomain ∧ C.toBase F ζ hζ hF U y ∉ tsupport f}
        ∪ {y : E C.n | C.radius < ‖y‖}), cutoff y = 0 := by
    intro y hy
    rcases hy with hy | hy
    · exact hcut_W y hy.1 hy.2
    · have hyb : y ∉ Metric.ball 0 C.radius := by
        rw [Metric.mem_ball, dist_zero_right]
        exact not_lt.mpr hy.le
      simp only [cutoff, Set.indicator_of_notMem hyb]

  have hsphere_notMem : ∀ x ∈ closure (Metric.ball 0 C.radius),
      x ∉ Metric.ball 0 C.radius → C.toBase F ζ hζ hF U x ∉ tsupport f := by
    intro x hxcl hxb hxts
    exact hxb (hkey x (C.closed_ball_in_extension hxcl) (hsupport hxts))

  have hcont : ContDiff ℝ (⊤ : ℕ∞) cutoff := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball 0 C.radius
    · have hxext : x ∈ C.extendedDomain := C.closed_ball_in_extension (subset_closure hx)
      have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => f (C.toBase F ζ hζ hF U y)) C.extendedDomain := by
        have houter : ContDiff ℝ (⊤ : ℕ∞)
            (fun z : KPFiniteCuspAtlas.SymmetricSpace F =>
              f (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative C.component)
                (KPCuspSiegel.projection F (KPCuspGenuineMonodromy.Component F ζ hζ U
                  (A.representative C.component)) z))) := hsmooth C.component
        have hcomp := houter.comp_contDiffOn C.smooth_coordinates
        convert hcomp using 1
        funext y
        simp only [Function.comp_apply, Chart.toBase]
      have hgat : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => f (C.toBase F ζ hζ hF U y)) x :=
        hg_smooth.contDiffAt (C.open_extendedDomain.mem_nhds hxext)
      refine hgat.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      simp only [cutoff, Set.indicator_of_mem hy]
    · rw [Metric.mem_ball, dist_zero_right] at hx
      have hxU : x ∈
          ({y : E C.n | y ∈ C.extendedDomain ∧ C.toBase F ζ hζ hF U y ∉ tsupport f}
            ∪ {y : E C.n | C.radius < ‖y‖}) := by
        rcases lt_or_eq_of_le (le_of_not_gt hx) with hlt | heq
        · exact Or.inr hlt
        · have hxcl : x ∈ closure (Metric.ball 0 C.radius) := by
            rw [closure_ball 0 (ne_of_gt C.positive_radius)]
            rw [Metric.mem_closedBall, dist_zero_right, heq]
          have hxb : x ∉ Metric.ball 0 C.radius := by
            rw [Metric.mem_ball, dist_zero_right, heq]
            exact lt_irrefl _
          exact Or.inl ⟨C.closed_ball_in_extension hxcl, hsphere_notMem x hxcl hxb⟩
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      exact hcutU y hy

  have hUc : ({y : E C.n | y ∈ C.extendedDomain ∧ C.toBase F ζ hζ hF U y ∉ tsupport f}
      ∪ {y : E C.n | C.radius < ‖y‖})ᶜ ⊆ Metric.ball 0 C.radius := by
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_setOf_eq] at hy
    rw [Metric.mem_ball, dist_zero_right]
    rcases lt_or_eq_of_le (not_lt.mp hy.2) with hlt | heq
    · exact hlt
    · exfalso
      have hxcl : y ∈ closure (Metric.ball 0 C.radius) := by
        rw [closure_ball 0 (ne_of_gt C.positive_radius)]
        rw [Metric.mem_closedBall, dist_zero_right, heq]
      have hyb : y ∉ Metric.ball 0 C.radius := by
        rw [Metric.mem_ball, dist_zero_right, heq]
        exact lt_irrefl _
      exact hy.1 ⟨C.closed_ball_in_extension hxcl, hsphere_notMem y hxcl hyb⟩
  have htsuppU : tsupport cutoff ⊆
      ({y : E C.n | y ∈ C.extendedDomain ∧ C.toBase F ζ hζ hF U y ∉ tsupport f}
        ∪ {y : E C.n | C.radius < ‖y‖})ᶜ := by
    rw [tsupport]
    exact closure_minimal (fun y hy hyU => hy (hcutU y hyU)) hU_open.isClosed_compl
  refine ⟨hcont, ?_, ?_, ?_⟩
  ·
    exact (isCompact_closedBall (0 : E C.n) C.radius).of_isClosed_subset
      (isClosed_tsupport cutoff)
      (htsuppU.trans (hUc.trans Metric.ball_subset_closedBall))
  ·
    exact htsuppU.trans hUc
  ·
    intro g x
    by_cases hx : x ∈ Metric.ball 0 C.radius
    · have hxext : x ∈ C.extendedDomain := C.closed_ball_in_extension (subset_closure hx)
      have hx' : C.orthogonal g x ∈ Metric.ball 0 C.radius := by
        rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
        rwa [Metric.mem_ball, dist_zero_right] at hx
      simp only [cutoff, Set.indicator_of_mem hx', Set.indicator_of_mem hx,
        toBase_orthogonal F ζ hζ hF U A C g x hxext]
    · have hx' : C.orthogonal g x ∉ Metric.ball 0 C.radius := fun h => hx (by
          rw [Metric.mem_ball, dist_zero_right] at h ⊢
          rwa [← LinearIsometryEquiv.norm_map (C.orthogonal g) x])
      simp only [cutoff, Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]

end DedekindZetaZeroFree.CoreChartLocalizers.CutoffConstruction

end

end

section
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

theorem finite_cutoffs (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (K : Set (X F ζ hζ U)) (hK : IsCompact K) :
    Nonempty (FiniteCutoffs F ζ hζ hF U A K) := by
  obtain ⟨P⟩ := CutoffConstruction.finite_smooth_chart_partition F ζ hζ hF U A
    (CutoffConstruction.normal_charts_cover F ζ hζ hF U A) K hK
  choose ellipticity positive_ellipticity uniform_ellipticity using
    fun i => CutoffConstruction.chart_uniform_ellipticity F ζ hζ hF U A (P.chart i)
  let cutoff : ∀ i, E (P.chart i).n → ℝ := fun i =>
    (Metric.ball 0 (P.chart i).radius).indicator
      (fun x => P.phi i ((P.chart i).toBase F ζ hζ hF U x))
  have cutoff_properties : ∀ i,
      ContDiff ℝ (⊤ : ℕ∞) (cutoff i) ∧ HasCompactSupport (cutoff i) ∧
        tsupport (cutoff i) ⊆ Metric.ball 0 (P.chart i).radius ∧
        ∀ (g : (P.chart i).G F ζ hζ hF U) x,
          cutoff i ((P.chart i).orthogonal g x) = cutoff i x := by
    intro i
    exact CutoffConstruction.chart_lifted_cutoff F ζ hζ hF U A (P.chart i)
      (P.phi i) (P.compact_phi i) (P.support_phi i) (P.smooth_phi i)
  exact ⟨{
    count := P.count
    empty_case := P.empty_case
    chart := P.chart
    chart_measure := fun i =>
      CutoffConstruction.chart_quotient_measure F ζ hζ hF U A (P.chart i)
    ellipticity := ellipticity
    positive_ellipticity := positive_ellipticity
    uniform_ellipticity := uniform_ellipticity
    phi := P.phi
    nonnegative_phi := P.nonnegative_phi
    compact_phi := P.compact_phi
    support_phi := P.support_phi
    smooth_phi := P.smooth_phi
    neighborhood := P.neighborhood
    open_neighborhood := P.open_neighborhood
    covers_compact := P.covers_compact
    partition := P.partition
    cutoff := cutoff
    cutoff_formula := fun _ => rfl
    smooth_cutoff := fun i => (cutoff_properties i).1
    compact_cutoff := fun i => (cutoff_properties i).2.1
    support_cutoff := fun i => (cutoff_properties i).2.2.1
    invariant_cutoff := fun i => (cutoff_properties i).2.2.2
  }⟩

end DedekindZetaZeroFree.CoreChartLocalizers

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.OrbifoldCharts.CoreCutoffsAndL2Reconstruction
section









noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree
namespace KPCoreChartLocalizers

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

abbrev X := KPFiniteCuspAtlas.rawXU F ζ hζ U
abbrev V := KPCuspGenuineMonodromy.scalarFiber F ζ hζ U

instance : MeasurableSpace (X F ζ hζ U) := borel _

def quotientMeasure (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    Measure (X F ζ hζ U) :=
  ∑ i : Fin A.componentCount,
    Measure.map (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))
      (KPFiniteCuspAtlas.quotientVolume F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
        (A.cuspAtlas i).fundamentalDomain)

abbrev Line (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :=
  Σ i : Fin A.componentCount, KPCuspGenuineMonodromy.OrbifoldLine F ζ hζ U
    (A.representative i) (A.line i).rho

def lineBase (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    Line F ζ hζ hF U A → X F ζ hζ U := fun p =>
  Quotient.lift (fun q => KPFiniteCuspAtlas.componentMap F ζ hζ U
    (A.representative p.1) (KPCuspSiegel.projection F _ q.1)) (by
      intro q q' h
      obtain ⟨γ, hbase, _⟩ := h
      rw [hbase]
      apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative p.1))
      apply Quotient.sound
      apply MulAction.orbitRel_apply.mpr
      exact MulAction.mem_orbit_iff.mpr ⟨γ⁻¹, by
        change γ⁻¹ • (γ • q.1) = q.1
        simp⟩) p.2

structure Realization (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) where
  component : X F ζ hζ U → Fin A.componentCount
  lift : X F ζ hζ U → KPFiniteCuspAtlas.SymmetricSpace F
  measurable_component : Measurable component
  measurable_lift : Measurable lift
  lift_formula : ∀ x, KPFiniteCuspAtlas.componentMap F ζ hζ U
    (A.representative (component x))
    (KPCuspSiegel.projection F _ (lift x)) = x
  lift_in_domain : ∀ᵐ x ∂quotientMeasure F ζ hζ hF U A,
    lift x ∈ (A.cuspAtlas (component x)).fundamentalDomain
  free_ae : ∀ᵐ x ∂quotientMeasure F ζ hζ hF U A,
    ∀ γ : KPCuspGenuineMonodromy.Component F ζ hζ U
      (A.representative (component x)),
      (γ : KPCuspArithmetic.PGL2 F) • lift x = lift x → γ = 1

  representative : KPFiniteCuspAtlas.genuineScalars F ζ hζ U →ₗ[ℂ]
    (X F ζ hζ U → V F ζ hζ U)
  section_formula : ∀ s x, (representative s x : ℂ) =
    s.val (lift x, A.representative (component x))

  frame : (x : X F ζ hζ U) → V F ζ hζ U → Line F ζ hζ hF U A
  frame_formula : ∀ x a, frame x a =
    ⟨component x, Quotient.mk _ (lift x, a)⟩
  frame_base : ∀ x a, lineBase F ζ hζ hF U A (frame x a) = x
  frame_injective_ae : ∀ᵐ x ∂quotientMeasure F ζ hζ hF U A,
    Function.Injective (frame x)
  frame_surjective_ae : ∀ᵐ x ∂quotientMeasure F ζ hζ hF U A,
    ∀ l : Line F ζ hζ hF U A, lineBase F ζ hζ hF U A l = x →
      ∃ a, frame x a = l

  smooth_test_memLp : ∀ s : KPFiniteCuspAtlas.genuineScalars F ζ hζ U,
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => s.val (z, A.representative i))) →
    HasCompactSupport (representative s) →
    MemLp (representative s) 2 (quotientMeasure F ζ hζ hF U A)

abbrev H (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :=
  Lp (V F ζ hζ U) 2 (quotientMeasure F ζ hζ hF U A)

abbrev HK (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (K : Set (X F ζ hζ U)) :=
  Lp (V F ζ hζ U) 2 ((quotientMeasure F ζ hζ hF U A).restrict K)

def restriction (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (K : Set (X F ζ hζ U)) :
    H F ζ hζ hF U A →L[ℂ] HK F ζ hζ hF U A K :=
  LpToLpRestrictCLM (X F ζ hζ U) (V F ζ hζ U) ℂ
    (quotientMeasure F ζ hζ hF U A) 2 K

theorem restriction_formula (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (K : Set (X F ζ hζ U)) (v : H F ζ hζ hF U A) :
    restriction F ζ hζ hF U A K v
      =ᵐ[(quotientMeasure F ζ hζ hF U A).restrict K] v :=
  LpToLpRestrictCLM_coeFn ℂ K v

theorem norm_restriction_le (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (K : Set (X F ζ hζ U)) (v : H F ζ hζ hF U A) :
    ‖restriction F ζ hζ hF U A K v‖ ≤ ‖v‖ :=
  norm_Lp_toLp_restrict_le K v

def core (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) : Set (H F ζ hζ hF U A) :=
  {v | ∃ s : KPFiniteCuspAtlas.genuineScalars F ζ hζ U,
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => s.val (z, A.representative i))) ∧
    HasCompactSupport (M.representative s) ∧
    (v : X F ζ hζ U → V F ζ hζ U) =ᵐ[quotientMeasure F ζ hζ hF U A]
      M.representative s}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cube (n : ℕ) (a : ℝ) : Set (E n) := {x | ∀ j, -a ≤ x j ∧ x j ≤ a}

structure Chart (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) where
  n : ℕ
  positive_n : 0 < n
  dimension : n = 3 * KPCuspLogShape.dimension F
  a : ℝ
  positive_a : 0 < a
  radius : ℝ
  positive_radius : 0 < radius
  closed_ball_in_cube : closure (Metric.ball (0 : E n) radius) ⊆ interior (cube n a)
  component : Fin A.componentCount
  center : KPFiniteCuspAtlas.SymmetricSpace F
  finite_stabilizer : Fintype (MulAction.stabilizer
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative component)) center)
  orthogonal : MulAction.stabilizer
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative component)) center →*
      (E n ≃ₗᵢ[ℝ] E n)
  extendedDomain : Set (E n)
  open_extendedDomain : IsOpen extendedDomain
  closed_ball_in_extension : closure (Metric.ball (0 : E n) radius) ⊆ extendedDomain
  invariant_extension : ∀ g, orthogonal g '' extendedDomain = extendedDomain
  coordinates : E n → KPFiniteCuspAtlas.SymmetricSpace F
  coordinates_center : coordinates 0 = center
  smooth_coordinates : ContDiffOn ℝ (⊤ : ℕ∞) coordinates extendedDomain
  coordinates_embedding : Topology.IsEmbedding (Set.restrict extendedDomain coordinates)
  coordinates_open : IsOpen (coordinates '' extendedDomain)
  smooth_inverse : ∃ inv : KPFiniteCuspAtlas.SymmetricSpace F → E n,
    ContDiffOn ℝ (⊤ : ℕ∞) inv (coordinates '' extendedDomain) ∧
    (∀ x ∈ extendedDomain, inv (coordinates x) = x)
  equivariance : ∀ g x, x ∈ extendedDomain →
    coordinates (orthogonal g x) =
      ((g.val : KPCuspArithmetic.PGL2 F) • coordinates x)

  separated : ∀ γ : KPCuspGenuineMonodromy.Component F ζ hζ U
      (A.representative component), ∀ x y,
    x ∈ extendedDomain → y ∈ extendedDomain →
    (γ : KPCuspArithmetic.PGL2 F) • coordinates x = coordinates y →
      γ ∈ MulAction.stabilizer _ center
  weight : E n → ℝ
  smooth_weight : ContDiffOn ℝ (⊤ : ℕ∞) weight extendedDomain
  invariant_weight : ∀ g x, x ∈ extendedDomain → weight (orthogonal g x) = weight x
  lower : ℝ
  upper : ℝ
  positive_lower : 0 < lower
  finite_bounds : ∀ x ∈ closure (Metric.ball (0 : E n) radius),
    lower ≤ weight x ∧ weight x ≤ upper

  coordinate_volume : Measure.map coordinates
    ((volume.restrict (Metric.ball (0 : E n) radius)).withDensity
      (fun x => ENNReal.ofReal (weight x))) =
    (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict
      (coordinates '' Metric.ball (0 : E n) radius)

attribute [instance] Chart.finite_stabilizer

abbrev Chart.G {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) :=
  MulAction.stabilizer (KPCuspGenuineMonodromy.Component F ζ hζ U
    (A.representative C.component)) C.center

def Chart.rho {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) : C.G F ζ hζ hF U →* ℂˣ :=
  (KPCuspGenuineMonodromy.chi F ζ hζ).comp
    ((A.line C.component).rho.comp (MulAction.stabilizer _ C.center).subtype)

theorem Chart.rho_unitary {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) (g : C.G F ζ hζ hF U) :
    ‖(C.rho F ζ hζ hF U g : ℂ)‖ = 1 := by
  exact (A.line C.component).unitary _

theorem Chart.section_equivariance {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A)
    (s : KPFiniteCuspAtlas.genuineScalars F ζ hζ U)
    (g : C.G F ζ hζ hF U) {x : E C.n} (hx : x ∈ C.extendedDomain) :
    s.val (C.coordinates (C.orthogonal g x), A.representative C.component) =
      (C.rho F ζ hζ hF U g : ℂ) *
        s.val (C.coordinates x, A.representative C.component) := by
  rw [C.equivariance g x hx]
  have h := (A.scalar_realization s C.component).property.2 g.val (C.coordinates x)
  simpa only [A.scalar_realization_formula, Chart.rho, MonoidHom.comp_apply,
    Subgroup.subtype_apply] using h

def Chart.toBase {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) (x : E C.n) : X F ζ hζ U :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative C.component)
    (KPCuspSiegel.projection F _ (C.coordinates x))

def Chart.toLine {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) (x : E C.n) (a : V F ζ hζ U) :
    Line F ζ hζ hF U A :=
  ⟨C.component, Quotient.mk _ (C.coordinates x, a)⟩

def Chart.lineRelation {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) :
    Setoid (Metric.ball (0 : E C.n) C.radius × V F ζ hζ U) :=
  Setoid.ker (fun p => C.toLine F ζ hζ hF U p.1.val p.2)

def Chart.O {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) : Set (X F ζ hζ U) :=
  C.toBase F ζ hζ hF U '' Metric.ball 0 C.radius

def Chart.relation {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) : Setoid (Metric.ball (0 : E C.n) C.radius) :=
  Setoid.ker (fun x => C.toBase F ζ hζ hF U x.val)

def Chart.average {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) (f : E C.n → ℂ) : E C.n → ℂ :=
  (Metric.ball 0 C.radius).indicator (fun x =>
    (Fintype.card (C.G F ζ hζ hF U) : ℂ)⁻¹ *
      ∑ g : C.G F ζ hζ hF U, ((C.rho F ζ hζ hF U g)⁻¹ : ℂˣ) *
        f (C.orthogonal g x))

def Chart.metricMatrix {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) (x : E C.n) : Matrix (Fin C.n) (Fin C.n) ℝ :=
  fun j k =>
    (KPArch.metric (KPCuspLogShape.dimension F) (C.coordinates x)
      (fderiv ℝ C.coordinates x (EuclideanSpace.single j 1 + EuclideanSpace.single k 1)) -
    KPArch.metric (KPCuspLogShape.dimension F) (C.coordinates x)
      (fderiv ℝ C.coordinates x (EuclideanSpace.single j 1)) -
    KPArch.metric (KPCuspLogShape.dimension F) (C.coordinates x)
      (fderiv ℝ C.coordinates x (EuclideanSpace.single k 1))) / 2

def Chart.energyMatrix {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) (x : E C.n) : Matrix (Fin C.n) (Fin C.n) ℝ :=
  (C.metricMatrix F ζ hζ hF U x)⁻¹

section ChartFacts

variable {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U} (C : Chart F ζ hζ hF U A)
theorem Chart.orthogonal_mem_ball (g : C.G F ζ hζ hF U) (x : E C.n) :
    C.orthogonal g x ∈ Metric.ball 0 C.radius ↔ x ∈ Metric.ball 0 C.radius := by
  simp only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
theorem Chart.average_eq_self (f : E C.n → ℂ)
    (heq : ∀ (g : C.G F ζ hζ hF U) x, x ∈ Metric.ball 0 C.radius →
      f (C.orthogonal g x) = (C.rho F ζ hζ hF U g : ℂ) * f x)
    {x : E C.n} (hx : x ∈ Metric.ball 0 C.radius) :
    C.average F ζ hζ hF U f x = f x := by
  rw [Chart.average, Set.indicator_of_mem hx]
  have hs : (∑ g : C.G F ζ hζ hF U,
      (((C.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) * f (C.orthogonal g x)) =
      (Fintype.card (C.G F ζ hζ hF U) : ℂ) * f x := by
    simp [heq _ _ hx, ← mul_assoc]
  rw [hs, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
theorem Chart.average_zero_outside (f : E C.n → ℂ)
    {x : E C.n} (hx : x ∉ Metric.ball 0 C.radius) :
    C.average F ζ hζ hF U f x = 0 := by
  exact Set.indicator_of_notMem hx _

theorem Chart.average_equivariant (f : E C.n → ℂ)
    (h : C.G F ζ hζ hF U) (x : E C.n) :
    C.average F ζ hζ hF U f (C.orthogonal h x) =
      (C.rho F ζ hζ hF U h : ℂ) * C.average F ζ hζ hF U f x := by
  by_cases hx : x ∈ Metric.ball 0 C.radius
  · rw [Chart.average, Set.indicator_of_mem ((C.orthogonal_mem_ball F ζ hζ hF U h x).mpr hx),
      Set.indicator_of_mem hx]
    have hs : (∑ g : C.G F ζ hζ hF U,
        (((C.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) * f (C.orthogonal g (C.orthogonal h x))) =
        (C.rho F ζ hζ hF U h : ℂ) *
        ∑ g : C.G F ζ hζ hF U,
          (((C.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) * f (C.orthogonal g x) := by
      rw [Finset.mul_sum]
      apply Fintype.sum_equiv (Equiv.mulRight h)
      intro g
      change (((C.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) *
        f (C.orthogonal g (C.orthogonal h x)) =
        (C.rho F ζ hζ hF U h : ℂ) *
          ((((C.rho F ζ hζ hF U (g * h))⁻¹ : ℂˣ) : ℂ) *
            f (C.orthogonal (g * h) x))
      simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val]
      have hn := Units.ne_zero (C.rho F ζ hζ hF U h)
      field_simp
    rw [hs]
    ring
  · rw [C.average_zero_outside F ζ hζ hF U f hx,
      C.average_zero_outside F ζ hζ hF U f
        (fun hh => hx ((C.orthogonal_mem_ball F ζ hζ hF U h x).mp hh)), mul_zero]

theorem Chart.average_idempotent (f : E C.n → ℂ) :
    C.average F ζ hζ hF U (C.average F ζ hζ hF U f) =
      C.average F ζ hζ hF U f := by
  funext x
  by_cases hx : x ∈ Metric.ball 0 C.radius
  · exact C.average_eq_self F ζ hζ hF U _
      (fun g y _ => C.average_equivariant F ζ hζ hF U f g y) hx
  · exact (C.average_zero_outside F ζ hζ hF U _ hx).trans
      (C.average_zero_outside F ζ hζ hF U _ hx).symm

theorem Chart.norm_average_le (f : E C.n → ℂ) (x : E C.n) :
    ‖C.average F ζ hζ hF U f x‖ ≤
      (Fintype.card (C.G F ζ hζ hF U) : ℝ)⁻¹ *
        ∑ g : C.G F ζ hζ hF U, ‖f (C.orthogonal g x)‖ := by
  by_cases hx : x ∈ Metric.ball 0 C.radius
  · rw [Chart.average, Set.indicator_of_mem hx, norm_mul, norm_inv,
      Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc
      _ ≤ ∑ g : C.G F ζ hζ hF U,
          ‖(((C.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) * f (C.orthogonal g x)‖ :=
        norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv,
          C.rho_unitary F ζ hζ hF U g, inv_one, one_mul]
  · rw [C.average_zero_outside F ζ hζ hF U f hx, norm_zero]
    positivity
theorem Chart.invariant_ball :
    ∀ g : C.G F ζ hζ hF U,
      C.orthogonal g '' Metric.ball 0 C.radius = Metric.ball 0 C.radius := by
  intro g
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (C.orthogonal_mem_ball F ζ hζ hF U g y).mpr hy
  · intro hx
    refine ⟨(C.orthogonal g).symm x, ?_, (C.orthogonal g).apply_symm_apply x⟩
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      using hx

theorem Chart.toBase_invariant (g : C.G F ζ hζ hF U) (x : E C.n)
    (hx : x ∈ C.extendedDomain) :
    C.toBase F ζ hζ hF U (C.orthogonal g x) = C.toBase F ζ hζ hF U x := by
  unfold Chart.toBase
  rw [C.equivariance g x hx]
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative C.component))
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  exact MulAction.mem_orbit_iff.mpr ⟨g.val, rfl⟩

theorem Chart.orbit_relation (x y : Metric.ball (0 : E C.n) C.radius) :
    (C.relation F ζ hζ hF U).r x y ↔
      ∃ g : C.G F ζ hζ hF U, C.orthogonal g x.val = y.val := by
  have hx : x.val ∈ C.extendedDomain :=
    C.closed_ball_in_extension (subset_closure x.property)
  have hy : y.val ∈ C.extendedDomain :=
    C.closed_ball_in_extension (subset_closure y.property)
  constructor
  · intro h
    change C.toBase F ζ hζ hF U x.val = C.toBase F ζ hζ hF U y.val at h
    have hb : KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component))
        (C.coordinates x.val) =
        KPCuspSiegel.projection F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component))
          (C.coordinates y.val) := by
      have he := A.components.injective
        ((A.components_formula _ _).trans (h.trans (A.components_formula _ _).symm))
      exact eq_of_heq (Sigma.mk.inj he).2
    have ho := MulAction.orbitRel_apply.mp (Quotient.exact hb)
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp ho
    have hγ' : ((γ⁻¹ : KPCuspGenuineMonodromy.Component F ζ hζ U
        (A.representative C.component)) : KPCuspArithmetic.PGL2 F) •
        C.coordinates x.val = C.coordinates y.val := by
      change γ⁻¹ • C.coordinates x.val = C.coordinates y.val
      rw [← hγ]
      simp
    have hstab : γ⁻¹ ∈ MulAction.stabilizer _ C.center :=
      C.separated γ⁻¹ x.val y.val hx hy hγ'
    let g : C.G F ζ hζ hF U := ⟨γ⁻¹, hstab⟩
    have hgx : C.orthogonal g x.val ∈ C.extendedDomain := by
      rw [← C.invariant_extension g]
      exact ⟨x.val, hx, rfl⟩
    refine ⟨g, ?_⟩
    apply congrArg Subtype.val
      (C.coordinates_embedding.injective (a₁ := ⟨C.orthogonal g x.val, hgx⟩)
        (a₂ := ⟨y.val, hy⟩) ?_)
    change C.coordinates (C.orthogonal g x.val) = C.coordinates y.val
    rw [C.equivariance g x.val hx]
    exact hγ'
  · rintro ⟨g, h⟩
    change C.toBase F ζ hζ hF U x.val = C.toBase F ζ hζ hF U y.val
    rw [← h]
    exact (C.toBase_invariant F ζ hζ hF U g x.val hx).symm
theorem Chart.lineBase_toLine (x : E C.n) (a : V F ζ hζ U) :
    lineBase F ζ hζ hF U A (C.toLine F ζ hζ hF U x a) =
      C.toBase F ζ hζ hF U x := rfl

theorem Chart.toLine_equivariant (g : C.G F ζ hζ hF U) (x : E C.n)
    (hx : x ∈ C.extendedDomain) (a b : V F ζ hζ U)
    (hab : (b : ℂ) = (C.rho F ζ hζ hF U g : ℂ) * (a : ℂ)) :
    C.toLine F ζ hζ hF U (C.orthogonal g x) b =
      C.toLine F ζ hζ hF U x a := by
  apply congrArg (Sigma.mk C.component)
  apply Eq.symm
  apply Quotient.sound
  exact ⟨g.val, C.equivariance g x hx, hab⟩

theorem Chart.line_orbit_relation (x y : Metric.ball (0 : E C.n) C.radius)
    (a b : V F ζ hζ U) :
    (C.lineRelation F ζ hζ hF U).r (x,a) (y,b) ↔
      ∃ g : C.G F ζ hζ hF U,
        C.orthogonal g x.val = y.val ∧
        (b : ℂ) = (C.rho F ζ hζ hF U g : ℂ) * (a : ℂ) := by
  have hx : x.val ∈ C.extendedDomain :=
    C.closed_ball_in_extension (subset_closure x.property)
  have hy : y.val ∈ C.extendedDomain :=
    C.closed_ball_in_extension (subset_closure y.property)
  constructor
  · intro h
    change C.toLine F ζ hζ hF U x.val a = C.toLine F ζ hζ hF U y.val b at h
    have hl : Quotient.mk (KPCuspGenuineMonodromy.flatLineRelation F ζ hζ U
        (A.representative C.component) (A.line C.component).rho) (C.coordinates x.val, a) =
        Quotient.mk _ (C.coordinates y.val, b) :=
      eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨γ, hγ, hab⟩ := Quotient.exact hl
    have hstab := C.separated γ x.val y.val hx hy hγ.symm
    let g : C.G F ζ hζ hF U := ⟨γ, hstab⟩
    refine ⟨g, ?_, hab⟩
    have hgx : C.orthogonal g x.val ∈ C.extendedDomain := by
      rw [← C.invariant_extension g]
      exact ⟨x.val, hx, rfl⟩
    apply congrArg Subtype.val
      (C.coordinates_embedding.injective (a₁ := ⟨C.orthogonal g x.val, hgx⟩)
        (a₂ := ⟨y.val, hy⟩) ?_)
    change C.coordinates (C.orthogonal g x.val) = C.coordinates y.val
    rw [C.equivariance g x.val hx]
    exact hγ.symm
  · rintro ⟨g, hxy, hab⟩
    change C.toLine F ζ hζ hF U x.val a = C.toLine F ζ hζ hF U y.val b
    rw [← hxy]
    exact (C.toLine_equivariant F ζ hζ hF U g x.val hx a b hab).symm

theorem Chart.line_chart_surjective (l : Line F ζ hζ hF U A)
    (hl : lineBase F ζ hζ hF U A l ∈ C.O F ζ hζ hF U) :
    ∃ (x : Metric.ball (0 : E C.n) C.radius) (a : V F ζ hζ U),
      C.toLine F ζ hζ hF U x.val a = l := by
  obtain ⟨x, hx, hxl⟩ := hl
  obtain ⟨j, l⟩ := l
  induction l using Quotient.inductionOn with
  | h p =>
    have he : (⟨C.component, KPCuspSiegel.projection F _ (C.coordinates x)⟩ :
        Σ i : Fin A.componentCount, KPCuspSiegel.OrbitQuotient F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))) =
        ⟨j, KPCuspSiegel.projection F _ p.1⟩ := by
      apply A.components.injective
      simpa only [A.components_formula, Chart.toBase, lineBase, Quotient.lift_mk] using hxl
    have hj : C.component = j := (Sigma.mk.inj he).1
    subst j
    have hb := eq_of_heq (Sigma.mk.inj he).2
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact hb))
    let a : V F ζ hζ U :=
      (KPCuspGenuineMonodromy.chi F ζ hζ ((A.line C.component).rho γ) : ℂ) • p.2
    refine ⟨⟨x, hx⟩, a, ?_⟩
    apply congrArg (Sigma.mk C.component)
    apply Eq.symm
    apply Quotient.sound
    refine ⟨γ, ?_, rfl⟩
    exact hγ.symm

theorem Chart.coordinates_open_embedding :
    IsOpenEmbedding (Set.restrict C.extendedDomain C.coordinates) := by
  refine ⟨C.coordinates_embedding, ?_⟩
  convert C.coordinates_open using 1
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
theorem Chart.coordinates_ball_open_map :
    IsOpenMap (Set.restrict (Metric.ball (0 : E C.n) C.radius) C.coordinates) := by
  let inc : Metric.ball (0 : E C.n) C.radius → C.extendedDomain := fun x =>
    ⟨x.val, C.closed_ball_in_extension (subset_closure x.property)⟩
  have ho : IsOpenMap inc := by
    exact (Metric.isOpen_ball.isOpenMap_subtype_val).subtype_mk _
  exact (Chart.coordinates_open_embedding F ζ hζ hF U C).isOpenMap.comp ho
theorem Chart.toBase_ball_open_map :
    IsOpenMap (Set.restrict (Metric.ball (0 : E C.n) C.radius) (C.toBase F ζ hζ hF U)) := by
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component)
  letI : ContinuousConstSMul Γ (KPFiniteCuspAtlas.SymmetricSpace F) :=
    ⟨fun g => KPCuspSiegel.continuous_action F g.val⟩
  have hq : IsOpenMap (KPCuspSiegel.projection F Γ) := isOpenMap_quotient_mk'_mul
  have hc : IsOpenMap (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative C.component)) := by
    have hh := A.components.isOpenMap.comp (isOpenMap_sigmaMk (i := C.component))
    simpa only [Function.comp_def, A.components_formula] using hh
  exact hc.comp (hq.comp (Chart.coordinates_ball_open_map F ζ hζ hF U C))
theorem Chart.open_image : IsOpen (C.O F ζ hζ hF U) := by
  have ho := (Chart.toBase_ball_open_map F ζ hζ hF U C).isOpen_range
  convert ho using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨x.val, x.property, rfl⟩
theorem Chart.toBase_ball_continuous :
    Continuous (Set.restrict (Metric.ball (0 : E C.n) C.radius) (C.toBase F ζ hζ hF U)) := by
  let inc : Metric.ball (0 : E C.n) C.radius → C.extendedDomain := fun x =>
    ⟨x.val, C.closed_ball_in_extension (subset_closure x.property)⟩
  have hi : Continuous inc := continuous_subtype_val.subtype_mk _
  have hc : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative C.component)) := by
    have hh := A.components.continuous.comp (continuous_sigmaMk (i := C.component))
    simpa only [Function.comp_def, A.components_formula] using hh
  exact hc.comp (continuous_quot_mk.comp (C.coordinates_embedding.continuous.comp hi))
def Chart.quotientChart : Quotient (C.relation F ζ hζ hF U) ≃ₜ C.O F ζ hζ hF U := by
  let f : Metric.ball (0 : E C.n) C.radius → C.O F ζ hζ hF U :=
    fun x => ⟨C.toBase F ζ hζ hF U x.val, Set.mem_image_of_mem _ x.property⟩
  have ho : IsOpenMap f := (Chart.toBase_ball_open_map F ζ hζ hF U C).subtype_mk _
  have hc : Continuous f := (Chart.toBase_ball_continuous F ζ hζ hF U C).subtype_mk _
  have hs : Function.Surjective f := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have he : C.relation F ζ hζ hF U = Setoid.ker f := by
    ext x y
    change (f x).val = (f y).val ↔ f x = f y
    exact Subtype.ext_iff.symm
  exact (Homeomorph.Quotient.congrRight (fun x y => by rw [he])).trans
    (Topology.IsQuotientMap.homeomorph (f := ⟨f, hc⟩) (ho.isQuotientMap hc hs))
theorem Chart.quotientChart_formula (x : Metric.ball (0 : E C.n) C.radius) :
    (Chart.quotientChart F ζ hζ hF U C (Quotient.mk _ x)).val =
      C.toBase F ζ hζ hF U x.val := by
  rfl

theorem Chart.measurePreserving_ball (g : C.G F ζ hζ hF U) :
    MeasurePreserving (C.orthogonal g)
      (volume.restrict (Metric.ball (0 : E C.n) C.radius))
      (volume.restrict (Metric.ball (0 : E C.n) C.radius)) := by
  have he : (C.orthogonal g) ⁻¹' Metric.ball (0 : E C.n) C.radius =
      Metric.ball (0 : E C.n) C.radius := by
    ext x
    exact C.orthogonal_mem_ball F ζ hζ hF U g x
  have hm : MeasurePreserving (C.orthogonal g) (volume : Measure (E C.n)) volume :=
    LinearIsometryEquiv.measurePreserving (C.orthogonal g)
  have hr := hm.restrict_preimage (s := Metric.ball (0 : E C.n) C.radius)
    Metric.isOpen_ball.measurableSet
  rw [he] at hr
  exact hr

def Chart.orthogonalPullback (g : C.G F ζ hζ hF U) :
    Lp ℂ 2 (volume.restrict (Metric.ball (0 : E C.n) C.radius)) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Metric.ball (0 : E C.n) C.radius)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (C.orthogonal g)
    (Chart.measurePreserving_ball F ζ hζ hF U C g)

def Chart.averageLp :
    Lp ℂ 2 (volume.restrict (Metric.ball (0 : E C.n) C.radius)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Metric.ball (0 : E C.n) C.radius)) :=
  (Fintype.card (C.G F ζ hζ hF U) : ℂ)⁻¹ •
    ∑ g : C.G F ζ hζ hF U, (((C.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) •
      (Chart.orthogonalPullback F ζ hζ hF U C g).toContinuousLinearMap
theorem Chart.norm_averageLp_le
    (f : Lp ℂ 2 (volume.restrict (Metric.ball (0 : E C.n) C.radius))) :
    ‖Chart.averageLp F ζ hζ hF U C f‖ ≤ ‖f‖ := by
  simp only [Chart.averageLp, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card (C.G F ζ hζ hF U) : ℝ)⁻¹ *
        ∑ g : C.G F ζ hζ hF U,
          ‖((((C.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ) •
            (Chart.orthogonalPullback F ζ hζ hF U C g).toContinuousLinearMap f)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (Fintype.card (C.G F ζ hζ hF U) : ℝ)⁻¹ *
        ((Fintype.card (C.G F ζ hζ hF U) : ℝ) * ‖f‖) := by
      congr 1
      simp only [norm_smul, Units.val_inv_eq_inv_val, norm_inv,
        C.rho_unitary F ζ hζ hF U, inv_one, one_mul,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ‖f‖ := by
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
theorem Chart.averageLp_formula
    (f : Lp ℂ 2 (volume.restrict (Metric.ball (0 : E C.n) C.radius))) :
    Chart.averageLp F ζ hζ hF U C f =ᵐ[volume.restrict (Metric.ball (0 : E C.n) C.radius)]
      C.average F ζ hζ hF U f := by
  let b : C.G F ζ hζ hF U → ℂ := fun g => (((C.rho F ζ hζ hF U g)⁻¹ : ℂˣ) : ℂ)
  let p := fun g : C.G F ζ hζ hF U => Chart.orthogonalPullback F ζ hζ hF U C g f
  have hp : ∀ g, (p g : E C.n → ℂ) =ᵐ[volume.restrict (Metric.ball (0 : E C.n) C.radius)]
      fun x => f (C.orthogonal g x) := fun g =>
    Lp.coeFn_compMeasurePreserving f (Chart.measurePreserving_ball F ζ hζ hF U C g)
  have hb : ∀ g, ((b g • p g : Lp ℂ 2 (volume.restrict (Metric.ball (0 : E C.n) C.radius))) : E C.n → ℂ)
      =ᵐ[volume.restrict (Metric.ball (0 : E C.n) C.radius)]
        fun x => b g * f (C.orthogonal g x) := by
    intro g
    exact (Lp.coeFn_smul (b g) (p g)).trans ((hp g).const_smul (b g))
  have hsum := Lp.coeFn_finsetSum Finset.univ (fun g => b g • p g)
  have hs := hsum.trans (eventuallyEq_sum fun g _ => hb g)
  have hout := (Lp.coeFn_smul (Fintype.card (C.G F ζ hζ hF U) : ℂ)⁻¹
    (∑ g, b g • p g)).trans (hs.const_smul _)
  filter_upwards [hout, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hball
  simpa only [Chart.averageLp, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, Chart.average, Set.indicator_of_mem hball,
    b, p, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hx
theorem Chart.average_congr_ae {f k : E C.n → ℂ}
    (hfk : f =ᵐ[volume.restrict (Metric.ball (0 : E C.n) C.radius)] k) :
    C.average F ζ hζ hF U f =ᵐ[volume.restrict (Metric.ball (0 : E C.n) C.radius)]
      C.average F ζ hζ hF U k := by
  have hg : ∀ g : C.G F ζ hζ hF U,
      (fun x => f (C.orthogonal g x)) =ᵐ[volume.restrict (Metric.ball (0 : E C.n) C.radius)]
        fun x => k (C.orthogonal g x) := fun g =>
    (Chart.measurePreserving_ball F ζ hζ hF U C g).quasiMeasurePreserving.ae_eq_comp hfk
  filter_upwards [Filter.eventually_all.mpr hg] with x hx
  by_cases hball : x ∈ Metric.ball (0 : E C.n) C.radius
  · simp only [Chart.average, Set.indicator_of_mem hball]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [hx g]
  · simp only [Chart.average, Set.indicator_of_notMem hball]
theorem Chart.averageLp_idempotent :
    (Chart.averageLp F ζ hζ hF U C).comp (Chart.averageLp F ζ hζ hF U C) =
      Chart.averageLp F ζ hζ hF U C := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (Chart.averageLp_formula F ζ hζ hF U C _).trans
    ((Chart.average_congr_ae F ζ hζ hF U C (Chart.averageLp_formula F ζ hζ hF U C f)).trans
      (by simpa only [C.average_idempotent F ζ hζ hF U f] using
        (Chart.averageLp_formula F ζ hζ hF U C f).symm))
theorem Chart.opNorm_averageLp_le : ‖Chart.averageLp F ζ hζ hF U C‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using Chart.norm_averageLp_le F ζ hζ hF U C f

theorem Chart.smooth_cutoff_section (ψ : E C.n → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ Metric.ball (0 : E C.n) C.radius)
    (s : KPFiniteCuspAtlas.genuineScalars F ζ hζ U)
    (hs : ContDiff ℝ (⊤ : ℕ∞) (fun z => s.val (z, A.representative C.component))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ x • s.val (C.coordinates x, A.representative C.component)) ∧
      HasCompactSupport (fun x => ψ x • s.val (C.coordinates x, A.representative C.component)) ∧
      tsupport (fun x => ψ x • s.val (C.coordinates x, A.representative C.component)) ⊆
        interior (cube C.n C.a) := by
  let f := fun x => ψ x • s.val (C.coordinates x, A.representative C.component)
  have ht : tsupport f ⊆ tsupport ψ := tsupport_smul_subset_left ψ _
  refine ⟨?_, hc.smul_right, ht.trans (hsupp.trans (subset_closure.trans C.closed_ball_in_cube))⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · have he : x ∈ C.extendedDomain := C.closed_ball_in_extension (subset_closure (hsupp hx))
    exact (hψ.contDiffAt).smul
      (hs.contDiffAt.comp x (C.smooth_coordinates.contDiffAt (C.open_extendedDomain.mem_nhds he)))
  · have hz : ψ =ᶠ[nhds x] 0 := by
      exact notMem_tsupport_iff_eventuallyEq.mp hx
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp only [f, hy, Pi.zero_apply, zero_smul]

end ChartFacts

theorem cutoff_derivative_bounds {n : ℕ} {f : E n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧
      ∀ k x, ‖iteratedFDeriv ℝ k f x‖ ≤ B k := by
  choose B hB hbound using hc.exists_bound_iteratedFDeriv hf
  exact ⟨B, hB, fun k x => hbound k k le_rfl x⟩

structure Localizers (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) (K : Set (X F ζ hζ U)) where
  count : ℕ
  empty_case : K = ∅ → count = 0
  chart : Fin count → Chart F ζ hζ hF U A
  open_image : ∀ i, IsOpen ((chart i).O F ζ hζ hF U)
  quotient_chart : ∀ i, Quotient ((chart i).relation F ζ hζ hF U) ≃ₜ
    ((chart i).O F ζ hζ hF U)
  quotient_chart_formula : ∀ i (x : Metric.ball (0 : E (chart i).n) (chart i).radius),
    (quotient_chart i (Quotient.mk _ x)).val = (chart i).toBase F ζ hζ hF U x.val
  orbit_relation : ∀ i (x y : Metric.ball (0 : E (chart i).n) (chart i).radius),
    ((chart i).relation F ζ hζ hF U).r x y ↔
      ∃ g : (chart i).G F ζ hζ hF U, (chart i).orthogonal g x.val = y.val

  line_orbit_relation : ∀ i (x y : Metric.ball (0 : E (chart i).n) (chart i).radius)
      (a b : V F ζ hζ U),
    ((chart i).lineRelation F ζ hζ hF U).r (x,a) (y,b) ↔
      ∃ g : (chart i).G F ζ hζ hF U,
        (chart i).orthogonal g x.val = y.val ∧
        (b : ℂ) = ((chart i).rho F ζ hζ hF U g : ℂ) * (a : ℂ)
  line_chart_surjective : ∀ i (l : Line F ζ hζ hF U A),
    lineBase F ζ hζ hF U A l ∈ (chart i).O F ζ hζ hF U →
      ∃ (x : Metric.ball (0 : E (chart i).n) (chart i).radius) (a : V F ζ hζ U),
        (chart i).toLine F ζ hζ hF U x.val a = l
  invariant_ball : ∀ i (g : (chart i).G F ζ hζ hF U),
    (chart i).orthogonal g '' Metric.ball 0 (chart i).radius =
      Metric.ball 0 (chart i).radius
  unitary_character : ∀ i (g : (chart i).G F ζ hζ hF U),
    ‖((chart i).rho F ζ hζ hF U g : ℂ)‖ = 1

  section_equivariance : ∀ i (s : KPFiniteCuspAtlas.genuineScalars F ζ hζ U)
      (g : (chart i).G F ζ hζ hF U) x, x ∈ (chart i).extendedDomain →
    s.val ((chart i).coordinates ((chart i).orthogonal g x),
      A.representative (chart i).component) =
    ((chart i).rho F ζ hζ hF U g : ℂ) *
      s.val ((chart i).coordinates x, A.representative (chart i).component)

  chart_measure : ∀ i, Measure.map ((chart i).toBase F ζ hζ hF U)
    ((Fintype.card ((chart i).G F ζ hζ hF U) : ℝ≥0∞)⁻¹ •
      (volume.restrict (Metric.ball 0 (chart i).radius)).withDensity
        (fun x => ENNReal.ofReal ((chart i).weight x))) =
    (quotientMeasure F ζ hζ hF U A).restrict ((chart i).O F ζ hζ hF U)
  ellipticity : Fin count → ℝ
  positive_ellipticity : ∀ i, 0 < ellipticity i
  uniform_ellipticity : ∀ i x, x ∈ closure (Metric.ball (0 : E (chart i).n) (chart i).radius) →
    ∀ ξ : E (chart i).n,
      ellipticity i * ‖ξ‖ ^ 2 ≤
        ∑ j, ∑ k, (chart i).energyMatrix F ζ hζ hF U x j k * ξ j * ξ k
  phi : Fin count → X F ζ hζ U → ℝ
  nonnegative_phi : ∀ i x, 0 ≤ phi i x
  compact_phi : ∀ i, HasCompactSupport (phi i)
  support_phi : ∀ i, tsupport (phi i) ⊆ (chart i).O F ζ hζ hF U
  smooth_phi : ∀ i j, ContDiff ℝ (⊤ : ℕ∞)
    (fun z => phi i (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j)
      (KPCuspSiegel.projection F _ z)))
  neighborhood : Set (X F ζ hζ U)
  open_neighborhood : IsOpen neighborhood
  covers_compact : K ⊆ neighborhood
  partition : ∀ x ∈ neighborhood, ∑ i, phi i x = 1

  cutoff : ∀ i, E (chart i).n → ℝ
  cutoff_formula : ∀ i, cutoff i =
    (Metric.ball 0 (chart i).radius).indicator
      (fun x => phi i ((chart i).toBase F ζ hζ hF U x))
  smooth_cutoff : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (cutoff i)
  compact_cutoff : ∀ i, HasCompactSupport (cutoff i)
  support_cutoff : ∀ i, tsupport (cutoff i) ⊆ Metric.ball 0 (chart i).radius
  invariant_cutoff : ∀ i (g : (chart i).G F ζ hζ hF U) x,
    cutoff i ((chart i).orthogonal g x) = cutoff i x
  derivativeBound : Fin count → ℕ → ℝ
  nonnegative_derivativeBound : ∀ i k, 0 ≤ derivativeBound i k
  derivative_bounds : ∀ i k x, x ∈ tsupport (cutoff i) →
    ‖iteratedFDeriv ℝ k (cutoff i) x‖ ≤ derivativeBound i k

  phase : ∀ i, E (chart i).n → ℂˣ
  measurable_phase : ∀ i, Measurable (phase i)
  unitary_phase : ∀ i x, ‖(phase i x : ℂ)‖ = 1
  frame_comparison : ∀ i (s : KPFiniteCuspAtlas.genuineScalars F ζ hζ U),
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 (chart i).radius),
      s.val ((chart i).coordinates x, A.representative (chart i).component) =
        (phase i x : ℂ) * (M.representative s ((chart i).toBase F ζ hζ hF U x) : ℂ)
  restriction : H F ζ hζ hF U A →L[ℂ] HK F ζ hζ hF U A K
  restriction_formula : ∀ v,
    restriction v =ᵐ[(quotientMeasure F ζ hζ hF U A).restrict K] v
  T : ∀ i, H F ζ hζ hF U A →L[ℂ]
    Lp ℂ 2 (volume.restrict (cube (chart i).n (chart i).a))
  T_formula : ∀ i v,
    T i v =ᵐ[volume.restrict (cube (chart i).n (chart i).a)]
      (Metric.ball 0 (chart i).radius).indicator (fun x =>
        (phi i ((chart i).toBase F ζ hζ hF U x) : ℂ) * (phase i x : ℂ) *
          (v ((chart i).toBase F ζ hζ hF U x) : ℂ))
  R : ∀ i, Lp ℂ 2 (volume.restrict (cube (chart i).n (chart i).a)) →L[ℂ]
    HK F ζ hζ hF U A K

  R_formula : ∀ i f,
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 (chart i).radius),
      (chart i).toBase F ζ hζ hF U x ∈ K →
      R i f ((chart i).toBase F ζ hζ hF U x) =
        (V F ζ hζ U).orthogonalProjectionOnto
          (((phase i x)⁻¹ : ℂˣ) * (chart i).average F ζ hζ hF U f x)
  R_zero_extension : ∀ i f,
    ∀ᵐ x ∂(quotientMeasure F ζ hζ hF U A).restrict K,
      x ∉ (chart i).O F ζ hζ hF U → R i f x = 0
  reconstruction : ∀ v, restriction v = ∑ i, R i (T i v)
  smooth_core_image : ∀ i v, v ∈ core F ζ hζ hF U A M →
    ∃ f : E (chart i).n → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ interior (cube (chart i).n (chart i).a) ∧
      T i v =ᵐ[volume.restrict (cube (chart i).n (chart i).a)] f

def emptyLocalizers (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) :
    Localizers F ζ hζ hF U A M ∅ := by
  refine { count := 0
           chart := Fin.elim0
           neighborhood := ∅
           restriction := 0
           empty_case := fun _ => rfl
           open_neighborhood := isOpen_empty
           covers_compact := Set.Subset.rfl
           partition := by intro x hx; exact False.elim hx
           restriction_formula := by intro v; simp only [Measure.restrict_empty, ae_zero]; exact Filter.eventually_bot
           reconstruction := by intro v; simp
           open_image := by intro i; exact Fin.elim0 i
           quotient_chart := by intro i; exact Fin.elim0 i
           quotient_chart_formula := by intro i; exact Fin.elim0 i
           orbit_relation := by intro i; exact Fin.elim0 i
           line_orbit_relation := by intro i; exact Fin.elim0 i
           line_chart_surjective := by intro i; exact Fin.elim0 i
           invariant_ball := by intro i; exact Fin.elim0 i
           unitary_character := by intro i; exact Fin.elim0 i
           section_equivariance := by intro i; exact Fin.elim0 i
           chart_measure := by intro i; exact Fin.elim0 i
           ellipticity := by intro i; exact Fin.elim0 i
           positive_ellipticity := by intro i; exact Fin.elim0 i
           uniform_ellipticity := by intro i; exact Fin.elim0 i
           phi := by intro i; exact Fin.elim0 i
           nonnegative_phi := by intro i; exact Fin.elim0 i
           compact_phi := by intro i; exact Fin.elim0 i
           support_phi := by intro i; exact Fin.elim0 i
           smooth_phi := by intro i; exact Fin.elim0 i
           cutoff := by intro i; exact Fin.elim0 i
           cutoff_formula := by intro i; exact Fin.elim0 i
           smooth_cutoff := by intro i; exact Fin.elim0 i
           compact_cutoff := by intro i; exact Fin.elim0 i
           support_cutoff := by intro i; exact Fin.elim0 i
           invariant_cutoff := by intro i; exact Fin.elim0 i
           derivativeBound := by intro i; exact Fin.elim0 i
           nonnegative_derivativeBound := by intro i; exact Fin.elim0 i
           derivative_bounds := by intro i; exact Fin.elim0 i
           phase := by intro i; exact Fin.elim0 i
           measurable_phase := by intro i; exact Fin.elim0 i
           unitary_phase := by intro i; exact Fin.elim0 i
           frame_comparison := by intro i; exact Fin.elim0 i
           T := by intro i; exact Fin.elim0 i
           T_formula := by intro i; exact Fin.elim0 i
           R := by intro i; exact Fin.elim0 i
           R_formula := by intro i; exact Fin.elim0 i
           R_zero_extension := by intro i; exact Fin.elim0 i
           smooth_core_image := by intro i; exact Fin.elim0 i }

theorem nonempty_localizers_empty (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) :
    Nonempty (Localizers F ζ hζ hF U A M ∅) :=
  ⟨emptyLocalizers F ζ hζ hF U A M⟩

 def ofRawRealization (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : CoreChartLocalizers.Realization F ζ hζ hF U A) :
    Realization F ζ hζ hF U A :=
  { component := M.component
    lift := M.lift
    measurable_component := M.measurable_component
    measurable_lift := M.measurable_lift
    lift_formula := M.lift_formula
    lift_in_domain := M.lift_in_domain
    free_ae := M.free_ae
    representative := M.representative
    section_formula := M.section_formula
    frame := M.frame
    frame_formula := M.frame_formula
    frame_base := M.frame_base
    frame_injective_ae := M.frame_injective_ae
    frame_surjective_ae := M.frame_surjective_ae
    smooth_test_memLp := M.smooth_test_memLp }

 def ofRawChart (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : CoreChartLocalizers.Chart F ζ hζ hF U A) :
    Chart F ζ hζ hF U A :=
  { n := C.n
    positive_n := C.positive_n
    dimension := C.dimension
    a := C.a
    positive_a := C.positive_a
    radius := C.radius
    positive_radius := C.positive_radius
    closed_ball_in_cube := C.closed_ball_in_cube
    component := C.component
    center := C.center
    finite_stabilizer := C.finite_stabilizer
    orthogonal := C.orthogonal
    extendedDomain := C.extendedDomain
    open_extendedDomain := C.open_extendedDomain
    closed_ball_in_extension := C.closed_ball_in_extension
    invariant_extension := C.invariant_extension
    coordinates := C.coordinates
    coordinates_center := C.coordinates_center
    smooth_coordinates := C.smooth_coordinates
    coordinates_embedding := C.coordinates_embedding
    coordinates_open := C.coordinates_open
    smooth_inverse := C.smooth_inverse
    equivariance := C.equivariance
    separated := C.separated
    weight := C.weight
    smooth_weight := C.smooth_weight
    invariant_weight := C.invariant_weight
    lower := C.lower
    upper := C.upper
    positive_lower := C.positive_lower
    finite_bounds := C.finite_bounds
    coordinate_volume := C.coordinate_volume }

 def ofRawLocalizers (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : CoreChartLocalizers.Realization F ζ hζ hF U A)
    {K : Set (X F ζ hζ U)} (hK : MeasurableSet K)
    (C : CoreChartLocalizers.FiniteCutoffs F ζ hζ hF U A K)
    (P : CoreChartLocalizers.FrameComparison F ζ hζ hF U A M C)
    (B : CoreChartLocalizers.LocalOperators F ζ hζ hF U A M C P) :
    Localizers F ζ hζ hF U A (ofRawRealization F ζ hζ hF U A M) K := by
  choose D hD hbound using fun i =>
    cutoff_derivative_bounds (C.smooth_cutoff i) (C.compact_cutoff i)
  refine {
    count := C.count
    chart := fun i => ofRawChart F ζ hζ hF U A (C.chart i)
    empty_case := C.empty_case
    open_image := fun i => Chart.open_image F ζ hζ hF U _
    quotient_chart := fun i => Chart.quotientChart F ζ hζ hF U _
    quotient_chart_formula := fun i x => Chart.quotientChart_formula F ζ hζ hF U _ x
    orbit_relation := fun i x y => Chart.orbit_relation F ζ hζ hF U _ x y
    line_orbit_relation := fun i x y a b => Chart.line_orbit_relation F ζ hζ hF U _ x y a b
    line_chart_surjective := fun i l hl => Chart.line_chart_surjective F ζ hζ hF U _ l hl
    invariant_ball := fun i => Chart.invariant_ball F ζ hζ hF U _
    unitary_character := fun i => Chart.rho_unitary F ζ hζ hF U _
    section_equivariance := fun i s g x hx => Chart.section_equivariance F ζ hζ hF U _ s g hx
    chart_measure := C.chart_measure
    ellipticity := C.ellipticity
    positive_ellipticity := C.positive_ellipticity
    uniform_ellipticity := C.uniform_ellipticity
    phi := C.phi
    nonnegative_phi := C.nonnegative_phi
    compact_phi := C.compact_phi
    support_phi := C.support_phi
    smooth_phi := C.smooth_phi
    neighborhood := C.neighborhood
    open_neighborhood := C.open_neighborhood
    covers_compact := C.covers_compact
    partition := C.partition
    cutoff := C.cutoff
    cutoff_formula := C.cutoff_formula
    smooth_cutoff := C.smooth_cutoff
    compact_cutoff := C.compact_cutoff
    support_cutoff := C.support_cutoff
    invariant_cutoff := C.invariant_cutoff
    derivativeBound := D
    nonnegative_derivativeBound := hD
    derivative_bounds := fun i k x _ => hbound i k x
    phase := P.phase
    measurable_phase := P.measurable_phase
    unitary_phase := P.unitary_phase
    frame_comparison := P.frame_comparison
    restriction := restriction F ζ hζ hF U A K
    restriction_formula := restriction_formula F ζ hζ hF U A K
    T := B.T
    T_formula := B.T_formula
    R := B.R
    R_formula := B.R_formula
    R_zero_extension := B.R_zero_extension
    smooth_core_image := B.smooth_core_image
    reconstruction := CoreChartLocalizers.local_reconstruction F ζ hζ hF U A M hK C P B }

theorem actual_realization_and_localizers
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    ∃ M : Realization F ζ hζ hF U A,
      ∀ K : Set (X F ζ hζ U), IsCompact K →
        Nonempty (Localizers F ζ hζ hF U A M K) := by
  obtain ⟨M⟩ := CoreChartLocalizers.measurable_realization F ζ hζ hF U A
  refine ⟨ofRawRealization F ζ hζ hF U A M, ?_⟩
  intro K hK
  letI : BorelSpace (X F ζ hζ U) := ⟨rfl⟩
  letI : T2Space (X F ζ hζ U) :=
    CoreChartLocalizers.quotient_hausdorff F ζ hζ hF U A
  obtain ⟨C⟩ := CoreChartLocalizers.finite_cutoffs F ζ hζ hF U A K hK
  obtain ⟨P⟩ := CoreChartLocalizers.frame_comparison F ζ hζ hF U A M C
  obtain ⟨B⟩ := CoreChartLocalizers.bounded_local_operators F ζ hζ hF U A M
    hK.measurableSet C P
  exact ⟨ofRawLocalizers F ζ hζ hF U A M hK.measurableSet C P B⟩

end KPCoreChartLocalizers

theorem kp_cont_core_chart_localizers
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) :
    ∃ (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
      (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
      (M : KPCoreChartLocalizers.Realization F ζ hζ hF U A),
      ∀ K : Set (KPCoreChartLocalizers.X F ζ hζ U), IsCompact K →
        Nonempty (KPCoreChartLocalizers.Localizers F ζ hζ hF U A M K) := by
  obtain ⟨hF, _, ⟨A⟩⟩ := kp_cont_finite_cusp_atlas F ζ hζ U
  obtain ⟨M, hM⟩ := KPCoreChartLocalizers.actual_realization_and_localizers F ζ hζ hF U A
  exact ⟨hF, A, M, hM⟩

end DedekindZetaZeroFree

end

end
