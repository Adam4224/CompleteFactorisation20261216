-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0380
public import DZ436.P0395
public import DZ436.P0386
public import DZ436.P0321
public import DZ436.P0349
public import DZ436.P0456
public import DZ436.P0388
public import DZ436.P0394
public import DZ436.P0453
public import DZ436.P0460
public import DZ436.P0336
public import DZ436.P0407
public import DZ436.P0454
public import DZ436.P0457
public import DZ436.P0381

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnergy.GradientDensityInvariance
section






noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPCompactGreenRadialIntegrability
open KPMeanZeroWeightedEnergy HyperbolicChart

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ} {T : ℝ}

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

private theorem representative_smoothAt (v : Representative ζ hζ S ρ V T)
    (x : Space (KPCuspLogShape.dimension F))
    (hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (v.val ∘ arch (KPCuspLogShape.dimension F)) x := by
  have hopen : IsOpen {z : KPArch.Space (KPCuspLogShape.dimension F) |
      T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z} :=
    isOpen_lt continuous_const (smooth_mean _).continuous
  exact (v.smooth.contDiffAt (hopen.mem_nhds hx)).comp x (smooth_arch _).contDiffAt

private theorem chart_smooth : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : KPCuspCharts.Coordinates F =>
      real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p)) :=
  (smooth_real _).comp ((KPCuspCharts.toArch_contDiff F).of_le (by simp))

private theorem chart_height (G : KPCuspCharts.ChartOutput F hF S D)
    (p : KPCuspCharts.Coordinates F) :
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F)
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))) = p.2 := by
  rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]

private theorem gradientSq_continuousOn (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) :
    ContinuousOn v.gradientSq {p | T < p.2} := by
  apply continuousOn_of_forall_continuousAt
  intro p hp
  have hv := representative_smoothAt v _ (by rwa [chart_height G p])
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro k hk
  exact (((differential_smoothAt _ _ _ hv i k).continuousAt.comp
    (f := fun p : KPCuspCharts.Coordinates F => real _ (KPCuspCharts.toArch F p))
    chart_smooth.continuous.continuousAt).norm.pow 2)

 def archL (d : ℕ) : Space d →L[ℝ] KPArch.Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := arch d
    map_add' := by intro x y; ext i <;> simp [arch, Complex.add_re, Complex.add_im]; rfl
    map_smul' := by intro a x; ext i : 1; apply Prod.ext <;> simp [arch, Complex.real_smul]; apply Complex.ext <;> simp }
 def realL (d : ℕ) : KPArch.Space d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := real d
    map_add' := by
      intro x y; ext ⟨i,k⟩; fin_cases k <;> simp [real]
    map_smul' := by
      intro a x; ext ⟨i,k⟩; fin_cases k <;> simp [real, Complex.real_smul] }

private lemma arch_real' (d : ℕ) (x : KPArch.Space d) : arch d (real d x) = x := by
  ext i <;> simp [real, arch]
 def scaleL (d : ℕ) (w : Fin d × Fin 3 → ℝ) : Space d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun j => w j * x j)
    map_add' := by intro x y; ext j; simp [mul_add]
    map_smul' := by intro a x; ext j; simp; ring }
private lemma scaleL_apply (d : ℕ) (w : Fin d × Fin 3 → ℝ) (z : Space d) (j) :
    scaleL d w z j = w j * z j := rfl
 def frame (d : ℕ) (x : Space d) : Space d →L[ℝ] Space d :=
  scaleL d (fun j => if j.2 = 2 then 1 else Real.exp (x (j.1, 2)))
 def unframe (d : ℕ) (x : Space d) : Space d →L[ℝ] Space d :=
  scaleL d (fun j => if j.2 = 2 then 1 else (Real.exp (x (j.1, 2)))⁻¹)
private lemma frame_unframe (d : ℕ) (x z : Space d) : frame d x (unframe d x z) = z := by
  ext j
  simp only [frame, unframe, scaleL_apply]
  split_ifs <;> simp [Real.exp_ne_zero, ← mul_assoc]
private lemma metric_frame (d : ℕ) (x z : Space d) :
    KPArch.metric d (arch d x) (arch d (frame d x z)) = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [KPArch.metric, KPArch.height, arch, frame, scaleL_apply,
    Fin.sum_univ_three, Fin.reduceEq, ite_true, ite_false, one_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  field_simp
private lemma sum_norm_basis (d : ℕ) (L : Space d →L[ℝ] ℂ)
    (e : Space d ≃ₗᵢ[ℝ] Space d) :
    (∑ j, ‖L (e (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j))‖ ^ 2) =
    ∑ j, ‖L (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j)‖ ^ 2 := by
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hr := ((EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).map e).norm_dual
    (Complex.reCLM.comp L)
  have hi := ((EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).map e).norm_dual
    (Complex.imCLM.comp L)
  rw [(EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).norm_dual (Complex.reCLM.comp L)] at hr
  rw [(EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).norm_dual (Complex.imCLM.comp L)] at hi
  simpa only [OrthonormalBasis.map_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, pow_two] using congrArg₂ (· + ·) hr.symm hi.symm
private lemma metric_unframe (d : ℕ) (x z : Space d) :
    ‖unframe d x z‖ ^ 2 = KPArch.metric d (arch d x) (arch d z) := by
  rw [← metric_frame d x (unframe d x z), frame_unframe]
private lemma transport_sum (d : ℕ) (x y : Space d) (J : Space d →L[ℝ] Space d)
    (hm : ∀ z, KPArch.metric d (arch d y) (arch d (J z)) =
      KPArch.metric d (arch d x) (arch d z)) (L : Space d →L[ℝ] ℂ) :
    (∑ j, ‖L (J (frame d x (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j)))‖ ^ 2) =
      ∑ j, ‖L (frame d y (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j))‖ ^ 2 := by
  let E : Space d →ₗᵢ[ℝ] Space d := {
    toLinearMap := ((unframe d y).comp (J.comp (frame d x))).toLinearMap
    norm_map' := by
      intro z
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖unframe d y (J (frame d x z))‖ ^ 2 = ‖z‖ ^ 2
      rw [metric_unframe, hm, metric_frame] }
  have hh := sum_norm_basis d (L.comp (frame d y)) (E.toLinearIsometryEquiv rfl)
  simpa only [LinearIsometry.toLinearIsometryEquiv_apply, ContinuousLinearMap.comp_apply,
    E, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, frame_unframe] using hh
private lemma frame_basis (d : ℕ) (x : Space d) (i : Fin d) (k : Fin 3) :
    frame d x (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ (i,k)) =
      (if k = 2 then 1 else Real.exp (x (i,2))) • coordinateVector d i k := by
  ext j
  simp only [frame, scaleL_apply, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, coordinateVector, PiLp.smul_apply,
    WithLp.ofLp_toLp, smul_eq_mul]
  by_cases h : j = (i,k)
  · subst j; simp
  · simp [h, Ne.symm h]
private lemma differential_sum (d : ℕ) (g : Space d → ℂ) (x : Space d) :
    (∑ i, ∑ k, ‖differential d g x i k‖ ^ 2) =
      ∑ j, ‖fderiv ℝ g x (frame d x (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j))‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Fin.sum_univ_three, differential, frame_basis, Fin.reduceEq,
    ite_true, ite_false, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, coordinateDerivative, map_smul,
    Complex.real_smul, Complex.ofReal_one, one_mul]
  simp
  ring
 def realAction (d : ℕ) (a : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x : Space d) : Space d := real d (KPArch.productAction d a (arch d x))
private lemma realAction_deriv (d : ℕ) (a : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x : Space d) :
    HasFDerivAt (realAction d a)
      ((realL d).comp ((fderiv ℝ (KPArch.productAction d a) (arch d x)).comp (archL d))) x := by
  exact (realL d).hasFDerivAt.comp x
    (((KPArch.productAction_contDiff d a).differentiable (by simp) (arch d x)).hasFDerivAt.comp x
      (archL d).hasFDerivAt)
private lemma realAction_metric (d : ℕ) (a : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x z : Space d) :
    KPArch.metric d (arch d (realAction d a x)) (arch d (fderiv ℝ (realAction d a) x z)) =
      KPArch.metric d (arch d x) (arch d z) := by
  rw [(realAction_deriv d a x).fderiv]
  change KPArch.metric d (arch d (real d _)) (arch d (real d _)) = _
  rw [arch_real', arch_real']
  exact KPArch.metric_invariant d a (arch d x) (arch d z)
private lemma differential_invariant (d : ℕ) (a : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (g : Space d → ℂ) (x : Space d) (c : ℂ)
    (hg : DifferentiableAt ℝ g x) (hy : DifferentiableAt ℝ g (realAction d a x))
    (heq : (g ∘ realAction d a) =ᶠ[nhds x] fun z => c * g z) (hc : ‖c‖ = 1) :
    (∑ i, ∑ k, ‖differential d g (realAction d a x) i k‖ ^ 2) =
      ∑ i, ∑ k, ‖differential d g x i k‖ ^ 2 := by
  have hd : (fderiv ℝ g (realAction d a x)).comp (fderiv ℝ (realAction d a) x) =
      c • fderiv ℝ g x := by
    rw [← fderiv_comp x hy (realAction_deriv d a x).differentiableAt]
    rw [Filter.EventuallyEq.fderiv_eq heq]
    exact (hg.hasFDerivAt.const_smul c).fderiv
  rw [differential_sum, differential_sum]
  rw [← transport_sum d x (realAction d a x) (fderiv ℝ (realAction d a) x)
    (realAction_metric d a x) (fderiv ℝ g (realAction d a x))]
  apply Finset.sum_congr rfl
  intro j hj
  have hh := congrArg (fun L : Space d →L[ℝ] ℂ => L
    (frame d x (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j))) hd
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, norm_mul, hc, one_mul] using congrArg (fun z : ℂ => ‖z‖ ^ 2) hh

theorem gradientSq_continuousOn_and_invariant
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) :
    ContinuousOn v.gradientSq {p | T < p.2} ∧
      ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
        KPCuspCharts.highRelation F S T p q →
          v.gradientSq p.val = v.gradientSq q.val := by
  refine ⟨gradientSq_continuousOn G v, ?_⟩
  intro p q hrel
  obtain ⟨s, hs⟩ := hrel
  change KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F)
    (KPCuspCharts.toArch F q.val) = KPCuspCharts.toArch F p.val at hs
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (s : KPCuspArithmetic.PGL2 F)
  let d := KPCuspLogShape.dimension F
  let a : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ := fun i =>
    Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A
  let x := real d (KPCuspCharts.toArch F q.val)
  let y := real d (KPCuspCharts.toArch F p.val)
  let g := v.val ∘ arch d
  have ha (z : KPArch.Space d) : KPArch.productAction d a z =
      KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F) z := by
    rw [← hA, KPCuspSiegel.action_mk]
    rfl
  have hy : realAction d a x = y := by
    change real d (KPArch.productAction d a (arch d (real d _))) = _
    rw [arch_real, ha, hs]
  have hx : T < KPCuspLogShape.meanHeight d (arch d x) := by
    exact (chart_height G q.val).symm ▸ q.property
  have hyp : T < KPCuspLogShape.meanHeight d (arch d y) := by
    exact (chart_height G p.val).symm ▸ p.property
  have hg : DifferentiableAt ℝ g x :=
    (representative_smoothAt v x hx).differentiableAt (by simp)
  have hgy : DifferentiableAt ℝ g (realAction d a x) := by
    rw [hy]
    exact (representative_smoothAt v y hyp).differentiableAt (by simp)
  have heq : (g ∘ realAction d a) =ᶠ[nhds x]
      fun z => (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * g z := by
    have hopen : IsOpen {z : Space d | T < KPCuspLogShape.meanHeight d (arch d z)} :=
      isOpen_lt continuous_const ((smooth_mean d).continuous.comp (smooth_arch d).continuous)
    filter_upwards [hopen.mem_nhds hx] with z hz
    change v.val (arch d (real d (KPArch.productAction d a (arch d z)))) = _
    rw [arch_real, ha]
    exact v.equivariant s (arch d z) hz
  have hc : ‖(KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ)‖ = 1 := by
    apply IsOfFinOrder.norm_eq_one
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨3, by decide, ?_⟩
    have hp : ρ s ^ 3 = 1 := by
      apply Subtype.ext
      exact (mem_rootsOfUnity 3 _).mp (ρ s).property
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun z => (KPCuspGenuineMonodromy.chi F ζ hζ z : ℂ)) hp
  have hh := differential_invariant d a g x
    (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) hg hgy heq hc
  rw [hy] at hh
  exact hh

end DedekindZetaZeroFree.KPCompactGreenRadialIntegrability

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.CompactModels.SmoothAngularProfiles
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal Topology
open MeasureTheory
open DedekindZetaZeroFree.KPMsRationalCompactCrossPairing
namespace DedekindZetaZeroFree.KPMsRationalCompactCrossPairingProof
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem scalarSmooth_continuous
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (f : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ Q)
    (hf : f ∈ scalarSmooth F ζ hζ Q) : Continuous f.val := by
  obtain ⟨p, hp⟩ := hf
  rw [← hp]
  exact KPMsResidualTailRestoration.OutgoingTailL2.AngularBound.scalarSection_continuous_of_levels Q
    (KPMsResidualTailRestoration.OutgoingTailL2.AngularBound.inducedLevel_scalar_continuous Q) p

theorem sourceCore_le_scalarSmooth (D : Iwasawa F ζ hζ) :
    sourceCore F ζ hζ D ≤ scalarSmooth F ζ hζ (sourcePolarization F ζ hζ 0) := by
  unfold sourceCore KPGlobalEisensteinData.hcHeckeCore
  apply iSup_le
  intro J
  apply iSup_le
  intro T
  exact le_trans inf_le_left inf_le_left

theorem sourceCore_continuous {D : Iwasawa F ζ hζ} (f : Vplus F ζ hζ D) :
    Continuous f.val.val :=
  scalarSmooth_continuous _ _ (sourceCore_le_scalarSmooth D f.property)

variable {C : ModelData F ζ hζ} {D : Iwasawa F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (A : RawCompactComparison F ζ hζ C D R P H)

end DedekindZetaZeroFree.KPMsRationalCompactCrossPairingProof

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSectionContinuity
section






noncomputable section
open scoped Classical NumberField NNReal Topology
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual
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

private theorem sourceFlat_formula
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ) (s : ℂ)
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ D)
    (g : KPMsRationalCompactCrossPairing.G F ζ hζ) :
    (A.sourceFlat s f).val g =
      Complex.exp (s * (Real.log
        (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)) : ℂ)) *
        f.val.val g := by
  let r : KPMsFixedHaarDisintegration.Radius :=
    ⟨((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ),
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))⟩
  let a := KPMsFixedHaarDisintegration.radialSection F ζ hζ
    (H.disintegration (A.atlasLevel U)).radial.slot r
  let k : KPMsRationalCompactCrossPairing.NormOne F ζ hζ D :=
    ⟨a⁻¹ * g, normalized_mem A U g⟩
  have hg : a * k.val = g := by dsimp [k]; group
  have hs := (KPMsRationalCompactCrossPairing.full_radial_angular_decomposition
    (A := A) U s r f 0 k).1
  have hz := (KPMsRationalCompactCrossPairing.full_radial_angular_decomposition
    (A := A) U 0 r f 0 k).1
  rw [hg] at hs hz
  rw [A.sourceFlat_zero] at hz
  rw [hs, hz]
  simp only [KPGlobalExceptionalParameter.realLogPower, add_zero, add_mul, Complex.exp_add]
  ring

 theorem actual_sourceFlat_continuous
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ) (s : ℂ)
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ D) :
    Continuous (A.sourceFlat s f).val := by
  have he : (A.sourceFlat s f).val = fun g =>
      Complex.exp (s * (Real.log
        (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)) : ℂ)) * f.val.val g :=
    funext (sourceFlat_formula A U s f)
  rw [he]
  have hn := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_iwasawaNorm_continuous F ζ hζ D
  have hne : ∀ g, (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)) ≠ 0 :=
    fun g => by exact_mod_cast Units.ne_zero (KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g)
  exact (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (hn.log hne)))).mul
    (KPMsRationalCompactCrossPairingProof.sourceCore_continuous f)

end DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.FiniteNormPartition
section






noncomputable section
open scoped Classical NumberField Topology NNReal

namespace DedekindZetaZeroFree.KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition

variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ}

def logIncrement (g u : KPMsRationalCompactCrossPairing.G F ζ hζ) : ℝ :=
  Real.log (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D (g * u) : ℝ≥0) : ℝ)) -
    Real.log (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ))

 def rawIwasawa (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ) :
    KPGlobalTorusBorelNormTwistTransport.IwasawaData F ζ hζ :=
  { K := D.K, compact := D.compact, decomposition := D.decomposition, overlap := D.overlap }

private theorem norm_borel_mul
    (t : KPMsRationalCompactCrossPairing.E F ζ hζ)
    (x : KPGlobalTorusFunctionData.Adeles F)
    (g : KPMsRationalCompactCrossPairing.G F ζ hζ) :
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
        ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalTorusFunctionData.delta F ζ hζ t *
        KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g :=
  KPGlobalTorusBorelNormTwistTransport.iwasawaNorm_borel_mul F ζ hζ (rawIwasawa D) t x g

theorem logIncrement_borel_mul
    (t : KPMsRationalCompactCrossPairing.E F ζ hζ)
    (x : KPGlobalTorusFunctionData.Adeles F)
    (g u : KPMsRationalCompactCrossPairing.G F ζ hζ) :
    logIncrement (D := D) ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) u =
      logIncrement (D := D) g u := by
  unfold logIncrement
  rw [mul_assoc, norm_borel_mul, norm_borel_mul]
  simp only [Units.val_mul, NNReal.coe_mul]
  have hn (v : (ℝ≥0)ˣ) : ((v : ℝ≥0) : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (Units.ne_zero v)
  rw [Real.log_mul (hn _) (hn _), Real.log_mul (hn _) (hn _)]
  ring

theorem logIncrement_range_eq
    (u : KPMsRationalCompactCrossPairing.G F ζ hζ) :
    Set.range (fun g => logIncrement (D := D) g u) =
      Set.range (fun k : D.K => logIncrement (D := D) k.val u) := by
  ext a
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨t, x, k, hg⟩ := D.decomposition g
    refine ⟨k, ?_⟩
    change logIncrement (D := D) k.val u = logIncrement (D := D) g u
    rw [hg, logIncrement_borel_mul]
  · rintro ⟨k, rfl⟩
    exact ⟨k.val, rfl⟩

theorem logIncrement_range_finite
    (u : KPMsRationalCompactCrossPairing.G F ζ hζ)
    (hlc : IsLocallyConstant (fun k : D.K => logIncrement (D := D) k.val u)) :
    (Set.range (fun g => logIncrement (D := D) g u)).Finite := by
  letI : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
  rw [logIncrement_range_eq]
  exact hlc.range_finite

end DedekindZetaZeroFree.KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.CompactModels.ScalarAngularDescent
section






noncomputable section
open scoped Classical NumberField Topology
open DedekindZetaZeroFree.KPMsRationalCompactCrossPairing
namespace DedekindZetaZeroFree.KPMsRationalCompactCrossPairingProof.ScalarAngularDescent
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem source_rational (s : ℂ) (f : Source F ζ hζ s)
    (y : Fˣ) (x : KPGlobalTorusFunctionData.Adeles F) (g : G F ζ hζ) :
    f.val (((KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ x) * g) = f.val g := by
  let t : (sourcePolarization F ζ hζ s).H :=
    ⟨KPGlobalTorusFunctionData.s F ζ hζ y, Subgroup.mem_sup_left ⟨y, rfl⟩⟩
  have hc : ((sourcePolarization F ζ hζ s).character t : ℂ) = 1 := by
    change (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ t : ℂ) *
      KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s t.val = 1
    rw [KPGlobalCenterRationalCharacter.lambdaR_rational F ζ hζ y t rfl]
    simp [t, KPGlobalTorusBorelTwistCompatibility.normPower,
      KPGlobalTorusBorelTwistCompatibility.delta_rational]
  have hd : KPGlobalTorusFunctionData.deltaHalf F ζ hζ t.val = 1 := by
    simp [KPGlobalTorusFunctionData.deltaHalf, t,
      KPGlobalTorusBorelTwistCompatibility.delta_rational]
  simpa only [hd, hc, one_mul] using f.property t x g

theorem target_rational (s : ℂ) (f : Target F ζ hζ s)
    (y : Fˣ) (x : KPGlobalTorusFunctionData.Adeles F) (g : G F ζ hζ) :
    f.val (((KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ x) * g) = f.val g := by
  let f' : Source F ζ hζ (-1 / 3 - s) := ⟨f.val, by
    change f.val ∈ KPGlobalTorusFunctionData.BorelFunctions F ζ hζ
      (sourcePolarization F ζ hζ (-1 / 3 - s))
    change f.val ∈ KPGlobalTorusFunctionData.BorelFunctions F ζ hζ
      (targetExponentPolarization F ζ hζ s)
    rw [← actual_weyl_fibre F ζ hζ s]
    exact f.property⟩
  exact source_rational (-1 / 3 - s) f' y x g

 def quotientLinear {V α : Type*} [AddCommMonoid V] [Module ℂ V]
    (S : Setoid α) (e : V →ₗ[ℂ] (α → ℂ))
    (he : ∀ f a b, S.r a b → e f a = e f b) : V →ₗ[ℂ] (Quotient S → ℂ) where
  toFun f := Quotient.lift (e f) (he f)
  map_add' f g := by
    funext q
    induction q using Quotient.inductionOn with
    | h a => exact congrFun (e.map_add f g) a
  map_smul' c f := by
    funext q
    induction q using Quotient.inductionOn with
    | h a => exact congrFun (e.map_smul c f) a

 theorem eqv_eval {α : Type*} {r : α → α → Prop} {v : α → ℂ}
    (h : ∀ a b, r a b → v a = v b) {a b : α} (hab : Relation.EqvGen r a b) :
    v a = v b := by
  induction hab with
  | rel a b hab => exact h a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

def fullSourceSection (D : Iwasawa F ζ hζ) (s : ℂ) :
    Source F ζ hζ s →ₗ[ℂ] (FullOmega F ζ hζ D → ℂ) :=
  quotientLinear (fullAngularSetoid F ζ hζ D)
    { toFun := fun f g => f.val g.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl } (by
    intro f a b hab
    apply eqv_eval (v := fun g : NormOne F ζ hζ D => f.val g.val) ?_ hab
    rintro a b ⟨y, x, hb⟩
    rw [hb, source_rational])

def fullTargetSection (D : Iwasawa F ζ hζ) (s : ℂ) :
    Target F ζ hζ s →ₗ[ℂ] (FullOmega F ζ hζ D → ℂ) :=
  quotientLinear (fullAngularSetoid F ζ hζ D)
    { toFun := fun f g => f.val g.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl } (by
    intro f a b hab
    apply eqv_eval (v := fun g : NormOne F ζ hζ D => f.val g.val) ?_ hab
    rintro a b ⟨y, x, hb⟩
    rw [hb, target_rational])

@[simp] theorem fullSourceSection_mk (D : Iwasawa F ζ hζ) (s : ℂ)
    (f : Source F ζ hζ s) (g : NormOne F ζ hζ D) :
    fullSourceSection D s f (Quotient.mk _ g) = f.val g.val := rfl

@[simp] theorem fullTargetSection_mk (D : Iwasawa F ζ hζ) (s : ℂ)
    (f : Target F ζ hζ s) (g : NormOne F ζ hζ D) :
    fullTargetSection D s f (Quotient.mk _ g) = f.val g.val := rfl

def sourceAngular (D : Iwasawa F ζ hζ) (U : Level F ζ hζ) :
    fixedPlus F ζ hζ D U →ₗ[ℂ] (Omega F ζ hζ D U → ℂ) :=
  quotientLinear (angularSetoid F ζ hζ D U)
    { toFun := fun f g => f.val.val.val g.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl } (by
    intro f a b hab
    apply eqv_eval (v := fun g : NormOne F ζ hζ D => f.val.val.val g.val) ?_ hab
    rintro a b ⟨y, x, u, hb⟩
    rw [hb, f.property, source_rational])

def targetAngular (D : Iwasawa F ζ hζ) (U : Level F ζ hζ) :
    fixedMinus F ζ hζ D U →ₗ[ℂ] (Omega F ζ hζ D U → ℂ) :=
  quotientLinear (angularSetoid F ζ hζ D U)
    { toFun := fun f g => f.val.val.val g.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl } (by
    intro f a b hab
    apply eqv_eval (v := fun g : NormOne F ζ hζ D => f.val.val.val g.val) ?_ hab
    rintro a b ⟨y, x, u, hb⟩
    rw [hb, f.property, target_rational])

@[simp] theorem sourceAngular_mk (D : Iwasawa F ζ hζ) (U : Level F ζ hζ)
    (f : fixedPlus F ζ hζ D U) (g : NormOne F ζ hζ D) :
    sourceAngular D U f (Quotient.mk _ g) = f.val.val.val g.val := rfl

@[simp] theorem targetAngular_mk (D : Iwasawa F ζ hζ) (U : Level F ζ hζ)
    (f : fixedMinus F ζ hζ D U) (g : NormOne F ζ hζ D) :
    targetAngular D U f (Quotient.mk _ g) = f.val.val.val g.val := rfl

def fullSourceAngular (D : Iwasawa F ζ hζ) :
    Vplus F ζ hζ D →ₗ[ℂ] (FullOmega F ζ hζ D → ℂ) :=
  (fullSourceSection D 0).comp (sourceCore F ζ hζ D).subtype

def fullTargetAngular (D : Iwasawa F ζ hζ) :
    Vminus F ζ hζ D →ₗ[ℂ] (FullOmega F ζ hζ D → ℂ) :=
  (fullTargetSection D 0).comp (targetCore F ζ hζ D).subtype

@[simp] theorem fullSourceAngular_mk (D : Iwasawa F ζ hζ)
    (f : Vplus F ζ hζ D) (g : NormOne F ζ hζ D) :
    fullSourceAngular D f (Quotient.mk _ g) = f.val.val g.val := rfl

@[simp] theorem fullTargetAngular_mk (D : Iwasawa F ζ hζ)
    (f : Vminus F ζ hζ D) (g : NormOne F ζ hζ D) :
    fullTargetAngular D f (Quotient.mk _ g) = f.val.val g.val := rfl

end DedekindZetaZeroFree.KPMsRationalCompactCrossPairingProof.ScalarAngularDescent

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.IncomingCasimirEigenfunctions
section









noncomputable section
namespace DedekindZetaZeroFree.KPIncomingCasimir

open scoped ContDiff

def nu (s : ℂ) : ℂ := (1 : ℂ) / 6 + s

def heightFactor (d : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((d : ℂ) * ((4 : ℂ) / 3 + 2 * s) * (t : ℂ))

def radialLaplacian (d : ℕ) (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  -((d : ℂ)⁻¹ * deriv (deriv w) t) + 2 * deriv w t

private theorem incoming_exp_hasDerivAt (c b : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)) * b)
      (c * (Complex.exp (c * (t : ℂ)) * b)) t := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one,
    mul_assoc, mul_comm, mul_left_comm] using
    (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).cexp.mul_const b)

theorem heightFactor_eigenfunction (d : ℕ) (hd : 0 < d) (s : ℂ) (b : ℂ) :
    ∀ t : ℝ,
      radialLaplacian d (fun u => heightFactor d s u * b) t =
        KPContinuation.spectralCoordinate (d : ℤ) s * (heightFactor d s t * b) := by
  let c : ℂ := (d : ℂ) * ((4 : ℂ) / 3 + 2 * s)
  have hfirst : deriv (fun u => heightFactor d s u * b) =
      fun t => c * (heightFactor d s t * b) := by
    funext t
    exact (incoming_exp_hasDerivAt c b t).deriv
  have hsecond (t : ℝ) :
      deriv (fun u => c * (heightFactor d s u * b)) t =
        c * (c * (heightFactor d s t * b)) :=
    ((incoming_exp_hasDerivAt c b t).const_mul c).deriv
  intro t
  unfold radialLaplacian
  rw [hfirst, hsecond]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  simp only [KPContinuation.spectralCoordinate, Int.cast_natCast]
  dsimp [c]
  field_simp
  ring

section RationalRealization

variable {G H A : Type*} [AddCommGroup H] [Module ℂ H]

def rationalIncoming (realize : ℂ → H →ₗ[ℂ] (G → ℂ))
    (cuspChart : A → ℝ → G) (a : A) (s : ℂ) : H →ₗ[ℂ] (ℝ → ℂ) where
  toFun f t := realize s f (cuspChart a t)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

def incomingCoefficient (realize : ℂ → H →ₗ[ℂ] (G → ℂ))
    (cuspChart : A → ℝ → G) (a : A) (s : ℂ) : H →ₗ[ℂ] ℂ where
  toFun f := realize s f (cuspChart a 0)
  map_add' := by intros; simp
  map_smul' := by intros; simp

end RationalRealization

end DedekindZetaZeroFree.KPIncomingCasimir

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Cusps.CutoffSourceData
section







noncomputable section
namespace DedekindZetaZeroFree.KPCutoffSource

open scoped ContDiff Topology
open MeasureTheory

structure SmoothCuspCutoff (T : ℝ) where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  zero_below : ∀ t, t ≤ T → toFun t = 0
  one_above : ∀ t, T + 1 ≤ t → toFun t = 1

def radialCutoff (d : ℕ) (χ : ℝ → ℝ) (s b : ℂ) (t : ℝ) : ℂ :=
  (χ t : ℂ) * KPIncomingCasimir.heightFactor d s t * b

def radialCommutator (d : ℕ) (χ : ℝ → ℝ) (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  (-((d : ℂ)⁻¹) * ((deriv (deriv χ) t : ℝ) : ℂ) + 2 * ((deriv χ t : ℝ) : ℂ)) * w t -
    2 * (d : ℂ)⁻¹ * ((deriv χ t : ℝ) : ℂ) * deriv w t

def incomingCommutatorMultiplier (d : ℕ) (χ : ℝ → ℝ)
    (s : ℂ) (t : ℝ) : ℂ :=
  -((d : ℂ)⁻¹) * ((deriv (deriv χ) t : ℝ) : ℂ) + 2 * ((deriv χ t : ℝ) : ℂ) -
    2 * ((4 : ℂ) / 3 + 2 * s) * ((deriv χ t : ℝ) : ℂ)

theorem radialCutoff_smooth (d : ℕ) {T : ℝ} (χ : SmoothCuspCutoff T) (s b : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialCutoff d χ.toFun s b) := by
  unfold radialCutoff KPIncomingCasimir.heightFactor
  have hcast : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t : ℂ)) := by
    have hcoe : (fun t : ℝ => (t : ℂ)) = Complex.ofRealCLM := by
      funext t
      exact (Complex.ofRealCLM_apply t).symm
    rw [hcoe]
    exact Complex.ofRealCLM.contDiff
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (χ.toFun t : ℂ)) :=
    hcast.comp χ.smooth
  exact (hχ.mul (Complex.contDiff_exp.comp
    ((contDiff_const.mul hcast) : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => ((d : ℂ) * ((4 : ℂ) / 3 + 2 * s)) * (t : ℂ))))).mul contDiff_const

private theorem wave_hasDerivAt (d : ℕ) (s b : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => KPIncomingCasimir.heightFactor d s u * b)
      ((d : ℂ) * ((4 : ℂ) / 3 + 2 * s) *
        (KPIncomingCasimir.heightFactor d s t * b)) t := by
  unfold KPIncomingCasimir.heightFactor
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, one_mul,
    mul_assoc, mul_comm, mul_left_comm] using
    (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
      ((d : ℂ) * ((4 : ℂ) / 3 + 2 * s))).cexp.mul_const b)

private theorem cutoff_hasDerivAt {T : ℝ} (χ : SmoothCuspCutoff T) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (χ.toFun u : ℂ)) ((deriv χ.toFun t : ℝ) : ℂ) t := by
  exact ((χ.smooth.differentiable (by simp)) t).hasDerivAt.ofReal_comp

theorem radialCutoff_equation (d : ℕ) (hd : 0 < d) {T : ℝ}
    (χ : SmoothCuspCutoff T) (s b : ℂ) (t : ℝ) :
    KPIncomingCasimir.radialLaplacian d (radialCutoff d χ.toFun s b) t -
        KPContinuation.spectralCoordinate (d : ℤ) s * radialCutoff d χ.toFun s b t =
      incomingCommutatorMultiplier d χ.toFun s t *
        (KPIncomingCasimir.heightFactor d s t * b) := by
  let c : ℂ := (d : ℂ) * ((4 : ℂ) / 3 + 2 * s)
  let w : ℝ → ℂ := fun u => KPIncomingCasimir.heightFactor d s u * b
  have hw (u : ℝ) : HasDerivAt w (c * w u) u := wave_hasDerivAt d s b u
  have hχ' (u : ℝ) : HasDerivAt (fun v : ℝ => ((deriv χ.toFun v : ℝ) : ℂ))
      ((deriv (deriv χ.toFun) u : ℝ) : ℂ) u :=
    (((χ.smooth.of_le (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)).differentiable_deriv_two)
      u).hasDerivAt.ofReal_comp
  have hrad : radialCutoff d χ.toFun s b = fun u => (χ.toFun u : ℂ) * w u := by
    funext u
    exact mul_assoc _ _ _
  have hfirst : deriv (radialCutoff d χ.toFun s b) =
      fun u => ((deriv χ.toFun u : ℝ) : ℂ) * w u + (χ.toFun u : ℂ) * (c * w u) := by
    funext u
    rw [hrad]
    exact ((cutoff_hasDerivAt χ u).mul (hw u)).deriv
  have hsecond : deriv (deriv (radialCutoff d χ.toFun s b)) t =
      ((deriv (deriv χ.toFun) t : ℝ) : ℂ) * w t +
        ((deriv χ.toFun t : ℝ) : ℂ) * (c * w t) +
        (((deriv χ.toFun t : ℝ) : ℂ) * (c * w t) +
          (χ.toFun t : ℂ) * (c * (c * w t))) := by
    rw [hfirst]
    exact (((hχ' t).mul (hw t)).add
      ((cutoff_hasDerivAt χ t).mul ((hw t).const_mul c))).deriv
  unfold KPIncomingCasimir.radialLaplacian
  rw [hsecond, hfirst]
  simp only [incomingCommutatorMultiplier, radialCutoff,
    KPContinuation.spectralCoordinate, Int.cast_natCast]
  dsimp [w, c]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  field_simp
  ring

theorem incoming_commutator_support (d : ℕ) {T : ℝ}
    (χ : SmoothCuspCutoff T) (s b : ℂ) :
    tsupport (fun t => incomingCommutatorMultiplier d χ.toFun s t *
      (KPIncomingCasimir.heightFactor d s t * b)) ⊆ Set.Icc T (T + 1) := by
  apply closure_minimal _ isClosed_Icc
  apply Function.support_subset_iff'.mpr
  intro t ht
  have hconst : ∃ c : ℝ, χ.toFun =ᶠ[𝓝 t] (fun _ => c) := by
    by_cases hlow : t < T
    · refine ⟨0, ?_⟩
      filter_upwards [Iio_mem_nhds hlow] with u hu
      exact χ.zero_below u (le_of_lt hu)
    · have hhigh : T + 1 < t := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with ht | ht
        · exact (hlow ht).elim
        · exact ht
      refine ⟨1, ?_⟩
      filter_upwards [Ioi_mem_nhds hhigh] with u hu
      exact χ.one_above u (le_of_lt hu)
  obtain ⟨c, hc⟩ := hconst
  have hfirst : deriv χ.toFun t = 0 := by
    simpa only [deriv_const] using hc.deriv_eq
  have hsecond : deriv (deriv χ.toFun) t = 0 := by
    simpa only [deriv_const', deriv_const] using hc.deriv.deriv_eq
  simp [incomingCommutatorMultiplier, hfirst, hsecond]

section AllCusps
variable {X A H : Type*} [Fintype A] [AddCommGroup H] [Module ℂ H]

def cutoffSum (ends : A → Set X) (height : A → X → ℝ)
    (χ : A → ℝ → ℝ) (realize : ℂ → H →ₗ[ℂ] (X → ℂ))
    (f : ℂ → H) (s : ℂ) (x : X) : ℂ := by
  classical
  exact ∑ a, if x ∈ ends a then (χ a (height a x) : ℂ) * realize s (f s) x else 0

def commutatorSum (d : ℕ) (ends : A → Set X) (height : A → X → ℝ)
    (χ : A → ℝ → ℝ) (realize : ℂ → H →ₗ[ℂ] (X → ℂ))
    (f : ℂ → H) (s : ℂ) (x : X) : ℂ := by
  classical
  exact ∑ a, if x ∈ ends a then
    incomingCommutatorMultiplier d (χ a) s (height a x) * realize s (f s) x else 0

def closedCollars [TopologicalSpace X] (ends : A → Set X)
    (height : A → X → ℝ) (T : ℝ) : Set X :=
  ⋃ a, closure {x | x ∈ ends a ∧ height a x ∈ Set.Icc T (T + 1)}

theorem cutoffSum_at_every_cusp {T : ℝ} (ends : A → Set X)
    (hdisjoint : Pairwise (fun a b => Disjoint (ends a) (ends b)))
    (height : A → X → ℝ) (χ : A → SmoothCuspCutoff T)
    (realize : ℂ → H →ₗ[ℂ] (X → ℂ)) (f : ℂ → H)
    (a : A) (s : ℂ) (x : X) (hx : x ∈ ends a) (ht : T + 1 ≤ height a x) :
    cutoffSum ends height (fun a => (χ a).toFun) realize f s x = realize s (f s) x := by
  classical
  unfold cutoffSum
  rw [Finset.sum_eq_single a]
  · simp [hx, (χ a).one_above _ ht]
  · intro b _ hba
    have hxb : x ∉ ends b := by
      intro hb
      exact Set.disjoint_left.mp (hdisjoint hba) hb hx
    simp [hxb]
  · simp

end AllCusps

def ChartSmoothHolomorphicOn {n : ℕ} (B : KPContLocalNorm.LocalBall n)
    (g : ℂ → KPContLocalNorm.Space n → ℂ) (Ω : Set ℂ) : Prop :=
  (∀ s ∈ Ω, ContDiffOn ℝ (⊤ : ℕ∞) (g s) B.carrier) ∧
  ∀ (K : Set (KPContLocalNorm.Space n)) (hcompact : IsCompact K), K ⊆ B.carrier →
    ∀ m : ℕ,
      letI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
      ∃ j : ℂ → KPContLocalNorm.CompactJets K m,
        DifferentiableOn ℂ j Ω ∧
        ∀ s ∈ Ω, ∀ α, ∀ x : K, j s α x =
          KPContLocalNorm.coordinateDerivative α (g s) x

def ChartSobolevHolomorphicOn {n : ℕ} (B : KPContLocalNorm.LocalBall n)
    (g : ℂ → KPContLocalNorm.Space n → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ k : ℕ, ∃ v : ℂ → (KPContLocalNorm.MultiIndex n k → KPContLocalNorm.BallL2 B),
    DifferentiableOn ℂ v Ω ∧
    ∀ s ∈ Ω, ∀ α,
      MemLp (KPContLocalNorm.coordinateDerivative α (g s)) 2
        (volume.restrict B.carrier) ∧
      (fun x => v s α x) =ᵐ[volume.restrict B.carrier]
        KPContLocalNorm.coordinateDerivative α (g s)

end DedekindZetaZeroFree.KPCutoffSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GreenIdentity.PairingsAndFluxDefinitions
section








noncomputable section
open scoped Classical NumberField ENNReal NNReal Topology BigOperators
open MeasureTheory

namespace DedekindZetaZeroFree.KPMsGreenFlux
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev Cover := KPMsFixedHaarDisintegration.Cover F ζ hζ
abbrev X := KPMsFixedHaarDisintegration.X F ζ hζ
abbrev K := NumberField.InfinitePlace F → KPCplxPrincipalSeriesCharts.compactSubgroup

instance : MeasurableSpace (K F) := borel _
instance : BorelSpace (K F) := ⟨rfl⟩

def compactInsertion (k : K F) : Cover F ζ hζ :=
  KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (fun w => (k w).val)

def rightDerivative (w : NumberField.InfinitePlace F) (j : Fin 6)
    (f : Cover F ζ hζ → ℂ) (g : Cover F ζ hζ) : ℂ :=
  deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPSmoothActualFlowData.flow F (w,j) t))) 0

def casimir (f : Cover F ζ hζ → ℂ) (g : Cover F ζ hζ) : ℂ :=
  ∑ w : NumberField.InfinitePlace F, -((1 : ℂ) / 4) *
    (rightDerivative F ζ hζ w 0 (rightDerivative F ζ hζ w 0 f) g -
     rightDerivative F ζ hζ w 1 (rightDerivative F ζ hζ w 1 f) g +
     2 * (rightDerivative F ζ hζ w 2 (rightDerivative F ζ hζ w 4 f) g +
          rightDerivative F ζ hζ w 4 (rightDerivative F ζ hζ w 2 f) g -
          rightDerivative F ζ hζ w 3 (rightDerivative F ζ hζ w 5 f) g -
          rightDerivative F ζ hζ w 5 (rightDerivative F ζ hζ w 3 f) g))

def Smooth (f : Cover F ζ hζ → ℂ) : Prop :=
  Continuous f ∧ ∀ g, ContDiff ℝ (⊤ : ℕ∞)
    (fun a : KPSmoothActualFlowData.LieCoordinates F =>
      f (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.exponential F a)))

def KFinite (f : Cover F ζ hζ → ℂ) : Prop :=
  Module.Finite ℂ (Submodule.span ℂ
    (Set.range (fun k : K F => fun g => f (g * compactInsertion F ζ hζ k))))

section Atlas
variable {F ζ hζ} {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

abbrev Cusps := KPMsFixedHaarDisintegration.CuspIndex A

structure AutomorphicAtLevel (f : Cover F ζ hζ → ℂ) : Prop where
  rational_left : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀ g,
    f (γ.val * g) = f g
  right_level : ∀ u : U.toOpenSubgroup, ∀ g, f (g * u.val.val) = f g
  ordinary_genuine : ∀ ε : rootsOfUnity 3 F, ∀ g,
    f (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) =
      (KPSmoothLocalQuotientCharts.ordinaryGenuine F ζ hζ ε : ℂ) * f g

def cuspRepresentative (j : Cusps A) : Cover F ζ hζ :=
  KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
    (KPRationalAdelicSplitting.rationalPGLQuotient F
      ((A.cuspAtlas j.1).representative j.2).out)

def constantTerm (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (j : Cusps A) (f : Cover F ζ hζ → ℂ) (g : Cover F ζ hζ) : ℂ :=
  ∫ q, f (cuspRepresentative A j *
    KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) *
    (cuspRepresentative A j)⁻¹ * g) ∂dn

def balancedArch (p : KPCuspCharts.Cross F) (k : K F) (r : ℝ) :
    KPSmoothActualFlowData.GInfinity F := fun w =>
  let i := (Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex})
    ⟨w, KPHilbert.infinite_isComplex F ζ hζ w⟩
  Matrix.ProjGenLinGroup.mk
    (KPCplxCharacterHaar.upperUnipotent (p.1 i) *
      KPCplxCharacterHaar.diagonal (Units.mk0
        (Real.exp (KPMsFixedHaarDisintegration.logHeight (F := F) r + p.2.val i) : ℂ)
        (by exact_mod_cast Real.exp_ne_zero _))) * (k w).val

def cuspLift (j : Cusps A) (p : KPCuspCharts.Cross F) (k : K F) (r : ℝ) :
    Cover F ζ hζ :=
  cuspRepresentative A j *
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (balancedArch (ζ := ζ) (hζ := hζ) p k r) *
    (A.representative j.1).val

def angularValue (f : Cover F ζ hζ → ℂ)
    (ω : KPMsFixedHaarDisintegration.Omega A) (k : K F) (r : ℝ) : ℂ :=
  f (cuspLift A ω.1 ((0 : KPCuspCharts.Horizontal F), ω.2.out) k r)

def endSet (j : Cusps A) (Y : ℝ) :
    Set (KPMsFixedHaarDisintegration.Spherical F ζ hζ U) :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1) ''
    KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).representative j.2)
      (KPMsFixedHaarDisintegration.logHeight (F := F) Y)

def truncate (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) (Y : ℝ)
    (f : Cover F ζ hζ → ℂ) (g : Cover F ζ hζ) : ℂ :=
  f g - ∑ j : Cusps A,
    if P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) ∈ endSet A j Y
    then constantTerm A dn j f g else 0

def quotientFunction (f : Cover F ζ hζ → ℂ) (x : X F ζ hζ) : ℂ := f x.out

def Eigenfunction (s : ℂ) (f : Cover F ζ hζ → ℂ) : Prop :=
  (∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀ g,
    f (γ.val * g) = f g) ∧
  (∀ u : U.toOpenSubgroup, ∀ g, f (g * u.val.val) = f g) ∧
  (∀ ε : rootsOfUnity 3 F, ∀ g,
    f (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) =
      (KPSmoothLocalQuotientCharts.ordinaryGenuine F ζ hζ ε : ℂ) * f g) ∧
  Smooth F ζ hζ f ∧ KFinite F ζ hζ f ∧
  ∀ g, casimir F ζ hζ f g =
    KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) s * f g

theorem Eigenfunction.automorphicAtLevel {s : ℂ} {f : Cover F ζ hζ → ℂ}
    (hf : Eigenfunction (U := U) s f) : AutomorphicAtLevel (U := U) f :=
  ⟨hf.1, hf.2.1, hf.2.2.1⟩

def TwoWaves (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (s : ℂ) (f : Cover F ζ hζ → ℂ)
    (plus minus : KPMsFixedHaarDisintegration.Omega A → K F → ℂ) : Prop :=
  ∀ ω k r, KPMsFixedHaarDisintegration.AdmissibleCutoff A r →
    constantTerm A dn ω.1 f (cuspLift A ω.1 (0, ω.2.out) k r) =
      Complex.exp (((2 : ℂ) / 3 + s) * (Real.log r : ℂ)) * plus ω k +
      Complex.exp (((1 : ℂ) / 3 - s) * (Real.log r : ℂ)) * minus ω k

def RapidTails (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (Y₀ : ℝ) (f : Cover F ζ hζ → ℂ) : Prop :=
  ∀ (word : List (KPSmoothActualFlowData.B F)) (N : ℕ)
      (B : Set (KPCuspCharts.Cross F)), IsCompact B →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j p, p ∈ B → ∀ k r, Y₀ ≤ r → 0 < r →
      let df := word.foldr (fun b v => rightDerivative F ζ hζ b.1 b.2 v) f
      let nc := fun ρ => df (cuspLift A j p k ρ) -
        constantTerm A dn j df (cuspLift A j p k ρ)
      ‖nc r‖ + ‖deriv nc r‖ ≤ C * r ^ (-(N : ℤ))

def wronskian (u v : ℝ → ℂ) (r : ℝ) : ℂ :=
  star (deriv u r) * v r - star (u r) * deriv v r

def constantFlux (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (β : Measure (KPMsFixedHaarDisintegration.Omega A))
    (dk : Measure (K F)) (u v : Cover F ζ hζ → ℂ) (Y : ℝ) : ℂ :=
  ∫ ω, ∫ k, wronskian
    (fun r => constantTerm A dn ω.1 u (cuspLift A ω.1 (0,ω.2.out) k r))
    (fun r => constantTerm A dn ω.1 v (cuspLift A ω.1 (0,ω.2.out) k r)) Y ∂dk ∂β

def nonconstantFlux
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) (dk : Measure (K F))
    (u v : Cover F ζ hζ → ℂ) (Y : ℝ) : ℂ :=
  ∫ ω, ∫ x, ∫ k, wronskian
    (fun r => u (cuspLift A x.1 x.2.out k r) -
      constantTerm A dn x.1 u (cuspLift A x.1 x.2.out k r))
    (fun r => v (cuspLift A x.1 x.2.out k r) -
      constantTerm A dn x.1 v (cuspLift A x.1 x.2.out k r)) Y
    ∂dk ∂D.unipotent ω ∂KPMsFixedHaarDisintegration.probability A D.beta

def quotientCore (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (T : ℝ) : Set (X F ζ hζ) :=
  {x | ∀ j : Cusps A, P.projection U x ∉ endSet A j T}

def slabPairing (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (u v : Cover F ζ hζ → ℂ) (Y T : ℝ) : ℂ :=
  ∫ x in quotientCore A P T,
    star (quotientFunction (truncate A P dn Y u) x) *
      quotientFunction (truncate A P dn Y v) x ∂(R.quotientHaar)

end Atlas
end DedekindZetaZeroFree.KPMsGreenFlux

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chambers.L2DefectData
section







noncomputable section
namespace DedekindZetaZeroFree.KPChamberL2Defect

open MeasureTheory
open scoped ENNReal

abbrev chamber : Set ℂ := KPEisensteinChamber.chamber

theorem chamber_isOpen : IsOpen chamber := by
  exact isOpen_lt continuous_const Complex.continuous_re

section ScalarFormula
variable {G Q X H A : Type*} [Group G] [Fintype A]
  [AddCommGroup H] [Module ℂ H]

def series (lift : Q → G) (representative : X → G)
    (realize : ℂ → H →ₗ[ℂ] (G → ℂ)) (f : ℂ → H) (s : ℂ) (x : X) : ℂ :=
  ∑' q, realize s (f s) (lift q * representative x)

def quotientRealization (representative : X → G)
    (realize : ℂ → H →ₗ[ℂ] (G → ℂ)) (s : ℂ) : H →ₗ[ℂ] (X → ℂ) where
  toFun v x := realize s v (representative x)
  map_add' := by intro v w; ext x; simp
  map_smul' := by intro c v; ext x; simp

end ScalarFormula

def scalarJet {X : Type*} (g : ℂ → X → ℂ) (k : ℕ) (s : ℂ) : X → ℂ :=
  fun x => iteratedDerivWithin k (fun z => g z x) chamber s

def spectralCorrection {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (d : ℕ) (u : ℕ → ℂ → H) (k : ℕ) (s : ℂ) : H :=
  ∑ j ∈ Finset.Icc 1 (min k 2),
    ((Nat.choose k j : ℂ) *
      iteratedDerivWithin j (KPContinuation.spectralCoordinate (d : ℤ)) chamber s) •
        u (k - j) s

def graphNorm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Δ : H →ₗ.[ℂ] H) (u : Δ.domain) : ℝ := ‖(u : H)‖ + ‖Δ u‖

section CuspOutput
variable {Y A W : Type*} [MeasurableSpace Y] [Fintype A]
  [NormedAddCommGroup W]

end CuspOutput

section GraphEstimates
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

end GraphEstimates
end DedekindZetaZeroFree.KPChamberL2Defect

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chambers.OutgoingL2Data
section






noncomputable section
namespace DedekindZetaZeroFree.KPChamberOutgoingL2

open MeasureTheory Filter Topology
open scoped ENNReal

def compactDecayRate (d : ℕ) (L : Set ℂ) : ℝ :=
  (d : ℝ) * sInf ((fun s : ℂ => (1 / 3 : ℝ) + 2 * s.re) '' L)

def outgoingFactor (d : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((d : ℂ) * ((2 / 3 : ℂ) - 2 * s) * (t : ℂ))

section Charts
variable (F : Type*) [Field F] [NumberField F]
variable {G Q N A H : Type*} [Group G] [MeasurableSpace N] [Finite A]
    [AddCommGroup H] [Module ℂ H]

end Charts

end DedekindZetaZeroFree.KPChamberOutgoingL2

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residual.RadialCommutatorIntegral
section






noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff
namespace DedekindZetaZeroFree.KPCutoffSource
theorem incoming_commutator_integral (d : ℕ) {T : ℝ} (χ : SmoothCuspCutoff T)
    (s : ℂ) :
    (∫ t in (T-1)..(T+2), incomingCommutatorMultiplier d χ.toFun s t) =
      -(2 : ℂ)/3 - 4*s := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv χ.toFun) := χ.smooth.deriv'
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv χ.toFun)) := h1.deriv'
  let p : ℝ → ℂ := fun t => -((d:ℂ)⁻¹) * ((deriv χ.toFun t:ℝ):ℂ) +
    (2-2*((4:ℂ)/3+2*s))*(χ.toFun t:ℂ)
  have hp (t : ℝ) : HasDerivAt p (incomingCommutatorMultiplier d χ.toFun s t) t := by
    have ha := ((h1.differentiable (by simp) t).hasDerivAt.ofReal_comp).const_mul (-((d:ℂ)⁻¹))
    have hb := ((χ.smooth.differentiable (by simp) t).hasDerivAt.ofReal_comp).const_mul
      (2-2*((4:ℂ)/3+2*s))
    convert ha.add hb using 1; dsimp [p, incomingCommutatorMultiplier]; ring
  have hi : IntervalIntegrable (fun t => incomingCommutatorMultiplier d χ.toFun s t)
      volume (T-1) (T+2) := by
    apply Continuous.intervalIntegrable
    unfold incomingCommutatorMultiplier
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp t) hi]
  have hlo : χ.toFun =ᶠ[𝓝 (T-1)] (fun _ => (0:ℝ)) := by
    filter_upwards [Iio_mem_nhds (show T-1 < T by linarith)] with t ht
    exact χ.zero_below t ht.le
  have hhi : χ.toFun =ᶠ[𝓝 (T+2)] (fun _ => (1:ℝ)) := by
    filter_upwards [Ioi_mem_nhds (show T+1 < T+2 by linarith)] with t ht
    exact χ.one_above t ht.le
  have hlo' : deriv χ.toFun (T-1)=0 := by simpa using hlo.deriv_eq
  have hhi' : deriv χ.toFun (T+2)=0 := by simpa using hhi.deriv_eq
  simp only [p,hlo',hhi',χ.zero_below (T-1) (by linarith),
    χ.one_above (T+2) (by linarith),Complex.ofReal_zero,Complex.ofReal_one,mul_zero,mul_one,add_zero,zero_add,sub_zero]
  ring

theorem incoming_commutator_integral_full (d : ℕ) {T : ℝ} (χ : SmoothCuspCutoff T)
    (s : ℂ) :
    (∫ t, incomingCommutatorMultiplier d χ.toFun s t) = -(2:ℂ)/3 - 4*s := by
  have hsupport (t : ℝ) (ht : t ∉ Set.Ioc (T-1) (T+2)) :
      incomingCommutatorMultiplier d χ.toFun s t = 0 := by
    have hconst : ∃ c : ℝ, χ.toFun =ᶠ[𝓝 t] (fun _ => c) := by
      by_cases hlo : t < T
      · refine ⟨0, ?_⟩
        filter_upwards [Iio_mem_nhds hlo] with u hu
        exact χ.zero_below u hu.le
      · have hhi : T+1 < t := by
          have hnot : ¬(T-1 < t ∧ t ≤ T+2) := ht
          push Not at hnot
          have hlow : T-1 < t := by linarith
          have := hnot hlow
          linarith
        refine ⟨1, ?_⟩
        filter_upwards [Ioi_mem_nhds hhi] with u hu
        exact χ.one_above u hu.le
    obtain ⟨c,hc⟩ := hconst
    have hfirst : deriv χ.toFun t = 0 := by simpa only [deriv_const] using hc.deriv_eq
    have hsecond : deriv (deriv χ.toFun) t = 0 := by
      simpa only [deriv_const',deriv_const] using hc.deriv.deriv_eq
    simp [incomingCommutatorMultiplier,hfirst,hsecond]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupport]
  rw [← intervalIntegral.integral_of_le (show T-1 ≤ T+2 by linarith)]
  exact incoming_commutator_integral d χ s
end DedekindZetaZeroFree.KPCutoffSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.ContinuityAndUnipotentInvariance
section







noncomputable section
open scoped Classical NumberField ENNReal NNReal Topology
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabActualMean
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

 theorem cuspRepresentative_mem_rational (j : Cusps A) :
    cuspRepresentative A j ∈ KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ := by
  exact ⟨_, rfl⟩

 theorem root_mem_rational (t : F) :
    KPGlobalTorusFunctionData.N F ζ hζ
      (algebraMap F (KPGlobalTorusFunctionData.Adeles F) t) ∈
        KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ := by
  refine ⟨KPRationalAdelicSplitting.rationalPGLQuotient F (KubotaRankTwo.n F t), ?_⟩
  rw [KPRationalAdelicSplitting.rationalPGLHom_mk]
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ _ =
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ _
  congr 1
  exact (KPRationalAdelicSplitting.N_rational F ζ hζ t).symm

theorem integrand_eq_of_additive_quotient_eq
    (j : Cusps A) (f : Cover F ζ hζ → ℂ)
    (hf : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀ g,
      f (γ.val * g) = f g)
    (g : Cover F ζ hζ) (b c : KPGlobalTorusFunctionData.Adeles F)
    (hbc : (QuotientAddGroup.mk b : KPCompactFourier.AdditiveQuotient F) =
      QuotientAddGroup.mk c) :
    f (cuspRepresentative A j * KPGlobalTorusFunctionData.N F ζ hζ b *
      (cuspRepresentative A j)⁻¹ * g) =
    f (cuspRepresentative A j * KPGlobalTorusFunctionData.N F ζ hζ c *
      (cuspRepresentative A j)⁻¹ * g) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.eq.mp hbc
  have hcb : c = algebraMap F (KPGlobalTorusFunctionData.Adeles F) t + b := by
    change c = algebraMap F (NumberField.AdeleRing (𝓞 F) F) t + b
    rw [ht]
    abel
  rw [hcb, KPGlobalTorusFunctionData.N_add]
  let γ := cuspRepresentative A j *
    KPGlobalTorusFunctionData.N F ζ hζ
      (algebraMap F (KPGlobalTorusFunctionData.Adeles F) t) * (cuspRepresentative A j)⁻¹
  have hγ : γ ∈ KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ :=
    (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).mul_mem
      ((KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).mul_mem
        (cuspRepresentative_mem_rational A j) (root_mem_rational t))
      ((KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).inv_mem
        (cuspRepresentative_mem_rational A j))
  have he : cuspRepresentative A j *
      (KPGlobalTorusFunctionData.N F ζ hζ
        (algebraMap F (KPGlobalTorusFunctionData.Adeles F) t) *
          KPGlobalTorusFunctionData.N F ζ hζ b) * (cuspRepresentative A j)⁻¹ * g =
      γ * (cuspRepresentative A j * KPGlobalTorusFunctionData.N F ζ hζ b *
        (cuspRepresentative A j)⁻¹ * g) := by
    dsimp [γ]
    group
  rw [he]
  exact (hf ⟨γ, hγ⟩ _).symm

theorem integrand_joint_continuous
    (j : Cusps A) (f : Cover F ζ hζ → ℂ) (hcont : Continuous f)
    (hf : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀ g,
      f (γ.val * g) = f g) :
    Continuous (fun p : KPCompactFourier.AdditiveQuotient F × Cover F ζ hζ =>
      f (cuspRepresentative A j * KPGlobalTorusFunctionData.N F ζ hζ
        (KPCompactFourier.representative F p.1) * (cuspRepresentative A j)⁻¹ * p.2)) := by
  letI : IsTopologicalGroup (Cover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  apply (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
    (IsOpenQuotientMap.id (X := Cover F ζ hζ))).continuous_comp_iff.mp
  have hout (z : KPGlobalTorusFunctionData.Adeles F × Cover F ζ hζ) :
      f (cuspRepresentative A j * KPGlobalTorusFunctionData.N F ζ hζ
        (KPCompactFourier.representative F (QuotientAddGroup.mk z.1)) *
          (cuspRepresentative A j)⁻¹ * z.2) =
      f (cuspRepresentative A j * KPGlobalTorusFunctionData.N F ζ hζ z.1 *
        (cuspRepresentative A j)⁻¹ * z.2) :=
    integrand_eq_of_additive_quotient_eq A j f hf z.2 _ _ (Quotient.out_eq _)
  change Continuous (fun z : KPGlobalTorusFunctionData.Adeles F × Cover F ζ hζ =>
    f (cuspRepresentative A j * KPGlobalTorusFunctionData.N F ζ hζ
      (KPCompactFourier.representative F (QuotientAddGroup.mk z.1)) *
        (cuspRepresentative A j)⁻¹ * z.2))
  simp_rw [hout]
  exact hcont.comp (((continuous_const.mul
    ((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
      F ζ hζ).comp continuous_fst)).mul continuous_const).mul continuous_snd)

end DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabActualMean

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GreenIdentity.CoreShellPartition
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal Topology BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabCoreShell
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

theorem isClosed_quotientCore
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ) (Y : ℝ) :
    IsClosed (quotientCore A P Y) := by
  have ho (j : Cusps A) : IsOpen (endSet A j Y) := by
    have hc : IsOpenMap
        (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1)) := by
      have he := A.components.isOpenMap.comp (isOpenMap_sigmaMk (i := j.1))
      simpa only [Function.comp_def, A.components_formula] using he
    apply hc
    exact KPCuspSiegel.isOpenMap_projection F _ _
      (KPCuspSiegel.isOpen_highCusp F _ _)
  have heq : quotientCore A P Y =
      ⋂ j : Cusps A, (P.projection U) ⁻¹' (endSet A j Y)ᶜ := by
    ext x
    simp only [quotientCore, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_compl_iff]
  rw [heq]
  exact isClosed_iInter fun j =>
    (ho j).isClosed_compl.preimage (P.continuous U)

theorem endSet_antitone (j : Cusps A) {Y T : ℝ} (hY : 0 < Y) (hYT : Y ≤ T) :
    endSet A j T ⊆ endSet A j Y := by
  apply Set.image_mono
  apply Set.image_mono
  apply Set.image_mono
  intro x hx
  exact lt_of_le_of_lt
    (div_le_div_of_nonneg_right (Real.log_le_log hY hYT) (by positivity)) hx

theorem quotientCore_mono
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    {Y T : ℝ} (hY : 0 < Y) (hYT : Y ≤ T) :
    quotientCore A P Y ⊆ quotientCore A P T := by
  intro x hx j hj
  exact hx j (endSet_antitone A j hY hYT hj)

end DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabCoreShell

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.DominatedFlowDifferentiation
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal Topology BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsGreenFlux
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

theorem constantTerm_casimir_expansion
    (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (j : Cusps A) (f : Cover F ζ hζ → ℂ)
    (hfi : ∀ (word : List (KPSmoothActualFlowData.B F)) g,
      Integrable (fun q =>
        (word.foldr (fun b v => rightDerivative F ζ hζ b.1 b.2 v) f)
          (cuspRepresentative A j *
            KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) *
              (cuspRepresentative A j)⁻¹ * g)) dn) (g : Cover F ζ hζ) :
    constantTerm A dn j (casimir F ζ hζ f) g =
      ∑ w : NumberField.InfinitePlace F, -((1 : ℂ) / 4) *
        (constantTerm A dn j (rightDerivative F ζ hζ w 0
            (rightDerivative F ζ hζ w 0 f)) g -
         constantTerm A dn j (rightDerivative F ζ hζ w 1
            (rightDerivative F ζ hζ w 1 f)) g +
         2 * (constantTerm A dn j (rightDerivative F ζ hζ w 2
                (rightDerivative F ζ hζ w 4 f)) g +
              constantTerm A dn j (rightDerivative F ζ hζ w 4
                (rightDerivative F ζ hζ w 2 f)) g -
              constantTerm A dn j (rightDerivative F ζ hζ w 3
                (rightDerivative F ζ hζ w 5 f)) g -
              constantTerm A dn j (rightDerivative F ζ hζ w 5
                (rightDerivative F ζ hζ w 3 f)) g)) := by
  let orbit := fun q => cuspRepresentative A j *
    KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) *
      (cuspRepresentative A j)⁻¹ * g
  let d := fun (w : NumberField.InfinitePlace F) (i k : Fin 6) q =>
    rightDerivative F ζ hζ w i (rightDerivative F ζ hζ w k f) (orbit q)
  have hd (w : NumberField.InfinitePlace F) (i k : Fin 6) : Integrable (d w i k) dn := by
    simpa only [List.foldr_cons, List.foldr_nil] using hfi [(w,i), (w,k)] g
  have hm (w : NumberField.InfinitePlace F) :
      Integrable (fun q => d w 2 4 q + d w 4 2 q - d w 3 5 q - d w 5 3 q) dn :=
    (((hd w 2 4).add (hd w 4 2)).sub (hd w 3 5)).sub (hd w 5 3)
  have hs (w : NumberField.InfinitePlace F) :
      Integrable (fun q => -((1 : ℂ) / 4) *
        (d w 0 0 q - d w 1 1 q + 2 *
          (d w 2 4 q + d w 4 2 q - d w 3 5 q - d w 5 3 q))) dn :=
    (((hd w 0 0).sub (hd w 1 1)).add ((hm w).const_mul 2)).const_mul (-((1 : ℂ) / 4))
  change (∫ q, ∑ w : NumberField.InfinitePlace F, -((1 : ℂ) / 4) *
    (d w 0 0 q - d w 1 1 q + 2 *
      (d w 2 4 q + d w 4 2 q - d w 3 5 q - d w 5 3 q)) ∂dn) = _
  rw [integral_finsetSum _ (fun w _ => hs w)]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [integral_const_mul]
  rw [integral_add (f := fun q => d w 0 0 q - d w 1 1 q)
    (g := fun q => 2 * (d w 2 4 q + d w 4 2 q - d w 3 5 q - d w 5 3 q))
    ((hd w 0 0).sub (hd w 1 1)) ((hm w).const_mul 2),
    integral_sub (hd w 0 0) (hd w 1 1), integral_const_mul,
    integral_sub (f := fun q => d w 2 4 q + d w 4 2 q - d w 3 5 q)
      (((hd w 2 4).add (hd w 4 2)).sub (hd w 3 5)) (hd w 5 3),
    integral_sub (f := fun q => d w 2 4 q + d w 4 2 q)
      ((hd w 2 4).add (hd w 4 2)) (hd w 3 5),
    integral_add (hd w 2 4) (hd w 4 2)]
  rfl

theorem constant_term_commutes_of_rightDerivative_commutes
    (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (j : Cusps A) (f : Cover F ζ hζ → ℂ)
    (hfi : ∀ (word : List (KPSmoothActualFlowData.B F)) g,
      Integrable (fun q =>
        (word.foldr (fun b v => rightDerivative F ζ hζ b.1 b.2 v) f)
          (cuspRepresentative A j *
            KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) *
              (cuspRepresentative A j)⁻¹ * g)) dn)
    (hcomm : ∀ (word : List (KPSmoothActualFlowData.B F)), word.length ≤ 1 →
      ∀ (w : NumberField.InfinitePlace F) (i : Fin 6),
        let df := word.foldr (fun b v => rightDerivative F ζ hζ b.1 b.2 v) f
        rightDerivative F ζ hζ w i (constantTerm A dn j df) =
          constantTerm A dn j (rightDerivative F ζ hζ w i df)) :
    casimir F ζ hζ (constantTerm A dn j f) =
      constantTerm A dn j (casimir F ζ hζ f) := by
  have hfirst (w : NumberField.InfinitePlace F) (i : Fin 6) :
      rightDerivative F ζ hζ w i (constantTerm A dn j f) =
        constantTerm A dn j (rightDerivative F ζ hζ w i f) :=
    hcomm [] (by simp) w i
  have hsecond (w : NumberField.InfinitePlace F) (i k : Fin 6) :
      rightDerivative F ζ hζ w i
        (rightDerivative F ζ hζ w k (constantTerm A dn j f)) =
      constantTerm A dn j
        (rightDerivative F ζ hζ w i (rightDerivative F ζ hζ w k f)) := by
    rw [hfirst]
    exact hcomm [(w,k)] (by simp) w i
  funext g
  rw [constantTerm_casimir_expansion A dn j f hfi g]
  simp only [casimir, hsecond]

end DedekindZetaZeroFree.KPMsGreenFlux

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.GenuineSector.SmoothScalarAndCotangentTests
section






noncomputable section

open scoped Classical NumberField ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentChartZeroExtension
open KPContActualCotangentCountableShrinking KPContActualCotangentMeasurableFamilies
open KPContActualCotangentPieceHilbertSum KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentActualOverlap
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

 def sectorTestOverlapEnumeration (b a : ShrunkChart F ζ hζ U R P H) :
    KPContCotangentCorrectedNullEquivalence.NonsingularEnumeration2 b a :=
  KPContCotangentCorrectedNullEquivalence.withNonsingularity2
    (Classical.choice (enumeration_exists b a))

private theorem coordinates_originalPoint_ext (a : ShrunkChart F ζ hζ U R P H) (x : omega a) :
    coordinates a (KPContActualCotangentPieceReconstruction.originalPoint a x) = x := by
  apply Subtype.ext
  simp [KPContActualCotangentPieceReconstruction.originalPoint, coordinates, labeledA, labeledAInv]

private lemma continuous_q (a : ShrunkChart F ζ hζ U R P H) : Continuous (q a) := by
  have hcm : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative a.component)) := by
    have he : KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component) =
        (H.atlas U).components ∘ Sigma.mk a.component := by
      funext x; exact ((H.atlas U).components_formula a.component x).symm
    rw [he]
    exact ((H.atlas U).components.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk).continuous
  have hproj : Continuous (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)) :=
    continuous_quotient_mk'
  have hcomp : q a = KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
      ∘ KPCuspSiegel.projection F (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
      ∘ labeledA (placeEquiv F ζ hζ) := rfl
  rw [hcomp]
  exact hcm.comp (hproj.comp continuous_labeledA_placeEquiv)

private lemma T_symm_coord {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) i}
    (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) (w : E F)
    (k : Fin (d F) × Fin 3) :
    (T ψ x hx).symm w k =
      inner ℂ (twistedOperator ψ x (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k)) w := by
  have hb : T ψ x hx (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k)
      = twistedOperator ψ x (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k) := rfl
  have h1 : (T ψ x hx).symm w k
      = inner ℂ (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k) ((T ψ x hx).symm w) := by
    simpa using (EuclideanSpace.basisFun_inner (ι := Fin (d F) × Fin 3) (𝕜 := ℂ)
      ((T ψ x hx).symm w) k).symm
  rw [h1, ← inner_conj_symm]
  conv_lhs =>
    rw [← (T ψ x hx).symm_apply_apply (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k),
      LinearIsometryEquiv.inner_map_map (T ψ x hx).symm w
        (T ψ x hx (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k))]
  rw [inner_conj_symm, hb]

theorem extendedFields_zero_off_base_support (a : ShrunkChart F ζ hζ U R P H)
    (f : omega a → E F) (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hfK : ∀ y : omega a, f y ≠ 0 → q a y.val ∈ K)
    (b : ShrunkChart F ζ hζ U R P H) (x : omega b) (hx : q b x.val ∉ K) :
    extendedFields a (liftField a f) b x = 0 := by
  by_cases hb : q b x.val ∈ a.baseDomain
  · dsimp only [extendedFields]
    rw [dite_eq_left hb]
    let k := Nat.find (directDomainExists b a x hb)
    let e := (sectorTestOverlapEnumeration b a).branch k
    have he : x.val ∈ e.domain := Nat.find_spec (directDomainExists b a x hb)
    have ht : e.psi x.val ∈ omega a := ((sectorTestOverlapEnumeration b a).properties k).target_subset ⟨x.val, he, rfl⟩
    have hz : f ⟨e.psi x.val, ht⟩ = 0 := by
      by_contra hn
      apply hx
      rw [← ((sectorTestOverlapEnumeration b a).properties k).quotient_compatibility x.val he]
      exact hfK _ hn
    change (e.transport x.val he).symm (liftField a f
      (KPContActualCotangentPieceReconstruction.originalPoint a ⟨e.psi x.val, ht⟩)) = 0
    rw [liftField, coordinates_originalPoint_ext, hz, map_zero]
  · exact extendedFields_zero_off a _ b x hb

set_option maxHeartbeats 1200000 in
theorem smooth_extended_base_support (a : ShrunkChart F ζ hζ U R P H)
    (f : omega a → E F) (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hK : IsClosed K) (hKa : K ⊆ a.baseDomain)
    (hfK : ∀ y : omega a, f y ≠ 0 → q a y.val ∈ K)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) (ambientField a f) (omega a))
    (he : PointwiseEquivariant a (liftField a f))
    (b : ShrunkChart F ζ hζ U R P H) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientField b (extendedFields a (liftField a f) b)) (omega b) := by
  intro x hx
  by_cases hb : q b x ∈ a.baseDomain
  · let z : omega b := ⟨x, hx⟩
    let k := Nat.find (directDomainExists b a z hb)
    let e := (sectorTestOverlapEnumeration b a).branch k
    have hx' : x ∈ e.domain := Nat.find_spec (directDomainExists b a z hb)
    have hat : ∀ (d : Branch b a) (hd : d.Properties), x ∈ d.domain →
        ContDiffAt ℝ (⊤ : ℕ∞) (ambientField b (extendedFields a (liftField a f) b)) x := by
      intro d hd hxd
      cases d with
      | none => exact False.elim hxd
      | some d =>
        let g : KPContCotangentActualOverlap.M F → E F := fun y => WithLp.toLp 2 (fun j => inner ℂ
          (twistedOperator d.arrow y (EuclideanSpace.basisFun _ ℂ j))
          (ambientField a f (d.arrow.psi y)))
        have hψ := (smooth_metric d.arrow).1.contDiffAt (d.arrow.isOpen_domain.mem_nhds hxd)
        have ht := (smooth_operators d.arrow).2.contDiffAt (d.arrow.isOpen_domain.mem_nhds hxd)
        have htarget := d.target_shrinking hxd
        have ho : IsOpen (omega a) := continuous_labeledA_placeEquiv.isOpen_preimage _ a.domain_open
        have hf := (hs.contDiffAt (ho.mem_nhds htarget)).comp x hψ
        have hg : ContDiffAt ℝ (⊤ : ℕ∞) g x := by
          apply (contDiffAt_piLp 2).mpr
          intro j
          have htR := (ContinuousLinearMap.restrictScalarsL ℂ (E F) (E F) ℝ ℝ).contDiff.contDiffAt.comp x ht
          exact (htR.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun _ ℂ j))).inner ℂ hf
        apply hg.congr_of_eventuallyEq
        filter_upwards [d.arrow.isOpen_domain.mem_nhds hxd] with y hy
        have hys := d.source_shrinking hy
        have hyt := d.target_shrinking hy
        have hc : Continuous f := by
          convert hs.continuousOn.restrict using 1
          funext w
          change f w = ambientField a f w.val
          rw [ambientField, dite_eq_left w.property]
        have hmeas : Measurable (liftField a f) := (hc.comp (coordinates_continuous a)).measurable
        rw [ambientField, dite_eq_left hys]
        rw [extendedFields_overlap a (liftField a f) hmeas he b d y hy]
        apply PiLp.ext
        intro j
        rw [T_symm_coord]
        dsimp only [g]
        rw [ambientField, dite_eq_left hyt, liftField, coordinates_originalPoint_ext]
    exact (hat e ((sectorTestOverlapEnumeration b a).properties k) hx').contDiffWithinAt
  · have hxq : q b x ∉ K := fun h => hb (hKa h)
    have hn : ∀ᶠ y in 𝓝 x, q b y ∉ K :=
      (hK.isOpen_compl.preimage (continuous_q b)).mem_nhds hxq
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : E F))).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    unfold ambientField
    split_ifs with hyb
    · exact extendedFields_zero_off_base_support a f K hfK b ⟨y, hyb⟩ hy
    · rfl

end DedekindZetaZeroFree.KPContActualCotangentChartZeroExtension

namespace DedekindZetaZeroFree.KPContActualSectorSmoothTestModules

open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentOverlapRationalBranches
open KPContActualCotangentMeasurableFamilies KPContSectorSmoothFramesSupport
open KPContSectorScalarLineAlgebra KPContSectorCoveredQuotientVocabulary

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

abbrev ActualChart := ShrunkChart F ζ hζ U R P H

def SmoothOnLift {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : ActualChart (U := U) (H := H)) (f : omega a → W) : Prop :=
  ∃ g : KPContCotangentActualOverlap.M F → W, ContDiffOn ℝ (⊤ : ℕ∞) g (omega a) ∧ ∀ x : omega a, g x.val = f x

abbrev ScalarFields (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ 12) (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) :=
  ∀ a : ShrunkChart F ζ hζ U R P H, omega a → ℂ

def ScalarEquivariant (a : ActualChart (U := U) (H := H)) (f : omega a → ℂ) : Prop :=
  ∀ (γ : Gamma a) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ omega a),
    f ⟨(isotropyArrow a γ).psi x, isotropy_mem a γ x hx⟩ =
      (isotropyArrow a γ).phase x * f ⟨x, hx⟩

def ScalarCompatible (f : ScalarFields F ζ hζ U R P H) : Prop :=
  (∀ a, ScalarEquivariant a (f a)) ∧
  (∀ (a b : ActualChart (U := U) (H := H)) (e : ActualBranch a b)
      (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.arrow.domain),
    f b ⟨e.arrow.psi x, e.target_shrinking hx⟩ =
      e.arrow.phase x * f a ⟨x, e.source_shrinking hx⟩)

def scalarSupport (f : ScalarFields F ζ hζ U R P H) :
    Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  closure {x | ∃ (a : ActualChart (U := U) (H := H)) (y : omega a),
    q a y.val = x ∧ f a y ≠ 0}

theorem scalarSupport_add_subset (f g : ScalarFields F ζ hζ U R P H) :
    scalarSupport (f + g) ⊆ scalarSupport f ∪ scalarSupport g := by
  unfold scalarSupport
  rw [← closure_union]
  apply closure_mono
  rintro x ⟨a, y, hq, hne⟩
  by_cases hf : f a y = 0
  · exact Or.inr ⟨a, y, hq, fun hg => hne (by simp [hf, hg])⟩
  · exact Or.inl ⟨a, y, hq, hf⟩

theorem scalarSupport_smul_subset (c : ℂ) (f : ScalarFields F ζ hζ U R P H) :
    scalarSupport (c • f) ⊆ scalarSupport f := by
  apply closure_mono
  rintro x ⟨a, y, hq, hne⟩
  exact ⟨a, y, hq, fun hf => hne (by simp [hf])⟩

def scalarTests : Submodule ℂ (ScalarFields F ζ hζ U R P H) where
  carrier := {f | (∀ a, SmoothOnLift a (f a)) ∧ ScalarCompatible f ∧ IsCompact (scalarSupport f)}
  zero_mem' := by
    refine ⟨fun a => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩, ⟨?_, ?_⟩, ?_⟩
    · intro a γ x hx
      simp
    · intro a b e x hx
      simp
    · have hs : scalarSupport (0 : ScalarFields F ζ hζ U R P H) = ∅ := by
        simp only [scalarSupport, Pi.zero_apply, ne_eq, not_true_eq_false,
          and_false, exists_false, Set.setOf_false, closure_empty]
      rw [hs]
      exact isCompact_empty
  add_mem' := by
    intro f g hf hg
    have hs : scalarSupport (f + g) ⊆ scalarSupport f ∪ scalarSupport g := by
      unfold scalarSupport
      rw [← closure_union]
      apply closure_mono
      rintro x ⟨a, y, hq, hne⟩
      by_cases h : f a y = 0
      · exact Or.inr ⟨a, y, hq, fun hz => hne (by simp [h, hz])⟩
      · exact Or.inl ⟨a, y, hq, h⟩
    refine ⟨?_, ⟨?_, ?_⟩, (hf.2.2.union hg.2.2).of_isClosed_subset isClosed_closure hs⟩
    · intro a
      rcases hf.1 a with ⟨f', hf', hfl⟩
      rcases hg.1 a with ⟨g', hg', hgl⟩
      exact ⟨fun x => f' x + g' x, hf'.add hg', fun x => by simp [hfl, hgl]⟩
    · intro a γ x hx
      simp only [Pi.add_apply, hf.2.1.1 a γ x hx, hg.2.1.1 a γ x hx, mul_add]
    · intro a b e x hx
      simp only [Pi.add_apply, hf.2.1.2 a b e x hx, hg.2.1.2 a b e x hx, mul_add]
  smul_mem' := by
    intro c f hf
    have hs : scalarSupport (c • f) ⊆ scalarSupport f := by
      unfold scalarSupport
      apply closure_mono
      rintro x ⟨a, y, hq, hne⟩
      exact ⟨a, y, hq, fun hz => hne (by simp [hz])⟩
    refine ⟨?_, ⟨?_, ?_⟩, hf.2.2.of_isClosed_subset isClosed_closure hs⟩
    · intro a
      rcases hf.1 a with ⟨f', hf', hfl⟩
      exact ⟨fun x => c • f' x, hf'.const_smul c, fun x => by simp [hfl]⟩
    · intro a γ x hx
      simp only [Pi.smul_apply, smul_eq_mul, hf.2.1.1 a γ x hx]
      exact mul_left_comm _ _ _
    · intro a b e x hx
      simp only [Pi.smul_apply, smul_eq_mul, hf.2.1.2 a b e x hx]
      exact mul_left_comm _ _ _

abbrev S_U (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) :=
  ↥(scalarTests (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H))

def cotangentSupport (v : Family (U := U) (H := H)) :
    Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  closure {x | ∃ (a : ActualChart (U := U) (H := H)) (y : omega a),
    q a y.val = x ∧ coefficient v a y ≠ 0}

theorem exists_actual_lift (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (a : ActualChart (U := U) (H := H)) (y : omega a), q a y.val = x := by
  let cover := Classical.choice
    (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨z, hz⟩ := hn
  let y := labeledAInv (placeEquiv F ζ hζ) z.val
  have hy : labeledA (placeEquiv F ζ hζ) y = z.val := by
    funext k
    simp [y, labeledA, labeledAInv]
  refine ⟨cover.chart n, ⟨y, ?_⟩, ?_⟩
  · change labeledA (placeEquiv F ζ hζ) y ∈ (cover.chart n).domain
    rw [hy]
    exact z.property
  · change q (cover.chart n) y = x
    simpa only [KPContCotangentOverlapRationalBranches.q, hy, ShrunkChart.toBase] using hz

theorem cotangentSupport_eq (v : Family (U := U) (H := H)) :
    cotangentSupport v = tsupport (normSquare v) := by
  unfold cotangentSupport tsupport
  congr 1
  ext x
  constructor
  · rintro ⟨a, y, rfl, hne⟩
    simpa only [Function.mem_support, normSquare_chart, ne_eq, pow_eq_zero_iff,
      OfNat.ofNat_ne_zero, not_false_eq_true, NNReal.coe_eq_zero, nnnorm_eq_zero] using hne
  · intro hx
    obtain ⟨a, y, hq⟩ := exists_actual_lift x
    refine ⟨a, y, hq, ?_⟩
    rw [← hq] at hx
    simpa only [Function.mem_support, normSquare_chart, ne_eq, pow_eq_zero_iff,
      OfNat.ofNat_ne_zero, not_false_eq_true, NNReal.coe_eq_zero, nnnorm_eq_zero] using hx

theorem cotangentSupport_add (v w : Family (U := U) (H := H)) :
    cotangentSupport (v + w) ⊆ cotangentSupport v ∪ cotangentSupport w := by
  unfold cotangentSupport
  rw [← closure_union]
  apply closure_mono
  rintro x ⟨a, y, hq, hne⟩
  by_cases h : coefficient v a y = 0
  · exact Or.inr ⟨a, y, hq, fun hz => hne (by
      change coefficient v a y + coefficient w a y = 0
      simp only [h, hz, add_zero])⟩
  · exact Or.inl ⟨a, y, hq, h⟩

theorem cotangentSupport_smul (c : ℂ) (v : Family (U := U) (H := H)) :
    cotangentSupport (c • v) ⊆ cotangentSupport v := by
  unfold cotangentSupport
  apply closure_mono
  rintro x ⟨a, y, hq, hne⟩
  exact ⟨a, y, hq, fun hz => hne (by
    change c • coefficient v a y = 0
    simp only [hz, smul_zero])⟩

def cotangentTests : Submodule ℂ (Family (U := U) (H := H)) where
  carrier := {v | (∀ a, SmoothOnLift a (coefficient v a)) ∧ HasCompactSupport (normSquare v)}
  zero_mem' := by
    refine ⟨fun a => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩, ?_⟩
    change IsCompact (tsupport (normSquare (0 : Family (U := U) (H := H))))
    rw [← cotangentSupport_eq]
    have hs : cotangentSupport (0 : Family (U := U) (H := H)) = ∅ := by
      simp only [cotangentSupport, coefficient, Submodule.coe_zero, Pi.zero_apply,
        ne_eq, not_true_eq_false, and_false, exists_false, Set.setOf_false, closure_empty]
    rw [hs]
    exact isCompact_empty
  add_mem' := by
    intro v w hv hw
    refine ⟨?_, ?_⟩
    · intro a
      rcases hv.1 a with ⟨v', hv', hvl⟩
      rcases hw.1 a with ⟨w', hw', hwl⟩
      refine ⟨fun x => v' x + w' x, hv'.add hw', ?_⟩
      intro x
      change v' x.val + w' x.val = coefficient v a x + coefficient w a x
      rw [hvl, hwl]
    · change IsCompact (tsupport (normSquare (v + w)))
      rw [← cotangentSupport_eq]
      exact ((hv.2 : IsCompact (tsupport (normSquare v))).union
        (hw.2 : IsCompact (tsupport (normSquare w)))).of_isClosed_subset
          isClosed_closure (by simpa only [cotangentSupport_eq] using cotangentSupport_add v w)
  smul_mem' := by
    intro c v hv
    refine ⟨?_, ?_⟩
    · intro a
      rcases hv.1 a with ⟨v', hv', hvl⟩
      refine ⟨fun x => c • v' x, hv'.const_smul c, ?_⟩
      intro x
      change c • v' x.val = c • coefficient v a x
      rw [hvl]
    · change IsCompact (tsupport (normSquare (c • v)))
      rw [← cotangentSupport_eq]
      exact (hv.2 : IsCompact (tsupport (normSquare v))).of_isClosed_subset
        isClosed_closure (by simpa only [cotangentSupport_eq] using cotangentSupport_smul c v)

abbrev T_U (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) :=
  ↥(cotangentTests (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H))

def sectionFields (s : Sections F ζ hζ U R P H) : ScalarFields F ζ hζ U R P H :=
  fun a x => (isotropyChart a).coefficient s x.val

theorem sectionFields_add (s t : Sections F ζ hζ U R P H) :
    sectionFields (s + t) = sectionFields s + sectionFields t := by
  funext a x
  simp [sectionFields, LiftedChart.coefficient, mul_add]

theorem sectionFields_smul (c : ℂ) (s : Sections F ζ hζ U R P H) :
    sectionFields (c • s) = c • sectionFields s := by
  funext a x
  simp [sectionFields, LiftedChart.coefficient, mul_left_comm]

theorem sectionNorm_chart (s : Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (y : omega a) :
    sectionNorm F ζ hζ U R P H s (q a y.val) = ‖sectionFields s a y‖ := by
  rw [show q a y.val = (H.atlas U).components
      ⟨a.component, Quotient.mk _ (labeledA (placeEquiv F ζ hζ) y.val)⟩ from
    ((H.atlas U).components_formula _ _).symm]
  rw [sectionNorm_component]
  simp [sectionFields, LiftedChart.coefficient, isotropyChart,
    ChartKind.representative]

theorem sectionFields_injective :
    Function.Injective (sectionFields (F := F) (U := U) (H := H)) := by
  intro s t h
  have hz : sectionFields (s - t) = 0 := by
    have hsub : sectionFields (s - t) = sectionFields s - sectionFields t := by
      funext a x
      simp [sectionFields, LiftedChart.coefficient, mul_sub]
    rw [hsub, h, sub_self]
  have hn : ∀ x, sectionNorm F ζ hζ U R P H (s - t) x = 0 := by
    intro x
    obtain ⟨a, y, hy⟩ := exists_actual_lift x
    rw [← hy, sectionNorm_chart, hz]
    simp
  have he : s - t = 0 := by
    funext i
    apply Subtype.ext
    funext x
    have hn' := hn ((H.atlas U).components ⟨i, Quotient.mk _ x⟩)
    rw [sectionNorm_component] at hn'
    exact norm_eq_zero.mp hn'
  exact sub_eq_zero.mp he

theorem scalarSupport_sectionFields (s : Sections F ζ hζ U R P H) :
    scalarSupport (sectionFields s) = tsupport (sectionNorm F ζ hζ U R P H s) := by
  unfold scalarSupport tsupport
  congr 1
  ext x
  constructor
  · rintro ⟨a, y, rfl, hne⟩
    simpa only [Function.mem_support, sectionNorm_chart, norm_ne_zero_iff] using hne
  · intro hx
    obtain ⟨a, y, hq⟩ := exists_actual_lift x
    refine ⟨a, y, hq, ?_⟩
    rw [← hq] at hx
    simpa only [Function.mem_support, sectionNorm_chart, norm_ne_zero_iff] using hx

open KPContSectorPhaseComponentCharts in
 theorem shrink_exists (i : Fin (H.atlas U).componentCount) (p : SymmetricSpace F) :
    ∃ C : ShrunkChart F ζ hζ U R P H, C.component = i ∧ C.center = p ∧ p ∈ C.domain := by
  let O := Classical.choice (KPContSectorPhaseComponentCharts.orbifoldChart_exists F ζ hζ U R P H i p)
  letI : Finite (MulAction.stabilizer (Component F ζ hζ U R P H i) p) :=
    chart_stabilizer_finite F ζ hζ U R P H i p O
  letI := Fintype.ofFinite (MulAction.stabilizer (Component F ζ hζ U R P H i) p)
  obtain ⟨W,hWo,hpW,hWsub,hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) O.isOpen (Set.singleton_subset_iff.mpr O.center_mem)
  let V := ⋂ g : MulAction.stabilizer (Component F ζ hζ U R P H i) p,
    (fun x : SymmetricSpace F => (g.val : KPCuspArithmetic.PGL2 F) • x) ⁻¹' W
  have hopen : IsOpen V := isOpen_iInter_of_finite fun g =>
    hWo.preimage (KPCuspSiegel.continuous_action F g.val.val)
  have hsub : V ⊆ W := by
    intro x hx
    simpa using Set.mem_iInter.mp hx (1 : MulAction.stabilizer (Component F ζ hζ U R P H i) p)
  have hp : p ∈ V := by
    apply Set.mem_iInter.mpr; intro g
    change g.val • p ∈ W
    rw [MulAction.mem_stabilizer_iff.mp g.property]
    exact hpW (Set.mem_singleton p)
  refine ⟨⟨i,p,O,V,hopen,hWc.of_isClosed_subset isClosed_closure (closure_mono hsub),
    (closure_mono hsub).trans hWsub,?_⟩,rfl,rfl,hp⟩
  intro g
  ext x; constructor
  · rintro ⟨y,hy,rfl⟩
    apply Set.mem_iInter.mpr; intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, ← mul_smul] using Set.mem_iInter.mp hy (h*g)
  · intro hx
    refine ⟨(g.val : KPCuspArithmetic.PGL2 F)⁻¹ • x,?_, smul_inv_smul _ _⟩
    apply Set.mem_iInter.mpr; intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul]
      using Set.mem_iInter.mp hx (h*g⁻¹)

 def coord (g : KPCuspArithmetic.PGL2 F) (x : KPContCotangentActualOverlap.M F) :=
  labeledAInv (placeEquiv F ζ hζ) (g • labeledA (placeEquiv F ζ hζ) x)
 theorem coord_continuous (g : KPCuspArithmetic.PGL2 F) : Continuous (coord (ζ:=ζ) (hζ:=hζ) g) := by
  apply (CotangentLogCoframe.A (d F)).symm.continuous.comp
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp ((KPCuspSiegel.continuous_action F g).comp (by
    apply continuous_pi
    intro k
    exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous))
 theorem chart_coord (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    coordinateMap (isotropyChart a) (targetChart a b h) g = coord (ζ:=ζ) (hζ:=hζ) g.val := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  funext x
  simp [coordinateMap, isotropyChart, targetChart, ChartKind.representative, coord]
 theorem chart_omega (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) :
    (targetChart a b h).omega = (isotropyChart b).omega := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  rfl
 theorem omega_open (a : ShrunkChart F ζ hζ U R P H) : IsOpen (omega a) := by
  apply a.domain_open.preimage
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
 def make (a b : ShrunkChart F ζ hζ U R P H) (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    ActualBranch a b := by
  let he := KPCuspGenuineMonodromy.finiteComparison_exists F ζ hζ U _ g
  let r := he.choose
  let u := he.choose_spec.choose
  have hu := he.choose_spec.choose_spec
  have ht : Set.MapsTo (coordinateMap (isotropyChart a) (targetChart a b h) g)
      (omega a ∩ coord (ζ:=ζ) (hζ:=hζ) g.val ⁻¹' omega b) (isotropyChart b).omega := by
    rw [chart_coord a b h g]
    exact fun _ hx => omega_subset_larger b hx.2
  exact {
    component_eq := h
    arrow := {
      gamma := g, root := r⁻¹, levelLift := u,
      finite_comparison := by simpa only [inv_inv] using hu
      domain := omega a ∩ coord (ζ:=ζ) (hζ:=hζ) g.val ⁻¹' omega b
      isOpen_domain := (omega_open a).inter ((omega_open b).preimage (coord_continuous g.val))
      source := fun _ hx => omega_subset_larger a hx.1
      target := by rw [chart_omega a b h]; exact ht }
    source_shrinking := fun _ hx => hx.1
    target_shrinking := by
      change Set.MapsTo (coordinateMap (isotropyChart a) (targetChart a b h) g)
        (omega a ∩ coord (ζ:=ζ) (hζ:=hζ) g.val ⁻¹' omega b) (omega b)
      rw [chart_coord a b h g]
      exact fun _ hx => hx.2
    target_larger := ht }

private theorem scalarCompatible_transform (f : ScalarFields F ζ hζ U R P H)
    (hf : ScalarCompatible f) (a b : ActualChart (U := U) (H := H))
    (hc : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component))
    (x : omega a) (y : omega b) (hy : y.val = coord (ζ := ζ) (hζ := hζ) g.val x.val) :
    f b y = (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line a.component).rho g) : ℂ) * f a x := by
  let e := make a b hc g
  obtain ⟨u, hu⟩ := ((H.atlas U).line a.component).finite_comparison g
  let e' : ActualBranch a b := { e with arrow := { e.arrow with
    root := ((H.atlas U).line a.component).rho g
    levelLift := u
    finite_comparison := hu } }
  have hx : x.val ∈ e'.arrow.domain := by
    change x.val ∈ omega a ∩ coord (ζ := ζ) (hζ := hζ) g.val ⁻¹' omega b
    refine ⟨x.property, ?_⟩
    change coord (ζ := ζ) (hζ := hζ) g.val x.val ∈ omega b
    rw [← hy]; exact y.property
  have heq : e'.arrow.psi x.val = y.val := by
    change coordinateMap (isotropyChart a) (targetChart a b hc) g x.val = y.val
    rw [chart_coord]
    exact hy.symm
  have h := hf.2 a b e' x.val hx
  have htarget : (⟨e'.arrow.psi x.val, e'.target_shrinking hx⟩ : omega b) = y := Subtype.ext heq
  rw [htarget] at h
  convert h using 1
  rcases a with ⟨i, ca, oa, da, dao, dac, das, dai⟩
  rcases b with ⟨j, cb, ob, db, dbo, dbc, dbs, dbi⟩
  dsimp at hc
  subst j
  simp [Arrow.phase, e', e, make, targetChart, isotropyChart]

 def pointChart (i : Fin (H.atlas U).componentCount) (y : SymmetricSpace F) :
    ActualChart (U := U) (H := H) :=
  (shrink_exists (H := H) i y).choose
private theorem pointChart_component (i : Fin (H.atlas U).componentCount) (y : SymmetricSpace F) :
    (pointChart (H := H) i y).component = i :=
  (shrink_exists (H := H) i y).choose_spec.1
 theorem pointChart_mem (i : Fin (H.atlas U).componentCount) (y : SymmetricSpace F) :
    y ∈ (pointChart (H := H) i y).domain :=
  (shrink_exists (H := H) i y).choose_spec.2.2
 def pointLift (i : Fin (H.atlas U).componentCount) (y : SymmetricSpace F) :
    omega (pointChart (H := H) i y) :=
  ⟨labeledAInv (placeEquiv F ζ hζ) y, by
    change labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y) ∈ (pointChart (H := H) i y).domain
    have he : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y) = y := by
      funext k; simp [labeledA, labeledAInv]
    rw [he]; exact pointChart_mem i y⟩
 def gluedScalar (f : S_U F ζ hζ U R P H) (i : Fin (H.atlas U).componentCount)
    (y : SymmetricSpace F) : ℂ := f.val (pointChart i y) (pointLift i y)
private theorem gluedScalar_chart (f : S_U F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    gluedScalar f a.component (labeledA (placeEquiv F ζ hζ) x.val) = f.val a x := by
  unfold gluedScalar
  have hc := pointChart_component (H := H) a.component (labeledA (placeEquiv F ζ hζ) x.val)
  have hy : (pointLift (H := H) a.component (labeledA (placeEquiv F ζ hζ) x.val)).val =
      coord (ζ := ζ) (hζ := hζ) (1 : KPCuspArithmetic.PGL2 F) x.val := by
    simp [pointLift, coord, labeledAInv, labeledA]
  have h := scalarCompatible_transform f.val f.property.2.1 a
    (pointChart a.component (labeledA (placeEquiv F ζ hζ) x.val)) hc.symm 1 x
    (pointLift a.component (labeledA (placeEquiv F ζ hζ) x.val)) hy
  simpa using h

def archCoordinates : KPContCotangentActualOverlap.M F ≃L[ℝ] SymmetricSpace F :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := labeledA (placeEquiv F ζ hζ)
      invFun := labeledAInv (placeEquiv F ζ hζ)
      left_inv := fun x => by simp [labeledAInv, labeledA]
      right_inv := fun y => by funext k; simp [labeledAInv, labeledA]
      map_add' := fun x y => by funext k; simp [labeledA]
      map_smul' := fun c x => by funext k; simp [labeledA] }

 theorem gluedScalar_fiber (f : S_U F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (y : SymmetricSpace F) :
    gluedScalar f i y ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U := by
  intro ε hε
  let a := pointChart (H := H) i y
  let x := pointLift (H := H) i y
  let γ : Gamma a := ⟨(1, ε), central_label_mem a ε hε⟩
  have h := f.property.2.1.1 a γ x.val x.property
  have hψ : (isotropyArrow a γ).psi x.val = x.val := by
    simp [isotropyArrow, γ, Arrow.psi, coordinateMap, isotropyChart,
      ChartKind.representative, labeledAInv, labeledA]
  have hx : (⟨(isotropyArrow a γ).psi x.val, isotropy_mem a γ x.val x.property⟩ : omega a) = x :=
    Subtype.ext hψ
  rw [hx] at h
  have hp : (isotropyArrow a γ).phase x.val = (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) := by
    simp [Arrow.phase, isotropyArrow, isotropyChart, γ]
  rw [hp] at h
  exact h.symm
 theorem gluedScalar_covariant (f : S_U F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
    (y : SymmetricSpace F) :
    gluedScalar f i (g.val • y) =
      (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line i).rho g) : ℂ) * gluedScalar f i y := by
  let a := pointChart (H := H) i y
  let b := pointChart (H := H) i (g.val • y)
  let x := pointLift (H := H) i y
  let z := pointLift (H := H) i (g.val • y)
  have ha : a.component = i := pointChart_component i y
  have hb : b.component = i := pointChart_component i (g.val • y)
  have hgen : ∀ (j : Fin (H.atlas U).componentCount) (haj : a.component = j)
      (gb : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative j))
      (w : omega b), b.component = j →
      w.val = coord (ζ := ζ) (hζ := hζ) gb.val x.val →
      f.val b w = (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line j).rho gb) : ℂ) * f.val a x := by
    intro j haj gb w hbj hw
    subst j
    exact scalarCompatible_transform f.val f.property.2.1 a b hbj.symm gb x w hw
  exact hgen i ha g z hb (by
    dsimp [z, x, pointLift, coord]
    congr 1
    have hi : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y) = y := by
      funext k; simp [labeledA, labeledAInv]
    rw [hi])

def gluedSections (f : S_U F ζ hζ U R P H) : Sections F ζ hζ U R P H :=
  fun i => ⟨gluedScalar f i, gluedScalar_fiber f i, gluedScalar_covariant f i⟩
theorem gluedSections_fields (f : S_U F ζ hζ U R P H) :
    sectionFields (gluedSections f) = f.val := by
  funext a x
  simpa [sectionFields, LiftedChart.coefficient, isotropyChart,
    ChartKind.representative, gluedSections] using gluedScalar_chart f a x

theorem scalar_gluing (f : S_U F ζ hζ U R P H) :
    ∃! s : Sections F ζ hζ U R P H,
      IsSmoothSections F ζ hζ U R P H s ∧
      HasCompactSupport (sectionNorm F ζ hζ U R P H s) ∧ sectionFields s = f.val := by
  have hsmooth : IsSmoothSections F ζ hζ U R P H (gluedSections f) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro y
    let a := pointChart (H := H) i y
    have ha : a.component = i := pointChart_component i y
    obtain ⟨g, hg, he⟩ := f.property.1 a
    let A := archCoordinates (F := F) (ζ := ζ) (hζ := hζ)
    have hmem : A.symm y ∈ omega a := (pointLift (H := H) i y).property
    have hopen : IsOpen (omega a) := a.domain_open.preimage A.continuous
    have hd := (hg.contDiffAt (hopen.mem_nhds hmem)).comp y A.symm.contDiff.contDiffAt
    apply hd.congr_of_eventuallyEq
    have hn : a.domain ∈ 𝓝 y := a.domain_open.mem_nhds (pointChart_mem i y)
    filter_upwards [hn] with z hz
    let x : omega a := ⟨A.symm z, by
      change A (A.symm z) ∈ a.domain
      rw [A.apply_symm_apply]; exact hz⟩
    have hc := gluedScalar_chart f a x
    have hi : labeledA (placeEquiv F ζ hζ) x.val = z := A.apply_symm_apply z
    rw [hi, ha] at hc
    exact hc.trans (he x).symm
  have hsupport : HasCompactSupport (sectionNorm F ζ hζ U R P H (gluedSections f)) := by
    change IsCompact (tsupport _)
    rw [← scalarSupport_sectionFields, gluedSections_fields]
    exact f.property.2.2
  refine ⟨gluedSections f, ⟨hsmooth, hsupport, gluedSections_fields f⟩, ?_⟩
  intro s hs
  exact sectionFields_injective (hs.2.2.trans (gluedSections_fields f).symm)

def scalarSections : S_U F ζ hζ U R P H →ₗ[ℂ] Sections F ζ hζ U R P H where
  toFun f := Classical.choose (scalar_gluing f)
  map_add' := by
    intro f g
    apply sectionFields_injective
    rw [sectionFields_add]
    exact (Classical.choose_spec (scalar_gluing (f + g))).1.2.2.trans
      (congrArg₂ (· + ·) (Classical.choose_spec (scalar_gluing f)).1.2.2
        (Classical.choose_spec (scalar_gluing g)).1.2.2).symm
  map_smul' := by
    intro c f
    apply sectionFields_injective
    rw [sectionFields_smul]
    exact (Classical.choose_spec (scalar_gluing (c • f))).1.2.2.trans
      (congrArg (c • ·) (Classical.choose_spec (scalar_gluing f)).1.2.2).symm

theorem scalarSections_fields (f : S_U F ζ hζ U R P H) :
    sectionFields (scalarSections f) = f.val :=
  (Classical.choose_spec (scalar_gluing f)).1.2.2

theorem scalarSections_smooth (f : S_U F ζ hζ U R P H) :
    IsSmoothSections F ζ hζ U R P H (scalarSections f) :=
  (Classical.choose_spec (scalar_gluing f)).1.1

theorem scalarSections_compact (f : S_U F ζ hζ U R P H) :
    HasCompactSupport (sectionNorm F ζ hζ U R P H (scalarSections f)) :=
  (Classical.choose_spec (scalar_gluing f)).1.2.1

theorem sectionFields_mem (s : Sections F ζ hζ U R P H)
    (hs : IsSmoothSections F ζ hζ U R P H s)
    (hc : HasCompactSupport (sectionNorm F ζ hζ U R P H s)) :
    sectionFields s ∈ scalarTests := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro a
    refine ⟨(isotropyChart a).coefficient s, ?_, fun _ => rfl⟩
    have hA : ContDiff ℝ (⊤ : ℕ∞) (labeledA (placeEquiv F ζ hζ)) := by
      unfold labeledA
      fun_prop
    have he : (isotropyChart a).coefficient s =
        fun x => (s a.component).val (labeledA (placeEquiv F ζ hζ) x) := by
      funext x
      simp [LiftedChart.coefficient, isotropyChart, ChartKind.representative]
    rw [he]
    exact ((hs a.component).comp hA).contDiffOn
  · intro a γ x hx
    exact (unitary_phase (isotropyArrow a γ)).2.2.2 s x
      (a.closure_subset (subset_closure hx))
  · intro a b e x hx
    have hh := (unitary_phase e.arrow).2.2.2 s x hx
    have hcast : ∀ (i j : Fin (H.atlas U).componentCount) (h : i = j)
        (c : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
          (U := U) (R := R) (P := P) (H := H) j),
        (h.symm ▸ c).coefficient s = c.coefficient s := by
      intro i j h c
      subst j
      rfl
    have he : (targetChart a b e.component_eq).coefficient s =
        (isotropyChart b).coefficient s := hcast _ _ e.component_eq _
    simpa only [sectionFields, he] using hh
  · rw [scalarSupport_sectionFields]
    exact hc

set_option maxHeartbeats 800000 in

def groupTests : Submodule ℂ (KPFiniteCuspAtlas.genuineScalars F ζ hζ U) where
  carrier := {f | (∀ c, ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F => f.val (x,c))) ∧
    HasCompactSupport ((J F ζ hζ U).symm f).val}
  zero_mem' := by
    refine ⟨fun c => contDiff_const, ?_⟩
    simpa using (HasCompactSupport.zero : HasCompactSupport
      (0 : CoveredSpherical F ζ hζ U → ℂ))
  add_mem' := by
    intro f g hf hg
    refine ⟨fun c => (hf.1 c).add (hg.1 c), ?_⟩
    simpa only [map_add, Submodule.coe_add] using hf.2.add hg.2
  smul_mem' := by
    intro c f hf
    refine ⟨fun k => (hf.1 k).const_smul c, ?_⟩
    rw [map_smul]
    change IsCompact (tsupport (c • ((J F ζ hζ U).symm f).val))
    apply (hf.2 : IsCompact (tsupport ((J F ζ hζ U).symm f).val)).of_isClosed_subset
      isClosed_closure
    apply closure_mono
    intro x hx
    change c • ((J F ζ hζ U).symm f).val x ≠ 0 at hx
    change ((J F ζ hζ U).symm f).val x ≠ 0
    intro h
    exact hx (by rw [h, smul_zero])

def groupIdentification : S_U F ζ hζ U R P H ≃ₗ[ℂ] groupTests (F := F) (ζ := ζ)
    (hζ := hζ) (U := U) where
  toFun f := ⟨(H.atlas U).scalar_realization.symm (scalarSections f), by
    let g := (H.atlas U).scalar_realization.symm (scalarSections f)
    have he : S F ζ hζ U R P H ((J F ζ hζ U).symm g) = scalarSections f := by
      simp [S, g]
    refine ⟨?_, ?_⟩
    · have hg := (smooth_iff F ζ hζ U R P H ((J F ζ hζ U).symm g)).mpr
        (by rw [he]; exact scalarSections_smooth f)
      simpa only [IsSmoothCovered, LinearEquiv.apply_symm_apply] using hg
    · exact (hasCompactSupport_iff F ζ hζ U R P H ((J F ζ hζ U).symm g)).mpr
        (by rw [he]; exact scalarSections_compact f)⟩
  invFun g := ⟨sectionFields ((H.atlas U).scalar_realization g.val), by
    apply sectionFields_mem
    · have hg : IsSmoothCovered F ζ hζ U ((J F ζ hζ U).symm g.val) := by
        simpa only [IsSmoothCovered, LinearEquiv.apply_symm_apply] using g.property.1
      exact (smooth_iff F ζ hζ U R P H ((J F ζ hζ U).symm g.val)).mp hg
    · exact (hasCompactSupport_iff F ζ hζ U R P H ((J F ζ hζ U).symm g.val)).mp
        g.property.2⟩
  left_inv := by
    intro f
    apply Subtype.ext
    simpa only [LinearEquiv.apply_symm_apply] using scalarSections_fields f
  right_inv := by
    intro g
    apply Subtype.ext
    apply (H.atlas U).scalar_realization.injective
    rw [LinearEquiv.apply_symm_apply]
    apply sectionFields_injective
    exact scalarSections_fields _
  map_add' := by
    intro f g
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
  map_smul' := by
    intro c f
    apply Subtype.ext
    simp only [map_smul, Submodule.coe_smul, RingHom.id_apply]

def groupLift (f : KPFiniteCuspAtlas.genuineScalars F ζ hζ U)
    (g : KPSmoothActualFlowData.GInfinity F) (c : FiniteCover F ζ hζ) : ℂ :=
  f.val (KPMsFixedHaarDisintegration.archBasepoint F g,c)

def scalarCovered (f : S_U F ζ hζ U R P H) : GenuineCoveredScalars F ζ hζ U :=
  (J F ζ hζ U).symm (groupIdentification f).val

def scalarRestriction (a : ActualChart (U := U) (H := H)) :
    S_U F ζ hζ U R P H →ₗ[ℂ] (omega a → ℂ) where
  toFun f := f.val a
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def cotangentRestriction (a : ActualChart (U := U) (H := H)) :
    T_U F ζ hζ U R P H →ₗ[ℂ] (omega a → E F) where
  toFun v := coefficient v.val a
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def localSupport {W : Type*} [Zero W] (a : ActualChart (U := U) (H := H))
    (f : omega a → W) : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  closure (q a '' {x : KPContCotangentActualOverlap.M F | ∃ hx : x ∈ omega a, f ⟨x,hx⟩ ≠ 0})

def localScalarTests (a : ActualChart (U := U) (H := H)) : Submodule ℂ (omega a → ℂ) where
  carrier := {f | SmoothOnLift a f ∧ ScalarEquivariant a f ∧
    IsCompact (localSupport a f) ∧ localSupport a f ⊆ a.baseDomain}
  zero_mem' := by
    have hsupport : localSupport a (0 : omega a → ℂ) = ∅ := by
      simp only [localSupport, Pi.zero_apply, ne_eq, not_true_eq_false,
        exists_false, Set.setOf_false, Set.image_empty, closure_empty]
    refine ⟨⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩, ?_, ?_, ?_⟩
    · intro γ x hx
      simp
    · rw [hsupport]
      exact isCompact_empty
    · rw [hsupport]
      exact Set.empty_subset _
  add_mem' := by
    intro f g hf hg
    rcases hf with ⟨⟨f', hf', hf'lift⟩, hfEq, hfCompact, hfDomain⟩
    rcases hg with ⟨⟨g', hg', hg'lift⟩, hgEq, hgCompact, hgDomain⟩
    have hsupport : localSupport a (f + g) ⊆ localSupport a f ∪ localSupport a g := by
      unfold localSupport
      rw [← closure_union]
      apply closure_mono
      rintro _ ⟨x, ⟨hx, hne⟩, rfl⟩
      have hnonzero : f ⟨x, hx⟩ ≠ 0 ∨ g ⟨x, hx⟩ ≠ 0 := by
        by_contra h
        push_neg at h
        exact hne (by simp [h.1, h.2])
      rcases hnonzero with hf | hg
      · exact Or.inl ⟨x, ⟨hx, hf⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hx, hg⟩, rfl⟩
    refine ⟨⟨fun x => f' x + g' x, hf'.add hg', ?_⟩, ?_, ?_, ?_⟩
    · intro x
      simp only [Pi.add_apply, hf'lift, hg'lift]
    · intro γ x hx
      simp only [Pi.add_apply, hfEq γ x hx, hgEq γ x hx, mul_add]
    · exact (hfCompact.union hgCompact).of_isClosed_subset isClosed_closure hsupport
    · exact hsupport.trans (Set.union_subset hfDomain hgDomain)
  smul_mem' := by
    intro c f hf
    rcases hf with ⟨⟨f', hf', hf'lift⟩, hfEq, hfCompact, hfDomain⟩
    have hsupport : localSupport a (c • f) ⊆ localSupport a f := by
      unfold localSupport
      apply closure_mono
      rintro _ ⟨x, ⟨hx, hne⟩, rfl⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      intro hzero
      exact hne (by simp [hzero])
    refine ⟨⟨fun x => c • f' x, hf'.const_smul c, ?_⟩, ?_, ?_, ?_⟩
    · intro x
      simp only [Pi.smul_apply, hf'lift]
    · intro γ x hx
      simp only [Pi.smul_apply, smul_eq_mul, hfEq γ x hx]
      exact mul_left_comm _ _ _
    · exact hfCompact.of_isClosed_subset isClosed_closure hsupport
    · exact hsupport.trans hfDomain

def CotangentEquivariant (a : ActualChart (U := U) (H := H)) (f : omega a → E F) : Prop :=
  ∀ (γ : Gamma a) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ omega a),
    f ⟨(isotropyArrow a γ).psi x, isotropy_mem a γ x hx⟩ =
      T (isotropyArrow a γ) x (omega_subset_larger a hx) (f ⟨x,hx⟩)

def localCotangentTests (a : ActualChart (U := U) (H := H)) :
    Submodule ℂ (omega a → E F) where
  carrier := {f | SmoothOnLift a f ∧ CotangentEquivariant a f ∧
    IsCompact (localSupport a f) ∧ localSupport a f ⊆ a.baseDomain}
  zero_mem' := by
    have hsupport : localSupport a (0 : omega a → E F) = ∅ := by
      simp only [localSupport, Pi.zero_apply, ne_eq, not_true_eq_false,
        exists_false, Set.setOf_false, Set.image_empty, closure_empty]
    refine ⟨⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩, ?_, ?_, ?_⟩
    · intro γ x hx
      exact (map_zero _).symm
    · rw [hsupport]
      exact isCompact_empty
    · rw [hsupport]
      exact Set.empty_subset _
  add_mem' := by
    intro f g hf hg
    rcases hf with ⟨⟨f', hf', hf'lift⟩, hfEq, hfCompact, hfDomain⟩
    rcases hg with ⟨⟨g', hg', hg'lift⟩, hgEq, hgCompact, hgDomain⟩
    have hsupport : localSupport a (f + g) ⊆ localSupport a f ∪ localSupport a g := by
      unfold localSupport
      rw [← closure_union]
      apply closure_mono
      rintro _ ⟨x, ⟨hx, hne⟩, rfl⟩
      by_cases h : f ⟨x,hx⟩ = 0
      · exact Or.inr ⟨x, ⟨hx, fun hz => hne (by simp [h, hz])⟩, rfl⟩
      · exact Or.inl ⟨x, ⟨hx, h⟩, rfl⟩
    refine ⟨⟨fun x => f' x + g' x, hf'.add hg', ?_⟩, ?_, ?_, ?_⟩
    · intro x
      simp only [Pi.add_apply, hf'lift, hg'lift]
    · intro γ x hx
      simp only [Pi.add_apply, hfEq γ x hx, hgEq γ x hx, map_add]
    · exact (hfCompact.union hgCompact).of_isClosed_subset isClosed_closure hsupport
    · exact hsupport.trans (Set.union_subset hfDomain hgDomain)
  smul_mem' := by
    intro c f hf
    rcases hf with ⟨⟨f', hf', hf'lift⟩, hfEq, hfCompact, hfDomain⟩
    have hsupport : localSupport a (c • f) ⊆ localSupport a f := by
      unfold localSupport
      apply closure_mono
      rintro _ ⟨x, ⟨hx, hne⟩, rfl⟩
      exact ⟨x, ⟨hx, fun hz => hne (by simp [hz])⟩, rfl⟩
    refine ⟨⟨fun x => c • f' x, hf'.const_smul c, ?_⟩, ?_, ?_, ?_⟩
    · intro x
      simp only [Pi.smul_apply, hf'lift]
    · intro γ x hx
      simp only [Pi.smul_apply, hfEq γ x hx, map_smul]
    · exact hfCompact.of_isClosed_subset isClosed_closure hsupport
    · exact hsupport.trans hfDomain

private theorem coord_smooth (g : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (coord (ζ:=ζ) (hζ:=hζ) g) := by
  obtain ⟨B, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  let G : Fin (d F) → Matrix.GeneralLinearGroup (Fin 2) ℂ := fun k =>
    Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F ((placeEquiv F ζ hζ) k)).embedding B
  have he : coord (ζ:=ζ) (hζ:=hζ) (Matrix.ProjGenLinGroup.mk B) =
      fun x => (CotangentLogCoframe.A (d F)).symm
        (KPArch.productAction (d F) G (CotangentLogCoframe.A (d F) x)) := by
    funext x
    simp only [coord, labeledAInv]
    congr 1
    funext k
    change KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk B) (labeledA (placeEquiv F ζ hζ) x) ((placeEquiv F ζ hζ) k) = _
    rw [KPCuspSiegel.action_mk]
    simp [labeledA, KPCuspSiegel.glAction, KPArch.productAction, G]
  rw [he]
  exact (CotangentLogCoframe.A (d F)).symm.contDiff.comp
    (((KPArch.productAction_contDiff (d F) G).of_le
      (show (⊤ : ℕ∞) ≤ (⊤ : ℕ∞ω) from le_top)).comp (CotangentLogCoframe.A (d F)).contDiff)

private theorem separated (b : ShrunkChart F ζ hζ U R P H)
    (g : KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H b.component)
    (x : KPCuspGenuineMonodromy.SymmetricSpace F)
    (hx : x ∈ b.domain) (hg : g • x ∈ b.domain) : g ∈ b.Isotropy := by
  open KPContSectorPhaseComponentCharts in
    let g' : ArchComponent F ζ hζ U R P H b.component :=
      ⟨complexProjectiveEmbedding F g.val, Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩⟩
    have hh : g' ∈ MulAction.stabilizer _ b.center :=
      b.larger.separated g' ⟨g • x,
        ⟨x,b.closure_subset (subset_closure hx),complexProjectiveEmbedding_smul F g.val x⟩,
        b.closure_subset (subset_closure hg)⟩
    apply MulAction.mem_stabilizer_iff.mpr
    have ht := MulAction.mem_stabilizer_iff.mp hh
    change complexProjectiveEmbedding F g.val • b.center = b.center at ht
    rwa [complexProjectiveEmbedding_smul] at ht

namespace ScalarExtension

variable (a : ActualChart (U := U) (H := H))
abbrev G := KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)
 def value (f : localScalarTests a) (y : a.domain) : ℂ :=
  let A := archCoordinates (F := F) (ζ := ζ) (hζ := hζ)
  f.val ⟨A.symm y.val, by
    change A (A.symm y.val) ∈ a.domain
    rw [A.apply_symm_apply]; exact y.property⟩
private theorem value_equivariant (f : localScalarTests a) (g : G a)
    (y : a.domain) (hy : g.val • y.val ∈ a.domain) :
    value a f ⟨g.val • y.val, hy⟩ =
      (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line a.component).rho g) : ℂ) * value a f y := by
  have hg : g ∈ a.Isotropy := separated a g y.val y.property hy
  obtain ⟨u, hu⟩ := ((H.atlas U).line a.component).finite_comparison g
  let γ : Gamma a := ⟨(⟨g, hg⟩, ((H.atlas U).line a.component).rho g), u, hu⟩
  let A := archCoordinates (F := F) (ζ := ζ) (hζ := hζ)
  let x : omega a := ⟨A.symm y.val, by
    change A (A.symm y.val) ∈ a.domain
    rw [A.apply_symm_apply]; exact y.property⟩
  have h := f.property.2.1 γ x.val x.property
  have hψ : (isotropyArrow a γ).psi x.val = A.symm (g.val • y.val) := by
    simp only [isotropyArrow, γ, Arrow.psi, coordinateMap, isotropyChart,
      ChartKind.representative, inv_one, one_mul, mul_one]
    have hi : labeledA (placeEquiv F ζ hζ) x.val = y.val := A.apply_symm_apply _
    rw [hi]; rfl
  have hp : (isotropyArrow a γ).phase x.val =
      (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line a.component).rho g) : ℂ) := by
    simp [Arrow.phase, isotropyArrow, isotropyChart, γ]
  rw [hp] at h
  convert h using 1
  apply congrArg f.val
  exact Subtype.ext hψ.symm
  rfl
 def reachable (z : SymmetricSpace F) : Prop := ∃ g : G a, g.val • z ∈ a.domain
 def extended (f : localScalarTests a) (z : SymmetricSpace F) : ℂ :=
  if hz : reachable a z then
    let g := hz.choose
    (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line a.component).rho g) : ℂ)⁻¹ *
      value a f ⟨g.val • z, hz.choose_spec⟩
  else 0
private theorem extended_at (f : localScalarTests a) (z : SymmetricSpace F)
    (g : G a) (hg : g.val • z ∈ a.domain) :
    extended a f z =
      (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line a.component).rho g) : ℂ)⁻¹ *
      value a f ⟨g.val • z, hg⟩ := by
  have hz : reachable a z := ⟨g, hg⟩
  rw [extended, dif_pos hz]
  let h : G a := hz.choose
  have hh : h.val • z ∈ a.domain := hz.choose_spec
  have ht : (h * g⁻¹).val • (g.val • z) ∈ a.domain := by
    simpa [mul_smul] using hh
  have he := value_equivariant a f (h * g⁻¹) ⟨g.val • z, hg⟩ ht
  have hv : (h * g⁻¹).val • (g.val • z) = h.val • z := by simp [mul_smul]
  have hs : (⟨(h * g⁻¹).val • (g.val • z), ht⟩ : a.domain) = ⟨h.val • z, hh⟩ := Subtype.ext hv
  rw [hs] at he
  dsimp only
  change (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line a.component).rho h) : ℂ)⁻¹ *
      value a f ⟨h.val • z, hh⟩ = _
  rw [he]
  simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp
private theorem extended_source (f : localScalarTests a) (z : a.domain) :
    extended a f z.val = value a f z := by
  have h := extended_at a f z.val 1 (by simpa using z.property)
  simpa using h
 theorem extended_covariant (f : localScalarTests a) (g : G a) (z : SymmetricSpace F) :
    extended a f (g.val • z) =
      (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line a.component).rho g) : ℂ) * extended a f z := by
  by_cases hz : reachable a z
  · obtain ⟨h, hh⟩ := hz
    have ht : (h * g⁻¹).val • (g.val • z) ∈ a.domain := by simpa [mul_smul] using hh
    rw [extended_at a f z h hh, extended_at a f (g.val • z) (h * g⁻¹) ht]
    have hs : (⟨(h * g⁻¹).val • (g.val • z), ht⟩ : a.domain) = ⟨h.val • z, hh⟩ :=
      Subtype.ext (by simp [mul_smul])
    rw [hs]
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv]
    ring
  · have hgz : ¬ reachable a (g.val • z) := by
      rintro ⟨h, hh⟩
      exact hz ⟨h * g, by simpa [mul_smul] using hh⟩
    simp [extended, hz, hgz]
 theorem extended_fiber (f : localScalarTests a) (z : SymmetricSpace F) :
    extended a f z ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U := by
  by_cases hz : reachable a z
  · obtain ⟨g, hg⟩ := hz
    rw [extended_at a f z g hg]
    intro ε hε
    let γ : Gamma a := ⟨(1, ε), central_label_mem a ε hε⟩
    let A := archCoordinates (F := F) (ζ := ζ) (hζ := hζ)
    let x : omega a := ⟨A.symm (g.val • z), by
      change A (A.symm (g.val • z)) ∈ a.domain
      rw [A.apply_symm_apply]; exact hg⟩
    have h := f.property.2.1 γ x.val x.property
    have hψ : (isotropyArrow a γ).psi x.val = x.val := by
      simp [isotropyArrow, γ, Arrow.psi, coordinateMap, isotropyChart,
        ChartKind.representative, labeledAInv, labeledA]
    have hx : (⟨(isotropyArrow a γ).psi x.val, isotropy_mem a γ x.val x.property⟩ : omega a) = x :=
      Subtype.ext hψ
    rw [hx] at h
    have hp : (isotropyArrow a γ).phase x.val = (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) := by
      simp [Arrow.phase, isotropyArrow, isotropyChart, γ]
    rw [hp] at h
    change _ * (_ * f.val x) = _ * f.val x
    rw [mul_left_comm, ← h]
  · rw [extended, dif_neg hz]
    exact (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).zero_mem
 def base (z : SymmetricSpace F) : KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  (H.atlas U).components ⟨a.component, Quotient.mk _ z⟩
private theorem base_continuous : Continuous (base a) :=
  (H.atlas U).components.continuous.comp (continuous_sigmaMk.comp continuous_quotient_mk')
private theorem base_action (g : G a) (z : SymmetricSpace F) : base a (g.val • z) = base a z := by
  apply congrArg (fun t => (H.atlas U).components ⟨a.component, t⟩)
  exact Quotient.sound ⟨g, rfl⟩
private theorem extended_off_support (f : localScalarTests a) (z : SymmetricSpace F)
    (hz : base a z ∉ localSupport a f.val) : extended a f z = 0 := by
  by_cases hr : reachable a z
  · obtain ⟨g, hg⟩ := hr
    rw [extended_at a f z g hg]
    suffices h : value a f ⟨g.val • z, hg⟩ = 0 by rw [h, mul_zero]
    by_contra hn
    let A := archCoordinates (F := F) (ζ := ζ) (hζ := hζ)
    let x : omega a := ⟨A.symm (g.val • z), by
      change A (A.symm (g.val • z)) ∈ a.domain
      rw [A.apply_symm_apply]; exact hg⟩
    apply hz
    have hq : q a x.val = base a z := by
      rw [show q a x.val = base a (g.val • z) from by
        rw [KPContCotangentOverlapRationalBranches.q, ← (H.atlas U).components_formula]
        change base a (A (A.symm (g.val • z))) = base a (g.val • z)
        rw [A.apply_symm_apply], base_action]
    exact subset_closure ⟨x.val, ⟨x.property, hn⟩, hq⟩
  · exact dif_neg hr
private theorem action_smooth (g : G a) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : SymmetricSpace F => g.val • z) := by
  let A := archCoordinates (F := F) (ζ := ζ) (hζ := hζ)
  have h := A.contDiff.comp ((coord_smooth (ζ := ζ) (hζ := hζ) g.val).comp A.symm.contDiff)
  convert h using 1
  funext z
  change g.val • z = A (A.symm (g.val • A (A.symm z)))
  rw [A.apply_symm_apply, A.apply_symm_apply]
private theorem extended_smooth (f : localScalarTests a) :
    ContDiff ℝ (⊤ : ℕ∞) (extended a f) := by
  let A := archCoordinates (F := F) (ζ := ζ) (hζ := hζ)
  obtain ⟨f', hf', he⟩ := f.property.1
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : reachable a z
  · obtain ⟨g, hg⟩ := hz
    have hmem : A.symm (g.val • z) ∈ omega a := by
      change A (A.symm (g.val • z)) ∈ a.domain
      rw [A.apply_symm_apply]; exact hg
    have ho : IsOpen (omega a) := a.domain_open.preimage A.continuous
    have hd := (hf'.contDiffAt (ho.mem_nhds hmem)).comp z
      (A.symm.contDiff.comp (action_smooth a g)).contDiffAt
    have hc := hd.const_smul
      ((KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line a.component).rho g) : ℂ)⁻¹)
    apply hc.congr_of_eventuallyEq
    have hn : ∀ᶠ w in 𝓝 z, g.val • w ∈ a.domain :=
      (a.domain_open.preimage (action_smooth a g).continuous).mem_nhds hg
    filter_upwards [hn] with w hw
    rw [extended_at a f w g hw]
    congr 1
    exact (he ⟨A.symm (g.val • w), by
      change A (A.symm (g.val • w)) ∈ a.domain
      rw [A.apply_symm_apply]; exact hw⟩).symm
  · have hbase : base a z ∉ a.baseDomain := by
      rintro ⟨y, hy⟩
      have he : Quotient.mk (MulAction.orbitRel (G a) (SymmetricSpace F)) y.val = Quotient.mk _ z := by
        apply (fun heq => eq_of_heq (Sigma.mk.inj ((H.atlas U).components.injective heq)).2)
        change (H.atlas U).components ⟨a.component, KPCuspSiegel.projection F (G a) y.val⟩ =
          (H.atlas U).components ⟨a.component, Quotient.mk _ z⟩
        exact ((H.atlas U).components_formula _ _).trans hy
      obtain ⟨g, hg⟩ := Quotient.exact he
      exact hz ⟨g, by change g.val • z = y.val at hg; rw [hg]; exact y.property⟩
    have hk : base a z ∉ localSupport a f.val := fun h => hbase (f.property.2.2.2 h)
    have hn : ∀ᶠ w in 𝓝 z, base a w ∉ localSupport a f.val :=
      (isClosed_closure.isOpen_compl.preimage (base_continuous a)).mem_nhds hk
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hn] with w hw
    exact extended_off_support a f w hw
 def componentSection (f : localScalarTests a) :
    KPCuspGenuineMonodromy.sections F ζ hζ U ((H.atlas U).representative a.component)
      ((H.atlas U).line a.component).rho :=
  ⟨extended a f, extended_fiber a f, extended_covariant a f⟩

def sections (f : localScalarTests a) : Sections F ζ hζ U R P H :=
  Pi.single a.component (componentSection a f)
 theorem sections_smooth (f : localScalarTests a) :
    IsSmoothSections F ζ hζ U R P H (sections a f) := by
  intro i
  by_cases hi : i = a.component
  · subst i
    simpa only [sections, Pi.single_eq_same, componentSection] using extended_smooth a f
  · have he : (sections a f i).val = 0 := by
      simp [sections, Pi.single_eq_of_ne hi]
    rw [he]; exact contDiff_const
private theorem fields_source (f : localScalarTests a) (x : omega a) :
    sectionFields (sections a f) a x = f.val x := by
  let A := archCoordinates (F := F) (ζ := ζ) (hζ := hζ)
  have hs := extended_source a f ⟨A x.val, x.property⟩
  simp only [sectionFields, LiftedChart.coefficient, isotropyChart, ChartKind.representative,
    sections, Pi.single_eq_same, componentSection, map_one, Units.val_one, one_mul, one_smul]
  change extended a f (A x.val) = f.val x
  rw [hs]
  unfold value
  apply congrArg f.val
  exact Subtype.ext (A.symm_apply_apply _)
private theorem fields_off_support (f : localScalarTests a)
    (b : ActualChart (U := U) (H := H)) (x : omega b)
    (hx : q b x.val ∉ localSupport a f.val) : sectionFields (sections a f) b x = 0 := by
  by_cases hc : b.component = a.component
  · have he : (sections a f b.component).val
        (labeledA (placeEquiv F ζ hζ) x.val) =
        extended a f (labeledA (placeEquiv F ζ hζ) x.val) := by
      rcases b with ⟨j, cb, ob, db, dbo, dbc, dbs, dbi⟩
      dsimp at hc
      subst j
      simp [sections, componentSection]
    simp only [sectionFields, LiftedChart.coefficient, isotropyChart, ChartKind.representative,
      map_one, Units.val_one, one_mul, one_smul]
    rw [he]
    apply extended_off_support a f
    have hq : base a (labeledA (placeEquiv F ζ hζ) x.val) = q b x.val := by
      unfold base KPContCotangentOverlapRationalBranches.q
      rw [← hc, (H.atlas U).components_formula]
      rfl
    rwa [hq]
  · have hs : sections a f b.component = 0 := by simp [sections, Pi.single_eq_of_ne hc]
    simp [sectionFields, LiftedChart.coefficient, hs]
private theorem fields_support (f : localScalarTests a) :
    scalarSupport (sectionFields (sections a f)) = localSupport a f.val := by
  apply Set.Subset.antisymm
  · unfold scalarSupport
    apply closure_minimal _ isClosed_closure
    rintro z ⟨b, x, hx, hn⟩
    by_contra hz
    exact hn (fields_off_support a f b x (by rwa [hx]))
  · unfold scalarSupport localSupport
    apply closure_mono
    rintro z ⟨x, ⟨hx, hn⟩, rfl⟩
    exact ⟨a, ⟨x, hx⟩, rfl, by rwa [fields_source]⟩
 theorem sections_compact (f : localScalarTests a) :
    HasCompactSupport (sectionNorm F ζ hζ U R P H (sections a f)) := by
  change IsCompact (tsupport _)
  rw [← scalarSupport_sectionFields, fields_support]
  exact f.property.2.2.1
end ScalarExtension

def scalarZeroExtension (a : ActualChart (U := U) (H := H)) :
    localScalarTests a →ₗ[ℂ] S_U F ζ hζ U R P H where
  toFun f := ⟨sectionFields (ScalarExtension.sections a f),
    sectionFields_mem _ (ScalarExtension.sections_smooth a f) (ScalarExtension.sections_compact a f)⟩
  map_add' f g := by
    apply Subtype.ext
    have hs : ScalarExtension.sections a (f + g) =
        ScalarExtension.sections a f + ScalarExtension.sections a g := by
      funext i
      by_cases hi : i = a.component
      · subst i
        apply Subtype.ext
        funext z
        simp only [ScalarExtension.sections, Pi.single_eq_same, ScalarExtension.componentSection]
        unfold ScalarExtension.extended
        by_cases hz : ScalarExtension.reachable a z <;>
          simp [hz, ScalarExtension.value, mul_add]
      · simp [ScalarExtension.sections, Pi.single_eq_of_ne hi]
    change sectionFields (ScalarExtension.sections a (f + g)) = _
    rw [hs]
    funext b x
    simp [sectionFields, LiftedChart.coefficient, mul_add]
  map_smul' c f := by
    apply Subtype.ext
    have hs : ScalarExtension.sections a (c • f) = c • ScalarExtension.sections a f := by
      funext i
      by_cases hi : i = a.component
      · subst i
        apply Subtype.ext
        funext z
        simp only [ScalarExtension.sections, Pi.smul_apply, Pi.single_eq_same,
          Submodule.coe_smul, Pi.smul_apply, ScalarExtension.componentSection, smul_eq_mul]
        unfold ScalarExtension.extended
        by_cases hz : ScalarExtension.reachable a z
        · simp only [dif_pos hz, ScalarExtension.value, Submodule.coe_smul,
            Pi.smul_apply, smul_eq_mul]
          exact mul_left_comm _ _ _
        · simp [hz]
      · simp [ScalarExtension.sections, Pi.single_eq_of_ne hi]
    change sectionFields (ScalarExtension.sections a (c • f)) = _
    rw [hs]
    funext b x
    simp only [sectionFields, LiftedChart.coefficient, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul]
    exact mul_left_comm _ _ _

theorem smoothOnLift_ambient (a : ActualChart (U := U) (H := H))
    (f : omega a → E F) (hf : SmoothOnLift a f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (KPContActualCotangentChartZeroExtension.ambientField a f) (omega a) := by
  obtain ⟨g, hg, he⟩ := hf
  apply hg.congr
  intro x hx
  rw [KPContActualCotangentChartZeroExtension.ambientField, dif_pos hx]
  exact (he ⟨x, hx⟩).symm
 theorem localTensor_equivariant (a : ActualChart (U := U) (H := H))
    (f : localCotangentTests a) :
    KPContActualCotangentChartZeroExtension.PointwiseEquivariant a
      (KPContActualCotangentChartZeroExtension.liftField a f.val) := by
  intro γ y
  dsimp only [KPContActualCotangentChartZeroExtension.liftField]
  have hc : KPContActualCotangentPieceHilbertSum.coordinates a
      (KPContActualCotangentPieceHilbertSum.actualActionEquiv a γ y) =
      ⟨(isotropyArrow a γ).psi (KPContActualCotangentPieceHilbertSum.coordinates a y).val,
        isotropy_mem a γ _ (KPContActualCotangentPieceHilbertSum.coordinates a y).property⟩ :=
    Subtype.ext (KPContActualCotangentPieceHilbertSum.coordinates_action a γ y)
  rw [hc]
  exact f.property.2.1 γ _ _
 theorem localTensor_continuous (a : ActualChart (U := U) (H := H))
    (f : localCotangentTests a) : Continuous f.val := by
  obtain ⟨g, hg, he⟩ := f.property.1
  convert hg.continuousOn.restrict using 1
  exact (funext he).symm

def cotangentExtendedFamily (a : ActualChart (U := U) (H := H))
    (f : localCotangentTests a) : Family (U := U) (H := H) :=
  KPContActualCotangentChartZeroExtension.extendedFamily a
    (KPContActualCotangentChartZeroExtension.liftField a f.val)
    ((localTensor_continuous a f).comp
      (KPContActualCotangentPieceHilbertSum.coordinates_continuous a)).measurable
    (localTensor_equivariant a f)
 theorem cotangentExtendedFamily_test (a : ActualChart (U := U) (H := H))
    (f : localCotangentTests a) : cotangentExtendedFamily a f ∈ cotangentTests := by
  have hn : ∀ y : omega a, f.val y ≠ 0 → q a y.val ∈ localSupport a f.val := by
    intro y hy
    exact subset_closure ⟨y.val, ⟨y.property, hy⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · intro b
    refine ⟨KPContActualCotangentChartZeroExtension.ambientField b
      (coefficient (cotangentExtendedFamily a f) b), ?_, ?_⟩
    · exact KPContActualCotangentChartZeroExtension.smooth_extended_base_support a f.val
        (localSupport a f.val) isClosed_closure f.property.2.2.2 hn
        (smoothOnLift_ambient a f.val f.property.1) (localTensor_equivariant a f) b
    · intro x
      exact dif_pos x.property
  · change IsCompact (tsupport (normSquare (cotangentExtendedFamily a f)))
    apply f.property.2.2.1.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro z hz
    by_contra h
    obtain ⟨b, x, hx⟩ := exists_actual_lift (H := H) z
    apply hz
    rw [← hx, normSquare_chart]
    have he := KPContActualCotangentChartZeroExtension.extendedFields_zero_off_base_support a
      f.val (localSupport a f.val) hn b x (by rwa [hx])
    change ‖KPContActualCotangentChartZeroExtension.extendedFields a
      (KPContActualCotangentChartZeroExtension.liftField a f.val) b x‖₊ ^ 2 = 0
    rw [he]; simp

def cotangentZeroExtension (a : ActualChart (U := U) (H := H)) :
    localCotangentTests a →ₗ[ℂ] T_U F ζ hζ U R P H where
  toFun f := ⟨cotangentExtendedFamily a f, cotangentExtendedFamily_test a f⟩
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext b x
    change KPContActualCotangentChartZeroExtension.extendedFields a
      (KPContActualCotangentChartZeroExtension.liftField a (f + g).val) b x =
      KPContActualCotangentChartZeroExtension.extendedFields a
        (KPContActualCotangentChartZeroExtension.liftField a f.val) b x +
      KPContActualCotangentChartZeroExtension.extendedFields a
        (KPContActualCotangentChartZeroExtension.liftField a g.val) b x
    unfold KPContActualCotangentChartZeroExtension.extendedFields
    split_ifs <;> simp [KPContActualCotangentChartZeroExtension.liftField, map_add]
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    funext b x
    change KPContActualCotangentChartZeroExtension.extendedFields a
      (KPContActualCotangentChartZeroExtension.liftField a (c • f).val) b x =
      c • KPContActualCotangentChartZeroExtension.extendedFields a
        (KPContActualCotangentChartZeroExtension.liftField a f.val) b x
    unfold KPContActualCotangentChartZeroExtension.extendedFields
    split_ifs <;> simp [KPContActualCotangentChartZeroExtension.liftField, map_smul]

theorem cotangentZeroExtension_restrict (a : ActualChart (U := U) (H := H))
    (f : localCotangentTests a) : cotangentRestriction a (cotangentZeroExtension a f) = f.val := by
  funext x
  have hi : KPContActualCotangentPieceHilbertSum.coordinates a
      (KPContActualCotangentPieceReconstruction.originalPoint a x) = x := by
    apply Subtype.ext
    simp [KPContActualCotangentPieceHilbertSum.coordinates,
      KPContActualCotangentPieceReconstruction.originalPoint, labeledA, labeledAInv]
  have h := KPContActualCotangentChartZeroExtension.extendedFields_source a
    (KPContActualCotangentChartZeroExtension.liftField a f.val)
    (((localTensor_continuous a f).comp
      (KPContActualCotangentPieceHilbertSum.coordinates_continuous a)).measurable)
    (localTensor_equivariant a f) (KPContActualCotangentPieceReconstruction.originalPoint a x)
  rw [hi] at h
  exact h.trans (congrArg f.val hi)

theorem cotangentZeroExtension_zero (a : ActualChart (U := U) (H := H))
    (f : localCotangentTests a) (b : ActualChart (U := U) (H := H)) (x : omega b)
    (hx : q b x.val ∉ a.baseDomain) : coefficient (cotangentZeroExtension a f).val b x = 0 :=
  KPContActualCotangentChartZeroExtension.extendedFields_zero_off a _ b x hx

theorem cotangentZeroExtension_support (a : ActualChart (U := U) (H := H))
    (f : localCotangentTests a) :
    tsupport (normSquare (cotangentZeroExtension a f).val) = localSupport a f.val := by
  rw [← cotangentSupport_eq]
  apply Set.Subset.antisymm
  · unfold cotangentSupport
    apply closure_minimal _ isClosed_closure
    rintro z ⟨b, x, hx, hn⟩
    by_contra hz
    exact hn (KPContActualCotangentChartZeroExtension.extendedFields_zero_off_base_support a
      f.val (localSupport a f.val) (fun y hy => subset_closure
        ⟨y.val, ⟨y.property, hy⟩, rfl⟩) b x (by rwa [hx]))
  · unfold localSupport cotangentSupport
    apply closure_mono
    rintro z ⟨y, ⟨hy, hn⟩, rfl⟩
    refine ⟨a, ⟨y, hy⟩, rfl, ?_⟩
    have hr := congrFun (cotangentZeroExtension_restrict a f) ⟨y, hy⟩
    change cotangentRestriction a (cotangentZeroExtension a f) ⟨y, hy⟩ ≠ 0
    rwa [hr]

theorem cotangentRestriction_regular (a : ActualChart (U := U) (H := H))
    (v : T_U F ζ hζ U R P H) :
    SmoothOnLift a (cotangentRestriction a v) ∧ CotangentEquivariant a (cotangentRestriction a v) :=
  ⟨v.property.1 a, v.val.property.2.1 a⟩

theorem scalarRestriction_support_subset (a : ActualChart (U := U) (H := H))
    (f : S_U F ζ hζ U R P H) : localSupport a (scalarRestriction a f) ⊆ scalarSupport f.val := by
  unfold localSupport scalarSupport
  apply closure_mono
  rintro z ⟨x, ⟨hx, hn⟩, rfl⟩
  exact ⟨a, ⟨x, hx⟩, rfl, hn⟩

theorem cotangentRestriction_support_subset (a : ActualChart (U := U) (H := H))
    (v : T_U F ζ hζ U R P H) :
    localSupport a (cotangentRestriction a v) ⊆ tsupport (normSquare v.val) := by
  rw [← cotangentSupport_eq]
  unfold localSupport cotangentSupport
  apply closure_mono
  rintro z ⟨x, ⟨hx, hn⟩, rfl⟩
  exact ⟨a, ⟨x, hx⟩, rfl, hn⟩
private theorem scalar_zero_off_support (f : S_U F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a)
    (hx : q a x.val ∉ scalarSupport f.val) : f.val a x = 0 := by
  by_contra hn
  exact hx (subset_closure ⟨a, x, rfl, hn⟩)
private theorem tensor_zero_off_support (v : T_U F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a)
    (hx : q a x.val ∉ tsupport (normSquare v.val)) : coefficient v.val a x = 0 := by
  rw [← cotangentSupport_eq] at hx
  by_contra hn
  exact hx (subset_closure ⟨a, x, rfl, hn⟩)
private theorem overlap_component (a b : ShrunkChart F ζ hζ U R P H)
    (x : KPContCotangentActualOverlap.M F) (hx : q a x ∈ b.baseDomain) : a.component = b.component := by
  obtain ⟨y, hy⟩ := hx
  have hh : (H.atlas U).components
      ⟨b.component, KPCuspSiegel.projection F
        (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H b.component) y.val⟩ =
    (H.atlas U).components
      ⟨a.component, KPCuspSiegel.projection F
        (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
          (labeledA (placeEquiv F ζ hζ) x)⟩ := by
    simpa only [(H.atlas U).components_formula, ShrunkChart.toBase,
      KPContCotangentOverlapRationalBranches.q] using hy
  exact (congrArg Sigma.fst ((H.atlas U).components.injective hh)).symm
private theorem overlap_iff (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) (x : KPContCotangentActualOverlap.M F) :
    (x ∈ omega a ∧ q a x ∈ b.baseDomain) ↔
      ∃ g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component),
        x ∈ (make a b h g).arrow.domain := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  constructor
  · rintro ⟨hx, y, hy⟩
    have hi : Function.Injective (KPFiniteCuspAtlas.componentMap F ζ hζ U
        ((H.atlas U).representative i)) := by
      intro u v huv
      have he : (H.atlas U).components ⟨i,u⟩ = (H.atlas U).components ⟨i,v⟩ := by
        simpa only [(H.atlas U).components_formula] using huv
      exact eq_of_heq (Sigma.mk.inj ((H.atlas U).components.injective he)).2
    obtain ⟨g,hg⟩ := Quotient.exact (hi hy)
    change g • labeledA (placeEquiv F ζ hζ) x = y.val at hg
    refine ⟨g, hx, ?_⟩
    change labeledA (placeEquiv F ζ hζ) (coord (ζ:=ζ) (hζ:=hζ) g.val x) ∈ db
    have ha : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ)
        (g • labeledA (placeEquiv F ζ hζ) x)) = g • labeledA (placeEquiv F ζ hζ) x := by
      funext k; simp [labeledA, labeledAInv]
    rw [coord]
    have ha' : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ)
        (g.val • labeledA (placeEquiv F ζ hζ) x)) = g.val • labeledA (placeEquiv F ζ hζ) x := by
      funext k; simp [labeledA, labeledAInv]
    rw [ha']
    change g • labeledA (placeEquiv F ζ hζ) x ∈ db
    rw [hg]
    exact y.property
  · rintro ⟨g,hx,hg⟩
    refine ⟨hx, ⟨⟨labeledA (placeEquiv F ζ hζ) (coord (ζ:=ζ) (hζ:=hζ) g.val x), hg⟩, ?_⟩⟩
    change KPContCotangentOverlapRationalBranches.q _ (coord (ζ:=ζ) (hζ:=hζ) g.val x) =
      KPContCotangentOverlapRationalBranches.q _ x
    unfold KPContCotangentOverlapRationalBranches.q coord
    have ha : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ)
        (g • labeledA (placeEquiv F ζ hζ) x)) = g • labeledA (placeEquiv F ζ hζ) x := by
      funext k; simp [labeledA, labeledAInv]
    have ha' : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ)
        (g.val • labeledA (placeEquiv F ζ hζ) x)) = g.val • labeledA (placeEquiv F ζ hζ) x := by
      funext k; simp [labeledA, labeledAInv]
    rw [ha']
    apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i))
    exact Quotient.sound ⟨g, rfl⟩

theorem scalar_eq_of_restriction (a : ActualChart (U := U) (H := H))
    (f g : S_U F ζ hζ U R P H) (hf : scalarSupport f.val ⊆ a.baseDomain)
    (hg : scalarSupport g.val ⊆ a.baseDomain)
    (he : scalarRestriction a f = scalarRestriction a g) : f = g := by
  apply Subtype.ext
  funext b x
  by_cases hx : q b x.val ∈ a.baseDomain
  · have hc := overlap_component b a x.val hx
    obtain ⟨u, hu⟩ := (overlap_iff b a hc x.val).mp ⟨x.property, hx⟩
    let y : omega a := ⟨coord (ζ := ζ) (hζ := hζ) u.val x.val, hu.2⟩
    have hfy := scalarCompatible_transform f.val f.property.2.1 b a hc u x y rfl
    have hgy := scalarCompatible_transform g.val g.property.2.1 b a hc u x y rfl
    have hy : f.val a y = g.val a y := congrFun he y
    rw [hfy, hgy] at hy
    exact mul_left_cancel₀ (Units.ne_zero _) hy
  · rw [scalar_zero_off_support f b x (fun h => hx (hf h)),
      scalar_zero_off_support g b x (fun h => hx (hg h))]

theorem cotangent_eq_of_restriction (a : ActualChart (U := U) (H := H))
    (v w : T_U F ζ hζ U R P H) (hv : tsupport (normSquare v.val) ⊆ a.baseDomain)
    (hw : tsupport (normSquare w.val) ⊆ a.baseDomain)
    (he : cotangentRestriction a v = cotangentRestriction a w) : v = w := by
  apply Subtype.ext
  apply Subtype.ext
  funext b x
  by_cases hx : q b x.val ∈ a.baseDomain
  · have hc := overlap_component b a x.val hx
    obtain ⟨u, hu⟩ := (overlap_iff b a hc x.val).mp ⟨x.property, hx⟩
    let e := make b a hc u
    let y : omega a := ⟨e.arrow.psi x.val, e.target_shrinking hu⟩
    have hfy := v.val.property.2.2 b a e x.val hu
    have hgy := w.val.property.2.2 b a e x.val hu
    have hy : coefficient v.val a y = coefficient w.val a y := congrFun he y
    change v.val.val a y = w.val.val a y at hy
    rw [hfy, hgy] at hy
    exact (T e.arrow x.val hu).injective hy
  · exact (tensor_zero_off_support v b x (fun h => hx (hv h))).trans
      (tensor_zero_off_support w b x (fun h => hx (hw h))).symm

structure Properties : Prop where
  cotangent_support : ∀ v : Family (U := U) (H := H),
    cotangentSupport v = tsupport (normSquare v)
  scalar_add_support : ∀ f g : S_U F ζ hζ U R P H,
    scalarSupport (f + g).val ⊆ scalarSupport f.val ∪ scalarSupport g.val
  scalar_smul_support : ∀ (c : ℂ) (f : S_U F ζ hζ U R P H),
    scalarSupport (c • f).val ⊆ scalarSupport f.val
  cotangent_add_support : ∀ v w : T_U F ζ hζ U R P H,
    cotangentSupport (v + w).val ⊆ cotangentSupport v.val ∪ cotangentSupport w.val
  cotangent_smul_support : ∀ (c : ℂ) (v : T_U F ζ hζ U R P H),
    cotangentSupport (c • v).val ⊆ cotangentSupport v.val
  scalar_represented : ∀ f : S_U F ζ hζ U R P H,
    sectionFields (scalarSections f) = f.val
  scalar_smooth : ∀ f : S_U F ζ hζ U R P H,
    IsSmoothSections F ζ hζ U R P H (scalarSections f)
  scalar_support : ∀ f : S_U F ζ hζ U R P H,
    scalarSupport f.val = tsupport (sectionNorm F ζ hζ U R P H (scalarSections f))
  original_scalar_realization : ∀ f : S_U F ζ hζ U R P H,
    (groupIdentification f).val = (H.atlas U).scalar_realization.symm (scalarSections f)
  covered_realization : ∀ f : S_U F ζ hζ U R P H,
    S F ζ hζ U R P H (scalarCovered f) = scalarSections f
  covered_support : ∀ f : S_U F ζ hζ U R P H,
    scalarSupport f.val = KPContSectorCoveredQuotientVocabulary.q F ζ hζ U ''
      tsupport (scalarCovered f).val
  group_lift : ∀ (f : S_U F ζ hζ U R P H)
      (g : KPSmoothActualFlowData.GInfinity F) (c : FiniteCover F ζ hζ),
    (scalarCovered f).val (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ g * (c : ActualCover F ζ hζ)))) =
      (groupIdentification f).val.val (KPMsFixedHaarDisintegration.archBasepoint F g, c)
  group_spherical : ∀ (f : S_U F ζ hζ U R P H)
      (g : KPSmoothActualFlowData.GInfinity F)
      (k : KPContSectorArchSphericalFibers.KInfinity F) (c : FiniteCover F ζ hζ),
    groupLift (groupIdentification f).val (g * k.val) c =
      groupLift (groupIdentification f).val g c
  group_level_fixed : ∀ (f : S_U F ζ hζ U R P H)
      (g : KPSmoothActualFlowData.GInfinity F) (c : FiniteCover F ζ hζ)
      (u : U.toOpenSubgroup),
    groupLift (groupIdentification f).val g (c * u.val) =
      groupLift (groupIdentification f).val g c
  group_genuine : ∀ (f : S_U F ζ hζ U R P H)
      (g : KPSmoothActualFlowData.GInfinity F) (c : FiniteCover F ζ hζ)
      (ε : rootsOfUnity 3 F),
    groupLift (groupIdentification f).val g (KPCuspGenuineMonodromy.central F ζ hζ ε * c) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * groupLift (groupIdentification f).val g c
  covered_smooth_compact : ∀ f : S_U F ζ hζ U R P H,
    IsSmoothCovered F ζ hζ U (scalarCovered f) ∧ HasCompactSupport (scalarCovered f).val
  scalar_restriction_smooth : ∀ a (f : S_U F ζ hζ U R P H),
    SmoothOnLift a (scalarRestriction a f) ∧ ScalarEquivariant a (scalarRestriction a f)
  cotangent_restriction_smooth : ∀ a (v : T_U F ζ hζ U R P H),
    SmoothOnLift a (cotangentRestriction a v) ∧ CotangentEquivariant a (cotangentRestriction a v)
  scalar_restriction_extension : ∀ a (f : localScalarTests (U := U) (H := H) a),
    scalarRestriction a (scalarZeroExtension a f) = f.val
  cotangent_restriction_extension : ∀ a (v : localCotangentTests (U := U) (H := H) a),
    cotangentRestriction a (cotangentZeroExtension a v) = v.val
  scalar_extension_zero : ∀ a (f : localScalarTests (U := U) (H := H) a)
      (b : ActualChart (U := U) (H := H)) (x : omega b),
    q b x.val ∉ a.baseDomain → (scalarZeroExtension a f).val b x = 0
  cotangent_extension_zero : ∀ a (v : localCotangentTests (U := U) (H := H) a)
      (b : ActualChart (U := U) (H := H)) (x : omega b),
    q b x.val ∉ a.baseDomain → coefficient (cotangentZeroExtension a v).val b x = 0
  scalar_extension_support : ∀ a (f : localScalarTests (U := U) (H := H) a),
    scalarSupport (scalarZeroExtension a f).val = localSupport a f.val
  cotangent_extension_support : ∀ a (v : localCotangentTests (U := U) (H := H) a),
    tsupport (normSquare (cotangentZeroExtension a v).val) = localSupport a v.val
  scalar_local_restriction : ∀ a (f : S_U F ζ hζ U R P H),
    scalarSupport f.val ⊆ a.baseDomain → scalarRestriction a f ∈ localScalarTests a
  cotangent_local_restriction : ∀ a (v : T_U F ζ hζ U R P H),
    tsupport (normSquare v.val) ⊆ a.baseDomain → cotangentRestriction a v ∈ localCotangentTests a
  scalar_extension_restriction : ∀ a (f : S_U F ζ hζ U R P H)
      (h : scalarRestriction a f ∈ localScalarTests a),
    scalarSupport f.val ⊆ a.baseDomain → scalarZeroExtension a ⟨scalarRestriction a f,h⟩ = f
  cotangent_extension_restriction : ∀ a (v : T_U F ζ hζ U R P H)
      (h : cotangentRestriction a v ∈ localCotangentTests a),
    tsupport (normSquare v.val) ⊆ a.baseDomain → cotangentZeroExtension a ⟨cotangentRestriction a v,h⟩ = v

end DedekindZetaZeroFree.KPContActualSectorSmoothTestModules

namespace DedekindZetaZeroFree

theorem kp_cont_actual_sector_smooth_test_modules
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualSectorSmoothTestModules.Properties (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) := by
  letI : T2Space (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
    KPContSectorQuotientRelationsComparison.instT2SpaceRawXU F ζ hζ U
  open KPContActualSectorSmoothTestModules KPContActualCotangentMeasurableFamilies
    KPContSectorSmoothFramesSupport KPContSectorScalarLineAlgebra in
    refine {
      cotangent_support := cotangentSupport_eq
      scalar_add_support := fun f g => scalarSupport_add_subset f.val g.val
      scalar_smul_support := fun c f => scalarSupport_smul_subset c f.val
      cotangent_add_support := fun v w => cotangentSupport_add v.val w.val
      cotangent_smul_support := fun c v => cotangentSupport_smul c v.val
      scalar_represented := scalarSections_fields
      scalar_smooth := scalarSections_smooth
      scalar_support := fun f => by
        rw [← scalarSupport_sectionFields, scalarSections_fields]
      original_scalar_realization := fun _ => rfl
      covered_realization := fun f => by simp [scalarCovered, S, groupIdentification]
      covered_support := fun f => ?_
      group_lift := fun f g c => ?_
      group_spherical := fun f g k c => ?_
      group_level_fixed := fun f g c u => (groupIdentification f).val.property.2.2 _ _ _
      group_genuine := fun f g c ε => (groupIdentification f).val.property.2.1 _ _ _
      covered_smooth_compact := fun f => ?_
      scalar_restriction_smooth := fun a f => ⟨f.property.1 a, f.property.2.1.1 a⟩
      cotangent_restriction_smooth := cotangentRestriction_regular
      scalar_restriction_extension := fun a f => funext (ScalarExtension.fields_source a f)
      cotangent_restriction_extension := cotangentZeroExtension_restrict
      scalar_extension_zero := fun a f b x hx =>
        ScalarExtension.fields_off_support a f b x (fun h => hx (f.property.2.2.2 h))
      cotangent_extension_zero := cotangentZeroExtension_zero
      scalar_extension_support := ScalarExtension.fields_support
      cotangent_extension_support := cotangentZeroExtension_support
      scalar_local_restriction := fun a f hf => ?_
      cotangent_local_restriction := fun a v hv => ?_
      scalar_extension_restriction := fun a f h hf => ?_
      cotangent_extension_restriction := fun a v h hv => ?_ }
    · rw [← tsupport_sectionNorm F ζ hζ U R P H (scalarCovered f)]
      have he : S F ζ hζ U R P H (scalarCovered f) = scalarSections f := by
        simp [scalarCovered, S, groupIdentification]
      rw [he, ← scalarSupport_sectionFields, scalarSections_fields]
    · have he : J F ζ hζ U (scalarCovered f) = (groupIdentification f).val := by
        simp [scalarCovered]
      rw [← he]
      exact group_lift_formula F ζ hζ U (scalarCovered f) g c
    · unfold groupLift
      have he : KPMsFixedHaarDisintegration.archBasepoint F (g * k.val) =
          KPMsFixedHaarDisintegration.archBasepoint F g :=
        ((KPContSectorArchSphericalFibers.archBasepoint_eq_iff F g (g * k.val)).mpr ⟨k, rfl⟩).symm
      rw [he]
    · refine ⟨?_, (groupIdentification f).property.2⟩
      intro c
      simpa [IsSmoothCovered, scalarCovered] using (groupIdentification f).property.1 c
    · have hs := scalarRestriction_support_subset a f
      exact ⟨f.property.1 a, f.property.2.1.1 a,
        f.property.2.2.of_isClosed_subset isClosed_closure hs, hs.trans hf⟩
    · have hs := cotangentRestriction_support_subset a v
      exact ⟨v.property.1 a, v.val.property.2.1 a,
        v.property.2.of_isClosed_subset isClosed_closure hs, hs.trans hv⟩
    · refine scalar_eq_of_restriction a _ f ?_ hf ?_
      · change scalarSupport (sectionFields (ScalarExtension.sections a _)) ⊆ _
        rw [ScalarExtension.fields_support]
        exact (⟨scalarRestriction a f, h⟩ : localScalarTests a).property.2.2.2
      · exact funext (ScalarExtension.fields_source a ⟨scalarRestriction a f, h⟩)
    · refine cotangent_eq_of_restriction a _ v ?_ hv ?_
      · rw [cotangentZeroExtension_support]
        exact (⟨cotangentRestriction a v, h⟩ : localCotangentTests a).property.2.2.2
      · exact cotangentZeroExtension_restrict a ⟨cotangentRestriction a v, h⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.UpperRootNormalization
section






noncomputable section
open scoped NumberField Classical Matrix
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
private lemma eval_ext (a b : Adeles F)
    (h : ∀ v, adeleEval F v a = adeleEval F v b) : a = b := by
  apply Prod.ext
  · funext w
    exact h (Sum.inl w)
  · apply Subtype.ext
    funext q
    exact h (Sum.inr q)
private lemma projection_A_entry (y : Ideles F) (i j : Fin 2) :
    (projection F ζ hζ (KPRationalAdelicSplitting.A F ζ hζ y)) i j =
      (!![(y : Adeles F), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (Adeles F)) i j := by
  apply eval_ext F
  intro v
  have h := congrArg (fun M : KPLocalCover.LocalGL2 F v => M i j)
    (KPRationalAdelicSplitting.projection_A F ζ hζ y v)
  fin_cases i <;> fin_cases j <;>
    simpa [matrixEval, Matrix.GeneralLinearGroup.map_apply, KubotaRankTwo.d] using h
private lemma same_torus_projection (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    pglProjection F ζ hζ (KPRationalAdelicSplitting.pglA F ζ hζ
      (KPGlobalTorusFunctionData.p F ζ hζ t)) = pglProjection F ζ hζ t.val := by
  obtain ⟨A, hA, h10, h01⟩ := t.property
  let a := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit
  let d := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit
  let y := KPGlobalTorusFunctionData.p F ζ hζ t
  have hy : y = a * d⁻¹ := by
    apply Units.ext
    exact KPGlobalTorusFunctionData.ratio_formula F
      ⟨pglProjection F ζ hζ t.val, t.property⟩ A hA h10 h01
  have ha : (a : Adeles F) = A 0 0 := by simp [a]
  have hd : (d : Adeles F) = A 1 1 := by simp [d]
  have hm : projection F ζ hζ (KPRationalAdelicSplitting.A F ζ hζ y) *
      Matrix.GeneralLinearGroup.scalar (Fin 2) d = A := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal]
    simp only [projection_A_entry]
    fin_cases i <;> fin_cases j <;> simp [hy, h10, h01, ← hd, ha, mul_assoc]
  change QuotientGroup.mk' (scalarSubgroup F)
      (projection F ζ hζ (KPRationalAdelicSplitting.A F ζ hζ y)) = _
  rw [← hA, ← hm, map_mul]
  have hs : QuotientGroup.mk' (scalarSubgroup F)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) d) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨d, rfl⟩
  rw [hs, mul_one]

theorem coveredTorus_normalizes_upperRoot
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) :
    t.val * KPGlobalTorusFunctionData.N F ζ hζ x =
      KPGlobalTorusFunctionData.N F ζ hζ
        ((KPGlobalTorusFunctionData.p F ζ hζ t : KPAdeles F) * x) * t.val := by
  let y := KPGlobalTorusFunctionData.p F ζ hζ t
  let a := KPRationalAdelicSplitting.pglA F ζ hζ y
  have hk : t.val * a⁻¹ ∈ (pglProjection F ζ hζ).ker := by
    change pglProjection F ζ hζ (t.val * a⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [same_torus_projection F ζ hζ t, mul_inv_cancel]
  have hc : t.val * a⁻¹ ∈ Subgroup.center (CubicPGL2Adelic F ζ hζ) := by
    apply pglCentralInjection_central F ζ hζ
    rwa [pglCentralInjection_kernel]
  have hn : a * KPGlobalTorusFunctionData.N F ζ hζ x =
      KPGlobalTorusFunctionData.N F ζ hζ ((y : KPAdeles F) * x) * a := by
    have h := KPRationalAdelicSplitting.quotient_upper_diagonal F ζ hζ
      ((y : KPAdeles F) * x) y
    have he : (y : KPAdeles F) * x * (↑y⁻¹ : KPAdeles F) = x := by
      calc
        _ = x * ((y : KPAdeles F) * (↑y⁻¹ : KPAdeles F)) := by ring
        _ = x := by simp
    rw [he] at h
    exact h.symm
  have hcomm := Subgroup.mem_center_iff.mp hc
    (KPGlobalTorusFunctionData.N F ζ hζ ((y : KPAdeles F) * x))
  calc
    t.val * KPGlobalTorusFunctionData.N F ζ hζ x =
        (t.val * a⁻¹) * (a * KPGlobalTorusFunctionData.N F ζ hζ x) := by group
    _ = (t.val * a⁻¹) *
        (KPGlobalTorusFunctionData.N F ζ hζ ((y : KPAdeles F) * x) * a) := by rw [hn]
    _ = KPGlobalTorusFunctionData.N F ζ hζ ((y : KPAdeles F) * x) * t.val := by
      rw [← mul_assoc, ← hcomm]
      group
end DedekindZetaZeroFree.KPLiteralChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.CompactAndFlatSections
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem compactExtension_eq_flat
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (s : ℂ) (g : G F ζ hζ) :
    compactExtension F ζ hζ K hK (f.val 0) s g = f.val s g := by
  let t := Classical.choose (hK.2.1 g)
  let x := Classical.choose (Classical.choose_spec (hK.2.1 g))
  let k := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (hK.2.1 g)))
  have hg : g = (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hK.2.1 g)))
  have hv : f.val s g = f.val s (t.val * k.val) := by
    rw [hg, coveredTorus_normalizes_upperRoot, mul_assoc]
    exact literal_unipotent_invariance F ζ hζ K f s _ _
  change KPGlobalExceptionalParameter.realLogPower
    (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) s *
      f.val 0 (t.val * k.val) = _
  rw [hv]
  exact (f.property.2.1 s t k).symm

end DedekindZetaZeroFree.KPLiteralChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSectionLinearRelations
section







noncomputable section
open scoped NumberField Classical
open NumberField
namespace DedekindZetaZeroFree.KPLiteralTensorEquivariance.FiniteClearedCovariance
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem flat_finite_combination_of_zero
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (n : ℕ) (d : Fin n → ℂ)
    (v : Fin n → Flat F ζ hζ K)
    (hzero : ∀ g, f.val 0 g = ∑ i, d i * (v i).val 0 g) :
    ∀ z g, f.val z g = ∑ i, d i * (v i).val z g := by
  intro z g
  simp_rw [← KPLiteralChamber.compactExtension_eq_flat F ζ hζ K hK,
    KPLiteralChamber.compactExtension]
  simp_rw [mul_left_comm (d _)]
  rw [← Finset.mul_sum, hzero]

end DedekindZetaZeroFree.KPLiteralTensorEquivariance.FiniteClearedCovariance

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.RadialCuspFrames
section








noncomputable section
open scoped Classical NumberField
open MeasureTheory

namespace DedekindZetaZeroFree.KPBoundedCuspFrames

open scoped Matrix
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}

abbrev Parabolic (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (j : KPMsGreenFlux.Cusps A) :=
  KPCuspArithmetic.conjugatedStabilizer F
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
    ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2)

 def rationalHom : KPCuspArithmetic.PGL2 F →*
    KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ :=
  (QuotientGroup.lift (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) F))
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ)) (by
        rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
        exact KPRationalAdelicSplitting.rationalScalars_le_ker F ζ hζ)).codRestrict _ (by
    intro g
    induction g using Matrix.ProjGenLinGroup.induction_on with
    | mk G => exact ⟨KPRationalAdelicSplitting.rationalPGLQuotient F G, rfl⟩)
 theorem rationalHom_out (g : KPCuspArithmetic.PGL2 F) :
    (rationalHom (ζ := ζ) (hζ := hζ) g).val =
      KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
        (KPRationalAdelicSplitting.rationalPGLQuotient F g.out) := by
  conv_lhs => rw [← Quotient.out_eq g]
  rfl

def actualFiniteRepresentative (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (j : KPMsGreenFlux.Cusps A) : KPFiniteCuspAtlas.FiniteCover F ζ hζ :=
  (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ
    ((A.cuspAtlas j.1).representative j.2))⁻¹ * A.representative j.1

def actualCuspLift (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (j : KPMsGreenFlux.Cusps A) (p : KPCuspCharts.Cross F)
    (k : KPMsGreenFlux.K F) (r : ℝ) : KPMsGreenFlux.Cover F ζ hζ :=
  KPMsGreenFlux.cuspRepresentative A j *
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPMsGreenFlux.balancedArch (ζ := ζ) (hζ := hζ) p k r) *
        (actualFiniteRepresentative A j).val

 theorem rationalHom_product (g : KPCuspArithmetic.PGL2 F) :
    (rationalHom (ζ := ζ) (hζ := hζ) g).val =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map w.embedding g.out)) *
          (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ g).val := by
  rw [rationalHom_out]
  have hl : KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
      (KPRationalAdelicSplitting.rationalPGLQuotient F g.out) =
      KPMsClearedTruncationL2.rationalLift F ζ hζ g := by
    have hs : g = Matrix.ProjGenLinGroup.mk g.out := (Quotient.out_eq g).symm
    conv_rhs => rw [hs, KPMsClearedTruncationL2.rationalLift_mk]
    rw [KPRationalAdelicSplitting.rationalPGLHom_mk]
    rfl
  rw [hl]
  exact KPContinuation.RationalArchFiniteSplitting.rationalLift_product F ζ hζ g

private theorem insertion_commutes_finite (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) c.val :=
  KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.insertion_commutes_cover
    F ζ hζ a c

theorem actualCuspLift_arch_finite_formula
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (j : KPMsGreenFlux.Cusps A) (p : KPCuspCharts.Cross F)
    (k : KPMsGreenFlux.K F) (r : ℝ) :
    actualCuspLift A j p k r = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      ((fun w => Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map w.embedding
        ((A.cuspAtlas j.1).representative j.2).out)) *
          KPMsGreenFlux.balancedArch (ζ := ζ) (hζ := hζ) p k r) *
            (A.representative j.1).val := by
  let σ := (A.cuspAtlas j.1).representative j.2
  let a := KPMsGreenFlux.balancedArch (ζ := ζ) (hζ := hζ) p k r
  let s := KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ σ
  have hσ : KPMsGreenFlux.cuspRepresentative A j =
      (rationalHom (ζ := ζ) (hζ := hζ) σ).val := (rationalHom_out σ).symm
  unfold actualCuspLift actualFiniteRepresentative
  rw [hσ, rationalHom_product,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  have hs := (insertion_commutes_finite (ζ := ζ) (hζ := hζ) a s).symm
  change (_ * s.val) * _ * (s.val⁻¹ * _) = _
  rw [mul_assoc _ s.val _, hs.eq]
  dsimp only [σ, a]
  group

def componentCorrection (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (j : KPMsGreenFlux.Cusps A) : Parabolic A j →*
      KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1) :=
  KPCuspGenuineMonodromy.cuspInclusion F _
    ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in

structure Frames (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (dk : Measure (KPMsGreenFlux.K F)) where
  compactCross : Set (KPCuspCharts.Cross F)
  isCompact_cross : IsCompact compactCross
  bounded : KPMsGreenFlux.Cusps A → KPCuspCharts.Cross F → KPCuspCharts.Cross F
  bounded_mem : ∀ j p, bounded j p ∈ compactCross
  gamma : ∀ j : KPMsGreenFlux.Cusps A, KPCuspCharts.Cross F → Parabolic A j
  upperMatrix : KPMsGreenFlux.Cusps A → KPCuspCharts.Cross F →
    Matrix.GeneralLinearGroup (Fin 2) F
  upperMatrix_formula : ∀ j p,
    Matrix.ProjGenLinGroup.mk (upperMatrix j p) = (gamma j p : KPCuspArithmetic.PGL2 F)
  upper : ∀ j p, upperMatrix j p 1 0 = 0
  ratio : KPMsGreenFlux.Cusps A → KPCuspCharts.Cross F → Fˣ
  ratio_integral : ∀ j p, ratio j p ∈ KPCuspArithmetic.rationalUnits F
  ratio_formula : ∀ j p,
    upperMatrix j p 0 0 = (ratio j p : F) * upperMatrix j p 1 1
  horizontal_formula : ∀ j p i,
    (bounded j p).1 i = (KPCusp.complexPlace F i).embedding (ratio j p : F) * p.1 i +
      (KPCusp.complexPlace F i).embedding (upperMatrix j p 0 1 / upperMatrix j p 1 1)
  rationalCorrection : KPMsGreenFlux.Cusps A → KPCuspCharts.Cross F →
    KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ
  rationalCorrection_formula : ∀ j p,
    (rationalCorrection j p).val = KPMsGreenFlux.cuspRepresentative A j *
      KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
        (KPRationalAdelicSplitting.rationalPGLQuotient F (gamma j p).val.out) *
          (KPMsGreenFlux.cuspRepresentative A j)⁻¹
  centralPhase : KPMsGreenFlux.Cusps A → KPCuspCharts.Cross F → rootsOfUnity 3 F
  levelCorrection : KPMsGreenFlux.Cusps A → KPCuspCharts.Cross F → U.toOpenSubgroup
  finite_correction : ∀ j p,
    KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ
      (componentCorrection A j (gamma j p)).val *
          A.representative j.1 =
      KPCuspGenuineMonodromy.central F ζ hζ (centralPhase j p) *
        A.representative j.1 * (levelCorrection j p).val
  compactCorrection : KPMsGreenFlux.Cusps A → KPCuspCharts.Cross F → KPMsGreenFlux.K F
  arch_transition : ∀ j p k r,
    (fun w => Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map w.embedding
      (gamma j p : KPCuspArithmetic.PGL2 F).out)) *
        KPMsGreenFlux.balancedArch (ζ := ζ) (hζ := hζ) p k r =
      KPMsGreenFlux.balancedArch (ζ := ζ) (hζ := hζ)
        (bounded j p) (compactCorrection j p * k) r
  transition : ∀ j p k r,
    (rationalCorrection j p).val * actualCuspLift A j p k r =
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ (centralPhase j p) *
        actualCuspLift A j (bounded j p) (compactCorrection j p * k) r *
          (levelCorrection j p).val.val
  compact_preserves_haar : ∀ j p,
    MeasurePreserving (fun k => compactCorrection j p * k) dk dk

end DedekindZetaZeroFree.KPBoundedCuspFrames

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.PGL.UpperRowHeightModulus
section






noncomputable section
open Matrix
open scoped NumberField
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm
private theorem upper_local {K : Type*} [NormedField K]
    (A : GL (Fin 2) K) (h10 : A 1 0 = 0) :
    (‖A 1 1‖ / Real.sqrt ‖(GeneralLinearGroup.det A : K)‖) ^ (-2 : ℤ) =
      ‖A 0 0‖ / ‖A 1 1‖ := by
  have hd : (GeneralLinearGroup.det A : K) = A 0 0 * A 1 1 := by
    simp [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10]
  have hn : (GeneralLinearGroup.det A : K) ≠ 0 := Units.ne_zero _
  have ha : A 0 0 ≠ 0 := by intro h; apply hn; simp [hd, h]
  have hb : A 1 1 ≠ 0 := by intro h; apply hn; simp [hd, h]
  have hdpos : 0 < ‖(GeneralLinearGroup.det A : K)‖ := norm_pos_iff.mpr hn
  have hbpos : 0 < ‖A 1 1‖ := norm_pos_iff.mpr hb
  rw [_root_.zpow_neg, zpow_ofNat]
  have hs := Real.sq_sqrt (le_of_lt hdpos)
  have hsqrt : Real.sqrt ‖(GeneralLinearGroup.det A : K)‖ ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
  rw [div_pow, hs, hd, norm_mul]
  field_simp
  <;> ring

variable (F : Type) [Field F] [NumberField F]

theorem finite_row_modulus
    (A : KPChamberHeight.AdelGL F) (h10 : A 1 0 = 0)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    (KPChamberHeight.finiteFactor F ![0, 1] A v) ^ (-2 : ℤ) =
      ‖KPChamberHeight.finiteEval F v (A 0 0)‖ /
        ‖KPChamberHeight.finiteEval F v (A 1 1)‖ := by
  let Av := GeneralLinearGroup.map (KPChamberHeight.finiteEval F v) A
  have hv : Av 1 0 = 0 := by
    change KPChamberHeight.finiteEval F v (A 1 0) = 0
    rw [h10, map_zero]
  have he : KPChamberHeight.finiteFactor F ![0, 1] A v =
      ‖Av 1 1‖ / Real.sqrt ‖(GeneralLinearGroup.det Av : v.adicCompletion F)‖ := by
    simp [KPChamberHeight.finiteFactor, KPChamberHeight.rowAction,
      Fin.sum_univ_two, hv, Av, h10]
  rw [he]
  exact upper_local Av hv

theorem infinite_row_modulus
    (A : KPChamberHeight.AdelGL F) (h10 : A 1 0 = 0)
    (v : NumberField.InfinitePlace F) :
    (KPChamberHeight.infiniteFactor F ![0, 1] A v) ^ (-2 : ℤ) =
      (‖KPChamberHeight.infiniteEval F v (A 0 0)‖ /
        ‖KPChamberHeight.infiniteEval F v (A 1 1)‖) ^
          KPChamberHeight.infiniteDegree F v := by
  let Av := GeneralLinearGroup.map (KPChamberHeight.infiniteEval F v) A
  have hv : Av 1 0 = 0 := by
    change KPChamberHeight.infiniteEval F v (A 1 0) = 0
    rw [h10, map_zero]
  have he : KPChamberHeight.infiniteFactor F ![0, 1] A v =
      (‖Av 1 1‖ / Real.sqrt ‖(GeneralLinearGroup.det Av : v.Completion)‖) ^
        KPChamberHeight.infiniteDegree F v := by
    unfold KPChamberHeight.infiniteFactor
    dsimp only
    change (Real.sqrt (‖KPChamberHeight.rowAction
      (fun i => algebraMap F v.Completion (![0, 1] i)) Av 0‖ ^ 2 +
      ‖KPChamberHeight.rowAction
      (fun i => algebraMap F v.Completion (![0, 1] i)) Av 1‖ ^ 2) / _) ^ _ = _
    simp only [KPChamberHeight.rowAction, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      map_zero, map_one, zero_mul, one_mul, zero_add, hv, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [he, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
    upper_local Av hv, zpow_natCast]
  rfl

open scoped BigOperators

theorem upper_rowHeight_modulus
    (A : KPChamberHeight.AdelGL F) (h10 : A 1 0 = 0) :
    (KPChamberHeight.rowHeight F ![0, 1] A) ^ (-2 : ℤ) =
      (∏ v : NumberField.InfinitePlace F,
        (‖KPChamberHeight.infiniteEval F v (A 0 0)‖ /
          ‖KPChamberHeight.infiniteEval F v (A 1 1)‖) ^
            KPChamberHeight.infiniteDegree F v) *
      ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
        ‖KPChamberHeight.finiteEval F v (A 0 0)‖ /
          ‖KPChamberHeight.finiteEval F v (A 1 1)‖ := by
  have hr : (![0, 1] : Fin 2 → F) ≠ 0 := by
    intro h
    have := congrFun h 1
    simpa using this
  have hf : Function.HasFiniteMulSupport (KPChamberHeight.finiteFactor F ![0, 1] A) :=
    Filter.eventually_cofinite.mp
      (KPChamberHeight.finiteFactor_eventually_one F ![0, 1] hr A)
  unfold KPChamberHeight.rowHeight
  rw [mul_zpow, ← Finset.prod_zpow]
  simp_rw [infinite_row_modulus F A h10]
  congr 1
  rw [_root_.zpow_neg, zpow_ofNat, finprod_pow hf, ← finprod_inv_distrib]
  apply finprod_congr
  intro v
  exact finite_row_modulus F A h10 v
end DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.PGL.UpperRowHeightProducts
section






noncomputable section
open Matrix
open scoped NumberField BigOperators
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm

private theorem bottom_mul {K : Type*} [CommRing K]
    (B C : GL (Fin 2) K) (h10 : B 1 0 = 0) (j : Fin 2) :
    (B * C) 1 j = B 1 1 * C 1 j := by
  change (B.val * C.val) 1 j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, h10]

private theorem max_row_mul {K : Type*} [NormedField K]
    (B C : GL (Fin 2) K) (h10 : B 1 0 = 0) :
    max ‖(B * C) 1 0‖ ‖(B * C) 1 1‖ /
        Real.sqrt ‖(GeneralLinearGroup.det (B * C) : K)‖ =
      (‖B 1 1‖ / Real.sqrt ‖(GeneralLinearGroup.det B : K)‖) *
      (max ‖C 1 0‖ ‖C 1 1‖ / Real.sqrt ‖(GeneralLinearGroup.det C : K)‖) := by
  rw [bottom_mul B C h10, bottom_mul B C h10, norm_mul, norm_mul,
    ← mul_max_of_nonneg _ _ (norm_nonneg _), map_mul, Units.val_mul, norm_mul,
    Real.sqrt_mul (norm_nonneg _)]
  ring

private theorem euclidean_row_mul {K : Type*} [NormedField K]
    (B C : GL (Fin 2) K) (h10 : B 1 0 = 0) :
    Real.sqrt (‖(B * C) 1 0‖ ^ 2 + ‖(B * C) 1 1‖ ^ 2) /
        Real.sqrt ‖(GeneralLinearGroup.det (B * C) : K)‖ =
      (‖B 1 1‖ / Real.sqrt ‖(GeneralLinearGroup.det B : K)‖) *
      (Real.sqrt (‖C 1 0‖ ^ 2 + ‖C 1 1‖ ^ 2) /
        Real.sqrt ‖(GeneralLinearGroup.det C : K)‖) := by
  rw [bottom_mul B C h10, bottom_mul B C h10, norm_mul, norm_mul]
  have he : (‖B 1 1‖ * ‖C 1 0‖) ^ 2 + (‖B 1 1‖ * ‖C 1 1‖) ^ 2 =
      ‖B 1 1‖ ^ 2 * (‖C 1 0‖ ^ 2 + ‖C 1 1‖ ^ 2) := by ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    map_mul, Units.val_mul, norm_mul, Real.sqrt_mul (norm_nonneg _)]
  ring

variable (F : Type) [Field F] [NumberField F]

theorem finiteFactor_upper_mul (B C : KPChamberHeight.AdelGL F)
    (h10 : B 1 0 = 0)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    KPChamberHeight.finiteFactor F ![0, 1] (B * C) v =
      KPChamberHeight.finiteFactor F ![0, 1] B v *
        KPChamberHeight.finiteFactor F ![0, 1] C v := by
  let Bv := GeneralLinearGroup.map (KPChamberHeight.finiteEval F v) B
  let Cv := GeneralLinearGroup.map (KPChamberHeight.finiteEval F v) C
  have hv : Bv 1 0 = 0 := by
    change KPChamberHeight.finiteEval F v (B 1 0) = 0
    rw [h10, map_zero]
  simpa [KPChamberHeight.finiteFactor, KPChamberHeight.rowAction,
    Fin.sum_univ_two, map_mul, Bv, Cv, h10] using max_row_mul Bv Cv hv

theorem infiniteFactor_upper_mul (B C : KPChamberHeight.AdelGL F)
    (h10 : B 1 0 = 0) (v : NumberField.InfinitePlace F) :
    KPChamberHeight.infiniteFactor F ![0, 1] (B * C) v =
      KPChamberHeight.infiniteFactor F ![0, 1] B v *
        KPChamberHeight.infiniteFactor F ![0, 1] C v := by
  let Bv := GeneralLinearGroup.map (KPChamberHeight.infiniteEval F v) B
  let Cv := GeneralLinearGroup.map (KPChamberHeight.infiniteEval F v) C
  have hv : Bv 1 0 = 0 := by
    change KPChamberHeight.infiniteEval F v (B 1 0) = 0
    rw [h10, map_zero]
  have hrow (A : KPChamberHeight.AdelGL F) :
      KPChamberHeight.infiniteFactor F ![0, 1] A v =
        (Real.sqrt (‖(GeneralLinearGroup.map (KPChamberHeight.infiniteEval F v) A) 1 0‖ ^ 2 +
          ‖(GeneralLinearGroup.map (KPChamberHeight.infiniteEval F v) A) 1 1‖ ^ 2) /
          Real.sqrt ‖(GeneralLinearGroup.det
            (GeneralLinearGroup.map (KPChamberHeight.infiniteEval F v) A) : v.Completion)‖) ^
          KPChamberHeight.infiniteDegree F v := by
    unfold KPChamberHeight.infiniteFactor
    dsimp only
    simp only [KPChamberHeight.rowAction, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      map_zero, map_one, zero_mul, one_mul, zero_add]
  rw [hrow, hrow, hrow, map_mul]
  change _ = (Real.sqrt (‖Bv 1 0‖ ^ 2 + ‖Bv 1 1‖ ^ 2) / _) ^ _ * _
  rw [hv, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    Real.sqrt_sq (norm_nonneg _), euclidean_row_mul Bv Cv hv, mul_pow]

theorem rowHeight_upper_mul (B C : KPChamberHeight.AdelGL F)
    (h10 : B 1 0 = 0) :
    KPChamberHeight.rowHeight F ![0, 1] (B * C) =
      KPChamberHeight.rowHeight F ![0, 1] B *
        KPChamberHeight.rowHeight F ![0, 1] C := by
  have hr : (![0, 1] : Fin 2 → F) ≠ 0 := by
    intro h
    have := congrFun h 1
    simpa using this
  have hf (A : KPChamberHeight.AdelGL F) :
      Function.HasFiniteMulSupport (KPChamberHeight.finiteFactor F ![0, 1] A) :=
    Filter.eventually_cofinite.mp
      (KPChamberHeight.finiteFactor_eventually_one F ![0, 1] hr A)
  unfold KPChamberHeight.rowHeight
  simp_rw [finiteFactor_upper_mul F B C h10, infiniteFactor_upper_mul F B C h10]
  rw [Finset.prod_mul_distrib, finprod_mul_distrib (hf B) (hf C)]
  ring

theorem rowHeight_upper_compact_bounds
    (S : Set (KPChamberHeight.AdelPGL F)) (hS : IsCompact S) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ (B C : KPChamberHeight.AdelGL F), B 1 0 = 0 →
        ProjGenLinGroup.mk C ∈ S →
          m * KPChamberHeight.rowHeight F ![0, 1] B ≤
            KPChamberHeight.rowHeight F ![0, 1] (B * C) ∧
          KPChamberHeight.rowHeight F ![0, 1] (B * C) ≤
            M * KPChamberHeight.rowHeight F ![0, 1] B := by
  have hr : (![0, 1] : Fin 2 → F) ≠ 0 := by
    intro h
    have := congrFun h 1
    simpa using this
  let ℓ : KPChamberHeight.Line F := Projectivization.mk F ![0, 1] hr
  obtain ⟨m, M, hm, hmM, hb⟩ := KPChamberHeight.compact_uniform_height F S hS
  let z := KPChamberHeight.height F ℓ 1
  have hz : 0 < z := KPChamberHeight.height_pos F ℓ 1
  refine ⟨m * z, M * z, mul_pos hm hz, mul_le_mul_of_nonneg_right hmM hz.le, ?_⟩
  intro B C h10 hC
  obtain ⟨hl, hu⟩ := hb ℓ (ProjGenLinGroup.mk C) hC
  rw [KPChamberHeight.height_mk F ![0, 1] hr C] at hl hu
  have hB : 0 ≤ KPChamberHeight.rowHeight F ![0, 1] B :=
    (KPChamberHeight.rowHeight_pos F ![0, 1] hr B).le
  rw [rowHeight_upper_mul F B C h10]
  constructor
  · simpa only [z, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hl hB
  · simpa only [z, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hu hB

end DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Height.CompactRowDistortion
section







noncomputable section
open scoped NumberField Classical
open NumberField Matrix
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue
variable (F : Type) [Field F] [NumberField F]

 theorem baseRow_ne_zero : (![0, 1] : Fin 2 → F) ≠ 0 := by
  intro h
  have := congrFun h 1
  simpa using this

def actualBaseRowLine : KPChamberHeight.Line F :=
  Projectivization.mk F ![0, 1] (baseRow_ne_zero F)

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem actualCompactHeightImage_isCompact
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IsCompact (K : Set (KPLiteralRaw.G F ζ hζ))) :
    IsCompact ((coveredHeightProjection F ζ hζ) '' (K : Set _)) :=
  hK.image (coveredHeightProjection_continuous F ζ hζ)

theorem actualBaseRowHeight_compact_upper_bounds
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IsCompact (K : Set (KPLiteralRaw.G F ζ hζ))) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ (B : KPChamberHeight.AdelGL F) (k : K), B 1 0 = 0 →
        m * KPChamberHeight.height F (actualBaseRowLine F) (ProjGenLinGroup.mk B) ≤
          KPChamberHeight.height F (actualBaseRowLine F)
            (ProjGenLinGroup.mk B * coveredHeightProjection F ζ hζ k.val) ∧
        KPChamberHeight.height F (actualBaseRowLine F)
            (ProjGenLinGroup.mk B * coveredHeightProjection F ζ hζ k.val) ≤
          M * KPChamberHeight.height F (actualBaseRowLine F) (ProjGenLinGroup.mk B) := by
  obtain ⟨m, M, hm, hmM, hb⟩ :=
    KPGlobalResidualKernel.ChamberNorm.rowHeight_upper_compact_bounds F
      ((coveredHeightProjection F ζ hζ) '' (K : Set _))
      (actualCompactHeightImage_isCompact F ζ hζ K hK)
  refine ⟨m, M, hm, hmM, fun B k h10 => ?_⟩
  obtain ⟨C, hC⟩ := ProjGenLinGroup.mk_surjective
    (coveredHeightProjection F ζ hζ k.val)
  have hh := hb B C h10 (by rw [hC]; exact ⟨k.val, k.property, rfl⟩)
  rw [← hC, ← map_mul]
  simpa only [actualBaseRowLine, KPChamberHeight.height_mk] using hh

end DedekindZetaZeroFree.KPLiteralExceptionalResidue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Height.TorusRootCoordinates
section







noncomputable section
open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open NumberField Matrix IsDedekindDomain KPChamberHeight

private theorem row_map (A : KPChamberHeight.RatGL F) (B : KPChamberHeight.AdelGL F)
    {K : Type*} [Field K] (f : KPChamberHeight.Adele F →+* K) (j : Fin 2) :
    KPChamberHeight.rowAction (fun i => (f.comp (algebraMap F (KPChamberHeight.Adele F))) (![0,1] i))
      (GeneralLinearGroup.map f (GeneralLinearGroup.map (algebraMap F (KPChamberHeight.Adele F)) A * B)) j =
    KPChamberHeight.rowAction (fun i => (f.comp (algebraMap F (KPChamberHeight.Adele F))) (A 1 i))
      (GeneralLinearGroup.map f B) j := by
  simp [KPChamberHeight.rowAction, Fin.sum_univ_two, Matrix.mul_apply, map_add, map_mul]

private theorem finite_rational_mul (A : RatGL F) (B : AdelGL F)
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    finiteFactor F ![0,1] (GeneralLinearGroup.map (algebraMap F (Adele F)) A * B) v =
      finiteFactor F (fun i => A 1 i) B v /
        Real.sqrt ‖algebraMap F (v.adicCompletion F) (GeneralLinearGroup.det A : F)‖ := by
  unfold finiteFactor
  dsimp only
  erw [row_map F A B (finiteEval F v) 0, row_map F A B (finiteEval F v) 1]
  rw [map_mul, map_mul, Units.val_mul, norm_mul,
    Real.sqrt_mul (norm_nonneg _)]
  have hd : (GeneralLinearGroup.det
      (GeneralLinearGroup.map (finiteEval F v)
        (GeneralLinearGroup.map (algebraMap F (Adele F)) A)) : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) (GeneralLinearGroup.det A : F) := by
    change ((finiteEval F v).mapMatrix
      ((algebraMap F (Adele F)).mapMatrix A.val)).det = _
    rw [← RingHom.map_det, ← RingHom.map_det]
    rfl
  have hc : (finiteEval F v).comp (algebraMap F (Adele F)) =
      algebraMap F (v.adicCompletion F) := by ext a; rfl
  rw [hd, hc]
  ring
private theorem infinite_rational_mul (A : RatGL F) (B : AdelGL F)
    (v : InfinitePlace F) :
    infiniteFactor F ![0,1] (GeneralLinearGroup.map (algebraMap F (Adele F)) A * B) v =
      infiniteFactor F (fun i => A 1 i) B v /
        (Real.sqrt (v (GeneralLinearGroup.det A : F))) ^ v.mult := by
  unfold infiniteFactor
  dsimp only
  erw [row_map F A B (infiniteEval F v) 0, row_map F A B (infiniteEval F v) 1]
  rw [map_mul, map_mul, Units.val_mul, norm_mul,
    Real.sqrt_mul (norm_nonneg _)]
  have hd : (GeneralLinearGroup.det
      (GeneralLinearGroup.map (infiniteEval F v)
        (GeneralLinearGroup.map (algebraMap F (Adele F)) A)) : v.Completion) =
      algebraMap F v.Completion (GeneralLinearGroup.det A : F) := by
    change ((infiniteEval F v).mapMatrix
      ((algebraMap F (Adele F)).mapMatrix A.val)).det = _
    rw [← RingHom.map_det, ← RingHom.map_det]
    rfl
  have hc : (infiniteEval F v).comp (algebraMap F (Adele F)) =
      algebraMap F v.Completion := by ext a; rfl
  have hn : ‖algebraMap F v.Completion (GeneralLinearGroup.det A : F)‖ =
      v (GeneralLinearGroup.det A : F) := by
    rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe] <;> rfl
  rw [hd, hc, hn]
  change (_ / (Real.sqrt (v (GeneralLinearGroup.det A : F)) * _)) ^ v.mult = _
  rw [mul_comm (Real.sqrt (v (GeneralLinearGroup.det A : F))), div_mul_eq_div_div, div_pow]
  rfl

private theorem rational_det_sqrt_product (a : F) (ha : a ≠ 0) :
    (∏ v : InfinitePlace F, (Real.sqrt (v a)) ^ v.mult) *
      (∏ᶠ v : HeightOneSpectrum (RingOfIntegers F),
        Real.sqrt ‖algebraMap F (v.adicCompletion F) a‖) = 1 := by
  have hf : Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (RingOfIntegers F) =>
        ‖algebraMap F (v.adicCompletion F) a‖) :=
    Function.HasFiniteMulSupport.fun_comp_of_injective
      FinitePlace.equivHeightOneSpectrum.symm.injective
      (FinitePlace.hasFiniteMulSupport ha)
  have hfs : Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (RingOfIntegers F) =>
        Real.sqrt ‖algebraMap F (v.adicCompletion F) a‖) :=
    hf.comp Real.sqrt_one
  have hp : (∏ v : InfinitePlace F, v a ^ v.mult) *
      (∏ᶠ v : HeightOneSpectrum (RingOfIntegers F),
        ‖algebraMap F (v.adicCompletion F) a‖) = 1 := by
    rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F))]
    have he : ∀ v : FinitePlace F,
        ‖algebraMap F ((FinitePlace.equivHeightOneSpectrum v).adicCompletion F) a‖ = v a := by
      intro v
      change FinitePlace.equivHeightOneSpectrum.symm (FinitePlace.equivHeightOneSpectrum v) a = v a
      rw [Equiv.symm_apply_apply]
    simp_rw [he]
    exact NumberField.prod_abs_eq_one ha
  have hs : ((∏ v : InfinitePlace F, (Real.sqrt (v a)) ^ v.mult) *
      (∏ᶠ v : HeightOneSpectrum (RingOfIntegers F),
        Real.sqrt ‖algebraMap F (v.adicCompletion F) a‖)) ^ 2 = 1 := by
    rw [mul_pow, ← Finset.prod_pow, finprod_pow hfs]
    have he (v : InfinitePlace F) : ((Real.sqrt (v a)) ^ v.mult) ^ 2 = v a ^ v.mult := by
      rw [← pow_mul, mul_comm v.mult 2, pow_mul, Real.sq_sqrt (apply_nonneg v a)]
    simp_rw [he, Real.sq_sqrt (norm_nonneg _)]
    exact hp
  have hn : 0 ≤ (∏ v : InfinitePlace F, (Real.sqrt (v a)) ^ v.mult) *
      (∏ᶠ v : HeightOneSpectrum (RingOfIntegers F),
        Real.sqrt ‖algebraMap F (v.adicCompletion F) a‖) :=
    mul_nonneg (Finset.prod_nonneg (fun _ _ => pow_nonneg (Real.sqrt_nonneg _) _))
      (finprod_nonneg (fun _ => Real.sqrt_nonneg _))
  nlinarith

private theorem rowHeight_rational_mul (A : RatGL F) (B : AdelGL F) :
    rowHeight F ![0,1] (GeneralLinearGroup.map (algebraMap F (Adele F)) A * B) =
      rowHeight F (fun i => A 1 i) B := by
  have hr : (fun i => A 1 i) ≠ 0 := by
    intro h
    have hz : ∀ i, A 1 i = 0 := fun i => congrFun h i
    have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 1) A.mul_inv
    simpa [Matrix.mul_apply, hz] using hi
  have hf : Function.HasFiniteMulSupport (finiteFactor F (fun i => A 1 i) B) :=
    Filter.eventually_cofinite.mp (finiteFactor_eventually_one F _ hr B)
  have hd : Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (RingOfIntegers F) =>
        Real.sqrt ‖algebraMap F (v.adicCompletion F) (GeneralLinearGroup.det A : F)‖) :=
    (Function.HasFiniteMulSupport.fun_comp_of_injective
      FinitePlace.equivHeightOneSpectrum.symm.injective
      (FinitePlace.hasFiniteMulSupport (GeneralLinearGroup.det A).ne_zero)).comp Real.sqrt_one
  unfold rowHeight
  simp_rw [finite_rational_mul, infinite_rational_mul]
  rw [Finset.prod_div_distrib, finprod_div_distrib hf hd, div_mul_div_comm,
    rational_det_sqrt_product F _ (GeneralLinearGroup.det A).ne_zero, div_one]

theorem actualBaseRowHeight_rational_mul
    (γ : Matrix.ProjGenLinGroup (Fin 2) F) (g : KPLiteralRaw.G F ζ hζ) :
    KPChamberHeight.height F (actualBaseRowLine F)
        (coveredHeightProjection F ζ hζ (KPLiteralRaw.rationalLift F ζ hζ γ * g)) =
      KPChamberHeight.height F (KPChamberHeight.bottomRow F γ)
        (coveredHeightProjection F ζ hζ g) := by
  rw [map_mul, coveredHeightProjection_rationalLift]
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective γ
  obtain ⟨B, hB⟩ := ProjGenLinGroup.mk_surjective (coveredHeightProjection F ζ hζ g)
  rw [← hB, bottomRow_mk]
  change height F (actualBaseRowLine F)
    (ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap F (Adele F)) A) * ProjGenLinGroup.mk B) = _
  rw [← map_mul]
  simp only [actualBaseRowLine, height_mk]
  exact rowHeight_rational_mul F A B

private theorem ideleAbs_product (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (y : KPGlobalTorusFunctionData.Ideles F) :
    (((KPGlobalTorusFunctionData.ideleAbs F y : NNReal) : ℝ)) =
      (∏ w : InfinitePlace F, ‖KPChamberHeight.infiniteEval F w (y : KPAdeles F)‖ ^ 2) *
      ∏ᶠ q : HeightOneSpectrum (𝓞 F), ‖KPChamberHeight.finiteEval F q (y : KPAdeles F)‖ := by
  letI := primitive12_totallyComplex F ζ hζ
  have h := KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct.idele_localAbs_finprod F y
  let c : NNRealˣ →* ℝ := { toFun := fun a => ((a : NNReal) : ℝ), map_one' := rfl, map_mul' := fun a b => rfl }
  have hc : Function.Injective c := by
    intro a b hab
    apply Units.ext
    exact NNReal.coe_injective hab
  have he := congrArg c h
  rw [c.map_finprod_of_injective hc] at he
  let f : KPHilbert.Place F → ℝ := fun v =>
    c (Units.mk0 (KPGlobalCenterRationalCharacterExtension.localAbs F v
      (KPGlobalCubicIdelePairing.ideleEval F v y))
      (ne_of_gt (KPGlobalCenterRationalCharacterExtension.localAbs_pos F v
        (KPGlobalCubicIdelePairing.ideleEval F v y))))
  have hf : Function.HasFiniteMulSupport f :=
    (KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct.idele_localAbs_hasFiniteMulSupport F y).comp c.map_one
  have hA : (Set.range (Sum.inl : InfinitePlace F → KPHilbert.Place F) ∩
      Function.mulSupport f).Finite := hf.subset (Set.inter_subset_right)
  have hB : (Set.range (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F) ∩
      Function.mulSupport f).Finite := hf.subset (Set.inter_subset_right)
  have hsplit : (∏ᶠ v, f v) =
      (∏ w : InfinitePlace F, f (Sum.inl w)) * (∏ᶠ q, f (Sum.inr q)) := by
    rw [← finprod_mem_univ f]
    rw [show (Set.univ : Set (KPHilbert.Place F)) =
        Set.range (Sum.inl : InfinitePlace F → KPHilbert.Place F) ∪
        Set.range (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F) from by
      ext v; cases v <;> simp]
    rw [finprod_mem_union' (Set.disjoint_left.mpr (fun v hv hw => by
      obtain ⟨w, rfl⟩ := hv; obtain ⟨q, h⟩ := hw; exact Sum.inr_ne_inl h)) hA hB]
    congr 1
    · rw [finprod_mem_range Sum.inl_injective, finprod_eq_prod_of_fintype]
    · rw [finprod_mem_range Sum.inr_injective]
  change (∏ᶠ v, f v) = _ at he
  change c (KPGlobalTorusFunctionData.ideleAbs F y) = _
  rw [← he, hsplit]
  rfl

private theorem eval_upper_ratio {K : Type*} [NormedField K]
    (e : KPAdeles F →+* K) (B : KPChamberHeight.AdelGL F) (hB : B 1 0 = 0) :
    ‖e (KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F B hB : KPAdeles F)‖ =
      ‖e (B 0 0)‖ / ‖e (B 1 1)‖ := by
  unfold KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio
  rw [Units.val_mul, map_mul, norm_mul]
  have hi : e (↑(KPGlobalTorusBorelNormTwistTransport.iwasawaUpperUnits F B hB).2.unit⁻¹ : KPAdeles F) =
      (e (↑(KPGlobalTorusBorelNormTwistTransport.iwasawaUpperUnits F B hB).2.unit : KPAdeles F))⁻¹ := by
    exact Units.val_inv_eq_inv_val (Units.map e.toMonoidHom _)
  rw [hi, norm_inv, IsUnit.unit_spec, IsUnit.unit_spec, div_eq_mul_inv]

private theorem root_projection (x : KPAdeles F) :
    KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (KPGlobalTorusFunctionData.N F ζ hζ x) =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
        (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) x) := by
  change QuotientGroup.mk' _
    (KPAdelicCoverRestrictedProduct.projection F ζ hζ (KPRationalAdelicSplitting.N F ζ hζ x)) = _
  congr 1
  have ht (v : KPHilbert.Place F) :
      KPAdelicCoverRestrictedProduct.matrixEval F v
        (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) x) =
      KubotaRankTwo.n (KPHilbert.Completion F v) (KPAdelicCoverRestrictedProduct.adeleEval F v x) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPAdelicCoverRestrictedProduct.matrixEval, Matrix.GeneralLinearGroup.transvection,
        Matrix.transvection, Matrix.single, KubotaRankTwo.n]
  apply Units.ext
  ext i j
  apply Prod.ext
  · funext w
    exact congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inl w) => M i j)
      ((KPRationalAdelicSplitting.projection_N F ζ hζ x (Sum.inl w)).trans (ht (Sum.inl w)).symm)
  · apply Subtype.ext
    funext q
    exact congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inr q) => M i j)
      ((KPRationalAdelicSplitting.projection_N F ζ hζ x (Sum.inr q)).trans (ht (Sum.inr q)).symm)

theorem actualBaseRowHeight_torus_root_modulus
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) :
    (KPChamberHeight.height F (actualBaseRowLine F)
        (coveredHeightProjection F ζ hζ
          (t.val * KPGlobalTorusFunctionData.N F ζ hζ x))) ^ (-2 : ℤ) =
      (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) := by
  obtain ⟨A, hA, h10, h01⟩ := t.property
  let B := A * Matrix.GeneralLinearGroup.transvection 0 1 (by decide) x
  have hB : B 1 0 = 0 := by
    simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, h10]
  have he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B =
      KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
        (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) := by
    simp only [B, map_mul, root_projection F ζ hζ x, hA]
  have hp : coveredHeightProjection F ζ hζ
      (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) = Matrix.ProjGenLinGroup.mk B := by
    change adelicHeightProjection F (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ _) = _
    rw [← he]
    rfl
  rw [hp]
  simp only [actualBaseRowLine, KPChamberHeight.height_mk]
  rw [KPGlobalResidualKernel.ChamberNorm.upper_rowHeight_modulus F B hB]
  have hr := KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio_torus_root F ζ hζ t x B hB he
  change _ = (((KPGlobalTorusFunctionData.ideleAbs F (KPGlobalTorusFunctionData.p F ζ hζ t) : NNReal) : ℝ))
  rw [← hr, ideleAbs_product F ζ hζ]
  simp_rw [eval_upper_ratio F]
  have hd (w : InfinitePlace F) : KPChamberHeight.infiniteDegree F w = 2 := by
    exact if_neg (InfinitePlace.not_isReal_iff_isComplex.mpr (KPHilbert.infinite_isComplex F ζ hζ w))
  simp_rw [hd]

end DedekindZetaZeroFree.KPLiteralExceptionalResidue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Height.ScalarSectionDecay
section






noncomputable section
open scoped NumberField Classical
open NumberField Matrix
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue
open KPLiteralRaw KPChamberHeight
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem actual_root_projection (x : KPAdeles F) :
    KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (KPGlobalTorusFunctionData.N F ζ hζ x) =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
        (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) x) := by
  change QuotientGroup.mk' _
    (KPAdelicCoverRestrictedProduct.projection F ζ hζ (KPRationalAdelicSplitting.N F ζ hζ x)) = _
  congr 1
  have ht (v : KPHilbert.Place F) :
      KPAdelicCoverRestrictedProduct.matrixEval F v
        (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) x) =
      KubotaRankTwo.n (KPHilbert.Completion F v) (KPAdelicCoverRestrictedProduct.adeleEval F v x) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPAdelicCoverRestrictedProduct.matrixEval, Matrix.GeneralLinearGroup.transvection,
        Matrix.transvection, Matrix.single, KubotaRankTwo.n]
  apply Units.ext
  ext i j
  apply Prod.ext
  · funext w
    exact congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inl w) => M i j)
      ((KPRationalAdelicSplitting.projection_N F ζ hζ x (Sum.inl w)).trans (ht (Sum.inl w)).symm)
  · apply Subtype.ext
    funext q
    exact congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inr q) => M i j)
      ((KPRationalAdelicSplitting.projection_N F ζ hζ x (Sum.inr q)).trans (ht (Sum.inr q)).symm)

theorem covered_torus_root_upper (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) :
    ∃ B : KPChamberHeight.AdelGL F, B 1 0 = 0 ∧
      Matrix.ProjGenLinGroup.mk B = coveredHeightProjection F ζ hζ
        (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) := by
  obtain ⟨A, hA, h10, h01⟩ := t.property
  let B := A * Matrix.GeneralLinearGroup.transvection 0 1 (by decide) x
  have hB : B 1 0 = 0 := by
    simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, h10]
  refine ⟨B, hB, ?_⟩
  have he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B =
      KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
        (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) := by
    simp only [B, map_mul, actual_root_projection F ζ hζ x, hA]
  change _ = adelicHeightProjection F (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ _)
  rw [← he]
  rfl

theorem actualScalarHeightDecay (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : G F ζ hζ,
      ‖f.val s g‖ ≤ B * (KPChamberHeight.height F (actualBaseRowLine F)
        (coveredHeightProjection F ζ hζ g)) ^ (-2 * (2 / 3 + s.re)) := by
  obtain ⟨B, hB, hb⟩ := norm_val_iwasawa_bound F ζ hζ K hK f
  obtain ⟨m, M, hm, hmM, hdist⟩ := actualBaseRowHeight_compact_upper_bounds F ζ hζ K hK.1
  have hM : 0 < M := hm.trans_le hmM
  let a : ℝ := 2 / 3 + s.re
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hq : -2 * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) ha
  refine ⟨B * (M⁻¹) ^ (-2 * a), mul_nonneg hB (Real.rpow_nonneg (inv_nonneg.mpr hM.le) _), fun g => ?_⟩
  obtain ⟨t, x, k, hg⟩ := hK.2.1 g
  obtain ⟨A, hA, hproj⟩ := covered_torus_root_upper F ζ hζ t x
  have hd := (hdist A k hA).2
  rw [hproj, ← map_mul, ← hg] at hd
  let H := KPChamberHeight.height F (actualBaseRowLine F) (coveredHeightProjection F ζ hζ g)
  let Ht := KPChamberHeight.height F (actualBaseRowLine F)
    (coveredHeightProjection F ζ hζ (t.val * KPGlobalTorusFunctionData.N F ζ hζ x))
  have hH : 0 < H := height_pos F _ _
  have hHt : 0 < Ht := height_pos F _ _
  have hlow : M⁻¹ * H ≤ Ht := by
    have hd' : H ≤ M * Ht := hd
    exact (inv_mul_le_iff₀ hM).mpr hd'
  have hpow : Ht ^ (-2 * a) ≤ (M⁻¹ * H) ^ (-2 * a) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hM) hH) hlow hq
  have hdelta : (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) ^ a = Ht ^ (-2 * a) := by
    rw [← actualBaseRowHeight_torus_root_modulus F ζ hζ t x]
    simpa only [Int.cast_neg, Int.cast_ofNat] using (Real.rpow_intCast_mul hHt.le (-2) a).symm
  calc
    ‖f.val s g‖ ≤ B * (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) ^ a := by
      rw [hg]; exact hb s t x k
    _ = B * Ht ^ (-2 * a) := by rw [hdelta]
    _ ≤ B * (M⁻¹ * H) ^ (-2 * a) := mul_le_mul_of_nonneg_left hpow hB
    _ = (B * (M⁻¹) ^ (-2 * a)) * H ^ (-2 * a) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hM.le) hH.le]; ring
end DedekindZetaZeroFree.KPLiteralExceptionalResidue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Height.ChamberCosetBounds
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def p1Inf : KPHeightSeries.P1 F :=
  Projectivization.mk (K := F) (![1, 0] : Fin 2 → F) (by
    intro h; have := congrFun h 0; simp at this)

 def p1Fin (t : F) : KPHeightSeries.P1 F :=
  Projectivization.mk (K := F) (![t, 1] : Fin 2 → F) (by
    intro h; have := congrFun h 1; simp at this)

 def optP1 : Option F → KPHeightSeries.P1 F
  | none => p1Inf F
  | some t => p1Fin F t

private theorem optP1_injective : Function.Injective (optP1 F) := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some t =>
      exfalso
      have hh : p1Inf F = p1Fin F t := h
      rw [p1Inf, p1Fin, Projectivization.mk_eq_mk_iff] at hh
      obtain ⟨a, ha⟩ := hh
      have h1 : (a : F) = 0 := by
        simpa [Units.smul_def] using congrFun ha 1
      exact a.ne_zero h1
  | some t =>
    cases j with
    | none =>
      exfalso
      have hh : p1Fin F t = p1Inf F := h
      rw [p1Fin, p1Inf, Projectivization.mk_eq_mk_iff] at hh
      obtain ⟨a, ha⟩ := hh
      have h1 : (a : F) = 0 := by
        simpa [Units.smul_def] using congrFun ha 1
      exact a.ne_zero h1
    | some u =>
      have hh : p1Fin F t = p1Fin F u := h
      rw [p1Fin, p1Fin, Projectivization.mk_eq_mk_iff] at hh
      obtain ⟨a, ha⟩ := hh
      have h1 : (a : F) = 1 := by
        simpa [Units.smul_def] using congrFun ha 1
      have h0 : (a : F) * u = t := by
        simpa [Units.smul_def] using congrFun ha 0
      have : t = u := by rw [← h0, h1, one_mul]
      exact congrArg some this

 noncomputable def chamberCellEquiv :
    KPChamberBruhatTwoCells.RationalQuotient F ≃ Option F :=
  (Equiv.ofBijective (KPChamberBruhatTwoCells.cellIndex F)
    (KPChamberBruhatTwoCells.cellIndex_bijective F)).symm

def chamberCosetIndex (c : KPChamberBruhatTwoCells.RationalQuotient F) :
    KPHeightSeries.P1 F :=
  optP1 F (chamberCellEquiv F c)

theorem chamberCosetIndex_injective : Function.Injective (chamberCosetIndex F) :=
  (optP1_injective F).comp (chamberCellEquiv F).injective

theorem chamberCosetIndex_mulHeight_out
    (c : KPChamberBruhatTwoCells.RationalQuotient F) :
    Projectivization.mulHeight (chamberCosetIndex F c) =
      Projectivization.mulHeight
        (KPChamberHeight.bottomRow F (Quotient.out c)) := by
  obtain ⟨i, rfl⟩ := (KPChamberBruhatTwoCells.cellIndex_bijective F).2 c
  have hi : chamberCellEquiv F (KPChamberBruhatTwoCells.cellIndex F i) = i :=
    (Equiv.ofBijective _ (KPChamberBruhatTwoCells.cellIndex_bijective F)).symm_apply_apply i
  unfold chamberCosetIndex
  rw [hi]
  cases i with
  | none =>
    have he := bottomRow_eq_of_rationalCoset_eq F
      (Quotient.out (KPChamberBruhatTwoCells.cellIndex F none)) 1
      (Quotient.out_eq _)
    rw [he, bottomRow_one_mulHeight]
    simp [optP1, p1Inf, Projectivization.mulHeight_mk]
  | some t =>
    have he := bottomRow_eq_of_rationalCoset_eq F
      (Quotient.out (KPChamberBruhatTwoCells.cellIndex F (some t)))
      (KPChamberBruhatTwoCells.rationalWeyl F *
        KPChamberBruhatTwoCells.rationalUnipotent F t) (Quotient.out_eq _)
    rw [he, bottomRow_open_mulHeight]
    simp [optP1, p1Fin, Projectivization.mulHeight_mk]

theorem chamberCoset_fixed_parameter_height_lower_bound
    (g : KPChamberHeight.AdelPGL F) :
    ∃ m : ℝ, 0 < m ∧ ∀ c : KPChamberBruhatTwoCells.RationalQuotient F,
      m * Projectivization.mulHeight (chamberCosetIndex F c) ≤
        KPChamberHeight.height F
          (KPChamberHeight.bottomRow F (Quotient.out c)) g := by
  obtain ⟨m, hm, hb⟩ := fixed_parameter_height_lower_bound F g
  refine ⟨m, hm, fun c => ?_⟩
  rw [chamberCosetIndex_mulHeight_out]
  exact hb _

theorem chamberCosetHeightBound (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) (g : G F ζ hζ) :
    ∃ B : ℝ, ∀ c : KPChamberBruhatTwoCells.RationalQuotient F,
      ‖f.val s (rationalLift F ζ hζ (Quotient.out c) * g)‖ ≤
        B * KPHeightSeries.term (Projectivization.mulHeight (K := F))
          (2 / 3 + s.re) (chamberCosetIndex F c) := by
  obtain ⟨B, hB, hb⟩ := actualScalarHeightDecay F ζ hζ K hK f s hs
  obtain ⟨m, hm, hlow⟩ := chamberCoset_fixed_parameter_height_lower_bound F
    (coveredHeightProjection F ζ hζ g)
  let a : ℝ := 2 / 3 + s.re
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hq : -2 * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) ha
  refine ⟨B * m ^ (-2 * a), fun c => ?_⟩
  have he := hb (rationalLift F ζ hζ (Quotient.out c) * g)
  rw [actualBaseRowHeight_rational_mul] at he
  have hpow :
      (KPChamberHeight.height F (KPChamberHeight.bottomRow F (Quotient.out c))
        (coveredHeightProjection F ζ hζ g)) ^ (-2 * a) ≤
      (m * Projectivization.mulHeight (chamberCosetIndex F c)) ^ (-2 * a) :=
    Real.rpow_le_rpow_of_nonpos
      (mul_pos hm (Projectivization.mulHeight_pos _)) (hlow c) hq
  calc
    ‖f.val s (rationalLift F ζ hζ (Quotient.out c) * g)‖ ≤
        B * (KPChamberHeight.height F (KPChamberHeight.bottomRow F (Quotient.out c))
          (coveredHeightProjection F ζ hζ g)) ^ (-2 * a) := he
    _ ≤ B * (m * Projectivization.mulHeight (chamberCosetIndex F c)) ^ (-2 * a) :=
      mul_le_mul_of_nonneg_left hpow hB
    _ = (B * m ^ (-2 * a)) * KPHeightSeries.term (Projectivization.mulHeight (K := F))
        (2 / 3 + s.re) (chamberCosetIndex F c) := by
      rw [Real.mul_rpow hm.le (Projectivization.mulHeight_pos _).le]
      dsimp [KPHeightSeries.term, a]
      ring

end DedekindZetaZeroFree.KPLiteralExceptionalResidue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSectionContinuityAndExponentialJets
section










section

noncomputable section
open scoped NumberField Classical Topology
namespace DedekindZetaZeroFree.KPLiteralChamber.JointProfile
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem literal_flat_multiplier_formula
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (s : ℂ) (g : G F ζ hζ) :
    f.val s g = Complex.exp (s * (Real.log
      (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
        (literalIwasawa F ζ hζ K hK) g : NNReal) : ℝ)) : ℂ)) * f.val 0 g := by
  obtain ⟨t, x, k, rfl⟩ := hK.2.1 g
  have hnorm := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_formula F ζ hζ
    (literalIwasawa F ζ hζ K hK) t x k
  rw [hnorm]
  rw [KPLiteralExceptionalResidue.val_torus_root_compact, KPLiteralExceptionalResidue.val_torus_root_compact]
  exact f.property.2.1 s t k

theorem literal_log_modulus_continuous
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) :
    Continuous (fun g : G F ζ hζ => Real.log
      (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
        (literalIwasawa F ζ hζ K hK) g : NNReal) : ℝ))) := by
  have hnorm := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_iwasawaNorm_continuous
    F ζ hζ (literalIwasawa F ζ hζ K hK)
  exact hnorm.log (fun g => NNReal.coe_ne_zero.mpr (Units.ne_zero _))

end DedekindZetaZeroFree.KPLiteralChamber.JointProfile

end

end

section

noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem chamberCoset_compact_covered_height_lower_bound
    (C : Set (G F ζ hζ)) (hC : IsCompact C) :
    ∃ m : ℝ, 0 < m ∧ ∀ c : KPChamberBruhatTwoCells.RationalQuotient F,
      ∀ g ∈ C, m * Projectivization.mulHeight (KPLiteralExceptionalResidue.chamberCosetIndex F c) ≤
        KPChamberHeight.height F (KPChamberHeight.bottomRow F (Quotient.out c))
          (KPLiteralExceptionalResidue.coveredHeightProjection F ζ hζ g) := by
  obtain ⟨m, M, hm, hmM, hb⟩ := KPChamberHeight.compact_uniform_height F
    ((KPLiteralExceptionalResidue.coveredHeightProjection F ζ hζ) '' C)
    (hC.image (KPLiteralExceptionalResidue.coveredHeightProjection_continuous F ζ hζ))
  obtain ⟨A, hA, hcompare⟩ := KPChamberHeight.height_one_compare F
  refine ⟨m, hm, fun c g hg => ?_⟩
  rw [KPLiteralExceptionalResidue.chamberCosetIndex_mulHeight_out]
  exact (mul_le_mul_of_nonneg_left (hcompare _).2.1 hm.le).trans
    (hb _ _ ⟨g, hg, rfl⟩).1

private theorem norm_flat_between_parameters (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (s s₀ s₁ : ℂ) (hlo : s₀.re ≤ s.re) (hhi : s.re ≤ s₁.re)
    (g : G F ζ hζ) :
    ‖f.val s g‖ ≤ ‖f.val s₀ g‖ + ‖f.val s₁ g‖ := by
  obtain ⟨t, x, k, rfl⟩ := hK.2.1 g
  simp only [KPLiteralExceptionalResidue.val_torus_root_compact,
    KPLiteralExceptionalResidue.norm_val_torus_compact]
  let d : ℝ := ((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)
  have hd : 0 < d := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hprofile : 0 ≤ KPLiteralExceptionalResidue.normalizedTorusProfile F ζ hζ K f t k :=
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg hd.le _)
  by_cases hdone : 1 ≤ d
  · have he : d ^ (2 / 3 + s.re) ≤ d ^ (2 / 3 + s₁.re) :=
      Real.rpow_le_rpow_of_exponent_le hdone (by linarith)
    exact (mul_le_mul_of_nonneg_right he hprofile).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hd.le _) hprofile))
  · have he : d ^ (2 / 3 + s.re) ≤ d ^ (2 / 3 + s₀.re) :=
      Real.rpow_le_rpow_of_exponent_ge hd (le_of_not_ge hdone) (by linarith)
    exact (mul_le_mul_of_nonneg_right he hprofile).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hd.le _) hprofile))

theorem chamber_scalar_compact_majorants (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (P : Set ℂ) (hP : IsCompact P)
    (hPc : P ⊆ {s : ℂ | (1 : ℝ) / 3 < s.re})
    (C : Set (G F ζ hζ)) (hC : IsCompact C) :
    ∃ b : KPChamberBruhatTwoCells.RationalQuotient F → ℝ,
      Summable b ∧ ∀ c s, s ∈ P → ∀ g, g ∈ C →
        ‖f.val s (rationalLift F ζ hζ (Quotient.out c) * g)‖ ≤ b c := by
  by_cases hne : P.Nonempty
  · obtain ⟨s₀, hs₀, hmin⟩ := hP.exists_isMinOn hne Complex.continuous_re.continuousOn
    obtain ⟨s₁, hs₁, hmax⟩ := hP.exists_isMaxOn hne Complex.continuous_re.continuousOn
    obtain ⟨m, hm, hlow⟩ := chamberCoset_compact_covered_height_lower_bound F ζ hζ C hC
    have aux (z : ℂ) (hz : z ∈ P) :
        ∃ b : KPChamberBruhatTwoCells.RationalQuotient F → ℝ,
          Summable b ∧ ∀ c g, g ∈ C →
            ‖f.val z (rationalLift F ζ hζ (Quotient.out c) * g)‖ ≤ b c := by
      obtain ⟨B, hB, hb⟩ := KPLiteralExceptionalResidue.actualScalarHeightDecay F ζ hζ K hK f z (hPc hz)
      let a : ℝ := 2 / 3 + z.re
      have ha : 1 < a := by dsimp [a]; have := hPc hz; simp only [Set.mem_setOf_eq] at this; linarith
      let D : ℝ := B * m ^ (-2 * a)
      refine ⟨fun c => D * KPHeightSeries.term Projectivization.mulHeight a
        (KPLiteralExceptionalResidue.chamberCosetIndex F c),
        ((KPHeightSeries.relativeHeight_summable_tail F a ha).1.comp_injective
          (KPLiteralExceptionalResidue.chamberCosetIndex_injective F)).mul_left D, ?_⟩
      intro c g hg
      have he := hb (rationalLift F ζ hζ (Quotient.out c) * g)
      rw [KPLiteralExceptionalResidue.actualBaseRowHeight_rational_mul] at he
      have hpow :
          (KPChamberHeight.height F (KPChamberHeight.bottomRow F (Quotient.out c))
            (KPLiteralExceptionalResidue.coveredHeightProjection F ζ hζ g)) ^ (-2 * a) ≤
          (m * Projectivization.mulHeight (KPLiteralExceptionalResidue.chamberCosetIndex F c)) ^ (-2 * a) :=
        Real.rpow_le_rpow_of_nonpos
          (mul_pos hm (Projectivization.mulHeight_pos _)) (hlow c g hg) (by linarith)
      refine he.trans ((mul_le_mul_of_nonneg_left hpow hB).trans_eq ?_)
      rw [Real.mul_rpow hm.le (Projectivization.mulHeight_pos _).le]
      dsimp [D, KPHeightSeries.term]
      ring
    obtain ⟨b₀, hb₀, hbound₀⟩ := aux s₀ hs₀
    obtain ⟨b₁, hb₁, hbound₁⟩ := aux s₁ hs₁
    refine ⟨b₀ + b₁, hb₀.add hb₁, ?_⟩
    intro c s hs g hg
    exact (norm_flat_between_parameters F ζ hζ K hK f s s₀ s₁
      (hmin hs) (hmax hs) _).trans (add_le_add (hbound₀ c g hg) (hbound₁ c g hg))
  · refine ⟨0, summable_zero, ?_⟩
    intro c s hs g hg
    exact (hne ⟨s, hs⟩).elim

end DedekindZetaZeroFree.KPLiteralChamber

end

end

section

noncomputable section
open scoped ContDiff
namespace DedekindZetaZeroFree.KPLiteralChamber.JointProfile.ExpJetPolynomial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem jet_succ (f : E → ℂ) (x : E) (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x)
    (n : ℕ) (v : Fin (n + 1) → E) :
    iteratedFDeriv ℝ (n + 1) f x v =
      iteratedFDeriv ℝ n (fun y => fderiv ℝ f y (v (Fin.last n))) x (Fin.init v) := by
  rw [iteratedFDeriv_succ_apply_right]
  let L : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (v (Fin.last n))
  have hh := L.iteratedFDeriv_comp_left (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)) (i := n) (by simp)
  exact (congrArg (fun T => T (Fin.init v)) hh).symm

private theorem derivative_exp_mul (A B : E → ℂ) (x : E)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (s : ℂ) (w : E) :
    fderiv ℝ (fun y => Complex.exp (s * A y) * B y) x w =
      s * (Complex.exp (s * A x) * (fderiv ℝ A x w * B x)) +
        Complex.exp (s * A x) * fderiv ℝ B x w := by
  have hh := (((hA.hasFDerivAt.const_mul s).cexp).mul hB.hasFDerivAt).fderiv
  change fderiv ℝ ((fun y => Complex.exp (s * A y)) * B) x w = _
  rw [hh]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul]
  ring

theorem iteratedFDeriv_exp_mul_eq_exp_mul_polynomial
    (A B : E → ℂ) (x : E) (hA : ContDiffAt ℝ (⊤ : ℕ∞) A x)
    (hB : ContDiffAt ℝ (⊤ : ℕ∞) B x) (n : ℕ) (v : Fin n → E) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ s : ℂ,
      iteratedFDeriv ℝ n (fun y => Complex.exp (s * A y) * B y) x v =
        Complex.exp (s * A x) * P.eval s := by
  induction n generalizing B with
  | zero =>
    exact ⟨Polynomial.C (B x), by simp, by intro s; simp⟩
  | succ n ih =>
    let w := v (Fin.last n)
    let B₁ : E → ℂ := fun y => fderiv ℝ A y w * B y
    let B₂ : E → ℂ := fun y => fderiv ℝ B y w
    have h₁ : ContDiffAt ℝ (⊤ : ℕ∞) B₁ x :=
      ((hA.fderiv_right (by simp)).clm_apply contDiffAt_const).mul hB
    have h₂ : ContDiffAt ℝ (⊤ : ℕ∞) B₂ x :=
      (hB.fderiv_right (by simp)).clm_apply contDiffAt_const
    obtain ⟨P₁,hdeg₁,hP₁⟩ := ih B₁ h₁ (Fin.init v)
    obtain ⟨P₂,hdeg₂,hP₂⟩ := ih B₂ h₂ (Fin.init v)
    refine ⟨Polynomial.X * P₁ + P₂, ?_, ?_⟩
    · apply Polynomial.natDegree_add_le_of_degree_le
      · exact (Polynomial.natDegree_mul_le).trans (by
            rw [Polynomial.natDegree_X]
            omega)
      · exact hdeg₂.trans (Nat.le_succ n)
    · intro s
      have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Complex.exp (s * A y) * B y) x := by
        exact ((contDiffAt_const.mul hA).cexp).mul hB
      rw [jet_succ _ _ hs n v]
      have he : (fun y => fderiv ℝ (fun z => Complex.exp (s * A z) * B z) y w) =ᶠ[nhds x]
          (fun y => s * (Complex.exp (s * A y) * B₁ y) + Complex.exp (s * A y) * B₂ y) := by
        have hA1 : ContDiffAt ℝ 1 A x := hA.of_le (by simp)
        have hB1 : ContDiffAt ℝ 1 B x := hB.of_le (by simp)
        have ha : ∀ᶠ y in nhds x, DifferentiableAt ℝ A y :=
          (hA1.eventually (by simp)).mono (fun y hy => hy.differentiableAt (by simp))
        have hb : ∀ᶠ y in nhds x, DifferentiableAt ℝ B y :=
          (hB1.eventually (by simp)).mono (fun y hy => hy.differentiableAt (by simp))
        filter_upwards [ha,hb] with y hyA hyB
        exact derivative_exp_mul A B y hyA hyB s w
      rw [(he.iteratedFDeriv ℝ n).self_of_nhds]
      have hs₁ : ContDiffAt ℝ n (fun y => Complex.exp (s * A y) * B₁ y) x :=
        (((contDiffAt_const.mul hA).cexp).mul h₁).of_le (by simp)
      have hs₂ : ContDiffAt ℝ n (fun y => Complex.exp (s * A y) * B₂ y) x :=
        (((contDiffAt_const.mul hA).cexp).mul h₂).of_le (by simp)
      have hsm : ContDiffAt ℝ n (s • (fun y => Complex.exp (s * A y) * B₁ y)) x := hs₁.const_smul s
      have hadd := iteratedFDeriv_add_apply hsm hs₂
      have hsmul := iteratedFDeriv_const_smul_apply (a := s) hs₁
      change iteratedFDeriv ℝ n ((s • (fun y => Complex.exp (s * A y) * B₁ y)) +
        (fun y => Complex.exp (s * A y) * B₂ y)) x (Fin.init v) = _
      rw [hadd, ContinuousMultilinearMap.add_apply, hsmul,
        ContinuousMultilinearMap.smul_apply, smul_eq_mul, hP₁ s, hP₂ s]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      ring

end DedekindZetaZeroFree.KPLiteralChamber.JointProfile.ExpJetPolynomial

end
end

section

noncomputable section
open scoped NumberField Classical Topology
namespace DedekindZetaZeroFree.KPLiteralChamber.JointProfile
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup P] [NormedSpace ℝ P]
private theorem partial_smooth (H : P × E → ℂ) (U : Set P) (V : Set E)
    (hU : IsOpen U) (hV : IsOpen V) (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (U ×ˢ V))
    (n : ℕ) (v : Fin n → E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × E => iteratedFDeriv ℝ n (fun x => H (p.1,x)) p.2 v) (U ×ˢ V) := by
  induction n with
  | zero => simpa using hH
  | succ n ih =>
    intro p hp
    let Q := fun q : P × E => iteratedFDeriv ℝ n (fun x => H (q.1,x)) q.2 (Fin.tail v)
    have hQ : ContDiffAt ℝ (⊤ : ℕ∞) Q p := (ih (Fin.tail v)).contDiffAt ((hU.prod hV).mem_nhds hp)
    have hQQ : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : (P × E) × E => Q (q.1.1,q.2)) (p,p.2) :=
      by
        simpa only [Function.comp_def] using hQ.comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hD : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : P × E => fderiv ℝ (fun x => Q (q.1,x)) q.2) p := by
      exact hQQ.fderiv contDiffAt_snd (by simp)
    have hA := hD.clm_apply (contDiffAt_const (c := v 0))
    apply hA.contDiffWithinAt.congr_of_eventuallyEq_insert
    have hn : ∀ᶠ q in nhds p, q ∈ U ×ˢ V := (hU.prod hV).mem_nhds hp
    have he : ∀ᶠ q in nhds p,
        fderiv ℝ (fun x => Q (q.1,x)) q.2 (v 0) =
          iteratedFDeriv ℝ (n+1) (fun x => H (q.1,x)) q.2 v := by
      filter_upwards [hn] with q hq
      have hh : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => H (q.1,x)) q.2 :=
        (hH.contDiffAt ((hU.prod hV).mem_nhds hq)).comp q.2
          (contDiffAt_const.prodMk contDiffAt_id)
      have ht : DifferentiableAt ℝ (iteratedFDeriv ℝ n (fun x => H (q.1,x))) q.2 :=
        (hh.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
      exact ht.iteratedFDeriv_succ_apply_left'.symm
    exact (he.mono (fun q hq => hq.symm)).filter_mono nhdsWithin_le_nhds
open KPGlobalResidualConstruction KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
private def jet (n : ℕ) (v : Fin n → ArchCoordinates F) (u : KPLiteralRaw.G F ζ hζ → ℂ) (g : KPLiteralRaw.G F ζ hζ) :=
  iteratedFDeriv ℝ n (fun x => u (g * archChart F ζ hζ x)) (archBase F) v
private def μ (p : ArchCoordinates F × ArchCoordinates F) : ArchCoordinates F := fun q =>
  ![p.1 q 0 + p.1 q 1 * p.2 q 0 / (1 + p.1 q 2 * p.2 q 0),
    p.1 q 1 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)^2,
    p.2 q 2 + p.1 q 2 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)]
set_option maxHeartbeats 800000 in
private theorem jet_continuous (n : ℕ) (v : Fin n → ArchCoordinates F)
    (u : KPLiteralRaw.G F ζ hζ → ℂ) (hu : Smooth F ζ hζ u) : Continuous (jet F ζ hζ n v u) := by
  obtain ⟨V,hVo,hb,hVD,hμ,hμD,hprod,hthick,hcomm⟩ :=
    KPLiteralChamber.JointProfile.ArchChartProduct.actual_archChart_product F ζ hζ
  change ContDiffOn ℝ (⊤ : ℕ∞) (μ F) (V ×ˢ V) at hμ
  change Set.MapsTo (μ F) (V ×ˢ V) (archDomain F) at hμD
  change ∀ y ∈ V, ∀ x ∈ V, archChart F ζ hζ (μ F (y,x)) = archChart F ζ hζ y * archChart F ζ hζ x at hprod
  obtain ⟨U,hU⟩ := hu.2.2
  apply continuous_iff_continuousAt.mpr
  intro g
  let H := fun p : ArchCoordinates F × ArchCoordinates F => u (g * archChart F ζ hζ (μ F p))
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) H (V ×ˢ V) := (hu.2.1 g).comp hμ hμD
  have hj : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p => iteratedFDeriv ℝ n (fun x => H (p.1,x)) p.2 v) (archBase F,archBase F) :=
    (partial_smooth H V V hVo hVo hH n v).contDiffAt ((hVo.prod hVo).mem_nhds ⟨hb,hb⟩)
  let J := fun y => iteratedFDeriv ℝ n (fun x => H (y,x)) (archBase F) v
  have hJ : ContinuousAt J (archBase F) := by
    have hc := ContinuousAt.comp (f := fun y : ArchCoordinates F => (y,archBase F)) (x := archBase F) hj.continuousAt (continuousAt_id.prodMk continuousAt_const)
    simpa only [Function.comp_def] using hc
  have heq (y : ArchCoordinates F) (hy : y ∈ V)
      (a : KPGlobalTorusFunctionData.globalLevel F ζ hζ U) :
      jet F ζ hζ n v u (g * (archChart F ζ hζ y * a.val)) = J y := by
    have he : (fun x => u ((g * (archChart F ζ hζ y * a.val)) * archChart F ζ hζ x)) =ᶠ[nhds (archBase F)]
        (fun x => H (y,x)) := by
      filter_upwards [show ∀ᶠ x in nhds (archBase F), x ∈ V from hVo.mem_nhds hb] with x hx
      dsimp [H]
      rw [hprod y hy x hx]
      rw [mul_assoc g, mul_assoc (archChart F ζ hζ y), (hcomm U a.val a.property x).eq.symm,
        ← mul_assoc, ← mul_assoc, hU _ a.val a.property, mul_assoc]
    exact congrArg (fun T => T v) ((he.iteratedFDeriv ℝ n).self_of_nhds)
  have hbase : J (archBase F) = jet F ζ hζ n v u g := by
    simpa only [KPInterface.ResidueConstruction.Raw.archChart_base, Subgroup.coe_one, mul_one] using
      (heq (archBase F) hb 1).symm
  apply Filter.tendsto_def.mpr
  intro S hS
  have hn : J ⁻¹' S ∈ nhds (archBase F) := hJ (by rwa [hbase])
  obtain ⟨W,hW,hoW,hbW⟩ := mem_nhds_iff.mp (Filter.inter_mem hn (hVo.mem_nhds hb))
  have hWV : W ⊆ V := fun y hy => (hW hy).2
  have hT := hthick W hoW hbW hWV U
  have hG : (fun k : KPLiteralRaw.G F ζ hζ => g⁻¹ * k) ⁻¹'
      {k | ∃ y ∈ W, ∃ a ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U,
        k = archChart F ζ hζ y * a} ∈ nhds g := by
    have hc : ContinuousAt (fun k : KPLiteralRaw.G F ζ hζ => g⁻¹ * k) g := continuousAt_const.mul continuousAt_id
    exact hc (by simpa using hT)
  apply Filter.mem_of_superset hG
  intro k hk
  obtain ⟨y,hy,a,ha,hk⟩ := hk
  have hk' : k = g * (archChart F ζ hζ y * a) := by rw [← hk]; group
  change jet F ζ hζ n v u k ∈ S
  rw [hk', heq y (hWV hy) ⟨a,ha⟩]
  exact (hW hy).1
private def logM (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (g : KPLiteralRaw.G F ζ hζ) : ℝ := Real.log
  (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
    (KPLiteralChamber.literalIwasawa F ζ hζ K hK) g : NNReal) : ℝ))
private theorem logM_chart_smooth
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (g : KPLiteralRaw.G F ζ hζ) (hg : f.val 0 g ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (logM F ζ hζ K hK (g * archChart F ζ hζ x) : ℂ)) (archBase F) := by
  have hD : IsOpen (archDomain F) := by
    change IsOpen {x : ArchCoordinates F | ∀ w, x w 1 ≠ 0}
    have he : {x : ArchCoordinates F | ∀ w, x w 1 ≠ 0} = ⋂ w, {x | x w 1 ≠ 0} := by ext; simp
    rw [he]; exact isOpen_iInter_of_finite (fun w => isOpen_ne_fun (by fun_prop) continuous_const)
  have hb : archBase F ∈ archDomain F := by intro w; simp [archBase]
  have hh (s : ℂ) : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => f.val s (g * archChart F ζ hζ x)) (archBase F) :=
    ((f.property.1 s).1.2.1 g).contDiffAt (hD.mem_nhds hb)
  have h0 : f.val 0 (g * archChart F ζ hζ (archBase F)) ≠ 0 := by
    simpa [KPInterface.ResidueConstruction.Raw.archChart_base] using hg
  have h1 : f.val 1 (g * archChart F ζ hζ (archBase F)) ≠ 0 := by
    rw [KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK f]
    exact mul_ne_zero (Complex.exp_ne_zero _) h0
  have hs := (((hh 1).norm ℂ h1).log (norm_ne_zero_iff.mpr h1)).sub
    (((hh 0).norm ℂ h0).log (norm_ne_zero_iff.mpr h0))
  have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp (archBase F) hs
  have he : (fun x => (Real.log ‖f.val 1 (g * archChart F ζ hζ x)‖ -
      Real.log ‖f.val 0 (g * archChart F ζ hζ x)‖ : ℂ)) =ᶠ[nhds (archBase F)]
        (fun x => (logM F ζ hζ K hK (g * archChart F ζ hζ x) : ℂ)) := by
    filter_upwards [(hh 0).continuousAt.eventually_ne h0] with x hx
    rw [KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK f]
    simp only [one_mul, norm_mul, Complex.norm_exp, Complex.ofReal_re]
    rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hx), Real.log_exp]
    simp [logM]
  apply hc.congr_of_eventuallyEq
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_sub] using he.symm
private def node (n : ℕ) (i : Fin (n+1)) : ℂ := (i.val : ℂ)
private def basisEval (n : ℕ) (i : Fin (n+1)) (s : ℂ) : ℂ :=
  (Lagrange.basis Finset.univ (node n) i).eval s
private theorem polynomial_nodes (n : ℕ) (P : Polynomial ℂ) (hP : P.natDegree ≤ n) (s : ℂ) :
    P.eval s = ∑ i : Fin (n+1), P.eval (node n i) * basisEval n i s := by
  have hi : Function.Injective (node n) := by
    intro i j h
    apply Fin.ext
    dsimp [node] at h
    exact_mod_cast h
  have hd : P.degree < (Finset.univ : Finset (Fin (n+1))).card :=
    Polynomial.degree_le_natDegree.trans_lt (by simpa using (show (P.natDegree : WithBot ℕ) < (n+1 : ℕ) by exact_mod_cast Nat.lt_succ_of_le hP))
  nth_rw 1 [Lagrange.eq_interpolate hi.injOn hd]
  simp [Lagrange.interpolate_apply, basisEval, Polynomial.eval_finsetSum]
private theorem jet_poly_at_nonzero
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (n : ℕ) (v : Fin n → ArchCoordinates F)
    (g : KPLiteralRaw.G F ζ hζ) (hg : f.val 0 g ≠ 0) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ s : ℂ,
      jet F ζ hζ n v (f.val s) g = Complex.exp (s * (logM F ζ hζ K hK g : ℂ)) * P.eval s := by
  have hD : IsOpen (archDomain F) := by
    change IsOpen {x : ArchCoordinates F | ∀ w, x w 1 ≠ 0}
    have he : {x : ArchCoordinates F | ∀ w, x w 1 ≠ 0} = ⋂ w, {x | x w 1 ≠ 0} := by ext; simp
    rw [he]; exact isOpen_iInter_of_finite (fun w => isOpen_ne_fun (by fun_prop) continuous_const)
  have hb : archBase F ∈ archDomain F := by intro w; simp [archBase]
  obtain ⟨P,hP,he⟩ := KPLiteralChamber.JointProfile.ExpJetPolynomial.iteratedFDeriv_exp_mul_eq_exp_mul_polynomial
    (fun x => (logM F ζ hζ K hK (g * archChart F ζ hζ x) : ℂ))
    (fun x => f.val 0 (g * archChart F ζ hζ x)) (archBase F)
    (logM_chart_smooth F ζ hζ K hK f g hg)
    (((f.property.1 0).1.2.1 g).contDiffAt (hD.mem_nhds hb)) n v
  refine ⟨P,hP,?_⟩
  intro s
  have hfun : (fun x => Complex.exp (s * (logM F ζ hζ K hK (g * archChart F ζ hζ x) : ℂ)) *
      f.val 0 (g * archChart F ζ hζ x)) = (fun x => f.val s (g * archChart F ζ hζ x)) := by
    funext x; exact (KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK f s _).symm
  simpa only [hfun, KPInterface.ResidueConstruction.Raw.archChart_base, mul_one, jet] using he s

private theorem units_cont {R X : Type*} [NormedRing R] [HasSummableGeomSeries R]
    [TopologicalSpace X] (f : X → Rˣ) (x : X) (hf : ContinuousAt (fun y => (f y : R)) x) :
    ContinuousAt f x := by
  exact (Units.isOpenEmbedding_val.isEmbedding.isInducing.continuousAt_iff).mpr hf
private theorem matrix_cont (w : NumberField.InfinitePlace F) (x : ArchCoordinates F) (hx : x w 1 ≠ 0) :
    ContinuousAt (fun y : ArchCoordinates F => KPLiteralChamber.rightMatrix (y w)) x := by
  have he : (fun y : ArchCoordinates F => (KPLiteralChamber.rightMatrix (y w)).val) =ᶠ[nhds x]
      (fun y => !![y w 1 + y w 0 * y w 2, y w 0; y w 2, 1]) := by
    have hc : ContinuousAt (fun y : ArchCoordinates F => y w 1) x :=
      ((continuous_apply 1).comp (continuous_apply w)).continuousAt
    filter_upwards [hc.eventually_ne hx] with y hy
    exact KPLiteralChamber.rightMatrix_val (y w) hy
  have hc : ContinuousAt (fun y : ArchCoordinates F => (KPLiteralChamber.rightMatrix (y w)).val) x := by
    have ev (k : Fin 3) : ContinuousAt (fun y : ArchCoordinates F => y w k) x :=
      ((continuous_apply k).comp (continuous_apply w)).continuousAt
    apply ContinuousAt.congr_of_eventuallyEq _ he
    apply continuousAt_pi.mpr; intro i
    apply continuousAt_pi.mpr; intro j
    fin_cases i <;> fin_cases j <;> simp
    · exact (ev 1).add ((ev 0).mul (ev 2))
    · exact ((continuous_apply 0).comp (continuous_apply w)).continuousAt
    · exact ((continuous_apply 2).comp (continuous_apply w)).continuousAt
    · exact continuousAt_const
  letI : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAddCommGroup
  letI : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  have hh := units_cont (fun y : ArchCoordinates F => KPLiteralChamber.rightMatrix (y w)) x hc
  simpa using! hh
private theorem chart_cont (x : ArchCoordinates F) (hx : x ∈ archDomain F) :
    ContinuousAt (archChart F ζ hζ) x := by
  have hmat : ContinuousAt (fun y : ArchCoordinates F => fun w =>
      Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (y w))) x := by
    apply continuousAt_pi.mpr; intro w
    exact ContinuousAt.comp (f := fun y : ArchCoordinates F => KPLiteralChamber.rightMatrix (y w))
      QuotientGroup.continuous_mk.continuousAt (matrix_cont F w x (hx w))
  have hh := ContinuousAt.comp (f := fun y : ArchCoordinates F => fun w =>
      Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (y w)))
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.continuousAt hmat
  apply hh.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun y => KPLiteralChamber.right_insertion F ζ hζ y)

private def normalizedJet
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (n : ℕ) (v : Fin n → ArchCoordinates F) (s : ℂ)
    (g : KPLiteralRaw.G F ζ hζ) : ℂ :=
  Complex.exp (-s * (logM F ζ hζ K hK g : ℂ)) * jet F ζ hζ n v (f.val s) g

private theorem normalizedJet_continuous
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (n : ℕ) (v : Fin n → ArchCoordinates F) (s : ℂ) :
    Continuous (normalizedJet F ζ hζ K hK f n v s) := by
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (literal_log_modulus_continuous F ζ hζ K hK))).cexp.mul
      (jet_continuous F ζ hζ n v (f.val s) (f.property.1 s).1)

private theorem jet_zero_on_interior
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (n : ℕ) (v : Fin n → ArchCoordinates F) (s : ℂ)
    (g : KPLiteralRaw.G F ζ hζ) (hg : g ∈ interior {h | f.val 0 h = 0}) :
    jet F ζ hζ n v (f.val s) g = 0 := by
  have hb : archBase F ∈ archDomain F := by intro w; simp [archBase]
  have hc : ContinuousAt (fun x => g * archChart F ζ hζ x) (archBase F) :=
    continuousAt_const.mul (chart_cont F ζ hζ (archBase F) hb)
  have hz : ∀ᶠ x in nhds (archBase F), f.val 0 (g * archChart F ζ hζ x) = 0 := by
    have hh := hc (by simpa only [KPInterface.ResidueConstruction.Raw.archChart_base,
      mul_one] using (show {h | f.val 0 h = 0} ∈ nhds g from mem_interior_iff_mem_nhds.mp hg))
    exact hh
  have he : (fun x => f.val s (g * archChart F ζ hζ x)) =ᶠ[nhds (archBase F)] (fun _ => (0 : ℂ)) := by
    filter_upwards [hz] with x hx
    rw [literal_flat_multiplier_formula F ζ hζ K hK f, hx, mul_zero]
  change iteratedFDeriv ℝ n _ _ v = _
  rw [(he.iteratedFDeriv ℝ n).self_of_nhds]
  simp

private theorem normalizedJet_interpolation
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (n : ℕ) (v : Fin n → ArchCoordinates F) (s : ℂ)
    (g : KPLiteralRaw.G F ζ hζ) :
    normalizedJet F ζ hζ K hK f n v s g =
      ∑ i : Fin (n+1), normalizedJet F ζ hζ K hK f n v (node n i) g * basisEval n i s := by
  let N : Set (KPLiteralRaw.G F ζ hζ) := {h | f.val 0 h ≠ 0}
  have hd : Dense (N ∪ interior Nᶜ) := by
    intro h
    by_cases hh : h ∈ closure N
    · exact closure_mono Set.subset_union_left hh
    · apply subset_closure
      right
      simpa only [interior_eq_compl_closure_compl, compl_compl, Set.mem_compl_iff] using hh
  have he : Set.EqOn (normalizedJet F ζ hζ K hK f n v s)
      (fun h => ∑ i : Fin (n+1), normalizedJet F ζ hζ K hK f n v (node n i) h * basisEval n i s)
      (N ∪ interior Nᶜ) := by
    intro h hh
    rcases hh with hh | hh
    · obtain ⟨P,hP,hpoly⟩ := jet_poly_at_nonzero F ζ hζ K hK f n v h hh
      have hn (z : ℂ) : normalizedJet F ζ hζ K hK f n v z h = P.eval z := by
        dsimp [normalizedJet]
        rw [hpoly z, ← mul_assoc, ← Complex.exp_add]
        simp
      simp_rw [hn]
      exact polynomial_nodes n P hP s
    · have hz (z : ℂ) : normalizedJet F ζ hζ K hK f n v z h = 0 := by
        dsimp [normalizedJet]
        rw [jet_zero_on_interior F ζ hζ K hK f n v z h (by
          simpa only [N, Set.compl_setOf, not_not] using hh), mul_zero]
      simp [hz]
  have hc : Continuous (fun h => ∑ i : Fin (n+1),
      normalizedJet F ζ hζ K hK f n v (node n i) h * basisEval n i s) := by
    exact continuous_finsetSum _ (fun i _ =>
      (normalizedJet_continuous F ζ hζ K hK f n v (node n i)).mul_const _)
  exact he.closure (normalizedJet_continuous F ζ hζ K hK f n v s) hc (hd g)

theorem literal_multiplier_spatial_jet_continuous
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (j : KPGlobalResidualConstruction.Jet F) :
    Continuous (fun p : ℂ × KPLiteralRaw.G F ζ hζ =>
      iteratedFDeriv ℝ j.1
        (fun x => Complex.exp (p.1 * (Real.log
          (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
            (literalIwasawa F ζ hζ K hK)
            (p.2 * KPGlobalResidualConstruction.archChart F ζ hζ x) : NNReal) : ℝ)) : ℂ)) *
          f.val 0 (p.2 * KPGlobalResidualConstruction.archChart F ζ hζ x))
        (KPGlobalResidualConstruction.archBase F) j.2) := by
  rcases j with ⟨n,v⟩
  have hfun : (fun p : ℂ × KPLiteralRaw.G F ζ hζ =>
      iteratedFDeriv ℝ n
        (fun x => Complex.exp (p.1 * (logM F ζ hζ K hK (p.2 * archChart F ζ hζ x) : ℂ)) *
          f.val 0 (p.2 * archChart F ζ hζ x)) (archBase F) v) =
      (fun p => jet F ζ hζ n v (f.val p.1) p.2) := by
    funext p
    have he : (fun x => Complex.exp (p.1 * (logM F ζ hζ K hK (p.2 * archChart F ζ hζ x) : ℂ)) *
        f.val 0 (p.2 * archChart F ζ hζ x)) = (fun x => f.val p.1 (p.2 * archChart F ζ hζ x)) := by
      funext x
      exact (literal_flat_multiplier_formula F ζ hζ K hK f p.1 _).symm
    rw [he]
    rfl
  change Continuous (fun p : ℂ × KPLiteralRaw.G F ζ hζ =>
    iteratedFDeriv ℝ n
      (fun x => Complex.exp (p.1 * (logM F ζ hζ K hK (p.2 * archChart F ζ hζ x) : ℂ)) *
        f.val 0 (p.2 * archChart F ζ hζ x)) (archBase F) v)
  rw [hfun]
  have hinterp : (fun p : ℂ × KPLiteralRaw.G F ζ hζ => jet F ζ hζ n v (f.val p.1) p.2) =
      (fun p => Complex.exp (p.1 * (logM F ζ hζ K hK p.2 : ℂ)) *
        ∑ i : Fin (n+1), normalizedJet F ζ hζ K hK f n v (node n i) p.2 * basisEval n i p.1) := by
    funext p
    rw [← normalizedJet_interpolation F ζ hζ K hK f n v p.1 p.2]
    dsimp [normalizedJet]
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  rw [hinterp]
  have hc : Continuous (fun p : ℂ × KPLiteralRaw.G F ζ hζ =>
      Complex.exp (p.1 * (logM F ζ hζ K hK p.2 : ℂ))) :=
    (continuous_fst.mul (Complex.continuous_ofReal.comp
      ((literal_log_modulus_continuous F ζ hζ K hK).comp continuous_snd))).cexp
  apply hc.mul
  exact continuous_finsetSum _ (fun i _ =>
    ((normalizedJet_continuous F ζ hζ K hK f n v (node n i)).comp continuous_snd).mul
      ((Lagrange.basis Finset.univ (node n) i).continuous.comp continuous_fst))

end DedekindZetaZeroFree.KPLiteralChamber.JointProfile

end
end
section

noncomputable section
open scoped NumberField Classical Topology
namespace DedekindZetaZeroFree.KPLiteralChamber.JointProfile
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem literal_normalized_jet_profile_continuous
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (P : Set ℂ) (hP : IsCompact P)
    (j : KPGlobalResidualConstruction.Jet F) :
    Continuous (fun p : KPGlobalTorusFunctionData.E F ζ hζ × (K × P) =>
      ‖iteratedFDeriv ℝ j.1
        (fun x => f.val p.2.2.val
          ((p.1.val * p.2.1.val) * KPGlobalResidualConstruction.archChart F ζ hζ x))
        (KPGlobalResidualConstruction.archBase F) j.2‖ /
        (((KPGlobalTorusFunctionData.delta F ζ hζ p.1 : NNReal) : ℝ)) ^
          ((2 : ℝ) / 3 + p.2.2.val.re)) := by
  have hj : Continuous (fun p : ℂ × G F ζ hζ =>
      iteratedFDeriv ℝ j.1
        (fun x => f.val p.1 (p.2 * KPGlobalResidualConstruction.archChart F ζ hζ x))
        (KPGlobalResidualConstruction.archBase F) j.2) := by
    convert literal_multiplier_spatial_jet_continuous F ζ hζ K hK f j using 1
    funext p
    congr 2
    funext x
    exact literal_flat_multiplier_formula F ζ hζ K hK f p.1 _
  have hd : Continuous (fun t : KPGlobalTorusFunctionData.E F ζ hζ =>
      ((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) := by
    have hn : Continuous (fun t : KPGlobalTorusFunctionData.E F ζ hζ =>
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ t : NNReal) : ℝ)) :=
      NNReal.continuous_coe.comp (Units.continuous_val.comp
        (KPGlobalCenterRationalCharacter.nu_continuous F ζ hζ))
    have he : (fun t : KPGlobalTorusFunctionData.E F ζ hζ =>
        ((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) =
        (fun t => ((KPGlobalCenterRationalCharacter.nu F ζ hζ t : NNReal) : ℝ) ^
          (6 : ℝ)) := by
      funext t
      rw [KPGlobalCenterRationalCharacter.nu_formula]
      change _ = (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ) ^
        ((1 : ℝ) / 6)) ^ (6 : ℝ)
      rw [← Real.rpow_mul (NNReal.coe_nonneg _)]
      norm_num
    rw [he]
    exact hn.rpow_const (fun t => Or.inl (ne_of_gt
      (KPGlobalCenterRationalCharacter.nu_positive F ζ hζ t)))
  have hdpos (t : KPGlobalTorusFunctionData.E F ζ hζ) :
      0 < ((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  apply Continuous.div
  · apply Continuous.norm
    exact hj.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
  · exact (hd.comp continuous_fst).rpow
      (continuous_const.add (Complex.continuous_re.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
      (fun p => Or.inl (ne_of_gt (hdpos p.1)))
  · intro p
    exact ne_of_gt (Real.rpow_pos_of_pos (hdpos p.1) _)

end DedekindZetaZeroFree.KPLiteralChamber.JointProfile

end
end

section

noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def rightJet (j : KPGlobalResidualConstruction.Jet F)
    (v : Functions F ζ hζ) (g : G F ζ hζ) : ℂ :=
  iteratedFDeriv ℝ j.1
    (fun x => v (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
    (KPGlobalResidualConstruction.archBase F) j.2

private theorem jet_chart_smooth (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ) (g : G F ζ hζ) (n : ℕ) :
    ContDiffAt ℝ n
      (fun x => f.val s (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
      (KPGlobalResidualConstruction.archBase F) := by
  have hopen : IsOpen (KPGlobalResidualConstruction.archDomain F) := by
    change IsOpen {x : KPGlobalResidualConstruction.ArchCoordinates F | ∀ w, x w 1 ≠ 0}
    have he : {x : KPGlobalResidualConstruction.ArchCoordinates F | ∀ w, x w 1 ≠ 0} =
        ⋂ w, {x | x w 1 ≠ 0} := by ext x; simp
    rw [he]
    exact isOpen_iInter_of_finite (fun w => isOpen_ne.preimage
      ((continuous_apply 1).comp (continuous_apply w)))
  have hmem : KPGlobalResidualConstruction.archBase F ∈
      KPGlobalResidualConstruction.archDomain F := by
    intro w
    simp [KPGlobalResidualConstruction.archBase]
  exact (((f.property.1 s).1.2.1 g).contDiffAt (hopen.mem_nhds hmem)).of_le
    (by exact_mod_cast le_top)

theorem rightJet_compactExtension_rational_eq
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (s : ℂ) (j : KPGlobalResidualConstruction.Jet F)
    (a : Matrix.ProjGenLinGroup (Fin 2) F) (g : G F ζ hζ) :
    rightJet F ζ hζ j
      (fun h => compactExtension F ζ hζ K hK (f.val 0) s
        (rationalLift F ζ hζ a * h)) g =
      rightJet F ζ hζ j (f.val s) (rationalLift F ζ hζ a * g) := by
  have he : (fun x => compactExtension F ζ hζ K hK (f.val 0) s
      (rationalLift F ζ hζ a * (g * KPGlobalResidualConstruction.archChart F ζ hζ x))) =
      (fun x => f.val s ((rationalLift F ζ hζ a * g) *
        KPGlobalResidualConstruction.archChart F ζ hζ x)) := by
    funext x
    rw [compactExtension_eq_flat, mul_assoc]
  unfold rightJet
  rw [he]

theorem rightJet_induction_covariance (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ) (j : KPGlobalResidualConstruction.Jet F)
    (r : R F ζ hζ) (u : KPAdeles F) (g : G F ζ hζ) :
    rightJet F ζ hζ j (f.val s)
      ((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ u) * g) =
    (KPGlobalExceptionalParameter.realLogPower
      (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1 / 2 + s) *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ)) *
      rightJet F ζ hζ j (f.val s) g := by
  let a : ℂ := KPGlobalExceptionalParameter.realLogPower
      (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1 / 2 + s) *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ)
  have he : (fun x => f.val s (((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ u) * g) *
      KPGlobalResidualConstruction.archChart F ζ hζ x)) =
      (fun x => a • f.val s (g * KPGlobalResidualConstruction.archChart F ζ hζ x)) := by
    funext x
    rw [mul_assoc, (f.property.1 s).2 r u]
    rfl
  unfold rightJet
  rw [he, iteratedFDeriv_const_smul_apply' (jet_chart_smooth F ζ hζ K f s g j.1)]
  rfl

theorem norm_rightJet_induction_covariance (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ) (j : KPGlobalResidualConstruction.Jet F)
    (r : R F ζ hζ) (u : KPAdeles F) (g : G F ζ hζ) :
    ‖rightJet F ζ hζ j (f.val s)
      ((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ u) * g)‖ =
    (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) ^
      ((2 : ℝ) / 3 + s.re) * ‖rightJet F ζ hζ j (f.val s) g‖ := by
  have hd : (0 : ℝ) < ((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
      (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ r.val)))
  rw [rightJet_induction_covariance F ζ hζ K f s j r u g, norm_mul, norm_mul,
    KPLiteralExceptionalResidue.norm_realLogPower _ hd _, KPLiteralExceptionalResidue.lambdaR_norm_eq F ζ hζ r,
    ← Real.rpow_add hd]
  congr 2
  rw [Complex.add_re]
  norm_num
  ring

theorem rightJet_N_invariant (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ) (j : KPGlobalResidualConstruction.Jet F)
    (x : KPAdeles F) (g : G F ζ hζ) :
    rightJet F ζ hζ j (f.val s) (KPGlobalTorusFunctionData.N F ζ hζ x * g) =
      rightJet F ζ hζ j (f.val s) g := by
  have h := rightJet_induction_covariance F ζ hζ K f s j
    (1 : R F ζ hζ) x g
  simpa [KPGlobalExceptionalParameter.realLogPower] using h

theorem rightJet_torus_root (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ) (j : KPGlobalResidualConstruction.Jet F)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) (g : G F ζ hζ) :
    rightJet F ζ hζ j (f.val s) ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      rightJet F ζ hζ j (f.val s) (t.val * g) := by
  rw [coveredTorus_normalizes_upperRoot F ζ hζ t x, mul_assoc,
    rightJet_N_invariant]

theorem normalized_rightJet_R_invariant (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ) (j : KPGlobalResidualConstruction.Jet F)
    (r : R F ζ hζ) (t : KPGlobalTorusFunctionData.E F ζ hζ) (g : G F ζ hζ) :
    ‖rightJet F ζ hζ j (f.val s) ((r.val * t).val * g)‖ /
        (((KPGlobalTorusFunctionData.delta F ζ hζ (r.val * t) : NNReal) : ℝ)) ^
          ((2 : ℝ) / 3 + s.re) =
      ‖rightJet F ζ hζ j (f.val s) (t.val * g)‖ /
        (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) ^
          ((2 : ℝ) / 3 + s.re) := by
  have hd (a : KPGlobalTorusFunctionData.E F ζ hζ) :
      (0 : ℝ) < ((KPGlobalTorusFunctionData.delta F ζ hζ a : NNReal) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
      (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ a)))
  have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have h := norm_rightJet_induction_covariance F ζ hζ K f s j r 0 (t.val * g)
  simp only [hN, mul_one] at h
  rw [Subgroup.coe_mul, mul_assoc, h, map_mul, Units.val_mul, NNReal.coe_mul,
    Real.mul_rpow (hd r.val).le (hd t).le]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.rpow_pos_of_pos (hd r.val) _))

theorem rightJet_zero (v : Functions F ζ hζ) (g : G F ζ hζ)
    (m : Fin 0 → KPGlobalResidualConstruction.ArchCoordinates F) :
    rightJet F ζ hζ ⟨0, m⟩ v g = v g := by
  simp [rightJet, iteratedFDeriv_zero_apply,
    KPInterface.ResidueConstruction.Raw.archChart_base]

private theorem jet_upper_projection (t : KPGlobalTorusFunctionData.E F ζ hζ)
    (x : KPAdeles F) :
    ∃ B : KPChamberHeight.AdelGL F, B 1 0 = 0 ∧
      Matrix.ProjGenLinGroup.mk B = KPLiteralExceptionalResidue.coveredHeightProjection F ζ hζ
        (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) := by
  have hroot : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
      (KPGlobalTorusFunctionData.N F ζ hζ x) =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
        (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) x) := by
    change QuotientGroup.mk' _
      (KPAdelicCoverRestrictedProduct.projection F ζ hζ (KPRationalAdelicSplitting.N F ζ hζ x)) = _
    congr 1
    have ht (v : KPHilbert.Place F) :
        KPAdelicCoverRestrictedProduct.matrixEval F v
          (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) x) =
        KubotaRankTwo.n (KPHilbert.Completion F v) (KPAdelicCoverRestrictedProduct.adeleEval F v x) := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [KPAdelicCoverRestrictedProduct.matrixEval, Matrix.GeneralLinearGroup.transvection,
          Matrix.transvection, Matrix.single, KubotaRankTwo.n]
    apply Units.ext
    ext i j
    apply Prod.ext
    · funext w
      exact congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inl w) => M i j)
        ((KPRationalAdelicSplitting.projection_N F ζ hζ x (Sum.inl w)).trans (ht (Sum.inl w)).symm)
    · apply Subtype.ext
      funext q
      exact congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inr q) => M i j)
        ((KPRationalAdelicSplitting.projection_N F ζ hζ x (Sum.inr q)).trans (ht (Sum.inr q)).symm)
  obtain ⟨A, hA, h10, h01⟩ := t.property
  let B := A * Matrix.GeneralLinearGroup.transvection 0 1 (by decide) x
  have hB : B 1 0 = 0 := by
    simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, h10]
  refine ⟨B, hB, ?_⟩
  have he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B =
      KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
        (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) := by
    simp only [B, map_mul, hroot, hA]
  change _ = KPLiteralExceptionalResidue.adelicHeightProjection F
    (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ _)
  rw [← he]
  rfl

theorem chamber_jet_majorants
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K)
    (P : Set ℂ) (hP : IsCompact P)
    (hPc : P ⊆ {s : ℂ | (1 : ℝ) / 3 < s.re})
    (C : Set (G F ζ hζ)) (hC : IsCompact C)
    (j : KPGlobalResidualConstruction.Jet F) :
    ∃ b : KPChamberBruhatTwoCells.RationalQuotient F → ℝ,
      Summable b ∧ ∀ c s, s ∈ P → ∀ g, g ∈ C →
        ‖rightJet F ζ hζ j
          (fun a => compactExtension F ζ hζ K hK (f.val 0) s
            (rationalLift F ζ hζ (Quotient.out c) * a)) g‖ ≤ b c := by
  rcases j with ⟨n, v⟩
  by_cases hn : n = 0
  · subst n
    obtain ⟨b, hb, hbound⟩ := chamber_scalar_compact_majorants F ζ hζ K hK f P hP hPc C hC
    refine ⟨b, hb, ?_⟩
    intro c s hs g hg
    rw [rightJet_compactExtension_rational_eq, rightJet_zero]
    exact hbound c s hs g hg
  · by_cases hne : P.Nonempty
    · obtain ⟨s₀, hs₀, hmin⟩ := hP.exists_isMinOn hne Complex.continuous_re.continuousOn
      obtain ⟨s₁, hs₁, hmax⟩ := hP.exists_isMaxOn hne Complex.continuous_re.continuousOn
      have hprofile : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ P,
          ∀ (t : KPGlobalTorusFunctionData.E F ζ hζ) (k : K),
          ‖rightJet F ζ hζ ⟨n, v⟩ (f.val s) (t.val * k.val)‖ ≤
            B * (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) ^
              ((2 : ℝ) / 3 + s.re) := by
        letI := KPLiteralExceptionalResidue.actualR_normal F ζ hζ
        letI := KPLiteralExceptionalResidue.actualR_cocompact F ζ hζ
        letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
        letI : CompactSpace P := isCompact_iff_compactSpace.mp hP
        let Q := KPGlobalTorusFunctionData.E F ζ hζ ⧸ KPGlobalCenterRationalCharacter.R F ζ hζ
        let profile : KPGlobalTorusFunctionData.E F ζ hζ → K × P → ℝ := fun t p =>
          ‖rightJet F ζ hζ ⟨n, v⟩ (f.val p.2.val) (t.val * p.1.val)‖ /
            (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) ^
              ((2 : ℝ) / 3 + p.2.val.re)
        have hcontinuous : Continuous (fun p : KPGlobalTorusFunctionData.E F ζ hζ × (K × P) =>
            profile p.1 p.2) := by
          simpa only [profile, rightJet] using
            JointProfile.literal_normalized_jet_profile_continuous F ζ hζ K hK f P hP ⟨n, v⟩
        let u : Q → K × P → ℝ := Quotient.lift profile (by
          intro a b hab
          funext p
          have hr : a⁻¹ * b ∈ KPGlobalCenterRationalCharacter.R F ζ hζ :=
            QuotientGroup.leftRel_apply.mp hab
          have hr' : b * a⁻¹ ∈ KPGlobalCenterRationalCharacter.R F ζ hζ := by
            simpa only [← mul_assoc, mul_inv_cancel, one_mul] using
              (KPLiteralExceptionalResidue.actualR_normal F ζ hζ).conj_mem (a⁻¹ * b) hr a
          have h := normalized_rightJet_R_invariant F ζ hζ K f p.2.val ⟨n, v⟩
            ⟨b * a⁻¹, hr'⟩ a p.1.val
          simpa only [profile, mul_assoc, inv_mul_cancel, mul_one] using h.symm)
        have hu : Continuous (fun p : Q × (K × P) => u p.1 p.2) := by
          have hid : IsOpenQuotientMap (id : K × P → K × P) :=
            ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩
          exact (QuotientGroup.isOpenQuotientMap_mk.prodMap hid).isQuotientMap.continuous_iff.mpr
            hcontinuous
        obtain ⟨B, hbound⟩ := (isCompact_univ.image hu).bddAbove
        refine ⟨max 0 B, le_max_left _ _, fun s hs t k => ?_⟩
        have h := (hbound ⟨(QuotientGroup.mk t, (k, ⟨s, hs⟩)), Set.mem_univ _, rfl⟩).trans
          (le_max_right 0 B)
        have hdpos : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) :=
          NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
        exact (div_le_iff₀ (Real.rpow_pos_of_pos hdpos _)).mp h
      obtain ⟨B, hB, hb⟩ := hprofile
      obtain ⟨m, hm, hlow⟩ := chamberCoset_compact_covered_height_lower_bound F ζ hζ C hC
      obtain ⟨mK, M, hmK, hmKM, hdist⟩ :=
        KPLiteralExceptionalResidue.actualBaseRowHeight_compact_upper_bounds F ζ hζ K hK.1
      have hM : 0 < M := hmK.trans_le hmKM
      let d : ℝ := M⁻¹ * m
      have hd : 0 < d := mul_pos (inv_pos.mpr hM) hm
      let a₀ : ℝ := 2 / 3 + s₀.re
      let a₁ : ℝ := 2 / 3 + s₁.re
      have ha₀ : 1 < a₀ := by
        dsimp [a₀]
        have := hPc hs₀
        simp only [Set.mem_setOf_eq] at this
        linarith
      let D : ℝ := B * (d ^ (-2 * a₀) + d ^ (-2 * a₁))
      refine ⟨fun c => D * KPHeightSeries.term Projectivization.mulHeight a₀
        (KPLiteralExceptionalResidue.chamberCosetIndex F c),
        ((KPHeightSeries.relativeHeight_summable_tail F a₀ ha₀).1.comp_injective
          (KPLiteralExceptionalResidue.chamberCosetIndex_injective F)).mul_left D, ?_⟩
      intro c s hs g hg
      rw [rightJet_compactExtension_rational_eq]
      let a : ℝ := 2 / 3 + s.re
      have ha : 1 < a := by
        dsimp [a]
        have := hPc hs
        simp only [Set.mem_setOf_eq] at this
        linarith
      have hslo : s₀.re ≤ s.re := hmin hs
      have hshi : s.re ≤ s₁.re := hmax hs
      have ha0 : a₀ ≤ a := by dsimp [a₀, a]; linarith
      have ha1 : a ≤ a₁ := by dsimp [a₁, a]; linarith
      obtain ⟨t, x, k, he⟩ := hK.2.1 (rationalLift F ζ hζ (Quotient.out c) * g)
      obtain ⟨A, hA, hproj⟩ := jet_upper_projection F ζ hζ t x
      have hdist' := (hdist A k hA).2
      rw [hproj, ← map_mul, ← he, KPLiteralExceptionalResidue.actualBaseRowHeight_rational_mul] at hdist'
      let H := KPChamberHeight.height F (KPLiteralExceptionalResidue.actualBaseRowLine F)
        (KPLiteralExceptionalResidue.coveredHeightProjection F ζ hζ
          (t.val * KPGlobalTorusFunctionData.N F ζ hζ x))
      let Hc := Projectivization.mulHeight (KPLiteralExceptionalResidue.chamberCosetIndex F c)
      have hH : 0 < H := KPChamberHeight.height_pos F _ _
      have hHc : 0 < Hc := Projectivization.mulHeight_pos _
      have hHc1 : 1 ≤ Hc := Projectivization.one_le_mulHeight _
      have hgeom : d * Hc ≤ H := by
        change (M⁻¹ * m) * Hc ≤ H
        rw [mul_assoc]
        apply (inv_mul_le_iff₀ hM).mpr
        exact (hlow c g hg).trans hdist'
      have hp : H ^ (-2 * a) ≤ (d * Hc) ^ (-2 * a) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hd hHc) hgeom (by linarith)
      have hpindex : Hc ^ (-2 * a) ≤ Hc ^ (-2 * a₀) :=
        Real.rpow_le_rpow_of_exponent_le hHc1 (by linarith)
      have hpconst : d ^ (-2 * a) ≤ d ^ (-2 * a₀) + d ^ (-2 * a₁) := by
        by_cases hd1 : 1 ≤ d
        · exact (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg hd.le _))
        · exact (Real.rpow_le_rpow_of_exponent_ge hd (le_of_not_ge hd1) (by linarith)).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg hd.le _))
      have hdelta : (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) ^ a =
          H ^ (-2 * a) := by
        rw [← KPLiteralExceptionalResidue.actualBaseRowHeight_torus_root_modulus F ζ hζ t x]
        simpa only [Int.cast_neg, Int.cast_ofNat] using
          (Real.rpow_intCast_mul hH.le (-2) a).symm
      calc
        ‖rightJet F ζ hζ ⟨n, v⟩ (f.val s) (rationalLift F ζ hζ (Quotient.out c) * g)‖
            = ‖rightJet F ζ hζ ⟨n, v⟩ (f.val s) (t.val * k.val)‖ := by
              rw [he, rightJet_torus_root]
        _ ≤ B * (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) ^ a := hb s hs t k
        _ = B * H ^ (-2 * a) := by rw [hdelta]
        _ ≤ B * (d * Hc) ^ (-2 * a) := mul_le_mul_of_nonneg_left hp hB
        _ = B * (d ^ (-2 * a) * Hc ^ (-2 * a)) := by
          rw [Real.mul_rpow hd.le hHc.le]
        _ ≤ B * ((d ^ (-2 * a₀) + d ^ (-2 * a₁)) * Hc ^ (-2 * a₀)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpconst hpindex (Real.rpow_nonneg hHc.le _)
              (by positivity)) hB
        _ = D * KPHeightSeries.term Projectivization.mulHeight a₀
            (KPLiteralExceptionalResidue.chamberCosetIndex F c) := by
          dsimp [D, Hc, KPHeightSeries.term]
          ring
    · refine ⟨0, summable_zero, ?_⟩
      intro c s hs g hg
      exact (hne ⟨s, hs⟩).elim

end DedekindZetaZeroFree.KPLiteralChamber

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.LocalJointPoleClearingAndContinuity
section








section

noncomputable section
open scoped Topology
open MeasureTheory Complex Metric

namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ResidualChamberConstruction.SpatialRegularity.LocalLaurent

end DedekindZetaZeroFree.KPGlobalResidualKernel.ResidualChamberConstruction.SpatialRegularity.LocalLaurent

end

end

section

noncomputable section
open scoped Topology
open Filter

namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ResidualChamberConstruction.SpatialRegularity.LocalLaurent

variable {G V J : Type*} [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]

theorem native_powerSeries_joint_continuousOn
    (D : J → V →ₗ[ℂ] C(G, ℂ)) (j : J)
    (s : ℂ) (ρ r : ℝ) (hr : 0 ≤ r) (hrρ : r < ρ)
    (a : ℕ → V) (f : ℂ → V)
    (ha : KPGlobalEisensteinData.SmoothPowerSeriesOn D s ρ a f)
    (K : Set G) (hK : IsCompact K) :
    ContinuousOn (fun p : ℂ × G => D j (f p.1) p.2)
      (Metric.closedBall s r ×ˢ K) := by
  let i : KPGlobalEisensteinData.DifferentialCompact G J := ⟨K, hK, j⟩
  letI : CompactSpace i.compact := isCompact_iff_compactSpace.mp i.isCompact
  have hlim : TendstoUniformlyOn
      (fun M (p : ℂ × G) => ∑ q ∈ Finset.range M, (p.1 - s)^q * D j (a q) p.2)
      (fun p : ℂ × G => D j (f p.1) p.2)
      atTop (Metric.closedBall s r ×ˢ K) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := ha i r hr hrρ ε hε
    filter_upwards [eventually_ge_atTop N] with M hM
    intro p hp
    have hbound : ‖D j ((∑ q ∈ Finset.range M, (p.1-s)^q • a q) - f p.1) p.2‖ ≤
        KPGlobalEisensteinData.smoothSeminorm D i
          ((∑ q ∈ Finset.range M, (p.1-s)^q • a q) - f p.1) :=
      (KPGlobalEisensteinData.derivativeRestriction D i _).norm_coe_le_norm ⟨p.2, hp.2⟩
    have h := lt_of_le_of_lt hbound (hN M hM p.1 hp.1)
    simpa only [map_sub, map_sum, map_smul, ContinuousMap.sub_apply,
      ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      dist_eq_norm, norm_sub_rev] using h
  apply hlim.continuousOn
  exact (Eventually.of_forall (fun M => (by fun_prop : Continuous
    (fun p : ℂ × G => ∑ q ∈ Finset.range M, (p.1-s)^q * D j (a q) p.2)).continuousOn)).frequently

end DedekindZetaZeroFree.KPGlobalResidualKernel.ResidualChamberConstruction.SpatialRegularity.LocalLaurent

end

end

end
