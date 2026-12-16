-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0572
public import DZ436.P0573
public import DZ436.P0576
public import DZ436.P0578
public import DZ436.P0575
public import DZ436.P0586
public import DZ436.P0556
public import DZ436.P0394
public import DZ436.P0535
public import DZ436.P0558
public import DZ436.P0571
public import DZ436.P0338
public import DZ436.P0331
public import DZ436.P0503
public import DZ436.P0468
public import DZ436.P0484
public import DZ436.P0560
public import DZ436.P0545
public import DZ436.P0567
public import DZ436.P0327
public import DZ436.P0523
public import DZ436.P0543
public import DZ436.P0549
public import DZ436.P0512

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.OpenCellIntegration
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling
open NumberField MeasureTheory KPLiteralRaw KPCplxCharacterHaar KPCplxPrincipalSeriesCharts TraceHaarTransport
local instance : (characterHaar TraceHaarTransport.standardComplexParameter).IsAddHaarMeasure :=
  characterHaar_isAddHaarMeasure _
open KPAdelicCoverRestrictedProduct KPLiteralScalarHCCompactOrbit
open KPReferenceChange.StandardComplexImage.FamilyCorrect
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem openCellComplexAmplitude_integrable (s : ℂ) (hs : s ∈ chamber)
    (h : KPLiteralTensor.harmonicPlus) (g : ComplexGL2) :
    Integrable (openCellComplexAmplitude s h g) (characterHaar TraceHaarTransport.standardComplexParameter) := by
  unfold openCellComplexAmplitude
  simpa only [literalLocalDeformation_eq_plusValue] using
    spectralJacquet_integrable h.val s hs g

theorem openCellComplexProduct_integral (s : ℂ) (hs : s ∈ chamber)
    (h : InfinitePlace F → KPLiteralTensor.harmonicPlus)
    (g : InfinitePlace F → ComplexGL2) :
    Integrable (fun a : InfiniteAdeleRing F => ∏ w,
      openCellComplexAmplitude s (h w) (g w) (archTraceCoordinates F ζ hζ a w))
        (KPAdditiveHaar.archMeasure F) ∧
    (∫ a : InfiniteAdeleRing F, ∏ w,
      openCellComplexAmplitude s (h w) (g w) (archTraceCoordinates F ζ hζ a w)
        ∂KPAdditiveHaar.archMeasure F) = ∏ w, spectralJacquet (h w).val s (g w) := by
  let k := fun w x => openCellComplexAmplitude s (h w) (g w) x
  have hk := Integrable.fintype_prod_dep (fun w => openCellComplexAmplitude_integrable s hs (h w) (g w))
  refine ⟨(integrable_archTraceCoordinates_iff F ζ hζ _).mpr hk, ?_⟩
  change (∫ a, (fun x : InfinitePlace F → ℂ => ∏ w, k w (x w))
    (archTraceCoordinates F ζ hζ a) ∂KPAdditiveHaar.archMeasure F) = _
  apply (integral_archTraceCoordinates F ζ hζ (fun x => ∏ w, k w (x w))).trans
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro w _
  unfold spectralJacquet
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    simp only [k, openCellComplexAmplitude, literalLocalDeformation_eq_plusValue])

theorem openCell_arch_integral_separation (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (n : ℕ) (p : Fin n → (InfinitePlace F → ComplexGL2))
      (b : Fin n → ℂ) (h : Fin n → InfinitePlace F → KPLiteralTensor.harmonicPlus),
      ∀ (s : ℂ), s ∈ chamber → ∀ (t : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
        (g : InfinitePlace F → ComplexGL2),
        Integrable (fun a : InfiniteAdeleRing F =>
          f.val s (KPRationalAdelicSplitting.pglW F ζ hζ *
            KPGlobalTorusFunctionData.N F ζ hζ (a,t) * archMatrixInsertion F ζ hζ g) *
          star (adelicTraceCharacter F ((a,t) : KPAdeles F) : ℂ)) (KPAdditiveHaar.archMeasure F) ∧
        (∫ a : InfiniteAdeleRing F,
          f.val s (KPRationalAdelicSplitting.pglW F ζ hζ *
            KPGlobalTorusFunctionData.N F ζ hζ (a,t) * archMatrixInsertion F ζ hζ g) *
          star (adelicTraceCharacter F ((a,t) : KPAdeles F) : ℂ) ∂KPAdditiveHaar.archMeasure F) =
        ∑ i, (b i * literalArchProduct F ζ hζ K f (openCellFiniteArgument F ζ hζ t) (p i) *
          literalFiniteDeformation F ζ hζ K hK s (openCellFiniteArgument F ζ hζ t) *
          star (adelicTraceCharacter F ((0,t) : KPAdeles F) : ℂ)) *
            ∏ w, spectralJacquet (h i w).val s (g w) := by
  obtain ⟨n,p,b,h,he⟩ := openCell_fourier_separation F ζ hζ K hK f
  refine ⟨n,p,b,h,?_⟩
  intro s hs t g
  let c := fun i => b i * literalArchProduct F ζ hζ K f (openCellFiniteArgument F ζ hζ t) (p i) *
    literalFiniteDeformation F ζ hζ K hK s (openCellFiniteArgument F ζ hζ t) *
    star (adelicTraceCharacter F ((0,t) : KPAdeles F) : ℂ)
  let k := fun i (a : InfiniteAdeleRing F) => ∏ w,
    openCellComplexAmplitude s (h i w) (g w) (archTraceCoordinates F ζ hζ a w)
  have hk (i) := openCellComplexProduct_integral F ζ hζ s hs (h i) g
  have hi : ∀ i, Integrable (fun a => c i * k i a) (KPAdditiveHaar.archMeasure F) :=
    fun i => (hk i).1.const_mul _
  have hident : (fun a : InfiniteAdeleRing F =>
      f.val s (KPRationalAdelicSplitting.pglW F ζ hζ *
        KPGlobalTorusFunctionData.N F ζ hζ (a,t) * archMatrixInsertion F ζ hζ g) *
      star (adelicTraceCharacter F ((a,t) : KPAdeles F) : ℂ)) =
      (fun a => ∑ i, c i * k i a) := funext (fun a => he s a t g)
  rw [hident]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  exact congrArg (c i * ·) (hk i).2

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.SelectedJacquetImage
section











noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling
open NumberField MeasureTheory KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPCplxJacquetFunctional
open KPLiteralRaw KPLiteralScalarHCCompactOrbit MomentSources
open KPReferenceChange.StandardComplexImage.FamilyCorrect TraceHaarTransport FiniteFunctionSpaces
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local instance : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩

theorem adelic_arch_first_integral (f : KPAdeles F → ℂ)
    (hf : Integrable f (KPAdditiveHaar.adelicMeasure F)) :
    Integrable (fun t : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F =>
      ∫ a : InfiniteAdeleRing F, f (a,t) ∂KPAdditiveHaar.archMeasure F)
      (KPAdditiveHaar.finiteMeasure F) ∧
    (∫ x : KPAdeles F, f x ∂KPAdditiveHaar.adelicMeasure F) =
      ∫ t : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F,
        ∫ a : InfiniteAdeleRing F, f (a,t) ∂KPAdditiveHaar.archMeasure F
          ∂KPAdditiveHaar.finiteMeasure F := by
  letI := KPAdditiveHaar.archMeasure_isAddHaarMeasure F
  letI := KPAdditiveHaar.finiteMeasure_isAddHaarMeasure F
  letI : SigmaCompactSpace (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  letI : BorelSpace (KPAdeles F) := ⟨rfl⟩
  have hm : @Measurable (InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
      (KPAdeles F) Prod.instMeasurableSpace (inferInstance : MeasurableSpace (KPAdeles F))
      (fun x => x) := by
    exact (@Continuous.measurable _ _ _ Prod.instMeasurableSpace _ _
      (inferInstance : MeasurableSpace (KPAdeles F)) _
      (fun x : InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F =>
        (x : KPAdeles F)) continuous_id)
  have hf' := hf
  rw [KPAdditiveHaar.adelicMeasure] at hf'
  have hp := (integrable_map_measure hf'.aestronglyMeasurable hm.aemeasurable).mp hf'
  refine ⟨hp.integral_prod_right, ?_⟩
  rw [KPAdditiveHaar.adelicMeasure]
  exact (integral_map hm.aemeasurable hf'.aestronglyMeasurable).trans (integral_prod_symm _ hp)

theorem selected_chamber_jacquet_image
    (R : PrincipalMellin.ActualRecipe S η) (Q : AdmissibleFlatSources R)
    (v : R.A.UnitQuotient) (w : InfinitePlace F) :
    ∃ T : Submodule ℂ (PrincipalSeries positiveParameter), FiniteDimensional ℂ T ∧
      ∀ s : ℂ, (1 / 3 : ℝ) < s.re →
      (fun g : ComplexGL2 => fourier R Q.dq
        (eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s)
        (archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
          (Function.update (fun _ => 1) w g))) ∈
        ((spectralJacquetMap s).comp T.subtype).range := by
  obtain ⟨n,p,b,h,he⟩ := openCell_arch_integral_separation F R.A.zeta12
    R.A.primitive_zeta12 Q.K Q.iwasawa (Q.flat v)
  let T : Submodule ℂ (PrincipalSeries positiveParameter) :=
    Submodule.span ℂ (Set.range (fun i : Fin n => (h i w).val))
  have hT : FiniteDimensional ℂ T := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  letI := hT
  refine ⟨T,hT,?_⟩
  intro s hs
  have hsc : s ∈ chamber := by change (-1 / 6 : ℝ) < s.re; linarith
  let G := fun g : ComplexGL2 => archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
    (Function.update (fun _ => 1) w g)
  let f := fun (t : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) (g : ComplexGL2) =>
    ∫ a : InfiniteAdeleRing F, (Q.flat v).val s
      (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (a,t) * G g) *
      star (adelicTraceCharacter F ((a,t) : KPAdeles F) : ℂ) ∂KPAdditiveHaar.archMeasure F
  have hh (g : ComplexGL2) := adelic_arch_first_integral
    (fun x : KPAdeles F => (Q.flat v).val s
      (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * G g) *
      star (adelicTraceQuotientCharacter F (QuotientAddGroup.mk x) : ℂ))
    (selected_open_cell_fourier_integrable R Q v s hs (G g))
  have hf : ∀ g, Integrable (fun t => f t g) (KPAdditiveHaar.finiteMeasure F) :=
    fun g => (hh g).1
  have hmem : ∀ t, f t ∈ ((spectralJacquetMap s).comp T.subtype).range := by
    intro t
    let c := fun i => b i * literalArchProduct F R.A.zeta12 R.A.primitive_zeta12
      Q.K (Q.flat v) (openCellFiniteArgument F R.A.zeta12 R.A.primitive_zeta12 t) (p i) *
      literalFiniteDeformation F R.A.zeta12 R.A.primitive_zeta12 Q.K Q.iwasawa s
        (openCellFiniteArgument F R.A.zeta12 R.A.primitive_zeta12 t) *
      star (adelicTraceCharacter F ((0,t) : KPAdeles F) : ℂ)
    let d := fun i => c i * ∏ u ∈ Finset.univ.erase w, spectralJacquet (h i u).val s 1
    let u : Fin n → T := fun i => ⟨(h i w).val, Submodule.subset_span ⟨i,rfl⟩⟩
    refine ⟨∑ i, d i • u i, ?_⟩
    funext g
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      LinearMap.comp_apply, Submodule.subtype_apply, spectralJacquetMap_apply s hsc]
    dsimp only [f,G]
    rw [(he s hsc t (Function.update (fun _ => 1) w g)).2]
    apply Finset.sum_congr rfl
    intro i _
    have hprod : (∏ u, spectralJacquet (h i u).val s
        (Function.update (fun _ : InfinitePlace F => (1 : ComplexGL2)) w g u)) =
        spectralJacquet (h i w).val s g *
          ∏ u ∈ Finset.univ.erase w, spectralJacquet (h i u).val s 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro u hu
      rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
    rw [hprod]
    dsimp only [d,c,u]
    ring
  let J : T →ₗ[ℂ] (ComplexGL2 → ℂ) := (spectralJacquetMap s).comp T.subtype
  have hr := integral_mem_finite_linear_image (V := T) (KPAdditiveHaar.finiteMeasure F)
    J f (Filter.Eventually.of_forall hmem) hf
  convert hr using 1
  funext g
  rw [selected_chamber_fourier_unfolding R Q v s hs (G g), (hh g).2]
  rfl

theorem selected_residue_jacquet_image
    (R : PrincipalMellin.ActualRecipe S η) (Q : AdmissibleFlatSources R)
    (T₀ : Realization R Q) (v : R.A.UnitQuotient) (w : InfinitePlace F) :
    ∃ f : PrincipalSeries positiveParameter, ∀ g : ComplexGL2,
      fourier R Q.dq (T₀.theta v)
        (archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
          (Function.update (fun _ => 1) w g)) =
      KPCplxJacquetFunctional.jacquetIntegral standardComplexParameter
        (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk g) f) := by
  obtain ⟨T,hT,hch⟩ := selected_chamber_jacquet_image R Q v w
  letI := hT
  let G := fun g : ComplexGL2 => archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
    (Function.update (fun _ => 1) w g)
  let J : ℂ → T →ₗ[ℂ] (ComplexGL2 → ℂ) := fun s => (spectralJacquetMap s).comp T.subtype
  have hzero : (0 : ℂ) ∈ chamber := by norm_num [chamber]
  have hinj : Function.Injective (J 0) := by
    intro f h he
    apply Subtype.ext
    apply KPCplxJacquetFunctional.jacquetEvaluation_injective
    funext g
    have hg := congrFun he g
    change jacquetEvaluation f.val g = jacquetEvaluation h.val g
    change KPCplxJacquetFunctional.jacquetIntegral standardComplexParameter
      (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk g) f.val) =
      KPCplxJacquetFunctional.jacquetIntegral standardComplexParameter
        (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk g) h.val)
    simpa only [J, LinearMap.comp_apply, Submodule.subtype_apply,
      spectralJacquetMap_apply 0 hzero, spectralJacquet_zero,
      DedekindZetaZeroFree.TraceHaarTransport.standardComplexParameter,
      DedekindZetaZeroFree.SheetRescaling.standardComplexParameter] using hg
  have hJa : ∀ f g, AnalyticOnNhd ℂ (fun s => J s f g) chamber := by
    intro f g s hs
    apply (spectralJacquet_analytic f.val g s hs).congr
    have hO : IsOpen chamber := by
      exact isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hO.mem_nhds hs] with t ht
    exact (spectralJacquetMap_apply t ht f.val g).symm
  choose I hm hc hp using fun g => selected_fourier_continuation_exists T₀ v (G g)
  let H := fun s g => fourier R Q.dq (T₀.cleared v s) (G g)
  have hdom : chamber = KPContinuation.spectralDomain := by
    ext s
    simp only [chamber, KPContinuation.spectralDomain, Set.mem_setOf_eq]

  have hmem : H 0 ∈ (J 0).range := by
    apply residue_mem_analytic_function_image (V := T) J hinj hzero
      (hdom.symm ▸ KPContinuation.spectralDomain_isConnected.isPreconnected)
      (isOpen_lt continuous_const Complex.continuous_re)
      (U := {s : ℂ | (1 / 3 : ℝ) < s.re})
      (fun s hs => by change (-1 / 6 : ℝ) < s.re; change (1/3 : ℝ) < s.re at hs; linarith)
      1 (by norm_num) hJa (fun s g => I g s) H
    · intro g
      rw [hdom]
      exact hm g
    · intro g
      exact selected_fourier_cleared_analyticOnNhd T₀ v (G g) 0
        (Metric.mem_ball_self T₀.radius_pos)
    · intro g
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) T₀.radius_pos),
        self_mem_nhdsWithin] with s hs hn
      exact hp g s hs hn
    · intro s hs
      convert hch s hs using 1
      funext g
      exact hc g s hs
  obtain ⟨f,hf⟩ := hmem
  refine ⟨f.val, ?_⟩
  intro g
  have hg := congrFun hf g
  simpa only [J, H, Realization.theta, LinearMap.comp_apply, Submodule.subtype_apply,
    spectralJacquetMap_apply 0 hzero, spectralJacquet_zero,
    DedekindZetaZeroFree.TraceHaarTransport.standardComplexParameter,
    DedekindZetaZeroFree.SheetRescaling.standardComplexParameter] using hg.symm

end DedekindZetaZeroFree.SheetRescaling

end

section

noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling
open NumberField MeasureTheory KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPLiteralRaw KPLiteralScalarHCCompactOrbit MomentSources
open KPReferenceChange.StandardComplexImage.FamilyCorrect
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local instance : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩

end DedekindZetaZeroFree.SheetRescaling

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.HighestRoot
section






noncomputable section
open scoped Classical Topology Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage
open KPCplxRootDerivativeVectors KPCplxIntertwinerEigenvalues TraceHaarTransport
open KPCplxHarmonicPropagation.RaisingCalculation
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

 def Bcurve (c d z : ℂ) (t : ℝ) : ℝ := ‖c‖^2 + ‖d + (t:ℂ)*c*z‖^2
 def Bvel (c d z : ℂ) : ℝ := 2 * inner ℝ d (c*z)
private lemma Bcurve_deriv (c d z : ℂ) : HasDerivAt (Bcurve c d z) (Bvel c d z) 0 := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const (c*z)).const_add d
  have hd := h.norm_sq
  convert hd.const_add (‖c‖^2) using 1
  · funext t; simp [Bcurve, mul_assoc]
  · simp [Bvel]

private lemma Bvel_complex (c d z : ℂ) :
    (Bvel c d z : ℂ) = c*z*star d + d*star (c*z) := by
  simp only [Bvel, real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  change ((2 * (c*z*star d).re : ℝ):ℂ) = _
  rw [← Complex.add_conj]
  simp only [map_mul, Complex.star_def, Complex.conj_conj]
  ring

 def Wcurve (c d z : ℂ) (t : ℝ) : ℂ :=
  2*c*star (d+(t:ℂ)*c*z) / (Bcurve c d z t : ℂ)
 def Wvel (c d z : ℂ) : ℂ :=
  (2*c*star (c*z)*(‖c‖^2+‖d‖^2:ℝ) - 2*c*star d*(Bvel c d z:ℂ)) /
    ((‖c‖^2+‖d‖^2:ℝ):ℂ)^2
private lemma Wcurve_deriv (c d z : ℂ) (hb : ‖c‖^2+‖d‖^2 ≠ 0) :
    HasDerivAt (Wcurve c d z) (Wvel c d z) 0 := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const (c*z)).const_add d
  have hB := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Bcurve_deriv c d z)
  convert (h.star.const_mul (2*c)).div hB (by simpa [Bcurve] using Complex.ofReal_ne_zero.mpr hb) using 1
  · funext t; simp [Wcurve, mul_assoc]
  · simp [Wvel, Bcurve, Function.comp_def]

 def Hcurve (s : ℝ) (n : ℕ) (D : ℝ) (c d z : ℂ) (t : ℝ) : ℂ :=
  (Real.rpow (D / Bcurve c d z t) (1+2*s) : ℂ) * Wcurve c d z t ^ n
 def Hvel (s : ℝ) (n : ℕ) (D : ℝ) (c d z : ℂ) : ℂ :=
  (Real.rpow (D/(‖c‖^2+‖d‖^2)) (1+2*s) : ℂ) *
    (-((1+2*s:ℝ):ℂ) * (Bvel c d z:ℂ) / ((‖c‖^2+‖d‖^2:ℝ):ℂ) *
      (2*c*star d/((‖c‖^2+‖d‖^2:ℝ):ℂ))^n +
      (n:ℂ)*(2*c*star d/((‖c‖^2+‖d‖^2:ℝ):ℂ))^(n-1)*Wvel c d z)
private lemma Hcurve_deriv (s : ℝ) (n : ℕ) (D : ℝ) (c d z : ℂ)
    (hD : 0 < D) (hb : 0 < ‖c‖^2+‖d‖^2) :
    HasDerivAt (Hcurve s n D c d z) (Hvel s n D c d z) 0 := by
  have hr := (hasDerivAt_const (0:ℝ) D).div (Bcurve_deriv c d z) (by simpa [Bcurve] using hb.ne')
  have hp := hr.rpow_const (p := 1+2*s) (Or.inl (by simpa [Bcurve] using (div_pos hD hb).ne'))
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hp
  convert hc.mul ((Wcurve_deriv c d z hb.ne').pow n) using 1
  · rfl
  · dsimp [Function.comp_def, Hvel, Bcurve, Wcurve, Complex.ofRealCLM_apply]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_sub]
    have he : (D/(‖c‖^2+‖d‖^2)) ^ (1+2*s-1:ℝ) =
        (D/(‖c‖^2+‖d‖^2)) ^ (1+2*s:ℝ) / (D/(‖c‖^2+‖d‖^2)) := by
      rw [Real.rpow_sub (div_pos hD hb), Real.rpow_one]
    rw [he]
    push_cast
    field_simp [hD.ne', hb.ne']
    <;> ring

private lemma highest_orbit_curve (s : ℝ) (n : ℕ) (g : ComplexGL2) (z : ℂ) (t : ℝ) :
    harmonicSection s n (g * upperUnipotent ((t:ℂ)*z)) =
      Hcurve s n ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ (g 1 0) (g 1 1) z t := by
  change (Real.rpow (‖((g * upperUnipotent ((t:ℂ)*z) : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
    rowB (g * upperUnipotent ((t:ℂ)*z))) (1+2*s) : ℂ) *
    rowW (g * upperUnipotent ((t:ℂ)*z)) ^ n = _
  simp only [Hcurve, rowW, rowB, Bcurve, Wcurve, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two, upperUnipotent, Matrix.det_mul]
  have he : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * ((t:ℂ)*z) + g 1 1 =
      g 1 1 + (t:ℂ)*(g 1 0*z) := by ring
  simp [Matrix.det_fin_two, he, mul_assoc, add_comm, mul_comm, mul_left_comm]

private lemma highest_orbit_deriv (s : ℝ) (n : ℕ) (g : ComplexGL2) (z : ℂ) :
    deriv (fun t : ℝ => harmonicSection s n (g * upperUnipotent ((t:ℂ)*z))) 0 =
      Hvel s n ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ (g 1 0) (g 1 1) z := by
  simp_rw [highest_orbit_curve]
  exact (Hcurve_deriv s n _ _ _ z
    (norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero g)) (rowB_pos g)).deriv

private lemma Hvel_plus (s : ℝ) (n : ℕ) (D : ℝ) (c d : ℂ)
    (hb : ‖c‖^2+‖d‖^2 ≠ 0) :
    (Hvel s n D c d 1 - Complex.I * Hvel s n D c d Complex.I)/2 =
      -((n:ℂ)+((1+2*s:ℝ):ℂ))/2 *
        (Real.rpow (D/(‖c‖^2+‖d‖^2)) (1+2*s):ℂ) *
          (2*c*star d/((‖c‖^2+‖d‖^2:ℝ):ℂ))^(n+1) := by
  simp only [Hvel, Wvel, Bvel_complex, star_mul, star_one, Complex.star_def, Complex.conj_I, mul_one]
  have hbc : ((‖c‖^2+‖d‖^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  cases n with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, zero_mul, add_zero, zero_add, pow_one]
    field_simp [hbc]
    ring_nf
    simp only [Complex.I_sq]
    ring
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    field_simp [hbc]
    ring_nf
    simp only [Complex.I_sq, pow_succ]
    ring

def highestImage (β : ℂˣ) (n : ℕ) : Theta β :=
  ⟨harmonicSection negativeParameter n,
    harmonicKType_le_imageSubmodule β n (harmonicSection_harmonic negativeParameter n)⟩

theorem highestImage_upper (β : ℂˣ) (n : ℕ) :
    dPiComplexUpperRoot β Z_plus (highestImage β n) =
      (-((n:ℂ)+(2/3:ℂ))/2) • highestImage β (n+1) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change (Z_plus.1 * deriv (fun t : ℝ => harmonicSection negativeParameter n
    (g * upperUnipotent ((t:ℂ)*1))) 0 +
    Z_plus.2 * deriv (fun t : ℝ => harmonicSection negativeParameter n
    (g * upperUnipotent ((t:ℂ)*Complex.I))) 0) = _
  rw [highest_orbit_deriv, highest_orbit_deriv]
  have hh := Hvel_plus negativeParameter n ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖
    (g 1 0) (g 1 1) (rowB_pos g).ne'
  norm_num [negativeParameter] at hh
  simp only [Z_plus, E_R, E_I, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ⊢
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_zero, Prod.snd_zero, smul_eq_mul, mul_zero, mul_one, sub_zero, zero_sub,
    mul_one]
  change (1/2:ℂ) * Hvel negativeParameter n _ _ _ 1 +
    (1/2:ℂ) * (-Complex.I) * Hvel negativeParameter n _ _ _ Complex.I = _
  change _ = (-((n:ℂ)+(2/3:ℂ))/2) *
    ((Real.rpow (‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ / rowB g)
      (1+2*negativeParameter):ℂ) * rowW g ^ (n+1))
  dsimp only [rowW, rowB]
  norm_num only [negativeParameter] at ⊢
  simp only [Real.rpow_eq_pow, Complex.star_def, Complex.ofReal_add, Complex.ofReal_pow] at ⊢
  convert hh using 1 <;> ring

private lemma whittaker_one (β : ℂˣ) (h : Theta β) :
    whittakerValue β h 1 = KPCplxJacquetFunctional.thetaJacquetFunctional β h := by
  have hd : diagonal (1:ℂˣ) = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [diagonal, Matrix.one_apply]
  unfold whittakerValue
  rw [hd, map_one]
  have he : imageAction β 1 h = h := by
    apply Subtype.ext
    exact pi_one negativeParameter h.val
  rw [he]

theorem highestImage_jacquet_ne_zero (n : ℕ) :
    KPCplxJacquetFunctional.thetaJacquetFunctional standardComplexParameter
      (highestImage standardComplexParameter n) ≠ 0 := by
  induction n with
  | zero =>
    have hs := spherical_image standardComplexParameter
    have hp := KPCplxPlanarKernel.jacquet_spherical_diagonal_positive
      (4*Real.pi) (by positivity) standardComplexParameter
      (by rfl) (1:ℂˣ)
    rw [← KPCplxJacquetFunctional.thetaJacquetFunctional_intertwiner] at hp
    have hw := whittaker_one standardComplexParameter
      (intertwinerToImage standardComplexParameter (sphericalSection positiveParameter))
    have hd : diagonal (1:ℂˣ) = 1 := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [diagonal, Matrix.one_apply]
    rw [hd, map_one, pi_one] at hp
    have he : intertwinerToImage standardComplexParameter (sphericalSection positiveParameter) =
        (3*characterScale standardComplexParameter/2:ℂ) • highestImage standardComplexParameter 0 := by
      apply Subtype.ext
      rw [hs.1]
      apply Subtype.ext
      funext g
      change _ = (3*characterScale standardComplexParameter/2:ℂ) *
        (sphericalSection negativeParameter g * rowW g ^ 0)
      simp
    rw [he, map_smul, smul_eq_mul] at hp
    intro hz
    rw [hz, mul_zero] at hp
    simpa using hp.2
  | succ n ih =>
    have h := (whittaker_complexUpperRootDerivatives (4*Real.pi) (by positivity)
      standardComplexParameter (by rfl) (highestImage standardComplexParameter n) 1).1
    rw [highestImage_upper, whittaker_one, whittaker_one, map_smul, smul_eq_mul] at h
    intro hz
    rw [hz, mul_zero] at h
    have hn : (Complex.I * (4*Real.pi:ℂ)/2) ≠ 0 := by
      apply div_ne_zero
      · exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (show (4*Real.pi:ℝ) ≠ 0 by positivity))
      · norm_num
    apply ih
    apply (mul_eq_zero.mp h.symm).resolve_left
    simpa only [Units.val_one, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using hn

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.AdelicCharts.TraceBoxFubini
section






noncomputable section
open scoped Classical NumberField Topology ENNReal
open MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox
open KPLocalExceptionalConstruction KPLocalPrincipalSeries KPLocalStoneVonNeumann
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P₀ : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C₀ : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P₀)
variable (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
variable (φ : ∀ q : E, compactPicture (C₀.canonical q.val).borel (C₀.polarization q.val) (C₀.canonical q.val).iwasawa .plus)
variable (k : ∀ q : E, (C₀.canonical q.val).iwasawa.compact.toOpenSubgroup)
variable (t : ∀ q : E, actualTorus F ζ hζ q.val)

def finiteIntegrand (s : ℂ) (q : E) (x : LocalField F q.val) : ℂ :=
  ((compactTrivialization (C₀.canonical q.val).borel (C₀.polarization q.val) (C₀.canonical q.val).iwasawa .plus s (φ q)).val
    ((C₀.canonical q.val).borel.liftedW⁻¹ * ((C₀.canonical q.val).borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q.val) * k q)).val (t q)

private theorem unit_integer_mass (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q)
      ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1 := by
  have he : (valuation (LocalField F q)).integer = (q.adicCompletionIntegers F).toSubring := by
    let : (Valued.v : Valuation (LocalField F q) (WithZero (Multiplicative ℤ))).Compatible :=
      Valuation.Compatible.ofValuation _
    ext x
    change valuation (LocalField F q) x ≤ 1 ↔ Valued.v x ≤ 1
    exact (ValuativeRel.isEquiv (valuation (LocalField F q)) (Valued.v)).le_one_iff_le_one
  rw [he]
  exact Measure.addHaarMeasure_self (K₀ := finiteCompletionIntegersPositiveCompacts F q)

theorem finite_integrand_integrable (s : ℂ) (hs : -(1 : ℝ)/6 < s.re) (q : E) :
    Integrable (finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q) (localNormalizedHaar F q.val) := by
  let μ := Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val)
  have hi : Integrable (finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q) μ :=
    KPRankOneShellRepair.actualCanonicalContinued_integrable F q.val ζ hζ (C₀.canonical q.val) (C₀.polarization q.val) μ
      (unit_integer_mass F q.val) .plus s
      (by simpa [KPRankOneShellContinuation.convergenceHalfPlane, neg_div] using hs)
      (compactTrivialization (C₀.canonical q.val).borel (C₀.polarization q.val) (C₀.canonical q.val).iwasawa .plus s (φ q)) (k q) (t q)
  exact hi.smul_measure ENNReal.ofReal_ne_top

theorem finite_box_fubini (s : ℂ) (hs : -(1 : ℝ)/6 < s.re) :
    Integrable (fun a : ∀ q : E, LocalField F q.val =>
      ∏ q : E, finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q (a q))
      (Measure.pi (fun q : E => localNormalizedHaar F q.val)) ∧
    (∫ a : ∀ q : E, LocalField F q.val,
      ∏ q : E, finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q (a q)
        ∂Measure.pi (fun q : E => localNormalizedHaar F q.val)) =
      ∏ q : E, ∫ x : LocalField F q.val,
        finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q x ∂localNormalizedHaar F q.val := by
  constructor
  · exact Integrable.fintype_prod_dep (finite_integrand_integrable F ζ hζ P₀ C₀ E φ k t s hs)
  · exact integral_fintype_prod_eq_prod _

def finiteCylinder (s : ℂ) (a : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) : ℂ :=
  ∏ q : E, finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q (a q.val)

theorem finiteCylinder_chartMap (s : ℂ) (a : KPAdditiveHaar.Chart F E) :
    finiteCylinder F ζ hζ P₀ C₀ E φ k t s (KPAdditiveHaar.chartMap F E a) =
      ∏ q : E, finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q (a.1 q) := by
  simp only [finiteCylinder]
  apply Finset.prod_congr rfl
  intro q _
  congr 1
  change (if h : q.val ∈ E then a.1 ⟨q.val, h⟩ else _) = a.1 q
  rw [dif_pos q.property]

theorem finite_adelic_chart_integrable
    (hE : localDifferentSupport F ⊆ (E : Set _)) (s : ℂ) (hs : -(1 : ℝ)/6 < s.re) :
    Integrable (finiteCylinder F ζ hζ P₀ C₀ E φ k t s)
      ((KPAdditiveHaar.finiteMeasure F).restrict (Set.range (KPAdditiveHaar.chartMap F E))) := by
  letI : ∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ E},
      IsProbabilityMeasure (KPAdditiveHaar.integerProbabilityMeasure F v.val) :=
    fun v => KPAdditiveHaar.integerProbabilityMeasure_isProbabilityMeasure F v.val
  rw [KPAdditiveHaar.finiteMeasure_chart F E hE,
    (KPAdditiveHaar.chartMap_isOpenEmbedding F E).measurableEmbedding.integrable_map_iff]
  have he : finiteCylinder F ζ hζ P₀ C₀ E φ k t s ∘ KPAdditiveHaar.chartMap F E =
      (fun a : KPAdditiveHaar.Chart F E =>
        (∏ q : E, finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q (a.1 q)) * (1 : ℂ)) := by
    funext a
    simp only [Function.comp_apply, finiteCylinder_chartMap, mul_one]
  rw [he]
  exact (finite_box_fubini F ζ hζ P₀ C₀ E φ k t s hs).1.mul_prod (integrable_const (1 : ℂ))

theorem finite_adelic_chart_integral
    (hE : localDifferentSupport F ⊆ (E : Set _)) (s : ℂ) :
    (∫ a : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F,
      finiteCylinder F ζ hζ P₀ C₀ E φ k t s a
        ∂(KPAdditiveHaar.finiteMeasure F).restrict (Set.range (KPAdditiveHaar.chartMap F E))) =
      ∏ q : E, ∫ x : LocalField F q.val,
        finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q x ∂localNormalizedHaar F q.val := by
  letI : ∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ E},
      IsProbabilityMeasure (KPAdditiveHaar.integerProbabilityMeasure F v.val) :=
    fun v => KPAdditiveHaar.integerProbabilityMeasure_isProbabilityMeasure F v.val
  rw [KPAdditiveHaar.finiteMeasure_chart F E hE,
    (KPAdditiveHaar.chartMap_isOpenEmbedding F E).measurableEmbedding.integral_map]
  have he : (fun a : KPAdditiveHaar.Chart F E =>
      finiteCylinder F ζ hζ P₀ C₀ E φ k t s (KPAdditiveHaar.chartMap F E a)) =
      (fun a => (∏ q : E, finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q (a.1 q)) * (1 : ℂ)) := by
    funext a
    simp only [finiteCylinder_chartMap, mul_one]
  rw [he]
  change (∫ a, (∏ q : E, finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q (a.1 q)) * (1 : ℂ)
    ∂(Measure.pi (fun q : E => localNormalizedHaar F q.val)).prod
      (Measure.infinitePi (fun v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ E} =>
        KPAdditiveHaar.integerProbabilityMeasure F v.val))) = _
  rw [integral_prod_mul
    (fun a : ∀ q : E, LocalField F q.val => ∏ q : E, finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q (a q))
    (fun _ : ∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ E},
      v.val.adicCompletionIntegers F => (1 : ℂ)),
    integral_const]
  simpa using integral_fintype_prod_eq_prod
    (fun q : E => finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q)

def complexIntegrand (s : ℂ) (x : ℂ) : ℂ :=
  KPComplexIntertwinerParameterMajorant.forwardSection s
    KPComplexStandardIntertwinerGerm.compactSpherical
      (KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent x * 1)

theorem complex_integrand_integrable (s : ℂ)
    (hs : s ∈ KPComplexStandardIntertwinerGerm.halfPlane) :
    Integrable (complexIntegrand s) ((2 : ℝ≥0∞) • KPCplxCharacterHaar.euclideanArea) := by
  have hi := KPComplexStandardIntertwinerGerm.haarIntegral_integrable (1 : ℂˣ) s hs
    KPComplexStandardIntertwinerGerm.compactSpherical 1
  unfold KPCplxCharacterHaar.characterHaar at hi
  have hpos : 0 < KPCplxCharacterHaar.characterScale (1 : ℂˣ) / (2 * Real.pi) :=
    div_pos (KPCplxCharacterHaar.characterScale_pos 1) (by positivity)
  exact ((integrable_smul_measure (ENNReal.ofReal_pos.mpr hpos).ne'
    ENNReal.ofReal_ne_top).mp hi).smul_measure (by norm_num)

def archCylinder (s : ℂ) (a : NumberField.InfiniteAdeleRing F) : ℂ :=
  TateTensorProfile.archTensor F (fun _ => complexIntegrand s)
    (PoissonArch.infiniteAdeleToSpace F a)

include ζ hζ in

theorem arch_cylinder_integrable (s : ℂ)
    (hs : s ∈ KPComplexStandardIntertwinerGerm.halfPlane) :
    Integrable (archCylinder F s) (KPAdditiveHaar.archMeasure F) := by
  letI := primitive12_totallyComplex F ζ hζ
  have hi : Integrable (complexIntegrand s) (volume : Measure ℂ) :=
    (integrable_smul_measure (μ := (volume : Measure ℂ)) (f := complexIntegrand s)
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
      (complex_integrand_integrable s hs)
  have he : MeasurableEmbedding ((PoissonArch.infiniteAdeleToSpace F).symm :
      PoissonArch.Space F → NumberField.InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).symm.toHomeomorph.measurableEmbedding
  rw [KPAdditiveHaar.archMeasure, he.integrable_map_iff]
  have hf : archCylinder F s ∘ (PoissonArch.infiniteAdeleToSpace F).symm =
      TateTensorProfile.archTensor F (fun _ => complexIntegrand s) := by
    funext a
    simp only [Function.comp_apply, archCylinder, ContinuousLinearEquiv.apply_symm_apply]
  rw [hf]
  exact TateTensorProfile.archTensor_integrable_of_factors F (fun _ => complexIntegrand s) (fun _ => hi)

include ζ hζ in

theorem arch_cylinder_integral (s : ℂ) :
    (∫ a, archCylinder F s a ∂KPAdditiveHaar.archMeasure F) =
      ∏ w : {w : NumberField.InfinitePlace F // w.IsComplex},
        ∫ x : ℂ, complexIntegrand s x ∂((2 : ℝ≥0∞) • KPCplxCharacterHaar.euclideanArea) := by
  letI := primitive12_totallyComplex F ζ hζ
  have he : MeasurableEmbedding ((PoissonArch.infiniteAdeleToSpace F).symm :
      PoissonArch.Space F → NumberField.InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).symm.toHomeomorph.measurableEmbedding
  rw [KPAdditiveHaar.archMeasure, he.integral_map]
  simp only [archCylinder, ContinuousLinearEquiv.apply_symm_apply]
  rw [TateTensorProfile.archTensor_integral]
  simp only [integral_smul_measure, ENNReal.toReal_ofNat, RCLike.real_smul_eq_coe_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  simp [PoissonArch.haarScalar, NumberField.InfinitePlace.nrComplexPlaces]

def adelicCylinder (s : ℂ) (a : A F) : ℂ :=
  archCylinder F s a.1 * finiteCylinder F ζ hζ P₀ C₀ E φ k t s a.2

def adelicBox : Set (A F) :=
  {a | a.2 ∈ Set.range (KPAdditiveHaar.chartMap F E)}

 theorem finite_measure_sigmaFinite : SigmaFinite (KPAdditiveHaar.finiteMeasure F) := by
  letI := KPAdditiveHaar.finiteMeasure_isAddHaarMeasure F
  infer_instance

 theorem arch_measure_sigmaFinite : SigmaFinite (KPAdditiveHaar.archMeasure F) := by
  letI := KPAdditiveHaar.archMeasure_isAddHaarMeasure F
  letI : SecondCountableTopology (NumberField.InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.secondCountableTopology
  infer_instance

 theorem adelic_measure_box :
    (KPAdditiveHaar.adelicMeasure F).restrict (adelicBox F E) =
      @Measure.map (NumberField.InfiniteAdeleRing F ×
        IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) (A F) inferInstance inferInstance
        (fun a => a)
        ((KPAdditiveHaar.archMeasure F).prod
          ((KPAdditiveHaar.finiteMeasure F).restrict (Set.range (KPAdditiveHaar.chartMap F E)))) := by
  letI := finite_measure_sigmaFinite F
  letI := arch_measure_sigmaFinite F
  let e : (NumberField.InfiniteAdeleRing F ×
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) ≃ₜ A F := Homeomorph.refl _
  have he : @MeasurableEmbedding (NumberField.InfiniteAdeleRing F ×
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) (A F) inferInstance inferInstance
      (fun a => a) := e.measurableEmbedding
  rw [KPAdditiveHaar.adelicMeasure, he.restrict_map]
  have hpre : (fun a : NumberField.InfiniteAdeleRing F ×
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F => (a : A F)) ⁻¹' adelicBox F E =
      Set.univ ×ˢ Set.range (KPAdditiveHaar.chartMap F E) := by
    ext a
    exact (and_iff_right (Set.mem_univ a.1)).symm
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ]

theorem adelic_box_integrable
    (hE : localDifferentSupport F ⊆ (E : Set _)) (s : ℂ) (hs : (1 : ℝ)/3 < s.re) :
    Integrable (adelicCylinder F ζ hζ P₀ C₀ E φ k t s)
      ((KPAdditiveHaar.adelicMeasure F).restrict (adelicBox F E)) := by
  letI := finite_measure_sigmaFinite F
  letI := arch_measure_sigmaFinite F
  let e : (NumberField.InfiniteAdeleRing F ×
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) ≃ₜ A F := Homeomorph.refl _
  have he : @MeasurableEmbedding (NumberField.InfiniteAdeleRing F ×
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) (A F) inferInstance inferInstance
      (fun a => a) := e.measurableEmbedding
  rw [adelic_measure_box F E, he.integrable_map_iff]
  exact (arch_cylinder_integrable F ζ hζ s (by
    change -(1 / 6 : ℝ) < s.re
    linarith)).mul_prod
    (finite_adelic_chart_integrable F ζ hζ P₀ C₀ E φ k t hE s (by linarith))

theorem adelic_box_integral
    (hE : localDifferentSupport F ⊆ (E : Set _)) (s : ℂ) :
    (∫ a : A F, adelicCylinder F ζ hζ P₀ C₀ E φ k t s a
      ∂(KPAdditiveHaar.adelicMeasure F).restrict (adelicBox F E)) =
      (∏ w : {w : NumberField.InfinitePlace F // w.IsComplex},
        ∫ x : ℂ, complexIntegrand s x ∂((2 : ℝ≥0∞) • KPCplxCharacterHaar.euclideanArea)) *
      (∏ q : E, ∫ x : LocalField F q.val,
        finiteIntegrand F ζ hζ P₀ C₀ E φ k t s q x ∂localNormalizedHaar F q.val) := by
  letI := finite_measure_sigmaFinite F
  letI := arch_measure_sigmaFinite F
  let e : (NumberField.InfiniteAdeleRing F ×
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) ≃ₜ A F := Homeomorph.refl _
  have he : @MeasurableEmbedding (NumberField.InfiniteAdeleRing F ×
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) (A F) inferInstance inferInstance
      (fun a => a) := e.measurableEmbedding
  rw [adelic_measure_box F E, he.integral_map]
  change (∫ a : NumberField.InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F,
    archCylinder F s a.1 * finiteCylinder F ζ hζ P₀ C₀ E φ k t s a.2 ∂_) = _
  rw [integral_prod_mul (archCylinder F s) (finiteCylinder F ζ hζ P₀ C₀ E φ k t s),
    arch_cylinder_integral F ζ hζ, finite_adelic_chart_integral F ζ hζ P₀ C₀ E φ k t hE]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.CompactFaithfulness
section






noncomputable section
open scoped Classical Topology
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage
open KPCplxJacquetFunctional KPCplxIntertwinerEigenvalues TraceHaarTransport
open KPCplxHarmonicPropagation.RaisingCalculation
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem highest_intertwiner (n : ℕ) :
    standardIntertwiner standardComplexParameter (harmonicSection positiveParameter n) =
      (eigenvalue standardComplexParameter n:ℂ) • harmonicSection negativeParameter n := by
  apply compactRestriction_injective negativeParameter
  rw [(standardIntertwiner_harmonic_eigenvalue standardComplexParameter n _
    (harmonicSection_harmonic positiveParameter n)).2, map_smul,
    harmonicSection_compact, harmonicSection_compact]

theorem highest_positive_jacquet_ne_zero (n : ℕ) :
    jacquetFunctional standardComplexParameter (harmonicSection positiveParameter n) ≠ 0 := by
  have h := highestImage_jacquet_ne_zero n
  have he : intertwinerToImage standardComplexParameter (harmonicSection positiveParameter n) =
      (eigenvalue standardComplexParameter n:ℂ) • highestImage standardComplexParameter n := by
    apply Subtype.ext
    exact highest_intertwiner n
  rw [← thetaJacquetFunctional_intertwiner, he, map_smul, smul_eq_mul]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (eigenvalue_ne_zero _ _)) h

theorem jacquet_compacts_separate (f : PrincipalSeries positiveParameter)
    (hf : ∀ k : ComplexSU2, jacquetIntegral standardComplexParameter
      (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (complexSU2Embedding k)) f) = 0) :
    f = 0 := by
  let J := jacquetFunctional standardComplexParameter
  let U : Submodule ℂ (PrincipalSeries positiveParameter) :=
    ⨅ k : ComplexSU2, (J.comp (jacquetEvaluationRightAction
      (Matrix.ProjGenLinGroup.mk (complexSU2Embedding k)))).ker
  have hmem (x : PrincipalSeries positiveParameter) :
      x ∈ U ↔ ∀ k : ComplexSU2, J (KPCplxPrincipalSeriesCharts.pi positiveParameter
        (Matrix.ProjGenLinGroup.mk (complexSU2Embedding k)) x) = 0 := by
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_comp', Function.comp_apply]
    rfl
  have hc : IsClosed (U : Set (PrincipalSeries positiveParameter)) := by
    letI := principalSeries_t2 positiveParameter
    have he : (U : Set (PrincipalSeries positiveParameter)) =
        ⋂ k : ComplexSU2, ((J.comp (jacquetEvaluationRightAction
          (Matrix.ProjGenLinGroup.mk (complexSU2Embedding k)))).ker :
            Set (PrincipalSeries positiveParameter)) := by
      ext x
      simp only [U, Set.mem_iInter, SetLike.mem_coe, Submodule.mem_iInf]
    rw [he]
    exact isClosed_iInter (fun k => (J.comp (jacquetEvaluationRightAction
      (Matrix.ProjGenLinGroup.mk (complexSU2Embedding k)))).isClosed_ker)
  have hi : IsKInvariant positiveParameter U := by
    rintro ⟨g,k,hk⟩ x hx
    apply (hmem _).mpr
    intro a
    change J (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (complexSU2Embedding a))
      (KPCplxPrincipalSeriesCharts.pi positiveParameter g x)) = 0
    change Matrix.ProjGenLinGroup.mk (complexSU2Embedding k) = g at hk
    rw [← hk, ← pi_mul, ← map_mul, ← map_mul]
    exact (hmem x).mp hx (a*k)
  have hu : U = ⊥ := by
    by_contra hn
    obtain ⟨n,hU⟩ := KPCplxActualImageProof.closed_invariant_harmonic_extraction
      positiveParameter U hc hi hn
    have hh := hU (harmonicSection_harmonic positiveParameter n)
    have hz := (hmem _).mp hh 1
    simp only [map_one, pi_one] at hz
    exact highest_positive_jacquet_ne_zero n hz
  have hx : f ∈ U := (hmem f).mpr hf
  simpa only [hu, Submodule.mem_bot] using hx

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.FiniteBaseSeparation
section






noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open NumberField MeasureTheory KPLiteralRaw KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPAdelicCoverRestrictedProduct KPLiteralScalarHCCompactOrbit KPLiteralScalarHCSliceCharts
open KPReferenceChange.StandardComplexImage.FamilyCorrect TraceHaarTransport
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem openCell_finite_base (a : InfiniteAdeleRing F)
    (b : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (g : InfinitePlace F → ComplexGL2) :
    KPRationalAdelicSplitting.pglW F ζ hζ *
      KPGlobalTorusFunctionData.N F ζ hζ (a,b) *
        (c.val * archMatrixInsertion F ζ hζ g) =
    (openCellFiniteArgument F ζ hζ b * c).val * archMatrixInsertion F ζ hζ
      (fun w => weyl * upperUnipotent (archTraceCoordinates F ζ hζ a w) * g w) := by
  have hc := (archMatrixInsertion_commutes_finite F ζ hζ g c).eq
  rw [← hc, ← mul_assoc, openCell_arch_finite]
  have hc' := (archMatrixInsertion_commutes_finite F ζ hζ
    (fun w => weyl * upperUnipotent (archTraceCoordinates F ζ hζ a w) * g w) c).eq
  simp only [Subgroup.coe_mul, openCellFiniteArgument]
  rw [mul_assoc, hc', ← mul_assoc]

theorem finiteBase_fourier_separation (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (n : ℕ) (p : Fin n → (InfinitePlace F → ComplexGL2))
      (b : Fin n → ℂ) (h : Fin n → InfinitePlace F → KPLiteralTensor.harmonicPlus),
      ∀ (s : ℂ) (a : InfiniteAdeleRing F)
        (t : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
        (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
        (g : InfinitePlace F → ComplexGL2),
        f.val s (KPRationalAdelicSplitting.pglW F ζ hζ *
          KPGlobalTorusFunctionData.N F ζ hζ (a,t) * (c.val * archMatrixInsertion F ζ hζ g)) *
          star (adelicTraceCharacter F ((a,t) : KPAdeles F) : ℂ) =
        ∑ i, (b i * literalArchProduct F ζ hζ K f (openCellFiniteArgument F ζ hζ t * c) (p i) *
          literalFiniteDeformation F ζ hζ K hK s (openCellFiniteArgument F ζ hζ t * c) *
          star (adelicTraceCharacter F ((0,t) : KPAdeles F) : ℂ)) *
          ∏ w, openCellComplexAmplitude s (h i w) (g w) (archTraceCoordinates F ζ hζ a w) := by
  obtain ⟨n,p,b,h,he⟩ := literalFlat_full_separation F ζ hζ K hK f
  refine ⟨n,p,b,h,?_⟩
  intro s a t c g
  rw [openCell_finite_base, adelicTraceCharacter_arch_finite F ζ hζ a t,
    he, star_mul, star_prod, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [openCellComplexAmplitude, Finset.prod_mul_distrib]
  ring

theorem finiteBase_arch_integral_separation (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (n : ℕ) (p : Fin n → (InfinitePlace F → ComplexGL2))
      (b : Fin n → ℂ) (h : Fin n → InfinitePlace F → KPLiteralTensor.harmonicPlus),
      ∀ s : ℂ, s ∈ chamber → ∀ (t : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
        (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) (g : InfinitePlace F → ComplexGL2),
        Integrable (fun a : InfiniteAdeleRing F =>
          f.val s (KPRationalAdelicSplitting.pglW F ζ hζ *
            KPGlobalTorusFunctionData.N F ζ hζ (a,t) * (c.val * archMatrixInsertion F ζ hζ g)) *
            star (adelicTraceCharacter F ((a,t) : KPAdeles F) : ℂ)) (KPAdditiveHaar.archMeasure F) ∧
        (∫ a : InfiniteAdeleRing F,
          f.val s (KPRationalAdelicSplitting.pglW F ζ hζ *
            KPGlobalTorusFunctionData.N F ζ hζ (a,t) * (c.val * archMatrixInsertion F ζ hζ g)) *
            star (adelicTraceCharacter F ((a,t) : KPAdeles F) : ℂ) ∂KPAdditiveHaar.archMeasure F) =
        ∑ i, (b i * literalArchProduct F ζ hζ K f (openCellFiniteArgument F ζ hζ t * c) (p i) *
          literalFiniteDeformation F ζ hζ K hK s (openCellFiniteArgument F ζ hζ t * c) *
          star (adelicTraceCharacter F ((0,t) : KPAdeles F) : ℂ)) *
            ∏ w, spectralJacquet (h i w).val s (g w) := by
  obtain ⟨n,p,b,h,he⟩ := finiteBase_fourier_separation F ζ hζ K hK f
  refine ⟨n,p,b,h,?_⟩
  intro s hs t c g
  let d := fun i => b i * literalArchProduct F ζ hζ K f (openCellFiniteArgument F ζ hζ t * c) (p i) *
    literalFiniteDeformation F ζ hζ K hK s (openCellFiniteArgument F ζ hζ t * c) *
    star (adelicTraceCharacter F ((0,t) : KPAdeles F) : ℂ)
  let k := fun i (a : InfiniteAdeleRing F) => ∏ w,
    openCellComplexAmplitude s (h i w) (g w) (archTraceCoordinates F ζ hζ a w)
  have hk (i) := openCellComplexProduct_integral F ζ hζ s hs (h i) g
  have hi : ∀ i, Integrable (fun a => d i * k i a) (KPAdditiveHaar.archMeasure F) :=
    fun i => (hk i).1.const_mul _
  have hident : (fun a : InfiniteAdeleRing F => f.val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ (a,t) *
        (c.val * archMatrixInsertion F ζ hζ g)) *
      star (adelicTraceCharacter F ((a,t) : KPAdeles F) : ℂ)) =
      (fun a => ∑ i, d i * k i a) := funext (fun a => he s a t c g)
  rw [hident]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  exact congrArg (d i * ·) (hk i).2

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.ProductFaithfulness
section






noncomputable section
open scoped Classical Topology
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxJacquetFunctional
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem jacquetEvaluation_eq_of_compacts
    (f h : PrincipalSeries positiveParameter)
    (he : ∀ k : ComplexSU2, KPCplxJacquetFunctional.jacquetEvaluation f (complexSU2Embedding k) =
      KPCplxJacquetFunctional.jacquetEvaluation h (complexSU2Embedding k)) :
    KPCplxJacquetFunctional.jacquetEvaluation f = KPCplxJacquetFunctional.jacquetEvaluation h := by
  have hz : f - h = 0 := by
    apply jacquet_compacts_separate
    intro k
    change KPCplxJacquetFunctional.jacquetEvaluation (f-h) (complexSU2Embedding k) = 0
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    exact he k
  exact congrArg KPCplxJacquetFunctional.jacquetEvaluation (sub_eq_zero.mp hz)

theorem product_eq_of_compact_slices {I : Type*} [Fintype I] [DecidableEq I]
    (P Q : (I → ComplexGL2) → ℂ)
    (hP : ∀ w g₀, (fun g => P (Function.update g₀ w g)) ∈ KPCplxJacquetFunctional.jacquetEvaluation.range)
    (hQ : ∀ w g₀, (fun g => Q (Function.update g₀ w g)) ∈ KPCplxJacquetFunctional.jacquetEvaluation.range)
    (he : ∀ k : I → ComplexSU2, P (fun w => complexSU2Embedding (k w)) =
      Q (fun w => complexSU2Embedding (k w))) : P = Q := by
  have hs : ∀ s : Finset I, ∀ (g : I → ComplexGL2) (k : I → ComplexSU2),
      P (fun w => if w ∈ s then g w else complexSU2Embedding (k w)) =
      Q (fun w => if w ∈ s then g w else complexSU2Embedding (k w)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g k
      simpa only [Finset.notMem_empty, ite_false] using he k
    | @insert w s hw ih =>
      intro g k
      let a := fun u => if u ∈ s then g u else complexSU2Embedding (k u)
      obtain ⟨f,hf⟩ := hP w a
      obtain ⟨h,hh⟩ := hQ w a
      have heval : KPCplxJacquetFunctional.jacquetEvaluation f = KPCplxJacquetFunctional.jacquetEvaluation h := by
        apply jacquetEvaluation_eq_of_compacts
        intro b
        rw [hf,hh]
        have ha : Function.update a w (complexSU2Embedding b) =
            (fun u => if u ∈ s then g u else complexSU2Embedding (Function.update k w b u)) := by
          funext u
          by_cases hu : u = w
          · subst u; simp [a,hw]
          · simp [Function.update_of_ne hu,a]
        dsimp only
        rw [ha]
        exact ih g (Function.update k w b)
      have ha : Function.update a w (g w) =
          (fun u => if u ∈ insert w s then g u else complexSU2Embedding (k u)) := by
        funext u
        by_cases hu : u = w
        · subst u; simp
        · simp [Function.update_of_ne hu,Finset.mem_insert,hu,a]
      have hx := congrFun heval (g w)
      rw [hf,hh] at hx
      dsimp only at hx
      rw [ha] at hx
      exact hx
  funext g
  simpa only [Finset.mem_univ, ite_true] using hs Finset.univ g (fun _ => 1)

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.FiniteBaseImage
section






noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open NumberField MeasureTheory KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPCplxJacquetFunctional
open KPLiteralRaw KPLiteralScalarHCCompactOrbit MomentSources
open KPReferenceChange.StandardComplexImage.FamilyCorrect TraceHaarTransport FiniteFunctionSpaces
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem finiteBase_chamber_jacquet_image
    (R : PrincipalMellin.ActualRecipe S η) (Q : AdmissibleFlatSources R)
    (v : R.A.UnitQuotient) (w : InfinitePlace F)
    (c : KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12)
    (g₀ : InfinitePlace F → ComplexGL2) :
    ∃ T : Submodule ℂ (PrincipalSeries positiveParameter), FiniteDimensional ℂ T ∧
      ∀ s : ℂ, (1 / 3 : ℝ) < s.re →
      (fun g : ComplexGL2 => fourier R Q.dq
        (eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s)
        (c.val * archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
          (Function.update g₀ w g))) ∈
        ((spectralJacquetMap s).comp T.subtype).range := by
  obtain ⟨n,p,b,h,he⟩ := finiteBase_arch_integral_separation F R.A.zeta12
    R.A.primitive_zeta12 Q.K Q.iwasawa (Q.flat v)
  let T : Submodule ℂ (PrincipalSeries positiveParameter) :=
    Submodule.span ℂ (Set.range (fun i : Fin n => (h i w).val))
  have hT : FiniteDimensional ℂ T := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  letI := hT
  refine ⟨T,hT,?_⟩
  intro s hs
  have hsc : s ∈ chamber := by change (-1 / 6 : ℝ) < s.re; linarith
  let G := fun g : ComplexGL2 => c.val * archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
    (Function.update g₀ w g)
  let f := fun (t : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) (g : ComplexGL2) =>
    ∫ a : InfiniteAdeleRing F, (Q.flat v).val s
      (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (a,t) * G g) *
      star (adelicTraceCharacter F ((a,t) : KPAdeles F) : ℂ) ∂KPAdditiveHaar.archMeasure F
  have hh (g : ComplexGL2) := adelic_arch_first_integral
    (fun x : KPAdeles F => (Q.flat v).val s
      (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * G g) *
      star (adelicTraceQuotientCharacter F (QuotientAddGroup.mk x) : ℂ))
    (selected_open_cell_fourier_integrable R Q v s hs (G g))
  have hf : ∀ g, Integrable (fun t => f t g) (KPAdditiveHaar.finiteMeasure F) :=
    fun g => (hh g).1
  have hmem : ∀ t, f t ∈ ((spectralJacquetMap s).comp T.subtype).range := by
    intro t
    let d₀ := fun i => b i * literalArchProduct F R.A.zeta12 R.A.primitive_zeta12
      Q.K (Q.flat v) (openCellFiniteArgument F R.A.zeta12 R.A.primitive_zeta12 t * c) (p i) *
      literalFiniteDeformation F R.A.zeta12 R.A.primitive_zeta12 Q.K Q.iwasawa s
        (openCellFiniteArgument F R.A.zeta12 R.A.primitive_zeta12 t * c) *
      star (adelicTraceCharacter F ((0,t) : KPAdeles F) : ℂ)
    let d := fun i => d₀ i * ∏ u ∈ Finset.univ.erase w, spectralJacquet (h i u).val s (g₀ u)
    let u : Fin n → T := fun i => ⟨(h i w).val, Submodule.subset_span ⟨i,rfl⟩⟩
    refine ⟨∑ i, d i • u i, ?_⟩
    funext g
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      LinearMap.comp_apply, Submodule.subtype_apply, spectralJacquetMap_apply s hsc]
    dsimp only [f,G]
    rw [(he s hsc t c (Function.update g₀ w g)).2]
    apply Finset.sum_congr rfl
    intro i _
    have hprod : (∏ u, spectralJacquet (h i u).val s (Function.update g₀ w g u)) =
        spectralJacquet (h i w).val s g *
          ∏ u ∈ Finset.univ.erase w, spectralJacquet (h i u).val s (g₀ u) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro u hu
      rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
    rw [hprod]
    dsimp only [d,d₀,u]
    ring
  let J : T →ₗ[ℂ] (ComplexGL2 → ℂ) := (spectralJacquetMap s).comp T.subtype
  have hr := integral_mem_finite_linear_image (V := T) (KPAdditiveHaar.finiteMeasure F)
    J f (Filter.Eventually.of_forall hmem) hf
  convert hr using 1
  funext g
  rw [selected_chamber_fourier_unfolding R Q v s hs (G g), (hh g).2]
  rfl

theorem finiteBase_residue_jacquet_image
    (R : PrincipalMellin.ActualRecipe S η) (Q : AdmissibleFlatSources R)
    (T₀ : Realization R Q) (v : R.A.UnitQuotient) (w : InfinitePlace F)
    (c : KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12)
    (g₀ : InfinitePlace F → ComplexGL2) :
    ∃ f : PrincipalSeries positiveParameter, ∀ g : ComplexGL2,
      fourier R Q.dq (T₀.theta v)
        (c.val * archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
          (Function.update g₀ w g)) =
      KPCplxJacquetFunctional.jacquetIntegral standardComplexParameter
        (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk g) f) := by
  obtain ⟨T,hT,hch⟩ := finiteBase_chamber_jacquet_image R Q v w c g₀
  letI := hT
  let G := fun g : ComplexGL2 => c.val * archMatrixInsertion F R.A.zeta12 R.A.primitive_zeta12
    (Function.update g₀ w g)
  let J : ℂ → T →ₗ[ℂ] (ComplexGL2 → ℂ) := fun s => (spectralJacquetMap s).comp T.subtype
  have hzero : (0 : ℂ) ∈ chamber := by norm_num [chamber]
  have hinj : Function.Injective (J 0) := by
    intro f h he
    apply Subtype.ext
    apply jacquetEvaluation_injective
    funext g
    have hg := congrFun he g
    change jacquetEvaluation f.val g = jacquetEvaluation h.val g
    change KPCplxJacquetFunctional.jacquetIntegral standardComplexParameter
      (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk g) f.val) =
      KPCplxJacquetFunctional.jacquetIntegral standardComplexParameter
        (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk g) h.val)
    simpa only [J, LinearMap.comp_apply, Submodule.subtype_apply,
      spectralJacquetMap_apply 0 hzero, spectralJacquet_zero,
      DedekindZetaZeroFree.TraceHaarTransport.standardComplexParameter,
      DedekindZetaZeroFree.SheetRescaling.standardComplexParameter] using hg
  have hJa : ∀ f g, AnalyticOnNhd ℂ (fun s => J s f g) chamber := by
    intro f g s hs
    apply (spectralJacquet_analytic f.val g s hs).congr
    have hO : IsOpen chamber := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hO.mem_nhds hs] with t ht
    exact (spectralJacquetMap_apply t ht f.val g).symm
  choose I hm hc hp using fun g => selected_fourier_continuation_exists T₀ v (G g)
  let H := fun s g => fourier R Q.dq (T₀.cleared v s) (G g)
  have hdom : chamber = KPContinuation.spectralDomain := by
    ext s
    simp only [chamber, KPContinuation.spectralDomain, Set.mem_setOf_eq]
  have hmem : H 0 ∈ (J 0).range := by
    apply residue_mem_analytic_function_image (V := T) J hinj hzero
      (hdom.symm ▸ KPContinuation.spectralDomain_isConnected.isPreconnected)
      (isOpen_lt continuous_const Complex.continuous_re)
      (U := {s : ℂ | (1 / 3 : ℝ) < s.re})
      (fun s hs => by change (-1 / 6 : ℝ) < s.re; change (1/3 : ℝ) < s.re at hs; linarith)
      1 (by norm_num) hJa (fun s g => I g s) H
    · intro g
      rw [hdom]
      exact hm g
    · intro g
      exact selected_fourier_cleared_analyticOnNhd T₀ v (G g) 0
        (Metric.mem_ball_self T₀.radius_pos)
    · intro g
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) T₀.radius_pos),
        self_mem_nhdsWithin] with s hs hn
      exact hp g s hs hn
    · intro s hs
      convert hch s hs using 1
      funext g
      exact hc g s hs
  obtain ⟨f,hf⟩ := hmem
  refine ⟨f.val, ?_⟩
  intro g
  have hg := congrFun hf g
  simpa only [J, H, Realization.theta, LinearMap.comp_apply, Submodule.subtype_apply,
    spectralJacquetMap_apply 0 hzero, spectralJacquet_zero,
    DedekindZetaZeroFree.TraceHaarTransport.standardComplexParameter,
    DedekindZetaZeroFree.SheetRescaling.standardComplexParameter] using hg.symm

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cofactors.ArchimedeanChamber
section







noncomputable section
open scoped NumberField Classical BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open KPLocalPrincipalSeries
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def chamberRaw (F : Type) [Field F] [NumberField F] (zeta : F) (hzeta : IsPrimitiveRoot zeta 12)
    (x : KPGlobalTorusFunctionData.Adeles F) :
    KPAdelicCoverRestrictedProduct.RestrictedCover F zeta hzeta :=
  KPRationalAdelicSplitting.WTuple F zeta hzeta * KPGlobalTorusFunctionData.rootTuple F zeta hzeta x

theorem chamberRaw_arch_epsilon (x : KPGlobalTorusFunctionData.Adeles F) (w : InfinitePlace F) :
    (chamberRaw F ζ hζ x (Sum.inl w)).epsilon = 1 := by
  simp [chamberRaw, KPGlobalTorusFunctionData.rootTuple,
    KPStandardLocalRootLifts.W, KPStandardLocalRootLifts.N,
    KPLocalCover.mul_epsilon, KPLocalCover.sectionMap, KPLocalCover.sigmaTwo,
    KubotaElementaryLastArgument.tau, KPHilbert.B3, KPHilbert.B6_infinite]

theorem chamberRaw_complexMatrix (x : KPGlobalTorusFunctionData.Adeles F) (w : InfinitePlace F) :
    LiteralSource.complexMatrix R.A w
      (chamberRaw F ζ hζ x (Sum.inl w)) =
      KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w) (x.1 w)) := by
  simp only [LiteralSource.complexMatrix,
    chamberRaw, RestrictedProduct.mul_apply,
    KPRationalAdelicSplitting.WTuple_eval, KPGlobalTorusFunctionData.rootTuple,
    KPLocalCover.mul_g, KPStandardLocalRootLifts.W, KPStandardLocalRootLifts.N,
    KPLocalCover.sectionMap_g, map_mul]
  apply congrArg₂ (· * ·)
  · apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [KPStandardLocalRootLifts.weylSwap, KPCplxCharacterHaar.weyl]
  · apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.n, KPCplxCharacterHaar.upperUnipotent,
        KPAdelicCoverRestrictedProduct.adeleEval]
    rfl

theorem chamberRaw_archCylinder (s : ℂ) (x : KPGlobalTorusFunctionData.Adeles F) :
    (∏ w : InfinitePlace F,
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ
        (chamberRaw F ζ hζ x (Sum.inl w)).epsilon : ℂ) *
          KPComplexIntertwinerParameterMajorant.forwardSection s
            KPComplexStandardIntertwinerGerm.compactSpherical
            (LiteralSource.complexMatrix R.A w
              (chamberRaw F ζ hζ x (Sum.inl w)))) =
        TraceBox.archCylinder F s x.1 := by
  simp only [chamberRaw_arch_epsilon R, map_one, Units.val_one,
    one_mul, chamberRaw_complexMatrix R]
  let := primitive12_totallyComplex F ζ hζ
  simp only [TraceBox.archCylinder, TateTensorProfile.archTensor,
    PoissonArch.infiniteAdeleToSpace_coordinates, InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
    TraceBox.complexIntegrand, mul_one]
  let e : {w : InfinitePlace F // w.IsComplex} ≃ InfinitePlace F :=
    Equiv.subtypeUnivEquiv (fun w => NumberField.IsTotallyComplex.isComplex w)
  exact (Fintype.prod_equiv e (fun w =>
    KPComplexIntertwinerParameterMajorant.forwardSection s
      KPComplexStandardIntertwinerGerm.compactSpherical
      (KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent
        (InfinitePlace.Completion.extensionEmbedding w.val (x.1 w.val)))) _
    (fun w => by rfl)).symm

end DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ChamberIntegrals.RationalAndArchimedeanFubini
section







noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ChamberReferenceInsertion
open KPGlobalTorusFiniteStages ActualCofactor
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
set_option backward.isDefEq.respectTransparency false

open MeasureTheory KPLocalPrincipalSeries KPLocalExceptionalConstruction KPLocalStoneVonNeumann

theorem rational_chamber_chart_integral
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hE : C.exceptional ⊆ E)
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (s : ℂ)
    (hs : KPRankOneShellContinuation.convergenceHalfPlane .plus s) :
    (∫ z : KPAdditiveHaar.Chart F E,
      rationalChamberIntegrand F ζ hζ P C E hE φ t s z.1 ∂(KPAdditiveHaar.chartMeasure F E)) =
    rationalStageEval F ζ hζ P C E hE t
      (fun q => (localHalfDifferentFactor F q.val : ℂ) •
        (KPRankOneShellRepair.actualCanonicalContinued F q.val ζ hζ (C.canonical q.val)
          (C.polarization q.val)
          (Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val))
          (ActualCofactor.unit_mass F q.val) .plus s (φ q)).val 1) := by
  let : ∀ q : {q : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // q ∉ E},
    IsProbabilityMeasure (KPAdditiveHaar.integerProbabilityMeasure F q.val) :=
      fun q => KPAdditiveHaar.integerProbabilityMeasure_isProbabilityMeasure F q.val
  have h := integral_fun_fst
    (μ := Measure.pi (fun q : E => localNormalizedHaar F q.val))
    (ν := Measure.infinitePi (fun q : {q : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // q ∉ E} =>
      KPAdditiveHaar.integerProbabilityMeasure F q.val))
    (rationalChamberIntegrand F ζ hζ P C E hE φ t s)
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
  exact h.trans (rational_finite_chamber_integral F ζ hζ P C E hE φ t s hs).2

include ζ hζ in

theorem arch_chamber_integral (s : ℂ) :
    (∫ a, TraceBox.archCylinder F s a ∂(KPAdditiveHaar.archMeasure F)) =
      ∏ _w : NumberField.InfinitePlace F, ∫ x : ℂ,
        TraceBox.complexIntegrand s x ∂((2 : ENNReal) • KPCplxCharacterHaar.euclideanArea) := by
  let := primitive12_totallyComplex F ζ hζ
  have h := TraceBox.arch_cylinder_integral F ζ hζ s
  let e : NumberField.InfinitePlace F ≃ {w : NumberField.InfinitePlace F // w.IsComplex} :=
    { toFun := fun w => ⟨w, NumberField.IsTotallyComplex.isComplex w⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact h.trans (e.prod_comp (fun _ => ∫ x : ℂ, TraceBox.complexIntegrand s x
    ∂((2 : ENNReal) • KPCplxCharacterHaar.euclideanArea))).symm

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ChamberReferenceInsertion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cofactors.NormOneTorus
section







noncomputable section
open scoped Classical NumberField TensorProduct BigOperators NNReal
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages KPLiteralRaw KPAdelicCoverRestrictedProduct
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open KPGlobalTorusPeriodizationInverse hiding productModel
attribute [local instance] KPGlobalTorusPeriodizationInverse.modelTopology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem rawCoreValue_normOne_torus (x : Core)
    (u g : Raw R.A) (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (a d : InfinitePlace F → ℂˣ) (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) (u (.inr q)))
    (hp : ∀ v, complexMatrix R.A v (u (.inl v)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a v) (d v) 0)
    (he : scalarQuotient F ζ hζ (amalgamation F ζ hζ u) = e.val)
    (hδ : KPGlobalTorusFunctionData.delta F ζ hζ e = 1) :
    rawCoreValue R.A P C (u*g) x =
      (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P
        (rawCoreFiber R.A P C g x)).val.val e := by
  rw [rawCoreValue_fiber, rawCoreFiber_torus R.A P C x u g t a d (fun _ => 0) e ht hp he,
    map_smul, map_smul]
  change (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e *
    ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ)) *
    ((untwistRational F ζ hζ).symm (unitaryPeriodization F ζ hζ P
      (rightAction F ζ hζ (productModel F ζ hζ P) e (rawCoreFiber R.A P C g x)))).val.val 1 =
    ((untwistRational F ζ hζ).symm (unitaryPeriodization F ζ hζ P
      (rawCoreFiber R.A P C g x))).val.val e
  rw [unitaryPeriodization_intertwines, retwistRational_formula, rightAction_formula,
    one_mul, retwistRational_formula]
  have hn : KPGlobalCenterRationalCharacter.nu F ζ hζ e = 1 := by
    change KPGlobalCenterRationalCharacter.sixthPower (KPGlobalTorusFunctionData.delta F ζ hζ e) = 1
    rw [hδ, map_one]
  simp [KPGlobalTorusFunctionData.deltaHalf, hδ, hn]

theorem height_normOne_torus (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (hδ : KPGlobalTorusFunctionData.delta F ζ hζ e = 1) (g : MomentSources.Group R) :
    ThetaExpansion.iwasawaLogHeight R (e.val*g) = ThetaExpansion.iwasawaLogHeight R g := by
  change KPContFlatFullProductIwasawa.alpha F ζ hζ (e.val*g) =
    KPContFlatFullProductIwasawa.alpha F ζ hζ g
  have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  simpa [hδ, hN] using KPContFlatFullProductIwasawa.alpha_borel_mul F ζ hζ e 0 g

theorem coreFlatFiber_normOne_value (x : Core) (z : ℂ) (g : Raw R.A)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (hδ : KPGlobalTorusFunctionData.delta F ζ hζ e = 1) :
    (coreFlatFiber R P C x z g).val.val e =
      (coreFlatInsertion R P C x).val z
        (e.val * scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) := by
  obtain ⟨u,t,a,d,ht,hp,he⟩ := EisensteinReferenceSections.TorusNorms.raw_lifts F ζ hζ e
  rw [← he, ← map_mul, ← map_mul, coreFlatInsertion_raw]
  change _ = Complex.exp (z * (ThetaExpansion.iwasawaLogHeight R
    (scalarQuotient F ζ hζ (amalgamation F ζ hζ (u*g))) : ℂ)) * rawCoreValue R.A P C (u*g) x
  rw [rawCoreValue_normOne_torus R P C x u g t a d e ht hp he hδ]
  have hh : ThetaExpansion.iwasawaLogHeight R
      (scalarQuotient F ζ hζ (amalgamation F ζ hζ (u*g))) =
      ThetaExpansion.iwasawaLogHeight R (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) := by
    rw [map_mul, map_mul, he]
    exact height_normOne_torus R e hδ _
  rw [hh]
  rfl

theorem chamberRaw_spec (y : KPGlobalTorusFunctionData.Adeles F) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ (CofactorChamber.chamberRaw F ζ hζ y)) =
      KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y := by
  simp only [CofactorChamber.chamberRaw, map_mul]
  rfl

theorem coreFlatFiber_chamber_normOne_value (x : Core) (z : ℂ)
    (y : KPGlobalTorusFunctionData.Adeles F) (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (hδ : KPGlobalTorusFunctionData.delta F ζ hζ e = 1) :
    (coreFlatFiber R P C x z (CofactorChamber.chamberRaw F ζ hζ y)).val.val e =
      (coreFlatInsertion R P C x).val z
        (e.val * (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y)) := by
  rw [coreFlatFiber_normOne_value R P C x z _ e hδ, chamberRaw_spec]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Uniqueness.ComplexTorusTranslates
section






noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPWildComplexWhittakerDictionary
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts KPCplxCharacterHaar
open KPCplxActualImage KPCplxWhittakerUnique
attribute [local instance] ContinuousLinearMap.addCommGroup

 def coreInImage (β : ℂˣ) : complexCore →ₗ[ℂ] Theta β :=
  complexCore.subtype.codRestrict (imageSubmodule β) (by
    intro h
    rw [imageSubmodule_eq_top]
    trivial)

 def coreRestriction (β : ℂˣ) : (Theta β →L[ℂ] ℂ) →ₗ[ℂ]
    (complexCore →ₗ[ℂ] ℂ) where
  toFun L := L.toLinearMap.comp (coreInImage β)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

 theorem coreRestriction_injective (β : ℂˣ) :
    Function.Injective (coreRestriction β) := by
  intro L M he
  ext h
  obtain ⟨a, ha, ht⟩ := KPCplxInverseTopology.harmonic_finiteSum_approximation
    negativeParameter h.val
  have hmem (N : ℕ) : (∑ ℓ ∈ Finset.range N, a ℓ) ∈ complexCore := by
    apply Submodule.sum_mem
    intro ℓ hℓ
    constructor
    · rw [imageSubmodule_eq_top]
      trivial
    · exact (le_iSup (fun ℓ => KPCplxIntertwinerEigenvalues.harmonicKType
        negativeParameter ℓ) ℓ) (ha ℓ)
  let b : ℕ → complexCore := fun N => ⟨∑ ℓ ∈ Finset.range N, a ℓ, hmem N⟩
  have hb : Filter.Tendsto (fun N => coreInImage β (b N)) Filter.atTop (nhds h) :=
    tendsto_subtype_rng.mpr ht
  have heval : (fun N => L (coreInImage β (b N))) =
      (fun N => M (coreInImage β (b N))) := by
    funext N
    exact LinearMap.congr_fun he (b N)
  have hL := (L.continuous.tendsto h).comp hb
  have hM := (M.continuous.tendsto h).comp hb
  change Filter.Tendsto (fun N => L (coreInImage β (b N))) Filter.atTop (nhds (L h)) at hL
  change Filter.Tendsto (fun N => M (coreInImage β (b N))) Filter.atTop (nhds (M h)) at hM
  rw [heval] at hL
  exact tendsto_nhds_unique hL hM

 def restrictedWhittakerSpace (β : ℂˣ) (ψ : AddChar ℂ Circle) :
    Submodule ℂ (complexCore →ₗ[ℂ] ℂ) :=
  (whittakerSpace β ψ).map (coreRestriction β)

 theorem restrictedWhittakerSpace_eq_span (β : ℂˣ) (ψ : AddChar ℂ Circle)
    (hψ : Continuous ψ) (hne : ψ ≠ 1) :
    ∃ L : Theta β →L[ℂ] ℂ, L ≠ 0 ∧ L ∈ whittakerSpace β ψ ∧
      restrictedWhittakerSpace β ψ = Submodule.span ℂ {coreRestriction β L} := by
  obtain ⟨L, hL, hmem, -, hspan⟩ := transported_jacquet_generator β ψ hψ hne
  refine ⟨L, hL, hmem, ?_⟩
  rw [restrictedWhittakerSpace, hspan, Submodule.map_span]
  simp only [Set.image_singleton]

 theorem continuousWhittaker_comparison (β : ℂˣ) (ψ : AddChar ℂ Circle)
    (hψ : Continuous ψ) (hne : ψ ≠ 1)
    (L M : Theta β →L[ℂ] ℂ) (hL : L ∈ whittakerSpace β ψ)
    (hM : M ∈ whittakerSpace β ψ) (h : complexCore)
    (hh : coreRestriction β M h ≠ 0) :
    L = (coreRestriction β L h / coreRestriction β M h) • M := by
  have hMne : M ≠ 0 := by
    intro hz
    apply hh
    simp [hz, coreRestriction]
  let : AddCommGroup (Theta β →L[ℂ] ℂ) :=
    @ContinuousLinearMap.addCommGroup ℂ _ ℂ _ (Theta β) _ _ ℂ _ _ _ _ (RingHom.id ℂ) _
  have hd := (whittaker_dimension_one β ψ hψ hne).2
  have hMn : (⟨M, hM⟩ : whittakerSpace β ψ) ≠ 0 := by
    intro hz
    exact hMne (congrArg Subtype.val hz)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hd hMn
    (⟨L, hL⟩ : whittakerSpace β ψ)
  have he : L = c • M := (congrArg Subtype.val hc).symm
  have hcoef : coreRestriction β L h / coreRestriction β M h = c := by
    rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_div_cancel_right₀ c hh
  rw [hcoef]
  exact he

 def smoothImageAction (β : ℂˣ) (g : ComplexPGL2) : Theta β →L[ℂ] Theta β where
  toFun := imageAction β g
  map_add' h k := by
    apply Subtype.ext
    apply Subtype.ext
    funext a
    induction g using Quotient.inductionOn with | h g => rfl
  map_smul' c h := by
    apply Subtype.ext
    apply Subtype.ext
    funext a
    induction g using Quotient.inductionOn with | h g => rfl
  cont := (imageAction_continuous β).comp (continuous_const.prodMk continuous_id)

end DedekindZetaZeroFree.KPWildComplexWhittakerDictionary

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Complex.TraceCharacterLines
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField ENNReal
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open KPGlobalResidualConstruction KPCplxActualImage KPCplxCharacterHaar
open KPCplxWhittakerUnique
open _root_.DedekindZetaZeroFree.KPWildComplexWhittakerDictionary renaming coreInImage → KPWildComplexWhittakerDictionary.coreInImage
open _root_.DedekindZetaZeroFree.KPWildComplexWhittakerDictionary renaming coreRestriction → KPWildComplexWhittakerDictionary.coreRestriction
open _root_.DedekindZetaZeroFree.KPWildComplexWhittakerDictionary renaming coreRestriction_injective → KPWildComplexWhittakerDictionary.coreRestriction_injective
open _root_.DedekindZetaZeroFree.KPWildComplexWhittakerDictionary renaming restrictedWhittakerSpace → KPWildComplexWhittakerDictionary.restrictedWhittakerSpace
open _root_.DedekindZetaZeroFree.KPWildComplexWhittakerDictionary renaming restrictedWhittakerSpace_eq_span → KPWildComplexWhittakerDictionary.restrictedWhittakerSpace_eq_span

def traceFrequency : ℂˣ := Units.mk0 ((4 * Real.pi : ℝ) : ℂ)
  (Complex.ofReal_ne_zero.mpr (by positivity))

theorem traceFrequency_haar : characterHaar traceFrequency =
    (2 : ℝ≥0∞) • euclideanArea := by
  have hs : characterScale traceFrequency = 4 * Real.pi := by
    simp only [characterScale, traceFrequency, Units.val_mk0, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  rw [characterHaar, hs]
  have hd : 4 * Real.pi / (2 * Real.pi) = (2 : ℝ) := by
    field_simp
    <;> ring
  rw [hd]
  norm_num

def traceCharacter : AddChar ℂ Circle := character (traceFrequency : ℂ)

theorem traceCharacter_continuous : Continuous traceCharacter := by
  change Continuous (fun z : ℂ => Circle.exp (((traceFrequency : ℂ) * z).re))
  fun_prop

theorem traceCharacter_ne_one : traceCharacter ≠ 1 := by
  intro he
  have hx := DFunLike.congr_fun he ((Real.pi : ℂ) / (traceFrequency : ℂ))
  have harg : ((traceFrequency : ℂ) * ((Real.pi : ℂ) / (traceFrequency : ℂ))).re = Real.pi := by
    rw [mul_div_cancel₀ _ traceFrequency.ne_zero]
    rfl
  change Circle.exp (((traceFrequency : ℂ) * ((Real.pi : ℂ) / (traceFrequency : ℂ))).re) = 1 at hx
  rw [harg] at hx
  exact Circle.exp_pi_ne_one hx

abbrev harmonicInclusion : complexCore →ₗ[ℂ] Theta traceFrequency :=
  KPWildComplexWhittakerDictionary.coreInImage traceFrequency

abbrev restriction : (Theta traceFrequency →L[ℂ] ℂ) →ₗ[ℂ] (complexCore →ₗ[ℂ] ℂ) :=
  KPWildComplexWhittakerDictionary.coreRestriction traceFrequency

theorem restriction_injective : Function.Injective restriction :=
  KPWildComplexWhittakerDictionary.coreRestriction_injective traceFrequency

def traceLine : Submodule ℂ (complexCore →ₗ[ℂ] ℂ) :=
  KPWildComplexWhittakerDictionary.restrictedWhittakerSpace traceFrequency traceCharacter

theorem traceLine_rank : Module.rank ℂ traceLine = 1 := by
  obtain ⟨L, hL, hmem, hspan⟩ :=
    KPWildComplexWhittakerDictionary.restrictedWhittakerSpace_eq_span traceFrequency
      traceCharacter traceCharacter_continuous traceCharacter_ne_one
  have hn : restriction L ≠ 0 := by
    intro he
    apply hL
    apply restriction_injective
    simpa only [map_zero] using he
  rw [traceLine, hspan]
  exact Module.rank_eq_one_iff_finrank_eq_one.mpr (finrank_span_singleton hn)

theorem mem_traceLine_of_extension (l : complexCore →ₗ[ℂ] ℂ)
    (L : Theta traceFrequency →L[ℂ] ℂ)
    (hL : L ∈ whittakerSpace traceFrequency traceCharacter)
    (he : ∀ v : complexCore, L (harmonicInclusion v) = l v) : l ∈ traceLine := by
  refine Submodule.mem_map.mpr ⟨L, hL, ?_⟩
  ext v
  exact he v

open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

theorem slice_rank_of_extensions (D : TensorHC R N) (w : NumberField.InfinitePlace F)
    (hext : ∀ (s : RestrictedTensorSimple.Level D.bad)
      (x : ∀ j : s.val, actualLocal R D.finiteData j) (hw : Sum.inl w ∈ s.val),
      ∃ L : Theta traceFrequency →L[ℂ] ℂ,
        L ∈ whittakerSpace traceFrequency traceCharacter ∧
        ∀ v : complexCore, L (harmonicInclusion v) =
          (coreStageMultilinear (actualLocal R D.finiteData) D.references D.bad
            (D.literalPeriod 1) s).toLinearMap x ⟨Sum.inl w, hw⟩ v) :
    Module.rank ℂ (D.sliceLine (Sum.inl w)) ≤ 1 := by
  have hle : D.sliceLine (Sum.inl w) ≤ traceLine := by
    apply Submodule.span_le.mpr
    rintro l ⟨s, x, hw, rfl⟩
    obtain ⟨L, hL, he⟩ := hext s x hw
    exact mem_traceLine_of_extension _ L hL he
  exact (Submodule.rank_mono hle).trans_eq traceLine_rank

def localLinesOfExtensions (D : TensorFiniteLines R N)
    (hext : ∀ (w : NumberField.InfinitePlace F)
      (s : RestrictedTensorSimple.Level D.bad)
      (x : ∀ j : s.val, actualLocal R D.finiteData j) (hw : Sum.inl w ∈ s.val),
      ∃ L : Theta traceFrequency →L[ℂ] ℂ,
        L ∈ whittakerSpace traceFrequency traceCharacter ∧
        ∀ v : complexCore, L (harmonicInclusion v) =
          (coreStageMultilinear (actualLocal R D.finiteData) D.references D.bad
            (D.toTensorHC.literalPeriod 1) s).toLinearMap x ⟨Sum.inl w, hw⟩ v) :
    TensorLocalLines R N where
  toTensorFiniteLines := D
  complex_rank := fun w => slice_rank_of_extensions D.toTensorHC w (hext w)

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Complex.SmoothExtensionByHarmonicDensity
section






noncomputable section
open scoped Classical Topology NNReal
open Filter
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts
open KPCplxActualImage KPCplxWhittakerUnique
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local instance : AddCommGroup complexCore := Submodule.addCommGroup complexCore
local instance : Module ℂ complexCore := Submodule.module complexCore
local instance : TopologicalSpace complexCore := instTopologicalSpaceSubtype

def coreSeminorm (n : ℕ) : Seminorm ℂ complexCore :=
  (chartSeminorm negativeParameter n).comp complexCore.subtype

theorem core_withSeminorms : WithSeminorms coreSeminorm :=
  complexCore.subtype.withSeminorms_induced
    (show WithSeminorms (chartSeminorm negativeParameter) from ⟨rfl⟩)

def smoothInclusion : complexCore →L[ℂ] PrincipalSeries negativeParameter :=
  ⟨complexCore.subtype, continuous_subtype_val⟩

theorem exists_harmonic_sequence (v : PrincipalSeries negativeParameter) :
    ∃ a : ℕ → complexCore, Tendsto (fun n => smoothInclusion (a n)) atTop (𝓝 v) := by
  obtain ⟨b, hb, ht⟩ := KPCplxInverseTopology.harmonic_finiteSum_approximation
    negativeParameter v
  have hm (N : ℕ) : (∑ ℓ ∈ Finset.range N, b ℓ) ∈ complexCore := by
    apply Submodule.sum_mem
    intro ℓ hℓ
    constructor
    · rw [imageSubmodule_eq_top]
      trivial
    · exact (le_iSup (fun ℓ => KPCplxIntertwinerEigenvalues.harmonicKType
        negativeParameter ℓ) ℓ) (hb ℓ)
  exact ⟨fun N => ⟨∑ ℓ ∈ Finset.range N, b ℓ, hm N⟩, ht⟩

theorem smoothInclusion_denseRange : DenseRange smoothInclusion := by
  intro v
  obtain ⟨a, ha⟩ := exists_harmonic_sequence v
  exact mem_closure_of_tendsto ha (Eventually.of_forall (fun n => ⟨a n, rfl⟩))

local instance : IsUniformAddGroup (PrincipalSeries negativeParameter) :=
  isUniformAddGroup_of_addCommGroup
local instance : IsUniformAddGroup complexCore := complexCore.toAddSubgroup.isUniformAddGroup

theorem smoothInclusion_isUniformInducing : IsUniformInducing smoothInclusion := by
  apply AddMonoidHom.isUniformInducing_of_isInducing
    (f := smoothInclusion.toLinearMap.toAddMonoidHom)
  exact ⟨rfl⟩

theorem continuous_of_native_bound (l : complexCore →ₗ[ℂ] ℂ)
    (orders : Finset ℕ) (B : ℝ≥0)
    (hb : ∀ v, ‖l v‖ ≤ B * (orders.sup coreSeminorm) v) : Continuous l := by
  apply core_withSeminorms.continuous_normedSpace_rng ℂ
  exact ⟨orders, B, hb⟩

theorem exists_smooth_extension (l : complexCore →ₗ[ℂ] ℂ) (hl : Continuous l) :
    ∃ L : Theta traceFrequency →L[ℂ] ℂ,
      ∀ v, L (harmonicInclusion v) = l v := by
  let j : complexCore →L[ℂ] ℂ := ⟨l, hl⟩
  let inc : Theta traceFrequency →L[ℂ] PrincipalSeries negativeParameter :=
    ⟨(imageSubmodule traceFrequency).subtype, continuous_subtype_val⟩
  refine ⟨(j.extend smoothInclusion).comp inc, ?_⟩
  intro v
  exact j.extend_eq smoothInclusion_denseRange smoothInclusion_isUniformInducing v

theorem smooth_extension_unique (l : complexCore →ₗ[ℂ] ℂ)
    (L M : Theta traceFrequency →L[ℂ] ℂ)
    (hL : ∀ v, L (harmonicInclusion v) = l v)
    (hM : ∀ v, M (harmonicInclusion v) = l v) : L = M := by
  apply restriction_injective
  ext v
  exact (hL v).trans (hM v).symm

theorem extension_whittaker_of_limits (l : complexCore →ₗ[ℂ] ℂ)
    (L : Theta traceFrequency →L[ℂ] ℂ)
    (he : ∀ v, L (harmonicInclusion v) = l v)
    (hroot : ∀ (t : ℂ) (v : Theta traceFrequency),
      ∃ a b : ℕ → complexCore,
        Tendsto (fun n => harmonicInclusion (a n)) atTop (𝓝 v) ∧
        Tendsto (fun n => harmonicInclusion (b n)) atTop
          (𝓝 (imageAction traceFrequency
            (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.upperUnipotent t)) v)) ∧
        Tendsto (fun n => l (b n) - (traceCharacter t : ℂ) * l (a n)) atTop (𝓝 0)) :
    L ∈ whittakerSpace traceFrequency traceCharacter := by
  intro t v
  obtain ⟨a, b, ha, hb, hr⟩ := hroot t v
  have hA := (L.continuous.tendsto v).comp ha
  have hB := (L.continuous.tendsto _).comp hb
  change Tendsto (fun n => L (harmonicInclusion (a n))) atTop (𝓝 (L v)) at hA
  change Tendsto (fun n => L (harmonicInclusion (b n))) atTop (𝓝 (L _)) at hB
  simp only [he] at hA hB
  have hlim := hB.sub (hA.const_mul (traceCharacter t : ℂ))
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim hr)

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ArchimedeanSectionRegularity
section







noncomputable section
open scoped NumberField Classical Topology ContDiff
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.ResidueAutomorphy.NativeArchSmooth renaming groupScalar_word_arch_smooth → groupScalar_word_arch_smooth

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction renaming actual_eq_word → actual_eq_word
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming rightWord_continuous_of_chart_smooth → rightWord_continuous_of_chart_smooth

theorem finite_level_arch_continuous
    (V : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : KPLiteralRaw.G F ζ hζ → ℂ)
    (hf : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => f (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
      (KPGlobalResidualConstruction.archDomain F))
    (hl : ∀ g a, a ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ V → f (g * a) = f g) :
    Continuous f := by
  have h := rightWord_continuous_of_chart_smooth F ζ hζ V f hf
    (fun g a => hl g a.val a.property) []
  exact h
end DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ArchimedeanJetSeries
section







noncomputable section
open scoped NumberField Classical Topology ContDiff BigOperators
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource.ArchSeries
open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeChartProduct renaming domain_open → domain_open
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction renaming native_word_smooth → native_word_smooth
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction renaming actual_eq_word → actual_eq_word
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming word_add → word_add
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming word_smul → word_smul

def space : Submodule ℂ (KPLiteralRaw.G F ζ hζ → ℂ) where
  carrier := {f | ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
    (fun x => f (g * archChart F ζ hζ x)) (archDomain F)}
  zero_mem' := fun _ => contDiffOn_const
  add_mem' := fun hf hh g => (hf g).add (hh g)
  smul_mem' := fun c f hf g => contDiffOn_const.smul (hf g)

abbrev Observation := (archDomain F) × (ℕ → ArchCoordinates F)
abbrev Index := KPLiteralRaw.G F ζ hζ × ℕ

def jets (i : Index F ζ hζ) : space F ζ hζ →ₗ[ℂ] C(Observation F, ℂ) where
  toFun f := ⟨fun p => iteratedFDeriv ℝ i.2
    (fun x => f.val (i.1 * archChart F ζ hζ x)) p.1.val (fun j => p.2 j.val), by
      have hc := (ContinuousOn.continuousOn_iteratedFDeriv (f.property i.1)
        (domain_open F) (by simp : (i.2 : ℕ∞ω) ≤ ∞)).restrict
      exact (hc.comp continuous_fst).eval (by fun_prop)⟩
  map_add' f h := by
    ext p
    change iteratedFDeriv ℝ i.2
      ((fun x => f.val (i.1 * archChart F ζ hζ x)) +
       (fun x => h.val (i.1 * archChart F ζ hζ x))) p.1.val _ = _
    rw [iteratedFDeriv_add_apply
      (((f.property i.1).contDiffAt ((domain_open F).mem_nhds p.1.property)).of_le (by simp))
      (((h.property i.1).contDiffAt ((domain_open F).mem_nhds p.1.property)).of_le (by simp))]
    rfl
  map_smul' c f := by
    ext p
    change iteratedFDeriv ℝ i.2
      (c • (fun x => f.val (i.1 * archChart F ζ hζ x))) p.1.val _ = _
    rw [iteratedFDeriv_const_smul_apply
      (((f.property i.1).contDiffAt ((domain_open F).mem_nhds p.1.property)).of_le (by simp))]
    rfl

def word (w : List (Fin (groupDimension F))) : space F ζ hζ →ₗ[ℂ] space F ζ hζ where
  toFun f := ⟨actualRightWord F ζ hζ w f.val, native_word_smooth F ζ hζ _ f.property w⟩
  map_add' f h := by
    apply Subtype.ext
    simp_rw [actual_eq_word]
    exact word_add F ζ hζ _ _ f.property h.property _
  map_smul' c f := by
    apply Subtype.ext
    simp_rw [actual_eq_word]
    exact word_smul F ζ hζ c _ f.property _

end DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource.ArchSeries

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SectionWordPowerSeries
section







noncomputable section
open scoped NumberField Classical Topology ContDiff BigOperators
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource.ArchSeries
open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
open KPContActualCommonDiskRightHolomorphy KPContSectorSmoothFramesSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def sectionLift : smoothSections F ζ hζ U R P H →ₗ[ℂ] space F ζ hζ :=
  ((ActualSectionLift.scalarLift F ζ hζ U R P H).comp
    (smoothSections F ζ hζ U R P H).subtype).codRestrict (space F ζ hζ)
    (fun u => ActualSectionLift.lift_arch_smooth F ζ hζ U R P H u)

def sectionWord (w : List (Fin (groupDimension F))) :
    smoothSections F ζ hζ U R P H →ₗ[ℂ] space F ζ hζ :=
  (word F ζ hζ w).comp (sectionLift F ζ hζ U R P H)

theorem sectionWord_series
    (W : ℂ → smoothSections F ζ hζ U R P H)
    (b : ℕ → smoothSections F ζ hζ U R P H) (c : ℂ) (ρ : ℝ)
    (hseries : CoherentSeries F ζ hζ U R P H W b c ρ)
    (w : List (Fin (groupDimension F))) :
    KPGlobalEisensteinData.SmoothPowerSeriesOn (jets F ζ hζ) c ρ
      (fun n => sectionWord F ζ hζ U R P H w (b n))
      (fun s => sectionWord F ζ hζ U R P H w (W s)) := by
  intro i r hr hrρ ε hε
  let X : Set (ArchCoordinates F) := (fun p : Observation F => p.1.val) '' i.compact
  have hX : IsCompact X := i.isCompact.image (by fun_prop)
  have hXd : X ⊆ archDomain F := by
    rintro _ ⟨p,_,rfl⟩
    exact p.1.property
  have hcont : ContinuousOn (fun p : Observation F => ∏ j : Fin i.operator.2, ‖p.2 j.val‖) i.compact := by
    fun_prop
  obtain ⟨B,hB⟩ := i.isCompact.exists_bound_of_continuousOn hcont
  let A := max 0 B
  have hA : 0 ≤ A := le_max_left _ _
  let δ := ε / (A + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := ActualCoherentSpatialSeries.coherentSeries_moving_jets
    F ζ hζ U R P H W b c ρ hseries {i.operator.1} isCompact_singleton X hX hXd
    [(1,w)] i.operator.2 r hr hrρ δ hδ
  refine ⟨N, ?_⟩
  intro M hM s hs
  let u := (∑ j ∈ Finset.range M, (s-c)^j • b j) - W s
  have heq : (∑ j ∈ Finset.range M, (s-c)^j • sectionWord F ζ hζ U R P H w (b j)) -
      sectionWord F ζ hζ U R P H w (W s) = sectionWord F ζ hζ U R P H w u := by
    change _ = (sectionWord F ζ hζ U R P H w)
      ((∑ j ∈ Finset.range M, (s-c)^j • b j) - W s)
    have hh := (sectionWord F ζ hζ U R P H w).map_sub
      (∑ j ∈ Finset.range M, (s-c)^j • b j) (W s)
    rw [hh]
    congr 1
    exact (map_sum (sectionWord F ζ hζ U R P H w) _ _).trans
      (Finset.sum_congr rfl (fun j _ => (sectionWord F ζ hζ U R P H w).map_smul _ _)) |>.symm
  rw [heq]
  apply lt_of_le_of_lt (show KPGlobalEisensteinData.smoothSeminorm (jets F ζ hζ) i
      (sectionWord F ζ hζ U R P H w u) ≤ δ * A from ?_) ?_
  · apply (ContinuousMap.norm_le _ (mul_nonneg hδ.le hA)).mpr
    intro p
    have ht := hN M hM s hs i.operator.1 (Set.mem_singleton _) p.val.1.val
      ⟨p.val,p.property,rfl⟩
    have ht' : ‖iteratedFDeriv ℝ i.operator.2
        (fun x => (sectionWord F ζ hζ U R P H w u).val
          (i.operator.1 * archChart F ζ hζ x)) p.val.1.val‖ < δ := by
      change ‖iteratedFDeriv ℝ i.operator.2
        (fun x => actualRightWord F ζ hζ w (lift F ζ hζ U R P H u.val)
          (i.operator.1 * archChart F ζ hζ x)) p.val.1.val‖ < δ
      simpa only [u, rightCombination, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, one_mul, add_zero] using ht
    have hprod : (∏ j : Fin i.operator.2, ‖p.val.2 j.val‖) ≤ A := by
      have hb := hB p.val p.property
      exact (le_abs_self _).trans (hb.trans (le_max_right _ _))
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul ht'.le hprod (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hδ.le)
  · have he : δ * (A+1) = ε := by dsimp [δ]; field_simp
    nlinarith

end DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource.ArchSeries

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactJetNormBounds
section






noncomputable section
open scoped Classical Topology ContDiff BigOperators NumberField
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource.ArchSeries
open KPGlobalResidualConstruction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem norm_le_of_unit_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (T : E [×m]→L[ℝ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : Fin m → E, (∀ i, ‖u i‖ ≤ 1) → ‖T u‖ ≤ C) : ‖T‖ ≤ C := by
  apply T.opNorm_le_bound hC
  intro u
  let v : Fin m → E := fun i => (‖u i‖ : ℝ)⁻¹ • u i
  have hv (i : Fin m) : ‖v i‖ ≤ 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    by_cases hz : u i = 0
    · simp [hz]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hu : u = fun i => ‖u i‖ • v i := by
    funext i
    by_cases hz : u i = 0
    · simp [v,hz]
    · simp [v, smul_smul, norm_ne_zero_iff.mpr hz]
  calc
    ‖T u‖ = ‖T (fun i => ‖u i‖ • v i)‖ := congrArg (fun a => ‖T a‖) hu
    _ = (∏ i, ‖u i‖) * ‖T v‖ := by
      rw [T.map_smul_univ, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Finset.prod_nonneg (fun i _ => norm_nonneg (u i)))]
    _ ≤ (∏ i, ‖u i‖) * C := mul_le_mul_of_nonneg_left (hb v hv)
      (Finset.prod_nonneg (fun i _ => norm_nonneg (u i)))
    _ = C * ∏ i, ‖u i‖ := mul_comm _ _

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem powerSeries_compact_jets {a : ℕ → space F ζ hζ} {f : ℂ → space F ζ hζ}
    {ρ : ℝ} (hf : KPGlobalEisensteinData.SmoothPowerSeriesOn (jets F ζ hζ) 0 ρ a f)
    (g : KPLiteralRaw.G F ζ hζ) (m : ℕ) (K : Set (ArchCoordinates F))
    (hK : IsCompact K) (hKd : K ⊆ archDomain F)
    (r : ℝ) (hr : 0 ≤ r) (hrρ : r < ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M ≥ N, ∀ s : ℂ, ‖s‖ ≤ r → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (fun x => (f s).val (g * archChart F ζ hζ x) -
        ∑ n ∈ Finset.range M, s^n * (a n).val (g * archChart F ζ hζ x)) x‖ < ε := by
  let K' : Set (archDomain F) := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := by
    exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
      (by convert hK using 1; ext x; simp only [K', Set.mem_image, Set.mem_preimage];
          constructor
          · rintro ⟨y,hy,rfl⟩; exact hy
          · intro hx; exact ⟨⟨x,hKd hx⟩,hx,rfl⟩)
  let B : Set (Fin m → ArchCoordinates F) := Metric.closedBall 0 1
  have hB : IsCompact B := isCompact_closedBall _ _
  let ext : (Fin m → ArchCoordinates F) → ℕ → ArchCoordinates F :=
    fun u n => if hn : n < m then u ⟨n,hn⟩ else 0
  have hext : Continuous ext := by
    apply continuous_pi
    intro n
    dsimp [ext]
    split <;> fun_prop
  let L : Set (Observation F) := K' ×ˢ (ext '' B)
  have hL : IsCompact L := hK'.prod (hB.image hext)
  let i : KPGlobalEisensteinData.DifferentialCompact (Observation F) (Index F ζ hζ) :=
    ⟨L,hL,(g,m)⟩
  letI : CompactSpace i.compact := isCompact_iff_compactSpace.mp hL
  obtain ⟨N,hN⟩ := hf i r hr hrρ (ε/2) (by positivity)
  refine ⟨N, ?_⟩
  intro M hM s hs x hx
  let u : space F ζ hζ := (∑ n ∈ Finset.range M, s^n • a n) - f s
  have hs' : s ∈ Metric.closedBall (0 : ℂ) r := by simpa using hs
  have hn := hN M hM s hs'
  have hn' : KPGlobalEisensteinData.smoothSeminorm (jets F ζ hζ) i u < ε/2 := by
    simpa only [sub_zero] using hn
  have hb : ∀ v : Fin m → ArchCoordinates F, (∀ j, ‖v j‖ ≤ 1) →
      ‖iteratedFDeriv ℝ m (fun y => u.val (g * archChart F ζ hζ y)) x v‖ ≤ ε/2 := by
    intro v hv
    have hvB : v ∈ B := by
      simp only [B, Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hv
    let p : i.compact := ⟨(⟨x,hKd hx⟩,ext v), ⟨hx,⟨v,hvB,rfl⟩⟩⟩
    have he : (fun j : Fin m => ext v j.val) = v := by funext j; simp [ext,j.isLt]
    have hh := ContinuousMap.norm_coe_le_norm
      (KPGlobalEisensteinData.derivativeRestriction (jets F ζ hζ) i u) p
    change ‖iteratedFDeriv ℝ m (fun y => u.val (g * archChart F ζ hζ y)) x
      (fun j => ext v j.val)‖ ≤ _ at hh
    rw [he] at hh
    exact hh.trans hn'.le
  have ht := norm_le_of_unit_ball _ (by positivity : 0 ≤ ε/2) hb
  have he : (fun y => (f s).val (g * archChart F ζ hζ y) -
      ∑ n ∈ Finset.range M, s^n * (a n).val (g * archChart F ζ hζ y)) =
      -(fun y => u.val (g * archChart F ζ hζ y)) := by
    funext y
    simp [u, Finset.sum_apply]
  rw [he, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
  exact ht.trans_lt (by linarith)

end DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource.ArchSeries

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.CanonicalExteriorVectorEulerFactors
section











noncomputable section
open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ExteriorVectorHaar
open KPLocalExceptionalConstruction KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPLocalGoodSphericalImage KPRankOneTameSphericalFactor KPRankOneShellContinuation
open KPLocalTameIntertwiningBlock KPActualReflectionData
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)
variable (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open _root_.DedekindZetaZeroFree.KPExceptionalRaw renaming root → root
open _root_.DedekindZetaZeroFree.KPLocalTameIntertwiningBlock renaming minus_fiber_fixed → minus_fiber_fixed
open _root_.DedekindZetaZeroFree.KPLocalTameIntertwiningBlock renaming compact_extension_value → compact_extension_value
open _root_.DedekindZetaZeroFree.KPAdditiveHaar renaming localNormalizedHaar_eq_addHaar_of_not_mem → localNormalizedHaar_eq_addHaar_of_not_mem
local notation "S" => C.canonical q
local notation "A₀" => NativeSource.arithmeticData F ζ hζ

def canonicalProfile : compactPicture (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus :=
  (compactTrivialization (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus 0).symm
    (CanonicalPlusReferences.normalized_canonical_section A₀ P C q hq).choose

private theorem canonical_reference_spec :
    let f := (CanonicalPlusReferences.normalized_canonical_section A₀ P C q hq).choose
    f ∈ fixedSubmodule (IPlus (C.canonical q).borel (C.polarization q)) (C.canonical q).iwasawa.compact.toOpenSubgroup ∧
      (f.val 1).val 1 = 1 := by
  dsimp only
  exact ⟨(CanonicalPlusReferences.normalized_canonical_section A₀ P C q hq).choose_spec.1,
    (congrArg (fun v : KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C q => v.val 1)
      (CanonicalPlusReferences.normalized_canonical_section A₀ P C q hq).choose_spec.2).trans
        (KPGlobalTorusFiniteStages.referenceGoodSpherical F ζ hζ P C q hq).2.1⟩

theorem canonicalProfile_spherical :
    IsSphericalVector (LocalField F q) (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus
      (canonicalProfile F ζ hζ P C q hq) := by
  apply (is_spherical_vector_iff (LocalField F q) _ _ _ _ _).mpr
  refine ⟨?_, ?_⟩
  · apply (compact_level_identification (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus
      (C.canonical q).iwasawa.compact le_rfl 0 _).mpr
    simpa only [canonicalProfile, LinearEquiv.apply_symm_apply] using
      (canonical_reference_spec F ζ hζ P C q hq).1
  · change (((CanonicalPlusReferences.normalized_canonical_section A₀ P C q hq).choose.val
        (1 : ActualCover F ζ hζ q))).val 1 = 1
    exact (canonical_reference_spec F ζ hζ P C q hq).2

theorem canonical_exterior_vector_integral
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (s : ℂ) (hs : convergenceHalfPlane .plus s) :
    ∀ t : actualTorus F ζ hζ q,
      (∫ x : LocalField F q,
        ((compactTrivialization (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus s
          (canonicalProfile F ζ hζ P C q hq)).val
            ((C.canonical q).borel.liftedW⁻¹ * (C.canonical q).borel.upperRoot (Multiplicative.ofAdd x) * 1)).val t ∂μ) =
      forwardFactor (LocalField F q) μ s *
        (KPGlobalTorusFiniteStages.localReference F ζ hζ P C q).val t := by
  obtain ⟨ht, hcompact⟩ := C.actual_compact q hq
  obtain ⟨hw, hn⟩ := kernel_generators_mem_of_actual_compact F ζ hζ q S ht hcompact
  have hcoord := negative_shell_iwasawa_coordinate F ζ hζ q S hw hn
  let φp := canonicalProfile F ζ hζ P C q hq
  have hp := canonicalProfile_spherical F ζ hζ P C q hq
  have hz := tame_spherical_zero_shells_of_actual_compact F ζ hζ q S (C.polarization q)
    μ hμ ht hcompact φp hp
  have hc := spherical_scalar_of_cubic_shell_integrals F ζ hζ q (C.canonical q)
    (C.polarization q) μ hμ φp hp
    (fun z _ => spherical_integer_ball_integral (LocalField F q)
      (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa μ φp hp hw hn z)
    (fun z _ n => spherical_shell_integral_deformation (LocalField F q)
      (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa μ φp hcoord hz z n)
  have hW := compact_torus_weyl_stable (LocalField F q) (C.canonical q).borel (C.canonical q).iwasawa hw
  obtain ⟨φm, hm⟩ := exists_minus_spherical_vector (LocalField F q) (C.canonical q).borel
    (C.polarization q) (C.canonical q).iwasawa (C.unramified q hq) hW
  have hch := FourierContinuation.CurrentSphericalReduction.actual_spherical_chamber F ζ hζ q (C.canonical q)
    (C.polarization q) μ hμ (C.unramified q hq) hW φp φm hp hm hc
  intro t
  have hv := hch s hs 1 t
  have hmval : φm.val 1 = KPGlobalTorusFiniteStages.localReference F ζ hζ P C q := by
    exact (KPGlobalTorusFiniteStages.referenceGoodSpherical F ζ hζ P C q hq).2.2 _
      (minus_fiber_fixed (LocalField F q) (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa hW φm
        ((is_spherical_vector_iff (LocalField F q) _ _ _ _ _).mp hm).1)
      ((is_spherical_vector_iff (LocalField F q) _ _ _ _ _).mp hm).2
  have he := compact_extension_value (LocalField F q) (C.canonical q).borel (C.polarization q)
    (C.canonical q).iwasawa .minus (-s) φm 1
  simp only [Subgroup.coe_one] at he
  rw [he, hmval] at hv
  exact hv

private theorem completion_residue_card : residueCardinality (LocalField F q) = q.asIdeal.absNorm := by
  let e : q.adicCompletionIntegers F ≃+* (valuation (LocalField F q)).integer := by
    letI : (Valued.v : Valuation (LocalField F q) (WithZero (Multiplicative ℤ))).Compatible :=
      Valuation.Compatible.ofValuation _
    have he := (Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv (Valued.v : Valuation (LocalField F q)
        (WithZero (Multiplicative ℤ))) (valuation (LocalField F q)))
    exact RingEquiv.restrict (RingEquiv.refl _) _ _ (fun x => by
      change x ∈ (Valued.v : Valuation (LocalField F q) (WithZero (Multiplicative ℤ))).valuationSubring ↔
        x ∈ (valuation (LocalField F q)).valuationSubring
      rw [he])
  let er := (GlobalClassFieldTheory.ClassFieldAxiom.ringOfIntegersQuotientEquivAdicResidueField q).trans
    (IsLocalRing.ResidueField.mapEquiv e)
  unfold residueCardinality
  rw [← Nat.card_congr er.toEquiv, Ideal.absNorm_apply]
  rfl

theorem forwardFactor_eq_goodFactor
    (μ : Measure (LocalField F q))
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1) (s : ℂ) :
    forwardFactor (LocalField F q) μ s = KPGlobalFiniteSIntertwiner.goodFactor F q s := by
  have hQ : 0 < (residueCardinality (LocalField F q) : ℝ) := by exact_mod_cast Nat.card_pos
  have he : (residueCardinality (LocalField F q) : ℂ)⁻¹ =
      Complex.exp (-(Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ)) := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hQ]
    simp only [Complex.ofReal_natCast]
  unfold forwardFactor forwardFactorInRoot KPRankOneRootParameter.r haarMass
  rw [hμ, ENNReal.toReal_one]
  simp only [Complex.ofReal_one, one_mul]
  rw [he]
  simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
  unfold KPGlobalFiniteSIntertwiner.goodFactor KPGlobalGoodEulerFactor.sphericalCoefficient
    KPGlobalFiniteSIntertwiner.residueSize
  rw [completion_residue_card F q]
  simp only [Complex.ofReal_one, one_mul]
  congr 2 <;> congr 1 <;> ring

include hq in

theorem canonical_compact_le_full :
    ((C.canonical q).iwasawa.compact.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤
      (ActualFullCompactTransport.fullCompactIwasawa F ζ hζ q (C.canonical q)).compact.toOpenSubgroup := by
  obtain ⟨ht, hc⟩ := C.actual_compact q hq
  rw [hc, ActualFullCompactTransport.fullCompactIwasawa_compact]
  rintro g ⟨k, rfl⟩
  change KPPGLLocalCover.projection F ζ hζ (Sum.inr q) _ ∈ KPRankOneCartanGeometry.K0 F q
  rw [actualGoodCompactSplit, MonoidHom.comp_apply, KPPGLLocalCover.projection_coverQuotient,
    KPGoodCompactSplitting.projection_kStar]
  exact ⟨k, rfl⟩

include hq in

theorem good_forwardAbs_eq (g : ActualCover F ζ hζ q) :
    LocalCompactChange.forwardAbs F ζ hζ q (C.canonical q)
      (ActualFullCompactTransport.fullCompactIwasawa F ζ hζ q (C.canonical q)) g =
    LocalCompactChange.forwardAbs F ζ hζ q (C.canonical q) (C.canonical q).iwasawa g := by
  let k := (C.canonical q).iwasawa.compactPart g
  let k' : (ActualFullCompactTransport.fullCompactIwasawa F ζ hζ q
      (C.canonical q)).compact.toOpenSubgroup :=
    ⟨k.val, canonical_compact_le_full F ζ hζ P C q hq k.property⟩
  have h := LocalCompactChange.forwardAbs_factorization F ζ hζ q (C.canonical q)
    (ActualFullCompactTransport.fullCompactIwasawa F ζ hζ q (C.canonical q))
    ((C.canonical q).iwasawa.borelPart g) k'
  rw [← (C.canonical q).iwasawa.decomposition g] at h
  exact h

theorem good_parameterSource_extension (s : ℂ) (g : ActualCover F ζ hζ q) :
    (compactTrivialization (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus s
      (FiniteSourceTransport.parameterSource (C.canonical q).borel (C.canonical q).iwasawa
        (ActualFullCompactTransport.fullCompactIwasawa F ζ hζ q (C.canonical q))
        (C.polarization q) .plus (canonicalProfile F ζ hζ P C q hq) s)).val g =
    (compactTrivialization (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus s
      (canonicalProfile F ζ hζ P C q hq)).val g := by
  rw [FiniteSourceTransport.parameterSource_extension]
  conv_rhs => rw [FiniteDisplacement.compact_extension_displacement]
  congr 1
  change Complex.exp (s * (Real.log (LocalCompactChange.forwardAbs F ζ hζ q
    (C.canonical q) (ActualFullCompactTransport.fullCompactIwasawa F ζ hζ q (C.canonical q)) g) : ℂ)) = _
  rw [good_forwardAbs_eq F ζ hζ P C q hq]
  rfl

theorem actual_exterior_euler_slot
    (hD : q ∉ localDifferentSupport F) (s : ℂ) (hs : convergenceHalfPlane .plus s) :
    ∀ t : actualTorus F ζ hζ q,
      Integrable (fun x : LocalField F q =>
        ((compactTrivialization (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus s
          (FiniteSourceTransport.parameterSource (C.canonical q).borel (C.canonical q).iwasawa
            (ActualFullCompactTransport.fullCompactIwasawa F ζ hζ q (C.canonical q))
            (C.polarization q) .plus (canonicalProfile F ζ hζ P C q hq) s)).val
              ((C.canonical q).borel.liftedW⁻¹ * (C.canonical q).borel.upperRoot (Multiplicative.ofAdd x) * 1)).val t)
        (localNormalizedHaar F q) ∧
      (∫ x : LocalField F q,
        ((compactTrivialization (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus s
          (FiniteSourceTransport.parameterSource (C.canonical q).borel (C.canonical q).iwasawa
            (ActualFullCompactTransport.fullCompactIwasawa F ζ hζ q (C.canonical q))
            (C.polarization q) .plus (canonicalProfile F ζ hζ P C q hq) s)).val
              ((C.canonical q).borel.liftedW⁻¹ * (C.canonical q).borel.upperRoot (Multiplicative.ofAdd x) * 1)).val t
        ∂(localNormalizedHaar F q)) =
          KPGlobalFiniteSIntertwiner.goodFactor F q s *
            (KPGlobalTorusFiniteStages.localReference F ζ hζ P C q).val t := by
  intro t
  simp_rw [good_parameterSource_extension F ζ hζ P C q hq]
  rw [localNormalizedHaar_eq_addHaar_of_not_mem F q hD]
  let μ := Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q)
  have hμ := ActualCofactor.unit_mass F q
  refine ⟨?_, ?_⟩
  · exact KPRankOneShellRepair.actualCanonicalContinued_integrable F q ζ hζ
      (C.canonical q) (C.polarization q) μ hμ .plus s hs
      (compactTrivialization (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus s
        (canonicalProfile F ζ hζ P C q hq)) 1 t
  · rw [canonical_exterior_vector_integral F ζ hζ P C q hq μ hμ s hs t,
      forwardFactor_eq_goodFactor F q μ hμ s]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ExteriorVectorHaar

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ExteriorReferenceIdentities
section






noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.FourierContinuation.CurrentExteriorReference
open KPLocalPrincipalSeries KPGlobalTorusFiniteStages
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
 theorem profile_eq_exterior (q : KPFinitePlace F) (hq : q ∉ C.exceptional) :
    profile A P C q hq =
      ExteriorVectorHaar.canonicalProfile F A.zeta12 A.primitive_zeta12 P C q hq := by
  rfl
 theorem plusReference_eq_exterior (q : KPFinitePlace F) (hq : q ∉ C.exceptional) :
    LiteralSource.plusReference A P C (Sum.inr q) =
      compactTrivialization (C.canonical q).borel (C.polarization q)
        (C.canonical q).iwasawa .plus 0
        (ExteriorVectorHaar.canonicalProfile F A.zeta12 A.primitive_zeta12 P C q hq) := by
  rw [← profile_eq_exterior A P C q hq, profile_zero]
end DedekindZetaZeroFree.FourierContinuation.CurrentExteriorReference

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ExteriorTensorEulerEnlargement
section






noncomputable section
open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ExteriorTensorHaar
open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPLocalStoneVonNeumann
open KPRankOneShellContinuation KPRankOneShellRepair ActualCofactor
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)
variable (E T : Finset (HeightOneSpectrum (𝓞 F))) (hE : C.exceptional ⊆ E) (hET : E ⊆ T)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open _root_.DedekindZetaZeroFree.KPLocalTameIntertwiningBlock renaming compact_extension_value → compact_extension_value
open _root_.DedekindZetaZeroFree.KPAdditiveHaar renaming localNormalizedHaar_eq_addHaar_of_not_mem → localNormalizedHaar_eq_addHaar_of_not_mem
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor renaming compact_forward_eq_integral → compact_forward_eq_integral

def enlargedProfiles
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus) (s : ℂ) (q : T) :=
  if hq : q.val ∈ E then ActualFullCompactTransport.fullCompactProfiles F ζ hζ P C E φ s ⟨q.val,hq⟩
  else FiniteSourceTransport.parameterSource (C.canonical q.val).borel (C.canonical q.val).iwasawa
    (ActualFullCompactTransport.fullCompactIwasawa F ζ hζ q.val (C.canonical q.val))
    (C.polarization q.val) .plus
    (ExteriorVectorHaar.canonicalProfile F ζ hζ P C q.val (fun h => hq (hE h))) s

private theorem rationalStageEval_insert
    (t : KPGlobalTorusFunctionData.E F ζ hζ)
    (v : ∀ q : E, KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C q.val) :
    rationalStageEval F ζ hζ P C T (hE.trans hET) t
      (fun q => if hq : q.val ∈ E then v ⟨q.val,hq⟩
        else KPGlobalTorusFiniteStages.localReference F ζ hζ P C q.val) =
      rationalStageEval F ζ hζ P C E hE t v := by
  have hc := congrArg (fun L => L (PiTensorProduct.tprod ℂ v))
    (KPGlobalTorusFiniteStages.tensor_insertion_compatible F ζ hζ P C E T hE hET)
  simp only [LinearMap.comp_apply, RestrictedTensorSimple.insert_pure] at hc
  unfold rationalStageEval
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
  rw [hc]

theorem actual_finite_euler_enlargement
    (hD : localDifferentSupport F ⊆ (E : Set (HeightOneSpectrum (𝓞 F))))
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (s : ℂ) (hs : convergenceHalfPlane .plus s) :
    (∫ x : ∀ q : T, LocalField F q.val,
      rationalChamberIntegrand F ζ hζ P C T (hE.trans hET)
        (enlargedProfiles F ζ hζ P C E T hE φ s) t s x
      ∂(Measure.pi (fun q : T => localNormalizedHaar F q.val))) =
    KPGlobalFiniteSIntertwiner.enlargementFactor F E T s *
      (∫ x : ∀ q : E, LocalField F q.val,
        rationalChamberIntegrand F ζ hζ P C E hE
          (ActualFullCompactTransport.fullCompactProfiles F ζ hζ P C E φ s) t s x
        ∂(Measure.pi (fun q : E => localNormalizedHaar F q.val))) := by
  have hT := rational_finite_chamber_integral F ζ hζ P C T (hE.trans hET)
    (enlargedProfiles F ζ hζ P C E T hE φ s) t s hs
  have hhead := rational_finite_chamber_integral F ζ hζ P C E hE
    (ActualFullCompactTransport.fullCompactProfiles F ζ hζ P C E φ s) t s hs
  unfold rationalChamberIntegrand
  rw [hT.2, hhead.2]
  let v (q : E) := (localHalfDifferentFactor F q.val : ℂ) •
    (actualCanonicalContinued F q.val ζ hζ (C.canonical q.val) (C.polarization q.val)
      (Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val))
      (unit_mass F q.val) .plus s
      (ActualFullCompactTransport.fullCompactProfiles F ζ hζ P C E φ s q)).val 1
  let c (q : T) : ℂ := if q.val ∈ E then 1 else KPGlobalFiniteSIntertwiner.goodFactor F q.val s
  let w (q : T) := if hq : q.val ∈ E then v ⟨q.val,hq⟩
    else KPGlobalTorusFiniteStages.localReference F ζ hζ P C q.val
  have hv (q : T) : (localHalfDifferentFactor F q.val : ℂ) •
      (actualCanonicalContinued F q.val ζ hζ (C.canonical q.val) (C.polarization q.val)
        (Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val))
        (unit_mass F q.val) .plus s (enlargedProfiles F ζ hζ P C E T hE φ s q)).val 1 =
      c q • w q := by
    by_cases hq : q.val ∈ E
    · simp [enlargedProfiles, c, w, v, hq]
    · apply Subtype.ext
      funext u
      have hdu : q.val ∉ localDifferentSupport F := fun h => hq (hD h)
      have he := (ExteriorVectorHaar.actual_exterior_euler_slot F ζ hζ P C q.val
        (fun h => hq (hE h)) hdu s hs u).2
      change (localHalfDifferentFactor F q.val : ℂ) *
        ((actualCanonicalContinued F q.val ζ hζ (C.canonical q.val) (C.polarization q.val)
          (Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val))
          (unit_mass F q.val) .plus s (enlargedProfiles F ζ hζ P C E T hE φ s q)).val 1).val u = _
      have hmass : localHalfDifferentFactor F q.val = 1 := by
        have hd0 := localDifferentExponent_eq_zero_of_not_mem F
          (finite_localDifferentSupport F).toFinset (by simp) q.val (by simpa using hdu)
        simp [localHalfDifferentFactor, hd0]
      rw [compact_forward_eq_integral F ζ hζ q.val (C.canonical q.val) (C.polarization q.val)
        (Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val))
        (unit_mass F q.val) (enlargedProfiles F ζ hζ P C E T hE φ s q) 1 u s hs]
      have he' := he
      rw [localNormalizedHaar_eq_addHaar_of_not_mem F q.val hdu] at he'
      simpa only [enlargedProfiles, dite_eq_right hq, c, ite_eq_right hq, w, hmass, Subgroup.coe_one,
        Complex.ofReal_one, one_mul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using he'
  rw [show (fun q : T => (localHalfDifferentFactor F q.val : ℂ) •
    (actualCanonicalContinued F q.val ζ hζ (C.canonical q.val) (C.polarization q.val)
      (Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val))
      (unit_mass F q.val) .plus s (enlargedProfiles F ζ hζ P C E T hE φ s q)).val 1) =
      (fun q => c q • w q) from funext hv,
    MultilinearMap.map_smul_univ, rationalStageEval_insert F ζ hζ P C E T hE hET]
  simp only [RingHom.id_apply]
  congr 1
  unfold c KPGlobalFiniteSIntertwiner.enlargementFactor
  rw [Finset.prod_coe_sort_eq_attach]
  rw [Finset.prod_attach T (fun q : HeightOneSpectrum (𝓞 F) => if q ∈ E then (1 : ℂ) else KPGlobalFiniteSIntertwiner.goodFactor F q s)]
  calc
    (∏ q ∈ T, if q ∈ E then (1 : ℂ) else KPGlobalFiniteSIntertwiner.goodFactor F q s) =
        ∏ q ∈ T.filter (fun q => q ∉ E), KPGlobalFiniteSIntertwiner.goodFactor F q s := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro q _
      by_cases hq : q ∈ E <;> simp [hq]
    _ = _ := by congr 1; ext q; simp

theorem unsigned_integer_chamber_mem
    (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional)
    (x : KPTameCompact.O F q) :
    KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q) *
        KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) (x : KPTameCompact.K F q)) ∈
      (C.canonical q).iwasawa.compact.toOpenSubgroup := by
  obtain ⟨ht, hc⟩ := C.actual_compact q hq
  change _ ∈ ((C.canonical q).iwasawa.compact.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q))
  rw [hc]
  refine ⟨KPStandardLocalRootLifts.integralW F q * KPStandardLocalRootLifts.integralN F q x, ?_⟩
  rw [map_mul, map_mul, KPStandardLocalRootLifts.W_eq_compact F ζ hζ q ht,
    KPStandardLocalRootLifts.N_eq_compact F ζ hζ q ht x]
  rfl

theorem actual_unsigned_integer_tail
    (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional)
    (s : ℂ) (x : KPTameCompact.O F q) :
    (compactTrivialization (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus s
      (FiniteSourceTransport.parameterSource (C.canonical q).borel (C.canonical q).iwasawa
        (ActualFullCompactTransport.fullCompactIwasawa F ζ hζ q (C.canonical q))
        (C.polarization q) .plus (ExteriorVectorHaar.canonicalProfile F ζ hζ P C q hq) s)).val
          (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
            (KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q) *
              KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) (x : KPTameCompact.K F q))) =
      KPGlobalTorusFiniteStages.localReference F ζ hζ P C q := by
  rw [ExteriorVectorHaar.good_parameterSource_extension F ζ hζ P C q hq]
  let k : (C.canonical q).iwasawa.compact.toOpenSubgroup :=
    ⟨_, unsigned_integer_chamber_mem F ζ hζ P C q hq x⟩
  rw [compact_extension_value (LocalField F q) (C.canonical q).borel (C.polarization q)
    (C.canonical q).iwasawa .plus s (ExteriorVectorHaar.canonicalProfile F ζ hζ P C q hq) k]
  rw [KPLocalTameIntertwiningBlock.compact_level_constant (LocalField F q)
    (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus
    (ExteriorVectorHaar.canonicalProfile F ζ hζ P C q hq)
    ((KPLocalTameIntertwiningBlock.is_spherical_vector_iff (LocalField F q) _ _ _ _ _).mp
      (ExteriorVectorHaar.canonicalProfile_spherical F ζ hζ P C q hq)).1 k]
  exact (KPActualReflectionData.CanonicalPlusReferences.normalized_canonical_section
    (NativeSource.arithmeticData F ζ hζ) P C q hq).choose_spec.2

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ExteriorTensorHaar

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Cofactors.HeightAndTailBounds
section









noncomputable section
open scoped Classical NumberField TensorProduct BigOperators
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber
open KPLocalPrincipalSeries KPGlobalTorusFiniteStages KPLocalExceptionalConstruction
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem integer_reference_value (q : KPFinitePlace F) (hq : q ∉ C.exceptional)
    (x : KPTameCompact.O F q) :
    localValue R.A P C (.inr q)
      (KPStandardLocalRootLifts.W F ζ hζ (.inr q) *
        KPStandardLocalRootLifts.N F ζ hζ (.inr q) (x : KPTameCompact.K F q))
      (plusReference R.A P C (.inr q)) = reference R.A P C (.inr q) := by
  rw [CurrentExteriorReference.plusReference_eq_exterior R.A P C q hq]
  have h := ExteriorTensorHaar.actual_unsigned_integer_tail F ζ hζ P C q hq 0 x
  simpa only [FiniteSourceTransport.parameterSource_zero, localValue, reference,
    KPGlobalResidualConstruction.ScalarAbsorption.fullReference] using h

theorem box_integer (Q : Finset (KPFinitePlace F))
    (x : KPGlobalTorusFunctionData.Adeles F) (hx : x ∈ TraceBox.adelicBox F Q)
    (q : KPFinitePlace F) (hq : q ∉ Q) : x.2 q ∈ KPTameCompact.O F q := by
  change x.2 ∈ Set.range (KPAdditiveHaar.chartMap F Q) at hx
  rw [KPAdditiveHaar.chartMap_range] at hx
  have hi := hx q hq
  let : (Valued.v : Valuation (LocalField F q) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  exact (ValuativeRel.isEquiv (ValuativeRel.valuation (LocalField F q)) Valued.v).le_one_iff_le_one.mpr hi

theorem chamber_raw_tail (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q)
    (x : KPGlobalTorusFunctionData.Adeles F) (hx : x ∈ TraceBox.adelicBox F Q) :
    ∀ j, j ∉ (cofactorSourceLevel R P C Q hQ).val →
      localValue R.A P C j (chamberRaw F ζ hζ x j) (plusReference R.A P C j) =
        reference R.A P C j := by
  intro j hj
  cases j with
  | inl w => exact False.elim (hj (by simp [cofactorSourceLevel]))
  | inr q =>
    have hq : q ∉ Q := by simpa [cofactorSourceLevel] using hj
    have hi := box_integer Q x hx q hq
    have hh := integer_reference_value R P C q (fun h => hq (hQ h)) ⟨x.2 q, hi⟩
    simp only [chamberRaw, RestrictedProduct.mul_apply,
      KPRationalAdelicSplitting.WTuple_eval, KPGlobalTorusFunctionData.rootTuple,
      RestrictedProduct.mk_apply, KPAdelicCoverRestrictedProduct.adeleEval] at *
    exact hh

theorem chamber_log_tail (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q)
    (x : KPGlobalTorusFunctionData.Adeles F) (hx : x ∈ TraceBox.adelicBox F Q) :
    ∀ j, j ∉ (cofactorSourceLevel R P C Q hQ).val →
      FaithfulSource.RepairedInducing.localLog R P C (chamberRaw F ζ hζ x) j = 0 := by
  intro j hj
  cases j with
  | inl w => exact False.elim (hj (by simp [cofactorSourceLevel]))
  | inr q =>
    have hq : q ∉ Q := by simpa [cofactorSourceLevel] using hj
    have hexc : q ∉ C.exceptional := fun h => hq (hQ h)
    let xi : KPTameCompact.O F q := ⟨x.2 q, box_integer Q x hx q hq⟩
    have hc := ExteriorTensorHaar.unsigned_integer_chamber_mem F ζ hζ P C q hexc xi
    have hm := ExteriorVectorHaar.canonical_compact_le_full F ζ hζ P C q hexc hc
    have hm' : KPPGLLocalCover.coverQuotient F ζ hζ (.inr q)
        (KPStandardLocalRootLifts.W F ζ hζ (.inr q) *
          KPStandardLocalRootLifts.N F ζ hζ (.inr q) (xi : KPTameCompact.K F q)) ∈
        (FaithfulSource.RepairedInducing.fullCompact R P C q).compact.toOpenSubgroup := by
      change _ ∈ ((FaithfulSource.RepairedInducing.fullCompact R P C q).compact.toOpenSubgroup :
        Subgroup (ActualCover F ζ hζ q))
      rw [FaithfulSource.RepairedInducing.fullCompact_eq]
      simpa only [ActualFullCompactTransport.fullCompactIwasawa_compact] using hm
    have hn := LocalCompactChange.forwardAbs_compact F ζ hζ q (C.canonical q)
      (FaithfulSource.RepairedInducing.fullCompact R P C q) ⟨_, hm'⟩
    change Real.log _ = 0
    simp only [chamberRaw, RestrictedProduct.mul_apply,
      KPRationalAdelicSplitting.WTuple_eval, KPGlobalTorusFunctionData.rootTuple,
      RestrictedProduct.mk_apply, KPAdelicCoverRestrictedProduct.adeleEval]
    exact (congrArg Real.log hn).trans Real.log_one

theorem chamber_height_stage (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q)
    (x : KPGlobalTorusFunctionData.Adeles F) (hx : x ∈ TraceBox.adelicBox F Q) :
    ThetaExpansion.iwasawaLogHeight R
      (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (chamberRaw F ζ hζ x))) =
      ∑ j : (cofactorSourceLevel R P C Q hQ).val,
        FaithfulSource.RepairedInducing.localLog R P C (chamberRaw F ζ hζ x) j :=
  current_height_stage R P C _ _ (chamber_log_tail R P C Q hQ x hx)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cofactors.BoxFiberDisplacement
section






noncomputable section
open _root_.DedekindZetaZeroFree.RestrictedTensorSimple renaming inclusion_insert → inclusion_insert
open scoped Classical NumberField TensorProduct BigOperators
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber
open KPLocalPrincipalSeries KPGlobalTorusFiniteStages KPLocalExceptionalConstruction
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem source_extend (E : Finset (KPFinitePlace F)) (hE : C.exceptional ⊆ E)
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus)
    (t : RestrictedTensorSimple.Level (bad R.A P C))
    (hst : cofactorSourceLevel R P C E hE ≤ t) :
    cofactorSourceCore R P C E hE φ =
      RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C)
        (bad R.A P C) t (PiTensorProduct.tprod ℂ (cofactorExtendedTuple R P C E hE φ t)) := by
  let s := cofactorSourceLevel R P C E hE
  let y := cofactorExtendedTuple R P C E hE φ t
  have ht := RestrictedTensorSimple.insert_pure (Plus R.A P C) (plusReference R.A P C)
    s.val t.val hst (cofactorSourceTuple R P C E hE φ)
  have hh := congrArg (RestrictedTensorSimple.stageInclusion (Plus R.A P C)
    (plusReference R.A P C) (bad R.A P C) t) ht
  change RestrictedTensorSimple.stageInclusion _ _ _ s _ = _
  calc
    _ = RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C)
        (bad R.A P C) t (RestrictedTensorSimple.insert (Plus R.A P C)
          (plusReference R.A P C) s.val t.val hst
          (PiTensorProduct.tprod ℂ (cofactorSourceTuple R P C E hE φ))) := by
      exact (LinearMap.congr_fun (inclusion_insert (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s t hst) _).symm
    _ = _ := by
      refine hh.trans ?_
      congr 1
      apply congrArg (PiTensorProduct.tprod ℂ)
      funext j
      by_cases hj : j.val ∈ s.val
      · simp only [y, cofactorExtendedTuple, show (cofactorSourceLevel R P C E hE).val = s.val from rfl, dite_eq_left hj]
      · simp only [y, cofactorExtendedTuple, show (cofactorSourceLevel R P C E hE).val = s.val from rfl, dite_eq_right hj]

theorem box_fiber_stage (E Q : Finset (KPFinitePlace F)) (hE : C.exceptional ⊆ E)
    (hEQ : E ⊆ Q)
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus)
    (x : KPGlobalTorusFunctionData.Adeles F) (hx : x ∈ TraceBox.adelicBox F Q)
    (z : ℂ) (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    let v := cofactorSourceLevel R P C Q (hE.trans hEQ)
    let y := cofactorExtendedTuple R P C E hE φ v
    (coreFlatFiber R P C (cofactorSourceCore R P C E hE φ) z
      (chamberRaw F ζ hζ x)).val.val t =
      Complex.exp (z * (ThetaExpansion.iwasawaLogHeight R
        (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (chamberRaw F ζ hζ x))) : ℂ)) *
      (comparison R.A P C (RestrictedTensorSimple.stageInclusion
        (Fiber R.A P C) (reference R.A P C) (bad R.A P C) v
        (PiTensorProduct.tprod ℂ (fun j => localValue R.A P C j.val
          (chamberRaw F ζ hζ x j.val) (y j))))).val.val t := by
  let v := cofactorSourceLevel R P C Q (hE.trans hEQ)
  have huv : cofactorSourceLevel R P C E hE ≤ v := by
    intro j hj
    cases j with
    | inl w => simp [v, cofactorSourceLevel]
    | inr q => exact Finset.inr_mem_disjSum.mpr (hEQ (Finset.inr_mem_disjSum.mp hj))
  dsimp only
  rw [source_extend R P C E hE φ v huv]
  exact coreFlatFiber_stage R P C v _ _ (chamber_raw_tail R P C Q (hE.trans hEQ) x hx) z t

theorem box_fiber_parameter (E Q : Finset (KPFinitePlace F)) (hE : C.exceptional ⊆ E)
    (hEQ : E ⊆ Q)
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus)
    (x : KPGlobalTorusFunctionData.Adeles F) (hx : x ∈ TraceBox.adelicBox F Q)
    (z : ℂ) (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    let v := cofactorSourceLevel R P C Q (hE.trans hEQ)
    let y := cofactorExtendedTuple R P C E hE φ v
    (coreFlatFiber R P C (cofactorSourceCore R P C E hE φ) z
      (chamberRaw F ζ hζ x)).val.val t =
      (comparison R.A P C (RestrictedTensorSimple.stageInclusion
        (Fiber R.A P C) (reference R.A P C) (bad R.A P C) v
        (PiTensorProduct.tprod ℂ (fun j =>
          Complex.exp (z * (FaithfulSource.RepairedInducing.localLog R P C
            (chamberRaw F ζ hζ x) j.val : ℂ)) •
          localValue R.A P C j.val (chamberRaw F ζ hζ x j.val) (y j))))).val.val t := by
  let v := cofactorSourceLevel R P C Q (hE.trans hEQ)
  let y := cofactorExtendedTuple R P C E hE φ v
  dsimp only
  rw [box_fiber_stage R P C E Q hE hEQ φ x hx z t,
    chamber_height_stage R P C Q (hE.trans hEQ) x hx]
  rw [(PiTensorProduct.tprod ℂ).map_smul_univ]
  simp only [RingHom.id_apply, map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hp : (∏ j : v.val, Complex.exp (z *
      (FaithfulSource.RepairedInducing.localLog R P C (chamberRaw F ζ hζ x) j.val : ℂ))) =
      Complex.exp (z * ((∑ j : v.val,
        FaithfulSource.RepairedInducing.localLog R P C (chamberRaw F ζ hζ x) j.val : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]
    apply congrArg Complex.exp
    rw [Complex.ofReal_sum, Finset.mul_sum]
  rw [hp]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cofactors.LocalParameterDisplacement
section







noncomputable section
open _root_.DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant renaming forwardSection_real_formula → forwardSection_real_formula
open scoped Classical NumberField TensorProduct BigOperators
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber
open KPLocalPrincipalSeries KPGlobalTorusFiniteStages KPLocalExceptionalConstruction
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem finite_parameter_value (E Q : Finset (KPFinitePlace F)) (hE : C.exceptional ⊆ E)
    (hEQ : E ⊆ Q)
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus)
    (g : Raw R.A) (z : ℂ) (q : Q) :
    let v := cofactorSourceLevel R P C Q (hE.trans hEQ)
    let y := cofactorExtendedTuple R P C E hE φ v
    Complex.exp (z * (FaithfulSource.RepairedInducing.localLog R P C g (.inr q.val) : ℂ)) •
      localValue R.A P C (.inr q.val) (g (.inr q.val))
        (y ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩) =
      (compactTrivialization (C.canonical q.val).borel (C.polarization q.val)
        (C.canonical q.val).iwasawa .plus z
        (ExteriorTensorHaar.enlargedProfiles F ζ hζ P C E Q hE φ z q)).val
        (KPPGLLocalCover.coverQuotient F ζ hζ (.inr q.val) (g (.inr q.val))) := by
  dsimp only
  simp only [FaithfulSource.RepairedInducing.localLog, CurrentFullCompactBinding.forwardAbs_eq]
  by_cases hq : q.val ∈ E
  · simp only [ExteriorTensorHaar.enlargedProfiles, dite_eq_left hq,
      ActualFullCompactTransport.fullCompactProfiles, FiniteSourceTransport.parameterSource_extension]
    simp [cofactorExtendedTuple, cofactorSourceLevel, cofactorSourceTuple, hq,
      localValue, FiniteSourceTransport.localLogNorm, LocalCompactChange.forwardAbs]
  · simp only [ExteriorTensorHaar.enlargedProfiles, dite_eq_right hq,
      FiniteSourceTransport.parameterSource_extension]
    have hn : q.val ∉ C.exceptional := fun h => hq (hE h)
    simp only [cofactorExtendedTuple, cofactorSourceLevel, Finset.inr_mem_disjSum,
      dite_eq_right hq]
    rw [CurrentExteriorReference.plusReference_eq_exterior R.A P C q.val hn]
    rfl

theorem complex_spherical_parameter (g : Raw R.A) (z : ℂ) (v : InfinitePlace F) :
    Complex.exp (z * (FaithfulSource.RepairedInducing.localLog R P C g (.inl v) : ℂ)) *
      localValue R.A P C (.inl v) (g (.inl v)) (plusReference R.A P C (.inl v)) =
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (g (.inl v)).epsilon : ℂ) *
      KPComplexIntertwinerParameterMajorant.forwardSection z
        KPComplexStandardIntertwinerGerm.compactSpherical (complexMatrix R.A v (g (.inl v))) := by
  let m := complexMatrix R.A v (g (.inl v))
  have hzero : KPComplexIntertwinerParameterMajorant.forwardSection 0
      KPComplexStandardIntertwinerGerm.compactSpherical m =
      KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter m := by
    simpa [KPComplexStandardIntertwinerGerm.compactSpherical,
      KPCplxPrincipalSeriesCharts.sphericalSection] using
      forwardSection_real_formula 0 KPComplexStandardIntertwinerGerm.compactSpherical m
  change Complex.exp (z * ((2 * Real.log (KPComplexIntertwinerParameterMajorant.rowRatio m) : ℝ) : ℂ)) *
    ((KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (g (.inl v)).epsilon : ℂ) *
      KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter m) = _
  rw [← hzero]
  unfold KPComplexIntertwinerParameterMajorant.forwardSection
  have he : Complex.exp (z * ((2 * Real.log
      (KPComplexIntertwinerParameterMajorant.rowRatio m) : ℝ) : ℂ)) *
      Complex.exp (((4/3 : ℂ) + 2*0) * (Real.log
        (KPComplexIntertwinerParameterMajorant.rowRatio m) : ℂ)) =
      Complex.exp (((4/3 : ℂ) + 2*z) * (Real.log
        (KPComplexIntertwinerParameterMajorant.rowRatio m) : ℂ)) := by
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    push_cast
    ring
  rw [mul_left_comm (Complex.exp _) _, ← mul_assoc (Complex.exp _) (Complex.exp _) _, he]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cofactors.BoxFiberCylinder
section







noncomputable section
open _root_.DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant renaming forwardSection_real_formula → forwardSection_real_formula
open scoped Classical NumberField TensorProduct BigOperators
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber
open KPLocalPrincipalSeries KPGlobalTorusFiniteStages KPLocalExceptionalConstruction
open KPGlobalResidualConstruction
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem rationalStageEval_congr (Q Q' : Finset (KPFinitePlace F))
    (hQ : Q = Q') (h : C.exceptional ⊆ Q) (h' : C.exceptional ⊆ Q')
    (t : KPGlobalTorusFunctionData.E F ζ hζ)
    (u : ∀ q : Q, Fiber R.A P C (.inr q.val))
    (u' : ∀ q : Q', Fiber R.A P C (.inr q.val))
    (hu : ∀ q hq hq', u ⟨q,hq⟩ = u' ⟨q,hq'⟩) :
    ActualCofactor.rationalStageEval F ζ hζ P C Q h t u =
      ActualCofactor.rationalStageEval F ζ hζ P C Q' h' t u' := by
  subst Q'
  apply congrArg (ActualCofactor.rationalStageEval F ζ hζ P C Q h t)
  funext q
  exact hu q.val q.property q.property

private theorem chamber_finite_signed (q : KPFinitePlace F) (z : ℂ)
    (f : sectionSpace (C.canonical q).borel (C.polarization q) .plus z)
    (x : KPGlobalTorusFunctionData.Adeles F) :
    f.val (KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) (chamberRaw F ζ hζ x (.inr q))) =
      f.val ((C.canonical q).borel.liftedW⁻¹ * (C.canonical q).borel.upperRoot
        (Multiplicative.ofAdd (x.2 q)) * 1) := by
  have hg : KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) (chamberRaw F ζ hζ x (.inr q)) =
      KPPGLLocalCover.W F ζ hζ (.inr q) * (C.canonical q).borel.upperRoot
        (Multiplicative.ofAdd (x.2 q)) := by
    simp only [chamberRaw, RestrictedProduct.mul_apply,
      KPRationalAdelicSplitting.WTuple_eval, KPGlobalTorusFunctionData.rootTuple, map_mul]
    rw [KPForwardHomRepair.canonicalUpperRoot_eq F ζ hζ q
      (C.canonical q) (C.polarization q)]
    rfl
  rw [hg, mul_one]
  exact LocalSignedChamber.section_unsigned_eq_signed F ζ hζ q
    (C.canonical q) (C.polarization q) z f _

theorem box_fiber_cylinder (E Q : Finset (KPFinitePlace F)) (hE : C.exceptional ⊆ E)
    (hEQ : E ⊆ Q)
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus)
    (x : KPGlobalTorusFunctionData.Adeles F) (hx : x ∈ TraceBox.adelicBox F Q)
    (z : ℂ) (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    (coreFlatFiber R P C (cofactorSourceCore R P C E hE φ) z
      (chamberRaw F ζ hζ x)).val.val t =
      TraceBox.archCylinder F z x.1 *
      ActualCofactor.rationalChamberIntegrand F ζ hζ P C Q (hE.trans hEQ)
        (ExteriorTensorHaar.enlargedProfiles F ζ hζ P C E Q hE φ z) t z
        (fun q => x.2 q.val) := by
  rw [box_fiber_parameter R P C E Q hE hEQ φ x hx z t,
    comparison_pure_rational R P C]
  let v : {v : Finset (Sum (InfinitePlace F) (KPFinitePlace F)) // bad R.A P C ⊆ v} :=
    ⟨Finset.univ.disjSum Q, (cofactorSourceLevel R P C Q (hE.trans hEQ)).property⟩
  let y : ∀ j : Finset.univ.disjSum Q, Plus R.A P C j.val := cofactorExtendedTuple R P C E hE φ v
  change (∏ a : (Finset.univ.disjSum Q).toLeft,
      Complex.exp (z * (FaithfulSource.RepairedInducing.localLog R P C
        (chamberRaw F ζ hζ x) (.inl a.val) : ℂ)) *
      localValue R.A P C (.inl a.val) (chamberRaw F ζ hζ x (.inl a.val))
        (y ⟨.inl a.val, Finset.mem_toLeft.mp a.property⟩)) *
    ActualCofactor.rationalStageEval F ζ hζ P C (Finset.univ.disjSum Q).toRight
      (by simpa only [Finset.toRight_disjSum] using hE.trans hEQ) t
      (fun q => Complex.exp (z * (FaithfulSource.RepairedInducing.localLog R P C
        (chamberRaw F ζ hζ x) (.inr q.val) : ℂ)) •
        localValue R.A P C (.inr q.val) (chamberRaw F ζ hζ x (.inr q.val))
          (y ⟨.inr q.val, Finset.mem_toRight.mp q.property⟩)) = _
  apply congrArg₂ (· * ·)
  · simp only [y, cofactorExtendedTuple, cofactorSourceLevel, Finset.inl_mem_disjSum,
      Finset.mem_univ, dite_true, cofactorSourceTuple]
    calc
      _ = ∏ a : (Finset.univ.disjSum Q).toLeft,
          (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ
            (chamberRaw F ζ hζ x (.inl a.val)).epsilon : ℂ) *
          KPComplexIntertwinerParameterMajorant.forwardSection z
            KPComplexStandardIntertwinerGerm.compactSpherical
            (complexMatrix R.A a.val (chamberRaw F ζ hζ x (.inl a.val))) := by
        apply Finset.prod_congr rfl
        intro a _
        exact complex_spherical_parameter R P C (chamberRaw F ζ hζ x) z a.val
      _ = _ := by
        let e : ((Finset.univ.disjSum Q).toLeft : Finset (InfinitePlace F)) ≃ InfinitePlace F :=
          Equiv.subtypeUnivEquiv (fun a => by simp)
        exact (Fintype.prod_equiv e _ _ (fun a => rfl)).trans (chamberRaw_archCylinder R z x)
  · unfold ActualCofactor.rationalChamberIntegrand
    apply rationalStageEval_congr R P C _ Q (Finset.toRight_disjSum) _ _ t
    intro q hq hq'
    change Complex.exp _ • localValue R.A P C (.inr q) _
      (cofactorExtendedTuple R P C E hE φ (cofactorSourceLevel R P C Q (hE.trans hEQ))
        ⟨.inr q, Finset.inr_mem_disjSum.mpr hq'⟩) = _
    rw [finite_parameter_value R P C E Q hE hEQ φ (chamberRaw F ζ hζ x) z ⟨q,hq'⟩]
    exact chamber_finite_signed R P C q z _ x

end DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ChamberRationalInvariance
section







noncomputable section
open scoped NumberField Classical Topology
namespace DedekindZetaZeroFree.EisensteinSmoothGerms
variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

 theorem rightRel_mul (a : Matrix.ProjGenLinGroup (Fin 2) F)
    {x y : Matrix.ProjGenLinGroup (Fin 2) F}
    (h : QuotientGroup.rightRel (KPChamberBruhatTwoCells.rationalBorel F) x y) :
    QuotientGroup.rightRel (KPChamberBruhatTwoCells.rationalBorel F) (x * a) (y * a) := by
  rw [QuotientGroup.rightRel_apply] at h ⊢
  simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using h

def rationalCosetRightMul (a : Matrix.ProjGenLinGroup (Fin 2) F) :
    KPChamberBruhatTwoCells.RationalQuotient F ≃ KPChamberBruhatTwoCells.RationalQuotient F where
  toFun := Quotient.map (fun x => x * a) (fun _ _ h => rightRel_mul a h)
  invFun := Quotient.map (fun x => x * a⁻¹) (fun _ _ h => rightRel_mul a⁻¹ h)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h x => simp only [Quotient.map_mk, mul_inv_cancel_right]
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h x => simp only [Quotient.map_mk, inv_mul_cancel_right]

theorem literal_summand_right_mul {K : Subgroup (KPLiteralRaw.G F ζ hζ)}
    (f : KPLiteralRaw.Flat F ζ hζ K) (s : ℂ)
    (a : Matrix.ProjGenLinGroup (Fin 2) F)
    (q : KPChamberBruhatTwoCells.RationalQuotient F) (g : KPLiteralRaw.G F ζ hζ) :
    f.val s (KPLiteralRaw.rationalLift F ζ hζ
      (Quotient.out (rationalCosetRightMul a q)) * g) =
    f.val s (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out q) *
      (KPLiteralRaw.rationalLift F ζ hζ a * g)) := by
  have hq : rationalCosetRightMul a q =
      KPChamberBruhatTwoCells.rationalCoset F (Quotient.out q * a) := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  rw [hq, KPLiteralExceptionalResidue.val_rationalCoset_out_eq,
    KPLiteralExceptionalResidue.rationalLift_mul, mul_assoc]

theorem literal_rational_invariant {K : Subgroup (KPLiteralRaw.G F ζ hζ)}
    (f : KPLiteralRaw.Flat F ζ hζ K) (s : ℂ)
    (a : Matrix.ProjGenLinGroup (Fin 2) F) (g : KPLiteralRaw.G F ζ hζ) :
    KPLiteralRaw.eisenstein F ζ hζ K f s (KPLiteralRaw.rationalLift F ζ hζ a * g) =
      KPLiteralRaw.eisenstein F ζ hζ K f s g := by
  unfold KPLiteralRaw.eisenstein
  simp_rw [← literal_summand_right_mul f s a]
  exact (rationalCosetRightMul a).tsum_eq
    (fun q : KPChamberBruhatTwoCells.RationalQuotient F =>
      f.val s (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out q) * g))
end DedekindZetaZeroFree.EisensteinSmoothGerms

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.LaurentNumeratorCovariance
section








noncomputable section
open scoped Topology
open Filter
namespace DedekindZetaZeroFree.KPScalarContinuation
open MomentSources EisensteinSmoothGerms

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
variable {C : ScalarContinuation R Q} {v : R.A.UnitQuotient}

theorem scalar_cleared_covariance (H : ScalarGerm C v) (g h : Group R) (c : ℂ)
    (hch : ∀ z : ℂ, (1 / 3 : ℝ) < z.re →
      KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) z h =
        c * KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) z g)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) H.radius) :
    H.cleared s h = c * H.cleared s g := by
  have hz : (0 : ℂ) ∈ KPContinuation.spectralDomain := by
    norm_num [KPContinuation.spectralDomain]
  have he : (fun z => C.E v z h) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => c * C.E v z g) := by
    apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
      (C.meromorphic v h) ((MeromorphicOn.const c).mul (C.meromorphic v g))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩ ?_ hz
    intro z hz
    change C.E v z h = c * C.E v z g
    rw [C.chamber v z hz h, C.chamber v z hz g]
    exact hch z hz
  have heN : (fun z => H.cleared z h) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => c * H.cleared z g) := by
    filter_upwards [he, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) H.radius_pos),
      self_mem_nhdsWithin] with z he hz hn
    have hh := congrFun (H.clears z hz hn) h
    have hg := congrFun (H.clears z hz hn) g
    change H.cleared z h = z * C.E v z h at hh
    change H.cleared z g = z * C.E v z g at hg
    rw [hh, hg, he, mul_left_comm]
  exact (H.analytic h).eqOn_of_preconnected_of_frequently_eq
    ((analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => c) _).mul (H.analytic g))
    (convex_ball (0 : ℂ) H.radius).isPreconnected
    (Metric.mem_ball_self H.radius_pos) heN.frequently hs

theorem scalar_cleared_exterior_spherical (H : ScalarGerm C v)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) H.radius)
    (p : KPFinitePlace F) (hp : p ∉ R.A.Sf)
    (k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (hk : k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12
      R.A.primitive_zeta12 (Sum.inr p)) (g : Group R) :
    H.cleared s (g * KPAdelicCoverRestrictedProduct.scalarQuotient F
      R.A.zeta12 R.A.primitive_zeta12 (KPAdelicCoverRestrictedProduct.localInjection
        F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) = H.cleared s g := by
  simpa only [one_mul] using scalar_cleared_covariance H g _ 1 (by
    intro z _
    unfold KPLiteralRaw.eisenstein
    rw [one_mul]
    apply tsum_congr
    intro a
    rw [← mul_assoc]
    exact Q.exterior_spherical v z p hp k hk _) s hs

end DedekindZetaZeroFree.KPScalarContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ScalarGerms.CovarianceAndRegularity
section








noncomputable section
open scoped Topology
open Filter
namespace DedekindZetaZeroFree.EisensteinSmoothGerms
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

theorem scalarGerm_covariance {C : ScalarContinuation R Q}
    {v : R.A.UnitQuotient} (H : ScalarGerm C v) (g h : Group R) (c : ℂ)
    (hc : ∀ z : ℂ, (1 / 3 : ℝ) < z.re →
      KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) z h =
        c * KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) z g)
    {s : ℂ} (hs : s ∈ Metric.ball 0 H.radius) :
    H.cleared s h = c * H.cleared s g := by
  have hz : (0 : ℂ) ∈ KPContinuation.spectralDomain := by
    norm_num [KPContinuation.spectralDomain]
  have he : (fun z => C.E v z h) =ᶠ[𝓝[≠] 0] (fun z => c * C.E v z g) := by
    apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
      (C.meromorphic v h) ((MeromorphicOn.const c).mul (C.meromorphic v g))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩ ?_ hz
    intro z hz
    change C.E v z h = c * C.E v z g
    rw [C.chamber v z hz h, C.chamber v z hz g]
    exact hc z hz
  have heN : (fun z => H.cleared z h) =ᶠ[𝓝[≠] 0]
      (fun z => c * H.cleared z g) := by
    filter_upwards [he, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) H.radius_pos),
      self_mem_nhdsWithin] with z he hz hn
    have hh := congrFun (H.clears z hz hn) h
    have hg := congrFun (H.clears z hz hn) g
    change H.cleared z h = z * C.E v z h at hh
    change H.cleared z g = z * C.E v z g at hg
    rw [hh, hg, he, mul_left_comm]
  exact (H.analytic h).eqOn_of_preconnected_of_frequently_eq
    ((analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => c) _).mul (H.analytic g))
    (convex_ball (0 : ℂ) H.radius).isPreconnected
    (Metric.mem_ball_self H.radius_pos) heN.frequently hs

theorem scalarGerm_level {C : ScalarContinuation R Q}
    {v : R.A.UnitQuotient} (H : ScalarGerm C v)
    {s : ℂ} (hs : s ∈ Metric.ball 0 H.radius) (g u : Group R)
    (hu : u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 Q.level) :
    H.cleared s (g * u) = H.cleared s g := by
  simpa only [one_mul] using scalarGerm_covariance H g (g * u) 1 (by
    intro z _
    unfold KPLiteralRaw.eisenstein
    rw [one_mul]
    apply tsum_congr
    intro a
    rw [← mul_assoc]
    exact Q.common_level v z _ u hu) hs

end DedekindZetaZeroFree.EisensteinSmoothGerms

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SphericalWordNumerators
section






noncomputable section
open scoped Classical NumberField Topology
open Filter
namespace DedekindZetaZeroFree.ResidueContinuity.ScalarSourceJointContinuity
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_line_construction → scalar_line_construction
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_analytic_of_right_holomorphic → scalar_analytic_of_right_holomorphic
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy renaming actualRightWord_compact_holomorphy → actualRightWord_compact_holomorphy
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "G" => KPSmoothLocalQuotientCharts.ActualCover F ζ hζ
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U

include C R P H in
 theorem spherical_word_numerators
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (w : List (Fin (groupDimension F))) :
    ∃ A : ℂ → G → ℂ,
      (∀ s, (1 / 3 : ℝ) < s.re → ∀ g, A s g = actualRightWord F ζ hζ w
        (fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
          (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
            (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * h)) g) ∧
      (∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain) ∧
      ∀ c ∈ KPContinuation.spectralDomain,
        ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          ∃ N : ℂ → G → ℂ,
            (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball c r)) ∧
            ContinuousOn (fun p : ℂ × G => N p.1 p.2) (Metric.ball c r ×ˢ Set.univ) ∧
            ∀ s ∈ Metric.ball c r, s ≠ c → N s = (s - c) • A s := by
  by_cases hv : v = 0
  · subst v
    refine ⟨fun _ _ => 0, ?_, fun g s hs => (analyticAt_const).meromorphicAt, ?_⟩
    · intro s hs g
      have hz : (KPContFlatSourceRecipe.flatR F ζ hζ s
          (0 : KPContActualSphericalFlatStage.Stage F ζ hζ U).val).val = fun _ => 0 := by
        funext h
        simp
      rw [hz]
      simp only [tsum_zero]
      have hw : actualRightWord F ζ hζ w (fun _ => 0) = fun _ => 0 := by
        induction w with
        | nil => rfl
        | cons b w ih =>
          simp only [actualRightWord, ih]
          funext h
          exact deriv_const _ _
      exact (congrFun hw g).symm
    · intro c hc
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp KPContinuation.spectralDomain_isOpen c hc
      exact ⟨r, hr, hb, fun _ _ => 0, fun _ _ _ => analyticAt_const,
        continuousOn_const, fun s hs hne => by ext g; simp⟩
  · obtain ⟨Z, hch, hlocal⟩ := scalar_line_construction F ζ hζ C R P H U v hv
    let A : ℂ → G → ℂ := fun s => actualRightWord F ζ hζ w
      (groupScalar F ζ hζ C R P H U (Z s))
    have hwordlocal (c : ℂ) (hc : c ∈ KPContinuation.spectralDomain) :
        ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          ∃ N : ℂ → G → ℂ,
            (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball c r)) ∧
            ContinuousOn (fun p : ℂ × G => N p.1 p.2) (Metric.ball c r ×ˢ Set.univ) ∧
            ∀ s ∈ Metric.ball c r, s ≠ c → N s = (s - c) • A s := by
      obtain ⟨r, hr, hb, N, hN, he⟩ := hlocal c hc
      let M : ℂ → G → ℂ := fun s => actualRightWord F ζ hζ w
        (groupScalar F ζ hζ C R P H U (N s))
      have hM (D : GroupChart F ζ hζ level R P H) :=
        actualRightWord_compact_holomorphy D _ _ (hN.right_holomorphic D) w
      refine ⟨r, hr, hb, M,
        scalar_analytic_of_right_holomorphic F ζ hζ C R P H U M _ Metric.isOpen_ball hM, ?_, ?_⟩
      · apply actual_joint_of_groupCharts (U := level) (R := R) (P := P) (H := H)
          M _ Metric.isOpen_ball _ hM
        intro s hs g u
        exact actual_word_right_level (U := level) _
          (fun g u => (KPContActualCutoffSmoothDescent.lift_covariance F ζ hζ C R P H U (N s)).2.1 g u)
          w g u
      · intro s hs hne
        dsimp [M, A]
        rw [he s hs hne, word_smul]
    refine ⟨A, ?_, ?_, hwordlocal⟩
    · intro s hs g
      have hz : groupScalar F ζ hζ C R P H U (Z s) =
          fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * h) := funext (hch s hs)
      exact congrFun (congrArg (actualRightWord F ζ hζ w) hz) g
    · intro g c hc
      obtain ⟨r, hr, hb, N, hNa, hNj, he⟩ := hwordlocal c hc
      have hn := ((hNa g) c (Metric.mem_ball_self hr)).meromorphicAt
      have hq : MeromorphicAt (fun s => N s g / (s - c)) c :=
        hn.div ((analyticAt_id.sub analyticAt_const).meromorphicAt)
      apply hq.congr
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)),
        self_mem_nhdsWithin] with s hs hne
      have hsne : s ≠ c := by simpa using hne
      have heq := congrFun (he s hs hsne) g
      change N s g = (s - c) * A s g at heq
      rw [heq]
      exact mul_div_cancel_left₀ (A s g) (sub_ne_zero.mpr hsne)

end DedekindZetaZeroFree.ResidueContinuity.ScalarSourceJointContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.FiniteWordJointNumerators
section






noncomputable section
open scoped Classical NumberField Topology
open Filter
namespace DedekindZetaZeroFree.ResidueContinuity.ScalarSourceJointContinuity
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming literal_finite_word_chamber → literal_finite_word_chamber
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
include C R P H in
 theorem literal_joint_numerators
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (Q : ℂ → ℂ) (S : ℂ → G F ζ hζ → ℂ),
      AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
      (∀ g, MeromorphicOn (fun s => S s g) KPContinuation.spectralDomain) ∧
      (∀ s, (1 / 3 : ℝ) < s.re → ∀ g, S s g = Q s * eisenstein F ζ hζ K f s g) ∧
      ∀ c ∈ KPContinuation.spectralDomain,
        ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          ∃ N : ℂ → G F ζ hζ → ℂ,
            (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball c r)) ∧
            ContinuousOn (fun p : ℂ × G F ζ hζ => N p.1 p.2) (Metric.ball c r ×ˢ Set.univ) ∧
            ∀ s ∈ Metric.ball c r, s ≠ c → N s = (s - c) • S s := by
  obtain ⟨n, U, m, v, w, Q, B, hQ, hQ0, hdisk, hB, hrec, hch⟩ :=
    literal_finite_word_chamber F ζ hζ K hK f
  have hp (i : Fin n) (j : Fin (m i)) :=
    spherical_word_numerators F ζ hζ C R P H (U i) (v i j) (w i j)
  choose A hAc hAm hAl using hp
  let S : ℂ → G F ζ hζ → ℂ := fun s g => ∑ i, ∑ j, B i j s * A i j s g
  refine ⟨Q, S, hQ, hQ0, ?_, ?_, ?_⟩
  · intro g s hs
    apply MeromorphicAt.fun_sum
    intro i _
    apply MeromorphicAt.fun_sum
    intro j _
    exact ((hB i j) s hs).meromorphicAt.mul (hAm i j g s hs)
  · intro s hs g
    dsimp [S]
    simp_rw [hAc _ _ s hs]
    exact (hch s hs g).symm
  · intro c hc
    choose r hr hb N hNa hNj hNe using fun i j => hAl i j c hc
    have hall : ∀ᶠ s in 𝓝 c, s ∈ KPContinuation.spectralDomain ∧
        ∀ i j, s ∈ Metric.ball c (r i j) := by
      apply Filter.Eventually.and (KPContinuation.spectralDomain_isOpen.mem_nhds hc)
      apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro j
      exact Metric.ball_mem_nhds _ (hr i j)
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hall
    let T : ℂ → G F ζ hζ → ℂ := fun s g => ∑ i, ∑ j, B i j s * N i j s g
    have hO : Metric.ball c ρ ⊆ KPContinuation.spectralDomain := fun s hs => (hρsub hs).1
    have hball (i) (j) : Metric.ball c ρ ⊆ Metric.ball c (r i j) := fun s hs => (hρsub hs).2 i j
    refine ⟨ρ, hρ, hO, T, ?_, ?_, ?_⟩
    · intro g s hs
      apply Finset.univ.analyticAt_fun_sum
      intro i _
      apply Finset.univ.analyticAt_fun_sum
      intro j _
      exact ((hB i j) s (hO hs)).mul (hNa i j g s (hball i j hs))
    · apply continuousOn_finsetSum
      intro i _
      apply continuousOn_finsetSum
      intro j _
      exact (((hB i j).continuousOn.mono hO).comp continuous_fst.continuousOn
        (fun p (hp : p ∈ Metric.ball c ρ ×ˢ (Set.univ : Set (G F ζ hζ))) => hp.1)).mul
          ((hNj i j).mono (Set.prod_mono (hball i j) (Set.Subset.refl Set.univ)))
    · intro s hs hne
      ext g
      dsimp [T, S]
      have he (i) (j) := congrFun (hNe i j s (hball i j hs) hne) g
      simp only [Pi.smul_apply, smul_eq_mul] at he ⊢
      simp_rw [he, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
end DedekindZetaZeroFree.ResidueContinuity.ScalarSourceJointContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.JointContinuityFromNumerators
section







noncomputable section
open scoped Classical NumberField Topology
open Filter MeasureTheory
namespace DedekindZetaZeroFree.ResidueContinuity.ScalarSourceJointContinuity
open MomentSources ThetaExpansion
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
variable {B : JointRootAlignedSources R N} {v : R.A.UnitQuotient}

 theorem selected_joint_from_numerators
    (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (Q : ℂ → ℂ) (A : ℂ → Functions R)
    (hQ : AnalyticOnNhd ℂ Q KPContinuation.spectralDomain) (hQ0 : Q 0 = 1)
    (hA : ∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain)
    (hch : ∀ s, (1 / 3 : ℝ) < s.re → ∀ g,
      A s g = Q s * KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
        B.sources.K (B.sources.flat v) s g)
    (hlocal : ∀ c ∈ KPContinuation.spectralDomain,
      ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
        ∃ T : ℂ → Functions R,
          (∀ g, AnalyticOnNhd ℂ (fun s => T s g) (Metric.ball c r)) ∧
          ContinuousOn (fun p : ℂ × Group R => T p.1 p.2) (Metric.ball c r ×ˢ Set.univ) ∧
          ∀ s ∈ Metric.ball c r, s ≠ c → T s = (s - c) • A s) :
    ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ) := by
  have hn : ∀ᶠ z in codiscreteWithin KPContinuation.spectralDomain, Q z ≠ 0 := by
    rcases hQ.eqOn_zero_or_eventually_ne_zero_of_preconnected
      KPContinuation.spectralDomain_isConnected.isPreconnected with hz | hn
    · have he := hz (by norm_num [KPContinuation.spectralDomain] :
        (0 : ℂ) ∈ KPContinuation.spectralDomain)
      simp only [hQ0, Pi.zero_apply] at he
      exact (one_ne_zero he).elim
    · exact hn
  apply selected_regular_joint_of_punctured D P
  intro c hc
  obtain ⟨r, hr, hb, T, hTa, hTj, hTe⟩ := hlocal c hc.1
  obtain ⟨t, ht, htB⟩ := regular_ball D P c hc
  have hne := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hn c hc.1
  obtain ⟨u, hu, huB⟩ := Metric.mem_nhdsWithin_iff.mp hne
  let ρ := min r (min t u)
  have hρ : 0 < ρ := lt_min hr (lt_min ht hu)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρt : ρ ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hρu : ρ ≤ u := (min_le_right _ _).trans (min_le_right _ _)
  have hreg : Metric.ball c ρ ⊆ KPContinuation.spectralDomain \ P.poles :=
    (Metric.ball_subset_ball hρt).trans htB
  have hqne : ∀ s ∈ Metric.ball c ρ \ {c}, Q s ≠ 0 := by
    intro s hs
    exact huB ⟨Metric.ball_subset_ball hρu hs.1,
      hs.2⟩ (hreg hs.1).1
  refine ⟨ρ, hρ, hreg, ?_⟩
  let V : ℂ → Functions R := fun s g => T s g / ((s - c) * Q s)
  have hVj : ContinuousOn (fun p : ℂ × Group R => V p.1 p.2)
      ((Metric.ball c ρ \ {c}) ×ˢ Set.univ) := by
    have hsub : Metric.ball c ρ \ {c} ⊆ Metric.ball c r :=
      fun _ hx => Metric.ball_subset_ball hρr hx.1
    refine (hTj.mono (Set.prod_mono hsub (Set.Subset.refl Set.univ))).div
      (g := fun p : ℂ × Group R => (p.1 - c) * Q p.1) ?_ ?_
    · exact (((continuous_fst.sub continuous_const).continuousOn).mul
        ((hQ.continuousOn.comp continuous_fst.continuousOn
          (fun p hp => (hreg hp.1.1).1))))
    · intro p hp
      exact mul_ne_zero (sub_ne_zero.mpr (fun he => hp.1.2 (Set.mem_singleton_iff.mpr he)))
        (hqne p.1 hp.1)
  apply hVj.congr
  intro p hp
  have hz : p.1 ≠ c := fun he => hp.1.2 (Set.mem_singleton_iff.mpr he)
  have hq := hqne p.1 hp.1
  have hVa : AnalyticAt ℂ (fun z => V z p.2) p.1 :=
    (hTa p.2 p.1 (Metric.ball_subset_ball hρr hp.1.1)).div
      ((analyticAt_id.sub analyticAt_const).mul (hQ p.1 (hreg hp.1.1).1))
      (mul_ne_zero (sub_ne_zero.mpr hz) hq)
  have heD := D.germ_eq_of_weighted_chamber Q A hQ (by simp [hQ0]) hA hch p.2
    (hreg hp.1.1).1
  have heT : (fun z => A z p.2 / Q z) =ᶠ[𝓝[≠] p.1] (fun z => V z p.2) := by
    have hnball : Metric.ball c r ∈ 𝓝 p.1 :=
      Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hρr hp.1.1)
    have hnne : {z : ℂ | z ≠ c} ∈ 𝓝 p.1 := isOpen_ne.mem_nhds hz
    filter_upwards [nhdsWithin_le_nhds (inter_mem hnball hnne)] with z hz
    have he := congrFun (hTe z hz.1 hz.2) p.2
    change T z p.2 = (z - c) * A z p.2 at he
    dsimp [V]
    rw [he, mul_div_mul_left _ _ (sub_ne_zero.mpr hz.2)]
  have hDc := (P.regular p.1 (hreg hp.1.1).1 (hreg hp.1.1).2 p.2).continuousAt
  exact ((hDc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hVa.continuousAt).mp
    (heD.trans heT)).eq_of_nhds

 theorem selected_regular_joint
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R}
    (B : JointRootAlignedSources R N) (v : R.A.UnitQuotient)
    (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D) :
    ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ) := by
  let ζ := R.A.zeta12
  let hζ := R.A.primitive_zeta12
  letI : T2Space (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  letI : IsTopologicalGroup (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨C, _⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  obtain ⟨Haar, _, _, T, ⟨H⟩⟩ :=
    kp_ms_fixed_haar_disintegration F ζ hζ
      (Measure.haar : Measure (KPLiteralRaw.G F ζ hζ)) inferInstance
  obtain ⟨Q, A, hQ, hQ0, hA, hch, hlocal⟩ :=
    literal_joint_numerators F ζ hζ C Haar T H B.sources.K B.sources.iwasawa (B.sources.flat v)
  exact selected_joint_from_numerators D P Q A hQ hQ0 hA hch hlocal

end DedekindZetaZeroFree.ResidueContinuity.ScalarSourceJointContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ScalarGerms.Coefficients
section







noncomputable section
open scoped Topology
namespace DedekindZetaZeroFree.EisensteinSmoothGerms
open MomentSources Complex
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

def ScalarGerm.coefficients {C : ScalarContinuation R Q}
    {v : R.A.UnitQuotient} (H : ScalarGerm C v) (n : ℕ) : Functions R := fun g =>
  (cauchyPowerSeries (fun z => H.cleared z g) 0 (H.radius / 2)).coeff n

theorem ScalarGerm.coefficients_eq_circle {C : ScalarContinuation R Q}
    {v : R.A.UnitQuotient} (H : ScalarGerm C v)
    (t : ℝ) (ht : 0 < t) (htH : t < H.radius) (n : ℕ) (g : Group R) :
    H.coefficients n g = (cauchyPowerSeries (fun z => H.cleared z g) 0 t).coeff n :=
  scalar_cauchy_coefficients_radius_independent _ _ (H.analytic g) _ _
    (half_pos H.radius_pos) ht (by linarith [H.radius_pos]) htH n

private theorem coefficient_covariance (f h : ℂ → ℂ) (t : ℝ) (ht : 0 < t)
    (c : ℂ) (he : ∀ z ∈ Metric.sphere (0 : ℂ) t, f z = c * h z) (n : ℕ) :
    (cauchyPowerSeries f 0 t).coeff n = c * (cauchyPowerSeries h 0 t).coeff n := by
  change (cauchyPowerSeries f 0 t n) (fun _ => 1) =
    c * (cauchyPowerSeries h 0 t n) (fun _ => 1)
  simp only [cauchyPowerSeries_apply, one_div, smul_eq_mul]
  have hi : (∮ z in C(0, t), (z - 0)⁻¹ ^ n * ((z - 0)⁻¹ * f z)) =
      ∮ z in C(0, t), c * ((z - 0)⁻¹ ^ n * ((z - 0)⁻¹ * h z)) := by
    apply circleIntegral.integral_congr ht.le
    intro z hz
    dsimp only
    rw [he z hz]
    ring
  rw [hi, circleIntegral.integral_const_mul]
  ring

theorem ScalarGerm.coefficients_level {C : ScalarContinuation R Q}
    {v : R.A.UnitQuotient} (H : ScalarGerm C v) (n : ℕ) (g u : Group R)
    (hu : u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 Q.level) :
    H.coefficients n (g * u) = H.coefficients n g := by
  apply (show _ = (1 : ℂ) * _ from coefficient_covariance _ _ _
    (half_pos H.radius_pos) 1 ?_ n).trans (one_mul _)
  intro z hz
  have hb : z ∈ Metric.ball (0 : ℂ) H.radius :=
    Metric.closedBall_subset_ball (by linarith [H.radius_pos])
      (Metric.sphere_subset_closedBall hz)
  simpa using scalarGerm_level H hb g u hu

end DedekindZetaZeroFree.EisensteinSmoothGerms

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ArchimedeanJetEvaluation
section







noncomputable section
open scoped NumberField Classical Topology ContDiff BigOperators
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource.ArchSeries
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.AnalyticScalarMultiplication renaming compactJet_series → compactJet_series
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.AnalyticScalarMultiplication renaming compactJet → compactJet
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction renaming chart_base → chart_base
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def point : Observation F :=
  (⟨archBase F, ActualDifferentialData.archBase_mem_domain F⟩,fun _ => 0)

theorem jets_point (f : space F ζ hζ) (g : KPLiteralRaw.G F ζ hζ) :
    jets F ζ hζ (g,0) f (point F) = f.val g := by
  simp [jets, point, iteratedFDeriv_zero_apply, chart_base F ζ hζ]

theorem powerSeries_eval {a : ℕ → space F ζ hζ} {f : ℂ → space F ζ hζ}
    {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : KPGlobalEisensteinData.SmoothPowerSeriesOn (jets F ζ hζ) c ρ a f)
    (g : KPLiteralRaw.G F ζ hζ) :
    HasFPowerSeriesOnBall (fun s => (f s).val g)
      (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((a n).val g)) c
      (ENNReal.ofReal ρ) := by
  let i : KPGlobalEisensteinData.DifferentialCompact (Observation F) (Index F ζ hζ) :=
    ⟨{point F},isCompact_singleton,(g,0)⟩
  letI : CompactSpace i.compact := isCompact_iff_compactSpace.mp i.isCompact
  let p : i.compact := ⟨point F,Set.mem_singleton _⟩
  let L : C(i.compact,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ p
  have ht := L.comp_hasFPowerSeriesOnBall (compactJet_series (jets F ζ hζ) i hρ hf)
  have he (v : space F ζ hζ) : L (compactJet (jets F ζ hζ) i v) = v.val g :=
    jets_point F ζ hζ v g
  convert ht using 1
  · funext s; exact (he (f s)).symm
  · funext n
    ext v
    simp [ContinuousLinearMap.compFormalMultilinearSeries, he,
      ContinuousMultilinearMap.mkPiRing_apply]

end DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource.ArchSeries

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SphericalWordHolomorphicGerm
section






noncomputable section
open scoped NumberField Classical Topology ContDiff BigOperators
open Filter
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource.ArchSeries
open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
open KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_line_construction → scalar_line_construction
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming scalar_eq_lift → scalar_eq_lift
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming word_zero → word_zero
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

theorem sectionWord_eq (u : KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U)
    (w : List (Fin (groupDimension F))) :
    (sectionWord F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H w u).val =
      actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U u) := by
  rw [scalar_eq_lift]
  rfl

theorem sectionWord_holomorphic {O : Set ℂ} (hO : IsOpen O)
    (Z : ℂ → KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U)
    (hZ : SmoothTaylorData F ζ hζ C R P H U O Z)
    (w : List (Fin (groupDimension F))) :
    KPGlobalEisensteinData.SmoothHolomorphicOn (jets F ζ hζ)
      (fun s => sectionWord F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H w (Z s)) O := by
  intro s hs
  obtain ⟨t,ht,htO⟩ := Metric.isOpen_iff.mp hO s hs
  let ρ := t/2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hclosed : Metric.closedBall s ρ ⊆ O := by
    intro z hz
    apply htO
    apply Metric.mem_ball.mpr
    apply (Metric.mem_closedBall.mp hz).trans_lt
    dsimp [ρ]
    linarith
  obtain ⟨b,hb,_⟩ := hZ.disks s ρ hρ hclosed
  exact ⟨ρ,hρ,Metric.ball_subset_closedBall.trans hclosed,
    fun n => sectionWord F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H w (b n),
    sectionWord_series F ζ hζ _ R P H Z b s ρ hb w⟩

theorem holomorphic_scalar {O : Set ℂ} {f : ℂ → space F ζ hζ}
    (hf : KPGlobalEisensteinData.SmoothHolomorphicOn (jets F ζ hζ) f O)
    (g : KPLiteralRaw.G F ζ hζ) : AnalyticOnNhd ℂ (fun s => (f s).val g) O := by
  intro s hs
  obtain ⟨r,hr,hb,a,ha⟩ := hf s hs
  exact (powerSeries_eval F ζ hζ hr ha g).analyticAt

include C R P H in
theorem spherical_word_germ
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (w : List (Fin (groupDimension F))) :
    ∃ (A : ℂ → KPLiteralRaw.G F ζ hζ → ℂ) (N : ℂ → space F ζ hζ) (r : ℝ),
      (∀ s, (1 : ℝ)/3 < s.re → ∀ g,
        A s g = actualRightWord F ζ hζ w
          (fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * h)) g) ∧
      (∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain) ∧
      0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → (N s).val = s • A s) ∧
      KPGlobalEisensteinData.SmoothHolomorphicOn (jets F ζ hζ) N (Metric.ball 0 r) := by
  by_cases hv : v = 0
  · subst v
    refine ⟨fun _ _ => 0,fun _ => 0,1/6,?_,?_,by norm_num,
      KPContinuation.exceptionalBall_subset_spectralDomain,?_,?_⟩
    · intro s hs g
      have hz : (KPContFlatSourceRecipe.flatR F ζ hζ s
          (0 : KPContActualSphericalFlatStage.Stage F ζ hζ U).val).val = fun _ => 0 := by
        funext h
        simp
      rw [hz]
      simp only [tsum_zero, word_zero]
    · exact fun _ _ _ => analyticAt_const.meromorphicAt
    · intro s hs hn
      funext g
      simp
    · simpa only [LinearMap.zero_apply] using
        FiniteStageAnalytic.holomorphic_into_smooth (jets F ζ hζ)
          (0 : ℂ →ₗ[ℂ] space F ζ hζ) Metric.isOpen_ball (differentiableOn_const (0 : ℂ))
  · obtain ⟨Z,hch,hlocal⟩ := scalar_line_construction F ζ hζ C R P H U v hv
    let A := fun s => actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U (Z s))
    have hnum (c : ℂ) (hc : c ∈ KPContinuation.spectralDomain) :
        ∃ (r : ℝ) (N : ℂ → space F ζ hζ), 0 < r ∧
          Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          KPGlobalEisensteinData.SmoothHolomorphicOn (jets F ζ hζ) N (Metric.ball c r) ∧
          ∀ s ∈ Metric.ball c r, s ≠ c → (N s).val = (s-c) • A s := by
      obtain ⟨r,hr,hb,W,hW,he⟩ := hlocal c hc
      let N := fun s => sectionWord F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H w (W s)
      refine ⟨r,N,hr,hb,sectionWord_holomorphic F ζ hζ C R P H U Metric.isOpen_ball W hW w,?_⟩
      intro s hs hn
      rw [sectionWord_eq, he s hs hn]
      change actualRightWord F ζ hζ w ((s-c) • groupScalar F ζ hζ C R P H U (Z s)) = _
      have hz := (word F ζ hζ w).map_smul (s-c)
        (sectionLift F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H (Z s))
      have hz' := congrArg Subtype.val hz
      change actualRightWord F ζ hζ w
        ((s-c) • KPContActualCommonDiskRightHolomorphy.lift F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H (Z s).val) =
        (s-c) • actualRightWord F ζ hζ w
          (KPContActualCommonDiskRightHolomorphy.lift F ζ hζ
            (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H (Z s).val) at hz'
      rw [← scalar_eq_lift] at hz'
      exact hz'
    have hm (g : KPLiteralRaw.G F ζ hζ) : MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain := by
      intro c hc
      obtain ⟨r,N,hr,hb,hN,he⟩ := hnum c hc
      have ha := holomorphic_scalar F ζ hζ hN g
      have hq : MeromorphicAt (fun s => (N s).val g / (s-c)) c :=
        (ha c (Metric.mem_ball_self hr)).meromorphicAt.div
          ((analyticAt_id.sub analyticAt_const).meromorphicAt)
      apply hq.congr
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)),
        self_mem_nhdsWithin] with s hs hn
      have heq := congrFun (he s hs hn) g
      change (N s).val g = (s-c) * A s g at heq
      rw [heq]
      exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)
    obtain ⟨r,N,hr,hb,hN,he⟩ := hnum 0 (by norm_num [KPContinuation.spectralDomain])
    refine ⟨A,N,r,?_,hm,hr,hb,?_,hN⟩
    · intro s hs g
      have heq := funext (hch s hs)
      exact congrFun (congrArg (actualRightWord F ζ hζ w) heq) g
    · simpa only [sub_zero] using he

end DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource.ArchSeries

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.FiniteLevelSmoothGerm
section






noncomputable section
open scoped NumberField Classical Topology ContDiff BigOperators
open Filter
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource.ArchSeries
open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming literal_finite_word_chamber → literal_finite_word_chamber
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

include C R P H in
theorem finite_germ (K : Subgroup (KPLiteralRaw.G F ζ hζ))
    (hK : KPLiteralRaw.IwasawaCompact F ζ hζ K) (f : KPLiteralRaw.Flat F ζ hζ K) :
    ∃ (Q : ℂ → ℂ) (S : ℂ → KPLiteralRaw.G F ζ hζ → ℂ)
      (T : ℂ → space F ζ hζ) (r : ℝ),
      AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
      (∀ g, MeromorphicOn (fun s => S s g) KPContinuation.spectralDomain) ∧
      (∀ s, (1 : ℝ)/3 < s.re → ∀ g,
        S s g = Q s * KPLiteralRaw.eisenstein F ζ hζ K f s g) ∧
      0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, Q s ≠ 0) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → (T s).val = s • S s) ∧
      KPGlobalEisensteinData.SmoothHolomorphicOn (jets F ζ hζ) T (Metric.ball 0 r) := by
  obtain ⟨n,U,m,v,w,Q,B,hQ,hQ0,⟨r₀,hr₀,hb₀,hne₀⟩,hB,_,hch⟩ :=
    literal_finite_word_chamber F ζ hζ K hK f
  have hp (i : Fin n) (j : Fin (m i)) :=
    spherical_word_germ F ζ hζ C R P H (U i) (v i j) (w i j)
  choose A N r hAc hAm hr hb hclear hNj using hp
  let S := fun s g => ∑ i, ∑ j, B i j s * A i j s g
  let T := fun s => ∑ i, ∑ j, B i j s • N i j s
  have hall : ∀ᶠ s in 𝓝 (0 : ℂ),
      s ∈ Metric.ball (0 : ℂ) r₀ ∧ ∀ i j, s ∈ Metric.ball (0 : ℂ) (r i j) := by
    apply Filter.Eventually.and (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr i j))
  obtain ⟨ρ,hρ,hρsub⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨Q,S,T,ρ,hQ,hQ0,?_,?_,hρ,(fun s hs => hb₀ (hρsub hs).1),
    (fun s hs => hne₀ s (hρsub hs).1),?_,?_⟩
  · intro g s hs
    apply MeromorphicAt.fun_sum
    intro i _
    apply MeromorphicAt.fun_sum
    intro j _
    exact ((hB i j) s hs).meromorphicAt.mul (hAm i j g s hs)
  · intro s hs g
    dsimp [S]
    simp_rw [hAc _ _ s hs]
    exact (hch s hs g).symm
  · intro s hs hn
    funext g
    change (∑ i, ∑ j, B i j s • N i j s).val g = s * S s g
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, S]
    simp_rw [show ∀ i j, (N i j s).val g = s * A i j s g from
      fun i j => congrFun (hclear i j s ((hρsub hs).2 i j) hn) g,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply SmoothSeriesAlgebra.holomorphic_sum (jets F ζ hζ) Finset.univ Metric.isOpen_ball
    intro i _
    apply SmoothSeriesAlgebra.holomorphic_sum (jets F ζ hζ) Finset.univ Metric.isOpen_ball
    intro j _
    apply AnalyticScalarMultiplication.holomorphic_smul (jets F ζ hζ) Metric.isOpen_ball
      ((hB i j).mono (fun s hs => hb₀ (hρsub hs).1))
    intro s hs
    obtain ⟨t,ht,hO,a,ha⟩ := hNj i j s ((hρsub hs).2 i j)
    obtain ⟨d,hd,hdB⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball s hs
    exact ⟨min t d,lt_min ht hd,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hdB,a,
      SmoothSeriesAlgebra.powerSeries_mono (jets F ζ hζ) ha (min_le_left _ _)⟩

end DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource.ArchSeries

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ArchimedeanSmoothGerm
section






noncomputable section
open scoped NumberField Classical Topology ContDiff BigOperators
open Filter
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource
open MomentSources ArchSeries
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
variable {C : ScalarContinuation R Q} {v : R.A.UnitQuotient}

theorem constructed_arch_germ (H : ScalarGerm C v) :
    ∃ (f : ℂ → ArchSeries.space F R.A.zeta12 R.A.primitive_zeta12) (r : ℝ),
      0 < r ∧ r ≤ H.radius ∧
      KPGlobalEisensteinData.SmoothHolomorphicOn
        (ArchSeries.jets F R.A.zeta12 R.A.primitive_zeta12) f (Metric.ball 0 r) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, (f s).val = (H.cleared s : Functions R) := by
  letI : T2Space (Group R) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover
    F R.A.zeta12 R.A.primitive_zeta12).1
  letI : LocallyCompactSpace (Group R) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover
    F R.A.zeta12 R.A.primitive_zeta12).2.1
  letI : IsTopologicalGroup (Group R) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover
    F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  obtain ⟨D,hD,hpositive,P,⟨L⟩⟩ := kp_ms_fixed_haar_disintegration F R.A.zeta12
    R.A.primitive_zeta12 (MeasureTheory.Measure.haar : MeasureTheory.Measure (Group R)) inferInstance
  obtain ⟨L₀⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data
    F R.A.zeta12 R.A.primitive_zeta12
  obtain ⟨I,_⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists
    F R.A.zeta12 R.A.primitive_zeta12 L₀
  obtain ⟨d,E,T,t,hd,hd0,hE,hEc,ht,hb,hdne,hclear,hT⟩ :=
    ArchSeries.finite_germ F R.A.zeta12 R.A.primitive_zeta12 I D P L Q.K Q.iwasawa (Q.flat v)
  let r := min t H.radius
  have hr : 0 < r := lt_min ht H.radius_pos
  have hrt : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 t := Metric.ball_subset_ball (min_le_left _ _)
  have hrH : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 H.radius := Metric.ball_subset_ball (min_le_right _ _)
  let f := fun s => (d s)⁻¹ • T s
  have hf : KPGlobalEisensteinData.SmoothHolomorphicOn
      (ArchSeries.jets F R.A.zeta12 R.A.primitive_zeta12) f (Metric.ball 0 r) := by
    apply KPGlobalResidualConstruction.AnalyticScalarMultiplication.holomorphic_smul
      _ Metric.isOpen_ball
    · exact (hd.mono (hrt.trans hb)).inv (fun s hs => hdne s (hrt hs))
    · intro s hs
      obtain ⟨a,ha,haO,b,hb⟩ := hT s (hrt hs)
      obtain ⟨c,hc,hcO⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball s hs
      exact ⟨min a c,lt_min ha hc,(Metric.ball_subset_ball (min_le_right _ _)).trans hcO,b,
        KPGlobalResidualConstruction.SmoothSeriesAlgebra.powerSeries_mono _ hb (min_le_left _ _)⟩
  refine ⟨f,r,hr,min_le_right _ _,hf,?_⟩
  intro s hs
  funext g
  have he : (fun z => E z g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => d z * C.E v z g) := by
    apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
      (hE g) (hd.meromorphicOn.mul (C.meromorphic v g))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1,by norm_num⟩ ?_
      (by norm_num [KPContinuation.spectralDomain])
    intro z hz
    change E z g = d z * C.E v z g
    rw [hEc z hz, C.chamber v z hz]
  have hen : (fun z => (f z).val g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => H.cleared z g) := by
    filter_upwards [he,nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      self_mem_nhdsWithin] with z hz hzball hzne
    have ht := congrFun (hclear z (hrt hzball) hzne) g
    have hh := congrFun (H.clears z (hrH hzball) hzne) g
    change (T z).val g = z * E z g at ht
    change H.cleared z g = z * C.E v z g at hh
    change (d z)⁻¹ * (T z).val g = H.cleared z g
    rw [ht,hz,hh]
    field_simp [hdne z (hrt hzball)]
  exact (ArchSeries.holomorphic_scalar _ _ _ hf g).eqOn_of_preconnected_of_frequently_eq
    ((H.analytic g).mono hrH) (convex_ball (0 : ℂ) r).isPreconnected
    (Metric.mem_ball_self hr) hen.frequently hs

end DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.LaurentCoefficientIdentificationAndSmoothness
section






noncomputable section
open scoped NumberField Classical Topology ContDiff BigOperators
open Filter
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource
open MomentSources
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
variable {C : ScalarContinuation R Q} {v : R.A.UnitQuotient}

theorem native_coefficients_eq (H : ScalarGerm C v)
    (f : ℂ → ArchSeries.space F R.A.zeta12 R.A.primitive_zeta12)
    (a : ℕ → ArchSeries.space F R.A.zeta12 R.A.primitive_zeta12)
    (t r : ℝ) (ht : 0 < t) (hr : 0 < r)
    (ha : KPGlobalEisensteinData.SmoothPowerSeriesOn
      (ArchSeries.jets F R.A.zeta12 R.A.primitive_zeta12) 0 t a f)
    (he : ∀ s ∈ Metric.ball (0 : ℂ) r, (f s).val = (H.cleared s : Functions R)) :
    ∀ n, (a n).val = H.coefficients n := by
  intro n
  funext g
  have hp := (ArchSeries.powerSeries_eval F R.A.zeta12 R.A.primitive_zeta12 ht ha g).hasFPowerSeriesAt
  have hc := ((H.analytic g).differentiableOn.mono
    (Metric.closedBall_subset_ball (by linarith [H.radius_pos] : H.radius/2 < H.radius))).hasFPowerSeriesOnBall
      (R := ⟨H.radius/2, (half_pos H.radius_pos).le⟩) (half_pos H.radius_pos)
  have hg : (fun s => (f s).val g) =ᶠ[𝓝 (0 : ℂ)] (fun s => H.cleared s g) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    exact congrFun (he s hs) g
  have hq := hp.eq_formalMultilinearSeries_of_eventually hc.hasFPowerSeriesAt hg
  have hn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => 1)) hq
  simp only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul] at hn
  change (a n).val g = (cauchyPowerSeries (fun z => H.cleared z g) 0 (H.radius/2) n) (fun _ => 1)
  convert hn using 1
  congr 2

theorem selected_smooth_upgrade (H : ScalarGerm C v) :
    ∃ G : IndividualSmoothGerm C v,
      G.radius ≤ H.radius ∧ ∀ s ∈ Metric.ball (0 : ℂ) G.radius,
        G.cleared s = (H.cleared s : Functions R) := by
  obtain ⟨f,r,hr,hrH,hf,he⟩ := constructed_arch_germ H
  obtain ⟨t,ht,htB,a,ha⟩ := hf 0 (Metric.mem_ball_self hr)
  have hcoeff := native_coefficients_eq H f a t r ht hr ha he
  let ρ := min r t
  have hρ : 0 < ρ := lt_min hr ht
  have hρr : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball 0 r := Metric.ball_subset_ball (min_le_left _ _)
  have hρH : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball 0 H.radius :=
    hρr.trans (Metric.ball_subset_ball hrH)
  let G : IndividualSmoothGerm C v := {
    radius := ρ
    radius_pos := hρ
    cleared := fun s => H.cleared s
    clears := fun s hs hn => H.clears s (hρH hs) hn
    smooth := by
      intro s hs
      refine ⟨(H.cleared s).continuous, ?_, Q.level, ?_⟩
      · rw [← he s (hρr hs)]
        exact (f s).property
      · exact fun g u hu => scalarGerm_level H (hρH hs) g u hu
    analytic := fun g => (H.analytic g).mono hρH
    coefficients := fun n => (a n).val
    coefficients_smooth := by
      intro n
      have hl : ∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel
          F R.A.zeta12 R.A.primitive_zeta12 Q.level → (a n).val (g*u) = (a n).val g := by
        rw [hcoeff n]
        exact fun g u hu => H.coefficients_level n g u hu
      exact ⟨finite_level_arch_continuous F R.A.zeta12 R.A.primitive_zeta12
        Q.level (a n).val (a n).property hl, (a n).property, Q.level, hl⟩
    compact_smooth_taylor := by
      intro g m K hK hKd b hb hbρ ε hε
      obtain ⟨N,hN⟩ := ArchSeries.powerSeries_compact_jets F R.A.zeta12
        R.A.primitive_zeta12 ha g m K hK hKd b hb.le
        (hbρ.trans_le (min_le_right _ _)) ε hε
      refine ⟨N, ?_⟩
      intro M hM s hs x hx
      have hsR : s ∈ Metric.ball (0 : ℂ) r := by
        apply Metric.mem_ball.mpr
        simpa only [dist_zero_right] using hs.trans_lt (hbρ.trans_le (min_le_left _ _))
      have hh := hN M hM s hs x hx
      rw [he s hsR] at hh
      exact hh }
  exact ⟨G, (min_le_left _ _).trans hrH, fun _ _ => rfl⟩

end DedekindZetaZeroFree.EisensteinSmoothGerms.SmoothSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ExteriorFactors.ArithmeticHaarIntegrals
section










noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources KPGlobalTorusFiniteStages KPLocalPrincipalSeries KPLocalExceptionalConstruction
open KPLocalStoneVonNeumann KPRankOneShellContinuation KPRankOneShellRepair
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open KPLocalTameIntertwiningBlock KPRankOneTameSphericalFactor
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

theorem good_compact_le_full (q : KPFinitePlace F) (hq : q ∉ C.exceptional) :
    ((C.canonical q).iwasawa.compact.toOpenSubgroup :
      Subgroup (ActualCover F R.A.zeta12 R.A.primitive_zeta12 q)) ≤
        (fullCompact R P C q).compact.toOpenSubgroup := by
  obtain ⟨ht, hc⟩ := C.actual_compact q hq
  rw [hc, fullCompact_eq R P C q]
  rintro g ⟨k, rfl⟩
  change KPPGLLocalCover.projection F R.A.zeta12 R.A.primitive_zeta12 (.inr q) _ ∈
    KPRankOneCartanGeometry.K0 F q
  rw [actualGoodCompactSplit, MonoidHom.comp_apply,
    KPPGLLocalCover.projection_coverQuotient, KPGoodCompactSplitting.projection_kStar]
  exact ⟨k, rfl⟩

theorem good_forwardAbs_eq (q : KPFinitePlace F) (hq : q ∉ C.exceptional)
    (g : ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) :
    LocalCompactChange.forwardAbs F R.A.zeta12 R.A.primitive_zeta12 q
      (C.canonical q) (fullCompact R P C q) g =
    LocalCompactChange.forwardAbs F R.A.zeta12 R.A.primitive_zeta12 q
      (C.canonical q) (C.canonical q).iwasawa g := by
  let k := (C.canonical q).iwasawa.compactPart g
  let k' : (fullCompact R P C q).compact.toOpenSubgroup :=
    ⟨k.val, good_compact_le_full R P C q hq k.property⟩
  have h := LocalCompactChange.forwardAbs_factorization F R.A.zeta12
    R.A.primitive_zeta12 q (C.canonical q) (fullCompact R P C q)
    ((C.canonical q).iwasawa.borelPart g) k'
  rw [← (C.canonical q).iwasawa.decomposition g] at h
  exact h

def exteriorProfile (q : KPFinitePlace F) :
    compactPicture (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus :=
  (compactTrivialization (C.canonical q).borel (C.polarization q)
    (C.canonical q).iwasawa .plus 0).symm (plusReference R N P C (.inr q))

theorem exteriorProfile_spherical (q : KPFinitePlace F)
    (hq : Sum.inr q ∉ bad R P C) :
    IsSphericalVector (LocalField F q) (C.canonical q).borel (C.polarization q)
      (C.canonical q).iwasawa .plus (exteriorProfile R N P C q) := by
  apply (is_spherical_vector_iff (LocalField F q) _ _ _ _ _).mpr
  refine ⟨?_, ?_⟩
  · apply (compact_level_identification (C.canonical q).borel (C.polarization q)
      (C.canonical q).iwasawa .plus (C.canonical q).iwasawa.compact le_rfl 0 _).mpr
    rw [exteriorProfile, LinearEquiv.apply_symm_apply,
      plusReference, dif_pos (finite_not_bad R P C q hq)]
    exact (normalized_section R N P C q (finite_not_bad R P C q hq)).choose_spec.1
  · change ((plusReference R N P C (.inr q)).val 1).val 1 = 1
    rw [plusReference_one R N P C q hq]
    exact (referenceGoodSpherical F R.A.zeta12 R.A.primitive_zeta12 P C q
      (finite_not_bad R P C q hq)).2.1

theorem exterior_parameter_input (q : KPFinitePlace F)
    (hq : Sum.inr q ∉ bad R P C) (z : ℂ)
    (g : ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) :
    (finiteParameterInput R N P C q (fullCompact R P C q) z
      (plusReference R N P C (.inr q))).val g =
    (compactTrivialization (C.canonical q).borel (C.polarization q)
      (C.canonical q).iwasawa .plus z (exteriorProfile R N P C q)).val g := by
  rw [finiteParameterInput_displacement,
    good_forwardAbs_eq R P C q (finite_not_bad R P C q hq)]
  conv_rhs => rw [FiniteDisplacement.compact_extension_displacement]
  rw [exteriorProfile, LinearEquiv.apply_symm_apply]
  rfl

open _root_.DedekindZetaZeroFree.KPExceptionalRaw renaming root → root
open _root_.DedekindZetaZeroFree.KPLocalTameIntertwiningBlock renaming minus_fiber_fixed → minus_fiber_fixed
open _root_.DedekindZetaZeroFree.KPLocalTameIntertwiningBlock renaming compact_extension_value → compact_extension_value

theorem exterior_integer_integral (q : KPFinitePlace F)
    (hq : Sum.inr q ∉ bad R P C) (z : ℂ) (hz : convergenceHalfPlane .plus z)
    (t : actualTorus F R.A.zeta12 R.A.primitive_zeta12 q) :
    (∫ x : LocalField F q,
      ((compactTrivialization (C.canonical q).borel (C.polarization q)
        (C.canonical q).iwasawa .plus z (exteriorProfile R N P C q)).val
          ((C.canonical q).borel.liftedW⁻¹ *
            (C.canonical q).borel.upperRoot (Multiplicative.ofAdd x) * 1)).val t
      ∂integerHaar R N q) =
    forwardFactor (LocalField F q) (integerHaar R N q) z * (reference R P C (.inr q)).val t := by
  have hcq := finite_not_bad R P C q hq
  obtain ⟨ht, hcompact⟩ := C.actual_compact q hcq
  obtain ⟨hw, hn⟩ := kernel_generators_mem_of_actual_compact F R.A.zeta12
    R.A.primitive_zeta12 q (C.canonical q) ht hcompact
  have hcoord := negative_shell_iwasawa_coordinate F R.A.zeta12 R.A.primitive_zeta12
    q (C.canonical q) hw hn
  let φp := exteriorProfile R N P C q
  have hp := exteriorProfile_spherical R N P C q hq
  have hzero := tame_spherical_zero_shells_of_actual_compact F R.A.zeta12
    R.A.primitive_zeta12 q (C.canonical q) (C.polarization q)
    (integerHaar R N q) (integerHaar_integer R N q) ht hcompact φp hp
  obtain ⟨ξ, _, hξ⟩ := root F R.A.zeta12 R.A.primitive_zeta12 q
  have hc := spherical_scalar_of_cubic_shell_integrals F R.A.zeta12 R.A.primitive_zeta12
    q (C.canonical q) (C.polarization q) (integerHaar R N q) (integerHaar_integer R N q) φp hp
    (fun u _ => spherical_integer_ball_integral (LocalField F q)
      (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa
      (integerHaar R N q) φp hp hw hn u)
    (fun u _ n => spherical_shell_integral_deformation (LocalField F q)
      (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa
      (integerHaar R N q) φp hcoord hzero u n)
  have hW := compact_torus_weyl_stable (LocalField F q)
    (C.canonical q).borel (C.canonical q).iwasawa hw
  obtain ⟨φm, hm⟩ := exists_minus_spherical_vector (LocalField F q)
    (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa (C.unramified q hcq) hW
  have hch := FourierContinuation.CurrentSphericalReduction.actual_spherical_chamber F R.A.zeta12
    R.A.primitive_zeta12 q (C.canonical q) (C.polarization q)
    (integerHaar R N q) (integerHaar_integer R N q) (C.unramified q hcq) hW φp φm hp hm hc
  have hv := hch z hz 1 t
  have hmval : φm.val 1 = reference R P C (.inr q) :=
    (referenceGoodSpherical F R.A.zeta12 R.A.primitive_zeta12 P C q hcq).2.2 _
      (minus_fiber_fixed (LocalField F q) (C.canonical q).borel (C.polarization q)
        (C.canonical q).iwasawa hW φm
        ((is_spherical_vector_iff (LocalField F q) _ _ _ _ _).mp hm).1)
      ((is_spherical_vector_iff (LocalField F q) _ _ _ _ _).mp hm).2
  have he := compact_extension_value (LocalField F q) (C.canonical q).borel
    (C.polarization q) (C.canonical q).iwasawa .minus (-z) φm 1
  simp only [Subgroup.coe_one] at he
  rw [he, hmval] at hv
  exact hv

theorem exterior_arithmetic_integral (q : KPFinitePlace F)
    (hq : Sum.inr q ∉ bad R P C) (z : ℂ) (hz : z ∈ KPContinuation.spectralDomain)
    (t : actualTorus F R.A.zeta12 R.A.primitive_zeta12 q) :
    Integrable (fun x : LocalField F q =>
      ((finiteParameterInput R N P C q (fullCompact R P C q) z
        (plusReference R N P C (.inr q))).val
          ((C.canonical q).borel.liftedW⁻¹ *
            (C.canonical q).borel.upperRoot (Multiplicative.ofAdd x) * 1)).val t)
      (arithmeticRootMeasure R N (.inr q)) ∧
    (∫ x : LocalField F q,
      ((finiteParameterInput R N P C q (fullCompact R P C q) z
        (plusReference R N P C (.inr q))).val
          ((C.canonical q).borel.liftedW⁻¹ *
            (C.canonical q).borel.upperRoot (Multiplicative.ofAdd x) * 1)).val t
      ∂arithmeticRootMeasure R N (.inr q)) =
    (arithmeticRootScale R (.inr q) : ℂ) *
      forwardFactor (LocalField F q) (integerHaar R N q) z * (reference R P C (.inr q)).val t := by
  have hz' : convergenceHalfPlane .plus z := by
    simpa [convergenceHalfPlane, KPContinuation.spectralDomain, neg_div] using hz
  simp_rw [exterior_parameter_input R N P C q hq]
  rw [arithmeticRootMeasure_eq R N (imageData R N P C) (.inr q)]
  have hi := actualCanonicalContinued_integrable F q R.A.zeta12 R.A.primitive_zeta12
    (C.canonical q) (C.polarization q) (integerHaar R N q) (integerHaar_integer R N q)
    .plus z hz'
    (compactTrivialization (C.canonical q).borel (C.polarization q)
      (C.canonical q).iwasawa .plus z (exteriorProfile R N P C q)) 1 t
  refine ⟨hi.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal (arithmeticRootScale_pos R (.inr q)).le]
  change (arithmeticRootScale R (.inr q) : ℂ) * (∫ x : LocalField F q,
    ((compactTrivialization (C.canonical q).borel (C.polarization q)
      (C.canonical q).iwasawa .plus z (exteriorProfile R N P C q)).val
        ((C.canonical q).borel.liftedW⁻¹ *
          (C.canonical q).borel.upperRoot (Multiplicative.ofAdd x) * 1)).val t
      ∂integerHaar R N q) = _
  rw [exterior_integer_integral R N P C q hq z hz' t]
  ring

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ExteriorFactors.IntegralEulerEnlargement
section







noncomputable section
open scoped Classical NumberField TensorProduct BigOperators
open NumberField MeasureTheory ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages KPLocalPrincipalSeries KPLocalExceptionalConstruction
open KPRankOneShellContinuation KPRankOneShellRepair KPRankOneTameSphericalFactor
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

theorem parameterOutput_exterior_one (q : KPFinitePlace F)
    (hq : Sum.inr q ∉ bad R P C) (z : ℂ) (hz : z ∈ KPContinuation.spectralDomain) :
    parameterOutput R N P C (fullCompact R P C) (.inr q) 1 z
      (plusReference R N P C (.inr q)) =
    ((arithmeticRootScale R (.inr q) : ℂ) *
      forwardFactor (LocalField F q) (integerHaar R N q) z) • reference R P C (.inr q) := by
  apply (inducingCoordinates R P C (.inr q)).injective
  funext j
  rw [← parameterKernel_integral R N P C (fullCompact R P C) (.inr q) 1 z hz]
  have hi := (exterior_arithmetic_integral R N P C q hq z hz
    (Function.surjInv (QuotientGroup.mk'_surjective
      ((C.polarization q).L.comap (C.canonical q).heisenberg.π)) j)).2
  simpa only [parameterKernel, inducingCoordinates, map_one, map_smul,
    Pi.smul_apply, smul_eq_mul]

def exteriorFactor (z : ℂ) : KPHilbert.Place F → ℂ
  | .inl _ => 1
  | .inr q => (arithmeticRootScale R (.inr q) : ℂ) *
      forwardFactor (LocalField F q) (integerHaar R N q) z

theorem parameterOutput_exterior (p : KPHilbert.Place F)
    (hp : p ∉ bad R P C) (z : ℂ) (hz : z ∈ KPContinuation.spectralDomain) :
    parameterOutput R N P C (fullCompact R P C) p 1 z (plusReference R N P C p) =
      exteriorFactor R N z p • reference R P C p := by
  cases p with
  | inl w => exact False.elim (hp (arch_bad R P C w))
  | inr q => exact parameterOutput_exterior_one R N P C q hp z hz

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ExteriorFactors.CompactParameterIntegrals
section






noncomputable section
open scoped Classical NumberField TensorProduct BigOperators
open NumberField MeasureTheory ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages KPLocalPrincipalSeries KPLocalExceptionalConstruction
open KPRankOneShellContinuation KPRankOneShellRepair KPRankOneTameSphericalFactor
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

theorem exterior_parameter_compact (q : KPFinitePlace F)
    (hq : Sum.inr q ∉ bad R P C) (z : ℂ)
    (g : ActualCover F R.A.zeta12 R.A.primitive_zeta12 q)
    (k : (C.canonical q).iwasawa.compact.toOpenSubgroup) :
    (finiteParameterInput R N P C q (fullCompact R P C q) z
      (plusReference R N P C (.inr q))).val (g * k.val) =
    (finiteParameterInput R N P C q (fullCompact R P C q) z
      (plusReference R N P C (.inr q))).val g := by
  rw [exterior_parameter_input R N P C q hq, exterior_parameter_input R N P C q hq]
  exact congrArg (fun f : sectionSpace (C.canonical q).borel (C.polarization q) .plus z => f.val g)
    ((exteriorProfile_spherical R N P C q hq).2 z k)

theorem parameterKernel_exterior_compact (q : KPFinitePlace F)
    (hq : Sum.inr q ∉ bad R P C)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (.inr q))
    (ha : KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) a ∈
      (C.canonical q).iwasawa.compact.toOpenSubgroup)
    (z : ℂ) (x : RootPoint R (.inr q)) :
    parameterKernel R N P C (fullCompact R P C) (.inr q) a z x (plusReference R N P C (.inr q)) =
    parameterKernel R N P C (fullCompact R P C) (.inr q) 1 z x (plusReference R N P C (.inr q)) := by
  have h := exterior_parameter_compact R N P C q hq z
    ((C.canonical q).borel.liftedW⁻¹ * (C.canonical q).borel.upperRoot (Multiplicative.ofAdd x))
    ⟨_, ha⟩
  simpa only [parameterKernel, LinearMap.coe_mk, AddHom.coe_mk, map_one, mul_one] using h

theorem parameterOutput_exterior_compact (q : KPFinitePlace F)
    (hq : Sum.inr q ∉ bad R P C)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (.inr q))
    (ha : KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) a ∈
      (C.canonical q).iwasawa.compact.toOpenSubgroup)
    (z : ℂ) (hz : z ∈ KPContinuation.spectralDomain) :
    parameterOutput R N P C (fullCompact R P C) (.inr q) a z (plusReference R N P C (.inr q)) =
    exteriorFactor R N z (.inr q) • reference R P C (.inr q) := by
  rw [← parameterOutput_exterior R N P C (.inr q) hq z hz]
  apply (inducingCoordinates R P C (.inr q)).injective
  funext j
  rw [← parameterKernel_integral R N P C (fullCompact R P C) (.inr q) a z hz,
    ← parameterKernel_integral R N P C (fullCompact R P C) (.inr q) 1 z hz]
  simp_rw [parameterKernel_exterior_compact R N P C q hq a ha]

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Tensors.CompactInvariance
section






noncomputable section
open scoped Classical NumberField TensorProduct BigOperators
open NumberField MeasureTheory ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages KPLocalPrincipalSeries KPLocalExceptionalConstruction
open KPRankOneShellContinuation KPRankOneShellRepair KPRankOneTameSphericalFactor
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

theorem parameterStage_compact_euler_enlargement
    (s t : RestrictedTensorSimple.Level (bad R P C)) (hst : s ≤ t)
    (a : Raw R)
    (ha : ∀ q : KPFinitePlace F, Sum.inr q ∈ t.val → Sum.inr q ∉ s.val →
      KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) (a (.inr q)) ∈
        (C.canonical q).iwasawa.compact.toOpenSubgroup)
    (z : ℂ) (hz : z ∈ KPContinuation.spectralDomain)
    (y : RestrictedTensorSimple.Stage (Plus R N P C) s.val) :
    parameterStage R N P C (fullCompact R P C) t a z
      (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
        (bad R P C) s t hst y) =
    (∏ p ∈ t.val \ s.val, exteriorFactor R N z p) •
      parameterStage R N P C (fullCompact R P C) s a z y := by
  let A := parameterOutput R N P C (fullCompact R P C)
  have hA (p : KPHilbert.Place F) (hpt : p ∈ t.val) (hps : p ∉ s.val) :
      A p (a p) z (plusReference R N P C p) =
        exteriorFactor R N z p • reference R P C p := by
    cases p with
    | inl w => exact False.elim (hps (s.property (arch_bad R P C w)))
    | inr q =>
      exact parameterOutput_exterior_compact R N P C q
        (fun h => hps (s.property h)) (a (.inr q)) (ha q hpt hps) z hz
  have hv := congrArg (comparisonSmooth R P C)
    (euler_core_insertion (Plus R N P C) (Fiber R P C)
      (plusReference R N P C) (reference R P C) (bad R P C) s t hst
      (fun p => A p (a p) z) (exteriorFactor R N z) hA y)
  simpa only [parameterStage, LinearMap.comp_apply, map_smul] using hv

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.GlobalScalarEvaluation
section






noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open NumberField MomentSources KPGlobalTorusFiniteStages FaithfulSource.RepairedInducing ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

theorem scalar_raw (x : PlusCore R N P C) (g : Raw R) :
    scalarSourceEvaluator R N P C x
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)) =
      LiteralSource.rawCoreInsertion R.A P C (coreEquiv R N P C x) g := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad R P C)) := ⟨⟨bad R P C, le_rfl⟩⟩
  obtain ⟨s, y, rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨u, hu⟩ := exists_reference_stage R N P C g
  let t : RestrictedTensorSimple.Level (bad R P C) :=
    ⟨s.val ∪ u.val, s.property.trans Finset.subset_union_left⟩
  have hst : s ≤ t := Finset.subset_union_left
  have ht : ∀ p, p ∉ t.val → localValue R N P C p (g p)
      (plusReference R N P C p) = reference R P C p := by
    intro p hp
    exact hu p (fun h => hp (Finset.mem_union_right _ h))
  have he : RestrictedTensorSimple.stageInclusion (Plus R N P C)
      (plusReference R N P C) (bad R P C) t
      (RestrictedTensorSimple.transition _ _ _ s t hst y) =
      RestrictedTensorSimple.stageInclusion _ _ _ s y := Module.DirectLimit.of_f
  have h := scalar_stage_raw R N P C t
    (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C) (bad R P C) s t hst y) g ht
  rw [he] at h
  exact h

theorem scalar_eq (x : PlusCore R N P C) :
    scalarSourceEvaluator R N P C x =
      LiteralSource.quotientCoreEvaluator R.A P C (coreEquiv R N P C x) := by
  funext g
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g => exact scalar_raw R N P C x g

theorem sourceFlat_value_eq (x : PlusCore R N P C) (z : ℂ)
    (g : KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12) :
    (sourceFlat R N P C x).val z g =
      (LiteralSource.coreFlatInsertion R P C (coreEquiv R N P C x)).val z g := by
  change Complex.exp (z * (iwasawaLogHeight R g : ℂ)) * scalarSourceEvaluator R N P C x g =
    Complex.exp (z * (iwasawaLogHeight R g : ℂ)) *
      LiteralSource.quotientCoreEvaluator R.A P C (coreEquiv R N P C x) g
  rw [scalar_eq]

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.InverseTensorSlots
section









noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines.NativeStageSlot
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts KPCplxActualImage
open KPActualReflectionData.LiteralProductEvaluator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

def sourceEquiv : PrincipalSeries positiveParameter ≃L[ℂ] Theta (1 : ℂˣ) :=
  (standardIntertwiner_topological_image_isomorphism (1 : ℂˣ)).choose

theorem sourceEquiv_forward (f : PrincipalSeries positiveParameter) :
    sourceEquiv f = intertwinerToImage (1 : ℂˣ) f :=
  (standardIntertwiner_topological_image_isomorphism (1 : ℂˣ)).choose_spec.1 f

def inverse : PrincipalSeries negativeParameter →L[ℂ] PrincipalSeries positiveParameter :=
  sourceEquiv.symm.toContinuousLinearMap.comp
    ⟨(LinearMap.id : PrincipalSeries negativeParameter →ₗ[ℂ] _).codRestrict
      (imageSubmodule (1 : ℂˣ)) (by intro f; rw [imageSubmodule_eq_top]; trivial),
      continuous_id.subtype_mk _⟩

@[simp] theorem inverse_integral (f : PrincipalSeries positiveParameter) :
    inverse (KPCplxIntertwinerEigenvalues.standardIntertwiner (1 : ℂˣ) f) = f := by
  change sourceEquiv.symm (intertwinerToImage (1 : ℂˣ) f) = f
  rw [← sourceEquiv_forward, sourceEquiv.symm_apply_apply]

@[simp] theorem integral_inverse (f : PrincipalSeries negativeParameter) :
    KPCplxIntertwinerEigenvalues.standardIntertwiner (1 : ℂˣ) (inverse f) = f := by
  have h := congrArg Subtype.val (sourceEquiv.apply_symm_apply
    (⟨f, by rw [imageSubmodule_eq_top]; trivial⟩ : Theta (1 : ℂˣ)))
  rw [sourceEquiv_forward] at h
  exact h

theorem inverse_compact_bound (K : Set KPCplxCharacterHaar.ComplexGL2) (hK : IsCompact K) :
    ∃ orders : Finset ℕ, ∃ B : ℝ≥0, B ≠ 0 ∧
      ∀ (f : PrincipalSeries negativeParameter) (a : KPCplxCharacterHaar.ComplexGL2), a ∈ K →
        ‖(inverse f) a‖ ≤ B * (orders.sup (chartSeminorm negativeParameter)) f := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ev := KPActualReflectionData.LiteralProductPointBound.compactMatrixEvaluation
    positiveParameter K hK
  let Q : Seminorm ℂ (PrincipalSeries negativeParameter) :=
    (normSeminorm ℂ C(K, ℂ)).comp (ev.comp inverse.toLinearMap)
  have hQ : Continuous Q := continuous_norm.comp
    ((KPActualReflectionData.LiteralProductPointBound.compactMatrixEvaluation_continuous
      positiveParameter K hK).comp inverse.continuous)
  obtain ⟨orders, B, hB, hb⟩ := Seminorm.bound_of_continuous
    (show WithSeminorms (chartSeminorm negativeParameter) from ⟨rfl⟩) Q hQ
  exact ⟨orders, B, hB, fun f a ha =>
    ((ev (inverse f)).norm_coe_le_norm ⟨a, ha⟩).trans (hb f)⟩

end DedekindZetaZeroFree.FourierContinuation.ComplexLines.NativeStageSlot

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.HarmonicInverse
section






noncomputable section
open scoped Classical
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance : AddCommGroup complexCore := Submodule.addCommGroup complexCore
local instance : Module ℂ complexCore := Submodule.module complexCore
local instance : TopologicalSpace complexCore := instTopologicalSpaceSubtype

private theorem harmonic_preimage (ℓ : ℕ) (h : PrincipalSeries negativeParameter)
    (hh : h ∈ harmonicKType negativeParameter ℓ) :
    ∃ f : PrincipalSeries positiveParameter,
      f ∈ harmonicKType positiveParameter ℓ ∧ standardIntertwiner (1 : ℂˣ) f = h := by
  have hm : compactRestriction negativeParameter h ∈
      (harmonicKType positiveParameter ℓ).map (compactRestriction positiveParameter) := by
    rw [← (harmonicKType_compact_identification negativeParameter positiveParameter ℓ).2]
    exact ⟨h, hh, rfl⟩
  obtain ⟨u, hu, he⟩ := hm
  let a : ℂ := (eigenvalue (1 : ℂˣ) ℓ : ℂ)⁻¹
  have hn : (eigenvalue (1 : ℂˣ) ℓ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (eigenvalue_ne_zero (1 : ℂˣ) ℓ)
  refine ⟨a • u, (harmonicKType positiveParameter ℓ).smul_mem a hu, ?_⟩
  apply compactRestriction_injective negativeParameter
  rw [map_smul, map_smul, (standardIntertwiner_harmonic_eigenvalue (1 : ℂˣ) ℓ u hu).2,
    smul_smul]
  simp only [a, inv_mul_cancel₀ hn, one_smul]
  exact he

theorem harmonic_preimage_exists (v : complexCore) :
    ∃ f : KPLiteralTensor.harmonicPlus, standardIntertwiner (1 : ℂˣ) f.val = v.val := by
  have he : KPLiteralTensor.harmonicPlus.map (standardIntertwiner (1 : ℂˣ)).toLinearMap =
      ⨆ ℓ : ℕ, harmonicKType negativeParameter ℓ := by
    rw [KPLiteralTensor.harmonicPlus, Submodule.map_iSup]
    congr 1
    funext ℓ
    apply le_antisymm
    · rintro h ⟨f, hf, rfl⟩
      exact (standardIntertwiner_harmonic_eigenvalue (1 : ℂˣ) ℓ f hf).1
    · intro h hh
      obtain ⟨f, hf, hfe⟩ := harmonic_preimage ℓ h hh
      exact ⟨f, hf, hfe⟩
  have hv : v.val ∈ KPLiteralTensor.harmonicPlus.map (standardIntertwiner (1 : ℂˣ)).toLinearMap := by
    rw [he]
    exact v.property.2
  obtain ⟨f, hf, hfe⟩ := hv
  exact ⟨⟨f,hf⟩, hfe⟩

theorem inverse_harmonic_mem (v : complexCore) :
    NativeStageSlot.inverse v.val ∈ KPLiteralTensor.harmonicPlus := by
  obtain ⟨f, hf⟩ := harmonic_preimage_exists v
  rw [← hf, NativeStageSlot.inverse_integral]
  exact f.property

def harmonicInverse : complexCore →ₗ[ℂ] KPLiteralTensor.harmonicPlus :=
  (NativeStageSlot.inverse.toLinearMap.comp complexCore.subtype).codRestrict
    KPLiteralTensor.harmonicPlus inverse_harmonic_mem

@[simp] theorem harmonicInverse_val (v : complexCore) :
    (harmonicInverse v).val = NativeStageSlot.inverse v.val := rfl

@[simp] theorem harmonicInverse_pin (v : complexCore) :
    standardIntertwiner (1 : ℂˣ) (harmonicInverse v).val = v.val :=
  NativeStageSlot.integral_inverse v.val

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Complex.TensorMatrixSlots
section








noncomputable section
open scoped Classical NumberField Topology NNReal BigOperators
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines.CanonicalStageSlot
open KPGlobalTorusFiniteStages KPGlobalResidualConstruction
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar
open PrincipalOfKP.ResidueCoreBridge.CanonicalBinding
open NativeStageSlot
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
local notation "Raw" => KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ
abbrev bad : Finset (KPHilbert.Place F) :=
  ScalarAbsorption.fullBad (A := InfinitePlace F) (Q := KPFinitePlace F) C.exceptional

abbrev Plus : KPHilbert.Place F → Type
  | Sum.inl _ => KPLiteralTensor.harmonicPlus
  | Sum.inr q => KPLocalPrincipalSeries.sectionSpace (C.canonical q).borel (C.polarization q) .plus 0

instance plusAdd (v : KPHilbert.Place F) : AddCommGroup (Plus A P C v) := by
  cases v <;> dsimp [Plus] <;> infer_instance
instance plusModule (v : KPHilbert.Place F) : Module ℂ (Plus A P C v) := by
  cases v <;> dsimp [Plus] <;> infer_instance

def matrix (w : InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) : ComplexGL2 :=
  Matrix.GeneralLinearGroup.map
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).toRingHom g.g

variable (s : RestrictedTensorSimple.Level (bad A P C))
variable (x : ∀ j : s.val, Plus A P C j.val)
variable (g : KPAdelicCoverRestrictedProduct.RestrictedCover F A.zeta12 A.primitive_zeta12)

def finiteTuple (x : ∀ j : s.val, Plus A P C j.val)
    (g : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) (q : s.val.toRight) : LocalFiber F ζ hζ P C q.val :=
  (x ⟨Sum.inr q.val, Finset.mem_toRight.mp q.property⟩).val
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) (g (Sum.inr q.val)))

def finiteFiber (x : ∀ j : s.val, Plus A P C j.val)
    (g : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) : KPGlobalTorusPeriodizationInverse.ProductUnitary F ζ hζ P :=
  EisensteinReferenceSections.SourceTensor.realization F ζ hζ P C
    (RestrictedTensorSimple.stageInclusion (LocalFiber F ζ hζ P C)
      (localReference F ζ hζ P C) C.exceptional (ScalarAbsorption.rightLevel C.exceptional s)
      (PiTensorProduct.tprod ℂ (finiteTuple A P C s x g)))

def finiteScalar : ℂ :=
  (productUnitaryToRational F ζ hζ P (finiteFiber A P C s x g)).val.val 1

def archComplement (w : InfinitePlace F) : ℂ :=
  ∏ j : s.val, match j with
    | ⟨Sum.inl u, hu⟩ => if u = w then 1 else
        (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (g (Sum.inl u)).epsilon : ℂ) *
          (x ⟨Sum.inl u, hu⟩).val (matrix A u (g (Sum.inl u)))
    | ⟨Sum.inr _, _⟩ => 1

def coefficient (w : InfinitePlace F) : ℂ :=
  archComplement A P C s x g w * finiteScalar A P C s x g *
    (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (g (Sum.inl w)).epsilon : ℂ)

def positive (w : InfinitePlace F) : PrincipalSeries positiveParameter →L[ℂ] ℂ :=
  (coefficient A P C s x g w) •
    ⟨{ toFun := fun f => f (matrix A w (g (Sum.inl w)))
       map_add' := by intros; rfl
       map_smul' := by intros; rfl },
     KPCplxHarmonicExtraction.principalSeries_evaluation_continuous
       positiveParameter (matrix A w (g (Sum.inl w)))⟩

def negative (w : InfinitePlace F) : PrincipalSeries negativeParameter →L[ℂ] ℂ :=
  (positive A P C s x g w).comp inverse

@[simp] theorem negative_apply (w : InfinitePlace F) (f : PrincipalSeries negativeParameter) :
    negative A P C s x g w f =
      coefficient A P C s x g w * (inverse f) (matrix A w (g (Sum.inl w))) := rfl

theorem negative_integral (w : InfinitePlace F) (f : KPLiteralTensor.harmonicPlus) :
    negative A P C s x g w
      (KPCplxIntertwinerEigenvalues.standardIntertwiner (1 : ℂˣ) f.val) =
      coefficient A P C s x g w * f.val (matrix A w (g (Sum.inl w))) := by
  rw [negative_apply, inverse_integral]

def matrixSlot (w : InfinitePlace F) (a : ComplexGL2) :
    PrincipalSeries negativeParameter →ₗ[ℂ] ℂ where
  toFun f := coefficient A P C s x g w * (inverse f) (matrix A w (g (Sum.inl w)) * a)
  map_add' := by intro f h; simp [mul_add]
  map_smul' := by intro c f; simp [mul_left_comm]

end DedekindZetaZeroFree.FourierContinuation.ComplexLines.CanonicalStageSlot

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Complex.NegativeSlotCompactBounds
section







noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField Filter
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines.CanonicalStageSlot
open KPGlobalTorusFiniteStages KPGlobalResidualConstruction
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 8000000
set_option diagnostics true
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
local notation "Raw" => KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ
variable (s : RestrictedTensorSimple.Level (bad A P C))
variable (x : ∀ j : s.val, Plus A P C j.val)

theorem finiteSection_locallyConstant (q : KPFinitePlace F)
    (f : Plus A P C (Sum.inr q)) : IsLocallyConstant f.val := by
  obtain ⟨J, hJ⟩ := f.property.2
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hc : Continuous (fun y : KPLocalExceptionalConstruction.ActualCover F ζ hζ q => g⁻¹ * y) :=
    continuous_const.mul continuous_id
  have hm : ∀ᶠ y in nhds g, g⁻¹ * y ∈ J :=
    hc.continuousAt.preimage_mem_nhds (by simpa using J.isOpen.mem_nhds J.one_mem)
  filter_upwards [hm] with y hy
  have he := congrFun (hJ (g⁻¹ * y) hy) g
  simpa [KPLocalPrincipalSeries.vectorRightTranslation] using he

theorem finiteTuple_locallyConstant : IsLocallyConstant (finiteTuple A P C s x) := by
  have hl (q : s.val.toRight) : IsLocallyConstant
      (fun g : Raw => finiteTuple A P C s x g q) := by
    exact (finiteSection_locallyConstant A P C q.val
      (x ⟨Sum.inr q.val, Finset.mem_toRight.mp q.property⟩)).comp_continuous
        (QuotientGroup.continuous_mk.comp (RestrictedProduct.continuous_eval _))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hq : ∀ q : s.val.toRight, ∀ᶠ h in nhds g,
      finiteTuple A P C s x h q = finiteTuple A P C s x g q := by
    intro q
    have h := hl q
    rw [IsLocallyConstant.iff_eventually_eq] at h
    exact h g
  filter_upwards [Filter.eventually_all.mpr hq] with h hh
  exact funext hh

theorem finiteScalar_locallyConstant : IsLocallyConstant
    (fun g : Raw => finiteScalar A P C s x g) := by
  let L := fun y : ∀ q : s.val.toRight, LocalFiber F ζ hζ P C q.val =>
    (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P
      (EisensteinReferenceSections.SourceTensor.realization F ζ hζ P C
        (RestrictedTensorSimple.stageInclusion (LocalFiber F ζ hζ P C)
          (localReference F ζ hζ P C) C.exceptional (ScalarAbsorption.rightLevel C.exceptional s)
          (PiTensorProduct.tprod ℂ y)))).val.val 1
  exact (finiteTuple_locallyConstant A P C s x).comp L

theorem matrix_continuous (w : InfinitePlace F) : Continuous (matrix A w) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  have hc : Continuous (KPLocalChartTopology.complexCoordinates F ζ hζ w) :=
    continuous_induced_dom
  have hg : Continuous (fun g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) => g.g) :=
    continuous_fst.comp hc
  have he := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (A.complex_place w)).continuous
  apply Units.continuous_iff.mpr
  constructor
  · have hv := Units.continuous_val.comp hg
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    exact he.comp ((continuous_apply j).comp ((continuous_apply i).comp hv))
  · have hv := Units.continuous_coe_inv.comp hg
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    exact he.comp ((continuous_apply j).comp ((continuous_apply i).comp hv))

theorem phase_continuous (w : InfinitePlace F) : Continuous
    (fun g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) =>
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ g.epsilon : ℂ)) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  have hc : Continuous (KPLocalChartTopology.complexCoordinates F ζ hζ w) :=
    continuous_induced_dom
  exact (continuous_of_discreteTopology : Continuous (fun e : rootsOfUnity 3 F =>
    (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ e : ℂ))).comp (continuous_snd.comp hc)

theorem archComplement_continuous (w : InfinitePlace F) : Continuous
    (fun g : Raw => archComplement A P C s x g w) := by
  apply continuous_finsetProd
  intro j _
  rcases j with ⟨j, hj⟩
  cases j with
  | inr q => exact continuous_const
  | inl u =>
    by_cases hu : u = w
    · simp only [archComplement, hu, if_true]
      exact continuous_const
    · simp only [if_neg hu]
      exact ((phase_continuous A u).comp (RestrictedProduct.continuous_eval _)).mul
        ((EisensteinReferenceSections.SourceContinuity.principal_continuous positiveParameter (x ⟨Sum.inl u,hj⟩).val).comp
          ((matrix_continuous A u).comp (RestrictedProduct.continuous_eval _)))

theorem coefficient_continuous (w : InfinitePlace F) : Continuous
    (fun g : Raw => coefficient A P C s x g w) := by
  change Continuous (fun g : Raw => archComplement A P C s x g w * finiteScalar A P C s x g *
    (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (g (Sum.inl w)).epsilon : ℂ))
  exact ((archComplement_continuous A P C s x w).mul
    (finiteScalar_locallyConstant A P C s x).continuous).mul
      ((phase_continuous A w).comp (RestrictedProduct.continuous_eval _))

theorem negative_raw_joint (w : InfinitePlace F) : Continuous
    (fun p : PrincipalSeries negativeParameter × Raw => negative A P C s x p.2 w p.1) := by
  have harg : Continuous (fun p : PrincipalSeries negativeParameter × Raw =>
      (NativeStageSlot.inverse p.1, matrix A w (p.2 (Sum.inl w)))) :=
    (NativeStageSlot.inverse.continuous.comp continuous_fst).prodMk
      ((matrix_continuous A w).comp ((RestrictedProduct.continuous_eval _).comp continuous_snd))
  change Continuous (fun p : PrincipalSeries negativeParameter × Raw =>
    coefficient A P C s x p.2 w * (NativeStageSlot.inverse p.1) (matrix A w (p.2 (Sum.inl w))))
  exact ((coefficient_continuous A P C s x w).comp continuous_snd).mul
    ((KPActualReflectionData.LiteralProductPointBound.principalSeries_matrix_evaluation_joint
      positiveParameter).comp harg)

theorem negative_raw_compact_bound (w : InfinitePlace F) (K : Set Raw) (hK : IsCompact K) :
    ∃ orders : Finset ℕ, ∃ B : ℝ≥0, B ≠ 0 ∧
      ∀ (f : PrincipalSeries negativeParameter) (g : Raw), g ∈ K →
        ‖negative A P C s x g w f‖ ≤
          B * (orders.sup (chartSeminorm negativeParameter)) f := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (coefficient_continuous A P C s x w).continuousOn
  let d : ℝ≥0 := ⟨max 0 D, le_max_left _ _⟩
  let M : Raw → ComplexGL2 := fun g => matrix A w (g (Sum.inl w))
  have hM : Continuous M := (matrix_continuous A w).comp (RestrictedProduct.continuous_eval _)
  obtain ⟨orders, B, hB, hb⟩ := NativeStageSlot.inverse_compact_bound (M '' K) (hK.image hM)
  refine ⟨orders, (1 + d) * B, by positivity, ?_⟩
  intro f g hg
  rw [negative_apply, norm_mul]
  have hv := hb f (M g) (Set.mem_image_of_mem M hg)
  have hc : ‖coefficient A P C s x g w‖ ≤ d := (hD g hg).trans (le_max_right _ _)
  have h := mul_le_mul hc hv (norm_nonneg _) d.coe_nonneg
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
  change ‖coefficient A P C s x g w‖ * ‖(NativeStageSlot.inverse f) (M g)‖ ≤ _
  exact h.trans (by
    have hp := mul_nonneg B.coe_nonneg (apply_nonneg (orders.sup (chartSeminorm negativeParameter)) f)
    nlinarith only [hp])

end DedekindZetaZeroFree.FourierContinuation.ComplexLines.CanonicalStageSlot

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.CompactReferenceTails
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPAdelicCoverRestrictedProduct
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)

 def compactTailStage (E : Finset (KPFinitePlace F)) : Set (Raw A) :=
  {g | ∀ q, q ∉ E → g (Sum.inr q) ∈ finiteCompact F A.zeta12 A.primitive_zeta12 q}

private theorem compactTailStage_open (E : Finset (KPFinitePlace F)) :
    IsOpen (compactTailStage A E) := by
  have h := RestrictedProduct.isOpen_forall_imp_mem
    (R := fun v : KPHilbert.Place F => KPLocalCover.CubicGL2Raw F A.zeta12 A.primitive_zeta12 v)
    (A := fun v => (compact F A.zeta12 A.primitive_zeta12 v : Set _))
    (p := fun v => match v with | Sum.inl _ => False | Sum.inr q => q ∉ E)
    (compact_open F A.zeta12 A.primitive_zeta12)
  convert h using 1
  ext g
  constructor
  · intro hg v hv
    cases v with
    | inl w => exact hv.elim
    | inr q => exact hg q hv
  · intro hg q hq
    exact hg (Sum.inr q) hq

theorem exists_uniform_compact_tail (K : Set (Raw A)) (hK : IsCompact K) :
    ∃ E : Finset (KPFinitePlace F),
      ∀ g ∈ K, ∀ q, q ∉ E → g (Sum.inr q) ∈ finiteCompact F A.zeta12 A.primitive_zeta12 q := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (compactTailStage A)
    (compactTailStage_open A) (by
      intro g _
      have hf : {q : KPFinitePlace F | g (Sum.inr q) ∉ finiteCompact F A.zeta12 A.primitive_zeta12 q}.Finite :=
        (Filter.eventually_cofinite.mp g.2).preimage Sum.inr_injective.injOn
      refine Set.mem_iUnion.mpr ⟨hf.toFinset, ?_⟩
      intro q hq
      by_contra h
      exact hq (hf.mem_toFinset.mpr h))
  refine ⟨t.biUnion id, ?_⟩
  intro g hg q hq
  obtain ⟨E, hEt, hgE⟩ := Set.mem_iUnion₂.mp (ht hg)
  exact hgE q (fun h => hq (Finset.mem_biUnion.mpr ⟨E, hEt, h⟩))

theorem exists_compact_reference_stage
    (s : RestrictedTensorSimple.Level (bad A P C)) (K : Set (Raw A)) (hK : IsCompact K) :
    ∃ t : RestrictedTensorSimple.Level (bad A P C), s ≤ t ∧
      ∀ g ∈ K, ∀ v, v ∉ t.val →
        localValue A P C v (g v) (plusReference A P C v) = reference A P C v := by
  obtain ⟨E, hE⟩ := exists_uniform_compact_tail A K hK
  let B := (bad_finite F).toFinset
  let t : RestrictedTensorSimple.Level (bad A P C) :=
    ⟨s.val ∪ E.image Sum.inr ∪ B.image Sum.inr,
      s.property.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ⟨t, Finset.subset_union_left.trans Finset.subset_union_left, ?_⟩
  intro g hg v hv
  have hvs : v ∉ s.val := fun h => hv ((Finset.subset_union_left.trans Finset.subset_union_left) h)
  cases v with
  | inl w =>
    have hb : Sum.inl w ∈ bad A P C := by simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad]
    exact False.elim (hvs (s.property hb))
  | inr q =>
    have hqE : q ∉ E := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨q, h, rfl⟩)))
    have hqB : ¬ Bad F q := fun h => hv (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨q, (bad_finite F).mem_toFinset.mpr h, rfl⟩))
    have hqC : q ∉ C.exceptional := by
      intro h
      exact hvs (s.property (by simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad, h]))
    have hc := hE g hg q hqE
    simp only [finiteCompact, dite_eq_right hqB, MonoidHom.mem_range] at hc
    obtain ⟨k, hk⟩ := hc
    rw [← hk]
    exact plusReference_compact_value A P C q hqC k

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Complex.NegativeSlotChartJets
section







noncomputable section
open scoped Classical NumberField Topology NNReal BigOperators Matrix.Norms.Elementwise ContDiff
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines.CanonicalStageSlot
open KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPLiteralChamber
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
local notation "Raw" => KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ
variable (s : RestrictedTensorSimple.Level (bad A P C))
variable (x : ∀ j : s.val, Plus A P C j.val) (g : Raw)

theorem matrix_sectionTuple (w : InfinitePlace F) (a : InfinitePlace F → ComplexGL2) :
    matrix A w (sectionTuple F ζ hζ a (Sum.inl w)) = a w := by
  unfold matrix sectionTuple
  change Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _ (a w)) = a w
  apply Units.ext
  ext i j
  simp [Matrix.GeneralLinearGroup.map]

theorem matrix_shift (g : Raw) (w : InfinitePlace F) (a : InfinitePlace F → ComplexGL2) :
    matrix A w ((g * sectionTuple F ζ hζ a) (Sum.inl w)) =
      matrix A w (g (Sum.inl w)) * a w := by
  change matrix A w (g (Sum.inl w) * sectionTuple F ζ hζ a (Sum.inl w)) = _
  unfold matrix
  change Matrix.GeneralLinearGroup.map _ ((g (Sum.inl w)).g *
    (sectionTuple F ζ hζ a (Sum.inl w)).g) = _
  rw [map_mul]
  change _ * matrix A w (sectionTuple F ζ hζ a (Sum.inl w)) = _
  rw [matrix_sectionTuple]

theorem phase_shift (g : Raw) (w : InfinitePlace F) (a : InfinitePlace F → ComplexGL2) :
    ((g * sectionTuple F ζ hζ a) (Sum.inl w)).epsilon = (g (Sum.inl w)).epsilon := by
  change (g (Sum.inl w)).epsilon * 1 * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) _ _ = _
  rw [KPLocalChartTopology.complex_sigmaTwo_eq_one]
  simp

theorem finiteTuple_shift (g : Raw) (a : InfinitePlace F → ComplexGL2) :
    finiteTuple A P C s x (g * sectionTuple F ζ hζ a) = finiteTuple A P C s x g := by
  funext q
  have he : (g * sectionTuple F ζ hζ a) (Sum.inr q.val) = g (Sum.inr q.val) := by
    change g (Sum.inr q.val) * 1 = _
    exact mul_one _
  simp only [finiteTuple, he]

theorem finiteScalar_shift (g : Raw) (a : InfinitePlace F → ComplexGL2) :
    finiteScalar A P C s x (g * sectionTuple F ζ hζ a) = finiteScalar A P C s x g := by
  unfold finiteScalar finiteFiber
  rw [finiteTuple_shift]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem principal_matrix_comp_smooth (U : Set E) (f : PrincipalSeries positiveParameter)
    (a : E → ComplexGL2)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (a z).val) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => f (a z)) U := by
  have hf := ((principalSeries_mem_iff _ f).mp f.property).2
  apply (hf.comp ha (fun z _ => Matrix.GeneralLinearGroup.det_ne_zero (a z))).congr
  intro z hz
  change f (a z) = matrixFunction f (a z)
  simp only [matrixFunction, dif_pos (Matrix.GeneralLinearGroup.det_ne_zero (a z))]
  exact congrArg (fun b : ComplexGL2 => f b) (Units.ext rfl)

theorem matrix_mul_comp_smooth (U : Set E) (M : ComplexGL2) (a : E → ComplexGL2)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (a z).val) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (M * a z).val) U := by
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M.val * (a z).val) U
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  apply ContDiffOn.sum
  intro k hk
  exact contDiffOn_const.mul ((contDiffOn_pi.mp (contDiffOn_pi.mp ha k)) j)

theorem coefficient_shift_smooth (g : Raw) (w : InfinitePlace F) (U : Set E)
    (a : InfinitePlace F → E → ComplexGL2)
    (ha : ∀ u, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (a u z).val) U) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => coefficient A P C s x (g * sectionTuple F ζ hζ (fun u => a u z)) w) U := by
  simp only [coefficient, finiteScalar_shift, phase_shift]
  apply ContDiffOn.mul _ contDiffOn_const
  apply ContDiffOn.mul _ contDiffOn_const
  apply contDiffOn_prod
  intro j _
  rcases j with ⟨j, hj⟩
  cases j with
  | inr q => exact contDiffOn_const
  | inl u =>
    by_cases hu : u = w
    · simp only [archComplement, hu, if_true]
      exact contDiffOn_const
    · simp only [archComplement, if_neg hu, phase_shift, matrix_shift]
      exact contDiffOn_const.mul (principal_matrix_comp_smooth U (x ⟨Sum.inl u, hj⟩).val
        (fun z => matrix A u (g (Sum.inl u)) * a u z)
        (matrix_mul_comp_smooth U _ _ (ha u)))

theorem negative_shift_smooth (g : Raw) (w : InfinitePlace F) (U : Set E)
    (a : InfinitePlace F → E → ComplexGL2)
    (ha : ∀ u, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (a u z).val) U)
    (f : PrincipalSeries negativeParameter) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z =>
      negative A P C s x (g * sectionTuple F ζ hζ (fun u => a u z)) w f) U := by
  simp only [negative_apply, matrix_shift]
  exact (coefficient_shift_smooth A P C s x g w U a ha).mul
    (principal_matrix_comp_smooth U (NativeStageSlot.inverse f) _
      (matrix_mul_comp_smooth U _ _ (ha w)))

end DedekindZetaZeroFree.FourierContinuation.ComplexLines.CanonicalStageSlot

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Complex.NegativeSlotTensorEvaluation
section







noncomputable section
open scoped Classical NumberField Topology NNReal BigOperators
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines.CanonicalStageSlot
open KPGlobalTorusFiniteStages KPGlobalResidualConstruction
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar
open PrincipalOfKP.ResidueCoreBridge.CanonicalBinding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option diagnostics true
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
local notation "Raw" => KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ
local notation "V" => ScalarAbsorption.FullV (LocalFiber F ζ hζ P C)
local notation "e" => ScalarAbsorption.fullReference (LocalFiber F ζ hζ P C) (localReference F ζ hζ P C)

def inducingValue (v : KPHilbert.Place F) (f : Plus A P C v)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ v) : V v :=
  match v with
  | Sum.inl w => (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ g.epsilon : ℂ) *
      f.val (matrix A w g)
  | Sum.inr q => f.val (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g)

def tensorValue (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g : Raw) : ℂ :=
  (productUnitaryToRational F ζ hζ P
    (EisensteinReferenceSections.SourceTensor.realization F ζ hζ P C
      (ScalarAbsorption.absorb (LocalFiber F ζ hζ P C) (localReference F ζ hζ P C) C.exceptional
        (RestrictedTensorSimple.stageInclusion V e (bad A P C) s
          (PiTensorProduct.tprod ℂ (fun j => inducingValue A P C j.val (x j) (g j.val))))))).val.val 1

theorem tensorValue_formula (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g : Raw) :
    tensorValue A P C s x g =
      (∏ w : s.val.toLeft,
        (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (g (Sum.inl w.val)).epsilon : ℂ) *
          (x ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩).val
            (matrix A w.val (g (Sum.inl w.val)))) * finiteScalar A P C s x g := by
  unfold tensorValue
  rw [ScalarAbsorption.absorb_stage, ScalarAbsorption.stageEquiv_pure,
    map_smul, map_smul, map_smul]
  rfl

theorem tensorValue_shared (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g : Raw) :
    tensorValue A P C s x g =
      LiteralSource.rawStageInsertion A P C s (PiTensorProduct.tprod ℂ x) g := by
  rw [LiteralSource.rawStageInsertion_pure, LiteralSource.comparison_stage,
    ScalarAbsorption.stageEquiv_pure]
  simp only [map_smul]
  rw [LiteralSource.finiteTensorMap_stage]
  unfold tensorValue
  rw [ScalarAbsorption.absorb_stage, ScalarAbsorption.stageEquiv_pure]
  simp only [map_smul]
  rw [EisensteinReferenceSections.SourceTensor.realization_stage]
  rfl

 def stageSplit (s : Finset (KPHilbert.Place F)) : s ≃ s.toLeft ⊕ s.toRight where
  toFun j := match j with
    | ⟨Sum.inl w, hw⟩ => Sum.inl ⟨w, Finset.mem_toLeft.mpr hw⟩
    | ⟨Sum.inr q, hq⟩ => Sum.inr ⟨q, Finset.mem_toRight.mpr hq⟩
  invFun j := match j with
    | Sum.inl w => ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩
    | Sum.inr q => ⟨Sum.inr q.val, Finset.mem_toRight.mp q.property⟩
  left_inv j := by rcases j with ⟨j, hj⟩; cases j <;> rfl
  right_inv j := by cases j <;> rfl

theorem archComplement_left (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g : Raw) (w : InfinitePlace F) :
    archComplement A P C s x g w = ∏ u : s.val.toLeft,
      if u.val = w then 1 else
        (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (g (Sum.inl u.val)).epsilon : ℂ) *
          (x ⟨Sum.inl u.val, Finset.mem_toLeft.mp u.property⟩).val
            (matrix A u.val (g (Sum.inl u.val))) := by
  unfold archComplement
  rw [← (stageSplit s.val).symm.prod_comp, Fintype.prod_sum_type]
  simp only [stageSplit, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk, Finset.prod_const_one,
    mul_one]

theorem finiteScalar_update (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g : Raw) (w : InfinitePlace F)
    (hw : Sum.inl w ∈ s.val) (f : KPLiteralTensor.harmonicPlus) :
    finiteScalar A P C s (Function.update x ⟨Sum.inl w, hw⟩ f) g =
      finiteScalar A P C s x g := by
  unfold finiteScalar finiteFiber
  congr 3

theorem negative_tensor_pin (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g : Raw) (w : InfinitePlace F)
    (hw : Sum.inl w ∈ s.val) (f : KPLiteralTensor.harmonicPlus) :
    negative A P C s x g w
      (KPCplxIntertwinerEigenvalues.standardIntertwiner (1 : ℂˣ) f.val) =
        tensorValue A P C s (Function.update x ⟨Sum.inl w, hw⟩ f) g := by
  rw [negative_integral, tensorValue_formula, finiteScalar_update,
    coefficient, archComplement_left]
  let i : s.val.toLeft := ⟨w, Finset.mem_toLeft.mpr hw⟩
  let b : s.val.toLeft → ℂ := fun u =>
    (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (g (Sum.inl u.val)).epsilon : ℂ) *
      (x ⟨Sum.inl u.val, Finset.mem_toLeft.mp u.property⟩).val
        (matrix A u.val (g (Sum.inl u.val)))
  have he : (fun u : s.val.toLeft =>
    (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (g (Sum.inl u.val)).epsilon : ℂ) *
      (Function.update x ⟨Sum.inl w, hw⟩ f ⟨Sum.inl u.val, Finset.mem_toLeft.mp u.property⟩).val
        (matrix A u.val (g (Sum.inl u.val)))) =
    Function.update b i
      ((KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (g (Sum.inl w)).epsilon : ℂ) *
        f.val (matrix A w (g (Sum.inl w)))) := by
    funext u
    by_cases hu : u = i
    · subst u
      simp [i]
    · have hv : u.val ≠ w := fun h => hu (Subtype.ext h)
      simp [Function.update_of_ne hu, b, Function.update_of_ne
        (show (⟨Sum.inl u.val, Finset.mem_toLeft.mp u.property⟩ : s.val) ≠ ⟨Sum.inl w, hw⟩
          from fun h => hv (Sum.inl.inj (congrArg Subtype.val h)))]
  rw [he, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  have hp : (∏ u : s.val.toLeft, if u.val = w then (1 : ℂ) else b u) =
      ∏ u ∈ (Finset.univ : Finset s.val.toLeft).erase i, b u := by
    have hi : (fun u : s.val.toLeft => if u.val = w then (1 : ℂ) else b u) =
        Function.update b i 1 := by
      funext u
      by_cases hu : u = i
      · subst u; simp [i]
      · have hv : u.val ≠ w := fun h => hu (Subtype.ext h)
        simp [hu, hv]
    rw [hi, Finset.prod_update_of_mem (Finset.mem_univ i), one_mul,
      Finset.sdiff_singleton_eq_erase]
  change (((∏ u : s.val.toLeft, if u.val = w then 1 else b u) * _) * _) * _ = _
  rw [hp]
  ring

end DedekindZetaZeroFree.FourierContinuation.ComplexLines.CanonicalStageSlot

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Complex.RestrictedTensorInsertionBounds
section








noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts
open LiteralSource
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
local instance : AddCommGroup complexCore := Submodule.addCommGroup complexCore
local instance : Module ℂ complexCore := Submodule.module complexCore
local instance : TopologicalSpace complexCore := instTopologicalSpaceSubtype
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)

def restrictedSlotTensor (s : RestrictedTensorSimple.Level (LiteralSource.bad A P C))
    (x : ∀ j : s.val, LiteralSource.Plus A P C j.val) (w : InfinitePlace F)
    (hw : Sum.inl w ∈ s.val) : complexCore →ₗ[ℂ]
      RestrictedTensorSimple.Core (LiteralSource.Plus A P C)
        (plusReference A P C) (LiteralSource.bad A P C) :=
  (RestrictedTensorSimple.stageInclusion _ _ _ s).comp
    (((PiTensorProduct.tprod ℂ (s := fun j : s.val => LiteralSource.Plus A P C j.val)).toLinearMap
      x ⟨Sum.inl w, hw⟩).comp
        harmonicInverse)

def enlargedTuple (s t : RestrictedTensorSimple.Level (LiteralSource.bad A P C))
    (x : ∀ j : s.val, LiteralSource.Plus A P C j.val) :
    ∀ j : t.val, LiteralSource.Plus A P C j.val :=
  fun j => if h : j.val ∈ s.val then x ⟨j.val, h⟩ else plusReference A P C j.val

theorem restrictedSlotTensor_enlarge
    (s t : RestrictedTensorSimple.Level (LiteralSource.bad A P C)) (hst : s ≤ t)
    (x : ∀ j : s.val, LiteralSource.Plus A P C j.val) (w : InfinitePlace F)
    (hw : Sum.inl w ∈ s.val) (v : complexCore) :
    restrictedSlotTensor A P C s x w hw v =
      restrictedSlotTensor A P C t (enlargedTuple A P C s t x) w (hst hw) v := by
  let f := harmonicInverse v
  have he : (fun j : t.val => if h : j.val ∈ s.val then
      Function.update x ⟨Sum.inl w, hw⟩ f ⟨j.val,h⟩ else plusReference A P C j.val) =
      Function.update (enlargedTuple A P C s t x) ⟨Sum.inl w, hst hw⟩ f := by
    funext j
    by_cases hj : j.val = Sum.inl w
    · have hj' : j = ⟨Sum.inl w, hst hw⟩ := Subtype.ext hj
      subst j
      simp [hw]
    · have hji : j ≠ (⟨Sum.inl w, hst hw⟩ : t.val) := fun h => hj (congrArg Subtype.val h)
      by_cases hs : j.val ∈ s.val
      · have hjs : (⟨j.val,hs⟩ : s.val) ≠ ⟨Sum.inl w,hw⟩ := fun h => hj (congrArg Subtype.val h)
        simp [hs, Function.update_of_ne hji, Function.update_of_ne hjs, enlargedTuple]
      · simp [hs, Function.update_of_ne hji, enlargedTuple]
  change RestrictedTensorSimple.stageInclusion _ _ _ s
    (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩ f)) =
    RestrictedTensorSimple.stageInclusion _ _ _ t
      (PiTensorProduct.tprod ℂ (Function.update (enlargedTuple A P C s t x) ⟨Sum.inl w,hst hw⟩ f))
  rw [← he]
  have hi := RestrictedTensorSimple.insert_pure (LiteralSource.Plus A P C)
    (plusReference A P C) s.val t.val hst (Function.update x ⟨Sum.inl w,hw⟩ f)
  have hi' := congrArg (RestrictedTensorSimple.stageInclusion (LiteralSource.Plus A P C)
    (plusReference A P C) (LiteralSource.bad A P C) t) hi
  have hf : RestrictedTensorSimple.stageInclusion (LiteralSource.Plus A P C)
      (plusReference A P C) (LiteralSource.bad A P C) t
      (RestrictedTensorSimple.transition (LiteralSource.Plus A P C) (plusReference A P C)
        (LiteralSource.bad A P C) s t hst
        (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩ f))) =
      RestrictedTensorSimple.stageInclusion (LiteralSource.Plus A P C)
        (plusReference A P C) (LiteralSource.bad A P C) s
        (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩ f)) :=
    Module.DirectLimit.of_f
  refine hf.symm.trans (hi'.trans ?_)
  congr 2
  funext j
  split_ifs <;> rfl

theorem restrictedSlot_raw_pin
    (s : RestrictedTensorSimple.Level (LiteralSource.bad A P C))
    (x : ∀ j : s.val, LiteralSource.Plus A P C j.val) (w : InfinitePlace F)
    (hw : Sum.inl w ∈ s.val) (g : LiteralSource.Raw A)
    (htail : ∀ v, v ∉ s.val → localValue A P C v (g v) (plusReference A P C v) =
      reference A P C v) (v : complexCore) :
    rawCoreInsertion A P C (restrictedSlotTensor A P C s x w hw v) g =
      CanonicalStageSlot.negative A P C s x g w v.val := by
  let f := harmonicInverse v
  change rawCoreInsertion A P C
    (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩ f))) g = _
  rw [rawCoreInsertion_stage A P C s _ g htail]
  change rawStageInsertion A P C s (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩ f)) g = _
  rw [← CanonicalStageSlot.tensorValue_shared,
    ← CanonicalStageSlot.negative_tensor_pin A P C s x g w hw f,
    harmonicInverse_pin]

theorem restrictedSlot_raw_compact_bound
    (s : RestrictedTensorSimple.Level (LiteralSource.bad A P C))
    (x : ∀ j : s.val, LiteralSource.Plus A P C j.val) (w : InfinitePlace F)
    (hw : Sum.inl w ∈ s.val) (K : Set (LiteralSource.Raw A)) (hK : IsCompact K) :
    ∃ orders : Finset ℕ, ∃ B : ℝ≥0, B ≠ 0 ∧
      ∀ (v : complexCore) (g : LiteralSource.Raw A), g ∈ K →
        ‖rawCoreInsertion A P C (restrictedSlotTensor A P C s x w hw v) g‖ ≤
          B * (orders.sup coreSeminorm) v := by
  obtain ⟨t, hst, htail⟩ := exists_compact_reference_stage A P C s K hK
  obtain ⟨orders, B, hB, hb⟩ := CanonicalStageSlot.negative_raw_compact_bound
    A P C t (enlargedTuple A P C s t x) w K hK
  refine ⟨orders, B, hB, ?_⟩
  intro v g hg
  rw [restrictedSlotTensor_enlarge A P C s t hst x w hw v,
    restrictedSlot_raw_pin A P C t _ w (hst hw) g (htail g hg) v]
  have he : (orders.sup coreSeminorm) v =
      (orders.sup (chartSeminorm negativeParameter)) v.val := by
    change (orders.sup (SeminormFamily.comp (chartSeminorm negativeParameter) complexCore.subtype)) v = _
    rw [← SeminormFamily.finset_sup_comp, Seminorm.comp_apply]
    rfl
  simpa only [he] using hb v.val g hg

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Complex.SmoothEvaluationExtension
section






noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts LiteralSource
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 8000000
set_option diagnostics true
attribute [local irreducible] CanonicalStageSlot.negative
local instance : AddCommGroup complexCore := Submodule.addCommGroup complexCore
local instance : Module ℂ complexCore := Submodule.module complexCore
local instance : TopologicalSpace complexCore := instTopologicalSpaceSubtype
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)

 def compactHead (s : RestrictedTensorSimple.Level (LiteralSource.bad A P C))
    (K : Set (LiteralSource.Raw A)) (hK : IsCompact K) :=
  (exists_compact_reference_stage A P C s K hK).choose

def stageSmoothObservationLinear
    (t : RestrictedTensorSimple.Level (LiteralSource.bad A P C))
    (y : ∀ j : t.val, LiteralSource.Plus A P C j.val) (w : InfinitePlace F)
    (K : Set (LiteralSource.Raw A)) :
    PrincipalSeries negativeParameter →ₗ[ℂ] C(K, ℂ) where
  toFun f := ⟨fun g => CanonicalStageSlot.negative A P C t y g.val w f,
    ((CanonicalStageSlot.negative_raw_joint A P C t y w).comp
      (continuous_const.prodMk continuous_subtype_val))⟩
  map_add' := by intro f h; ext g; exact (CanonicalStageSlot.negative A P C t y g.val w).map_add f h
  map_smul' := by intro c f; ext g; exact (CanonicalStageSlot.negative A P C t y g.val w).map_smul c f

theorem stageSmoothObservationLinear_continuous
    (t : RestrictedTensorSimple.Level (LiteralSource.bad A P C))
    (y : ∀ j : t.val, LiteralSource.Plus A P C j.val) (w : InfinitePlace F)
    (K : Set (LiteralSource.Raw A)) : Continuous (stageSmoothObservationLinear A P C t y w K) := by
  exact ContinuousMap.continuous_of_continuous_uncurry _
    ((CanonicalStageSlot.negative_raw_joint A P C t y w).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

def stageSmoothObservation
    (t : RestrictedTensorSimple.Level (LiteralSource.bad A P C))
    (y : ∀ j : t.val, LiteralSource.Plus A P C j.val) (w : InfinitePlace F)
    (K : Set (LiteralSource.Raw A)) : PrincipalSeries negativeParameter →L[ℂ] C(K, ℂ) :=
  ⟨stageSmoothObservationLinear A P C t y w K,
    stageSmoothObservationLinear_continuous A P C t y w K⟩

def rawSmoothObservation
    (s : RestrictedTensorSimple.Level (LiteralSource.bad A P C))
    (x : ∀ j : s.val, LiteralSource.Plus A P C j.val) (w : InfinitePlace F)
    (K : Set (LiteralSource.Raw A)) (hK : IsCompact K) :
    PrincipalSeries negativeParameter →L[ℂ] C(K, ℂ) :=
  let t := compactHead A P C s K hK
  stageSmoothObservation A P C t (enlargedTuple A P C s t x) w K

theorem rawSmoothObservation_core
    (s : RestrictedTensorSimple.Level (LiteralSource.bad A P C))
    (x : ∀ j : s.val, LiteralSource.Plus A P C j.val) (w : InfinitePlace F)
    (hw : Sum.inl w ∈ s.val) (K : Set (LiteralSource.Raw A)) (hK : IsCompact K)
    (v : complexCore) (g : K) :
    rawSmoothObservation A P C s x w K hK v.val g =
      rawCoreInsertion A P C (restrictedSlotTensor A P C s x w hw v) g.val := by
  let t := compactHead A P C s K hK
  have hst : s ≤ t := (exists_compact_reference_stage A P C s K hK).choose_spec.1
  have ht := (exists_compact_reference_stage A P C s K hK).choose_spec.2 g.val g.property
  change CanonicalStageSlot.negative A P C t (enlargedTuple A P C s t x) g.val w v.val = _
  rw [restrictedSlotTensor_enlarge A P C s t hst x w hw v,
    restrictedSlot_raw_pin A P C t _ w (hst hw) g.val ht v]

theorem rawSmoothObservation_bound
    (s : RestrictedTensorSimple.Level (LiteralSource.bad A P C))
    (x : ∀ j : s.val, LiteralSource.Plus A P C j.val) (w : InfinitePlace F)
    (K : Set (LiteralSource.Raw A)) (hK : IsCompact K) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ orders : Finset ℕ, ∃ B : ℝ≥0, B ≠ 0 ∧
      ∀ f : PrincipalSeries negativeParameter,
        ‖rawSmoothObservation A P C s x w K hK f‖ ≤
          B * (orders.sup (chartSeminorm negativeParameter)) f := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let t := compactHead A P C s K hK
  obtain ⟨orders, B, hB, hb⟩ := CanonicalStageSlot.negative_raw_compact_bound
    A P C t (enlargedTuple A P C s t x) w K hK
  refine ⟨orders, B, hB, fun f => ?_⟩
  apply (ContinuousMap.norm_le _ (mul_nonneg B.coe_nonneg (apply_nonneg _ _))).mpr
  intro g
  exact hb f g.val g.property

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Complex.RestrictedSourceMatrixSmoothness
section






noncomputable section
open scoped Classical NumberField Topology NNReal Matrix.Norms.Elementwise ContDiff
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts LiteralSource
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
attribute [local irreducible] CanonicalStageSlot.negative
local instance : AddCommGroup complexCore := Submodule.addCommGroup complexCore
local instance : Module ℂ complexCore := Submodule.module complexCore
local instance : TopologicalSpace complexCore := instTopologicalSpaceSubtype
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
variable (s : RestrictedTensorSimple.Level (LiteralSource.bad A P C))
variable (x : ∀ j : s.val, LiteralSource.Plus A P C j.val) (w : InfinitePlace F)
variable (hw : Sum.inl w ∈ s.val)

def wholeRawSlot (g : LiteralSource.Raw A) : PrincipalSeries negativeParameter →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ (⟨g, Set.mem_singleton g⟩ : ({g} : Set (LiteralSource.Raw A)))).comp
    (rawSmoothObservation A P C s x w {g} isCompact_singleton)

theorem wholeRawSlot_core (g : LiteralSource.Raw A) (v : complexCore) :
    wholeRawSlot A P C s x w g v.val =
      rawCoreInsertion A P C (restrictedSlotTensor A P C s x w hw v) g :=
  rawSmoothObservation_core A P C s x w hw {g} isCompact_singleton v ⟨g, rfl⟩

include hw in

theorem wholeRawSlot_compact (K : Set (LiteralSource.Raw A)) (hK : IsCompact K)
    (g : K) (f : PrincipalSeries negativeParameter) :
    wholeRawSlot A P C s x w g.val f = rawSmoothObservation A P C s x w K hK f g := by
  let L := (ContinuousMap.evalCLM ℂ g).comp (rawSmoothObservation A P C s x w K hK)
  have he : (wholeRawSlot A P C s x w g.val : PrincipalSeries negativeParameter → ℂ) = L := by
    apply smoothInclusion_denseRange.equalizer (wholeRawSlot A P C s x w g.val).continuous L.continuous
    funext v
    exact (wholeRawSlot_core A P C s x w hw g.val v).trans
      (rawSmoothObservation_core A P C s x w hw K hK v g).symm
  exact congrFun he f

include hw in

theorem wholeRawSlot_compact_bound (K : Set (LiteralSource.Raw A)) (hK : IsCompact K) :
    ∃ orders : Finset ℕ, ∃ B : ℝ≥0, B ≠ 0 ∧
      ∀ (f : PrincipalSeries negativeParameter) (g : LiteralSource.Raw A), g ∈ K →
        ‖wholeRawSlot A P C s x w g f‖ ≤
          B * (orders.sup (chartSeminorm negativeParameter)) f := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨orders, B, hB, hb⟩ := rawSmoothObservation_bound A P C s x w K hK
  refine ⟨orders, B, hB, fun f g hg => ?_⟩
  rw [wholeRawSlot_compact A P C s x w hw K hK ⟨g,hg⟩ f]
  exact ((rawSmoothObservation A P C s x w K hK f).norm_coe_le_norm ⟨g,hg⟩).trans (hb f)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Evaluation.SourceCompactBounds
section






noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem restrictedSlot_source_compact_bound
    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀ j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (K : Set (LiteralSource.Raw R.A)) (hK : IsCompact K) :
    ∃ orders : Finset ℕ, ∃ B : ℝ≥0, B ≠ 0 ∧
      ∀ (v : complexCore) (g : LiteralSource.Raw R.A), g ∈ K →
        ‖LiteralSource.rawCoreInsertion R.A P C
          (restrictedSlotTensor R.A P C s x w hw v) g‖ ≤ B * (orders.sup coreSeminorm) v := by
  obtain ⟨orders,B,hB,hb⟩ := wholeRawSlot_compact_bound R.A P C s x w hw K hK
  refine ⟨orders,B,hB,?_⟩
  intro v g hg
  have h := hb v.val g hg
  rw [wholeRawSlot_core R.A P C s x w hw g v] at h
  have he : (orders.sup coreSeminorm) v =
      (orders.sup (chartSeminorm negativeParameter)) v.val := by
    change (orders.sup (SeminormFamily.comp (chartSeminorm negativeParameter) complexCore.subtype)) v = _
    rw [←SeminormFamily.finset_sup_comp,Seminorm.comp_apply]
    rfl
  simpa only [he] using h
end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.FiniteTranslationLieCommutation
section






noncomputable section
open scoped NumberField Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualScalarCasimirTransport
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem insertion_commutes_finitePart
    (r : KPSmoothActualFlowData.GInfinity F)
    (a : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ r) a.val := by
  have ht : a.val ∈ ActualFiniteFactor.tupleFactor F ζ hζ := by
    obtain ⟨b, hb, he⟩ := a.property
    refine ⟨b, ?_, he⟩
    intro w
    exact (Subgroup.mem_iInf.mp hb) w
  have ha : a.val ∈ ActualFiniteFactor.finiteSubgroup F ζ hζ := by
    rw [ActualFiniteFactor.finiteSubgroup_eq_tupleFactor]
    exact ht
  exact ActualFiniteFactor.archInsertion_commutes F ζ hζ r ⟨a.val, ha⟩

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualScalarCasimirTransport

end

section

noncomputable section
open scoped NumberField Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualScalarCasimirTransport

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

theorem insertion_commutes_finiteRepresentative
    (r : KPSmoothActualFlowData.GInfinity F)
    (a : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ r) a.val := by
  have ha : a.val ∈ ActualFiniteFactor.finiteSubgroup F ζ hζ := by
    rw [ActualFiniteFactor.finiteSubgroup_eq_ker]
    change ActualFiniteFactor.archProjection F ζ hζ a.val = 1
    funext w
    rw [KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.archProjection_compare]
    have hp := congrFun (show KPCuspGenuineMonodromy.archProjection F ζ hζ a.val = 1 from a.property) w
    rw [hp]
    exact map_one _
  exact ActualFiniteFactor.archInsertion_commutes F ζ hζ r ⟨a.val, ha⟩

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualScalarCasimirTransport

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.HCRecovery
section









noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources NumberField
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction renaming actual_eq_word → actual_eq_word
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming word_add → word_add
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.RawFiniteCompact renaming smooth_translate → smooth_translate
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming smooth_smul → smooth_smul
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
local notation "ρ" => KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
local notation "W" => AdelicRightLieWords.actualRightWord F R.A.zeta12 R.A.primitive_zeta12
local notation "FinG" => KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12

theorem actualWord_finite_translate (w : List (Fin (AdelicRightLieWords.groupDimension F)))
    (a : FinG) (f : Functions R) : W w (ρ a.val f) = ρ a.val (W w f) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    funext g
    simp only [AdelicRightLieWords.actualRightWord, ih]
    change deriv _ 0 = deriv _ 0
    congr 1
    funext t
    change W w f _ = W w f _
    rw [mul_assoc, (KPGlobalResidualConstruction.ActualScalarCasimirTransport.insertion_commutes_finitePart
      F R.A.zeta12 R.A.primitive_zeta12 _ a).eq, ← mul_assoc]

def finiteTranslateSpan {Q : AdmissibleFlatSources R} (T : Realization R Q) : Submodule ℂ (Functions R) :=
  Submodule.span ℂ {f | ∃ (v : R.A.UnitQuotient) (a : FinG), f = ρ a.val (T.theta v)}

theorem finiteTranslateSpan_words {Q : AdmissibleFlatSources R} (T : Realization R Q)
    {f : Functions R} (hf : f ∈ finiteTranslateSpan R T) :
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f ∧
      ∀ (w : List (Fin (AdelicRightLieWords.groupDimension F)))
        (a : Group R), ρ a (W w f) ∈ hcHeckeSpan T := by
  have actual_eq_word (w : List (Fin (AdelicRightLieWords.groupDimension F)))
      (u : Functions R) :
      W w u = KPMsClearedTruncationL2.NativeStageJets.word F R.A.zeta12 R.A.primitive_zeta12
        (w.map (fun b =>
          KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource.actualBasisReindex F
            (AdelicRightLieWords.lieEnumeration F b))) u := by
    have word_eq (w : List (Fin (AdelicRightLieWords.groupDimension F))) :
        W w u = KPContActualSphericalRightFieldIdentification.actualRightWord
          F R.A.zeta12 R.A.primitive_zeta12 w u := by
      induction w with
      | nil => rfl
      | cons b w ih =>
        simp only [AdelicRightLieWords.actualRightWord,
          KPContActualSphericalRightFieldIdentification.actualRightWord]
        rw [ih]
        rfl
    rw [word_eq]
    exact KPGlobalResidualConstruction.NativeWordAction.actual_eq_word
      F R.A.zeta12 R.A.primitive_zeta12 w u
  change f ∈ Submodule.span ℂ _ at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v,a,rfl⟩ := hf
    refine ⟨smooth_translate F R.A.zeta12 R.A.primitive_zeta12 a _ (T.automorphic v).1, ?_⟩
    intro w b
    rw [actualWord_finite_translate, ← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span ⟨v,b*a.val,w,rfl⟩
  | zero =>
    have hs := ((FlatFiniteSum.zero F R.A.zeta12 R.A.primitive_zeta12 ⊥).property.1 0).1
    refine ⟨hs, ?_⟩
    intro w a
    have hw : W w (0 : Functions R) = 0 := by
      rw [actual_eq_word]
      have hh := word_smul F R.A.zeta12 R.A.primitive_zeta12 (0 : ℂ) (0 : Functions R) hs.2.1
        (w.map (fun b => KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource.actualBasisReindex F
          (AdelicRightLieWords.lieEnumeration F b)))
      simpa using hh
    rw [hw, map_zero]
    exact Submodule.zero_mem _
  | add f g hf hg ihf ihg =>
    refine ⟨smooth_add F R.A.zeta12 R.A.primitive_zeta12 f g ihf.1 ihg.1, ?_⟩
    intro w a
    have hw : W w (f+g) = W w f + W w g := by
      simp_rw [actual_eq_word]
      exact word_add F R.A.zeta12 R.A.primitive_zeta12 f g ihf.1.2.1 ihg.1.2.1 _
    rw [hw, map_add]
    exact Submodule.add_mem _ (ihf.2 w a) (ihg.2 w a)
  | smul c f hf ih =>
    refine ⟨smooth_smul F R.A.zeta12 R.A.primitive_zeta12 c f ih.1, ?_⟩
    intro w a
    have hw : W w (c • f) = c • W w f := by
      simp_rw [actual_eq_word]
      exact word_smul F R.A.zeta12 R.A.primitive_zeta12 c f ih.1.2.1 _
    rw [hw, map_smul]
    exact Submodule.smul_mem _ c (ih.2 w a)

theorem hcHeckeSpan_le_of_finite_recovery {Q Q' : AdmissibleFlatSources R}
    (T : Realization R Q) (T' : Realization R Q')
    (h : ∀ v, T.theta v ∈ finiteTranslateSpan R T') : hcHeckeSpan T ≤ hcHeckeSpan T' := by
  apply Submodule.span_le.mpr
  rintro f ⟨v,a,w,rfl⟩
  exact (finiteTranslateSpan_words R T' (h v)).2 w a

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.HarishChandra.ScalarWordSpan
section








noncomputable section
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.FourierContinuation.HCGeneration
open MomentSources EisensteinSmoothGerms SharedSource
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_zero → smooth_zero
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_smul → smooth_smul
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming word_zero → word_zero
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
local notation "W" => KPContActualSphericalRightFieldIdentification.actualRightWord
  F R.A.zeta12 R.A.primitive_zeta12

def scalarWordSpan (T : Realization R Q) : Submodule ℂ (Functions R) :=
  Submodule.span ℂ (Set.range (fun vw : R.A.UnitQuotient ×
    List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)) =>
      W vw.2 (T.theta vw.1)))

theorem realization_word_smooth (T : Realization R Q) (v : R.A.UnitQuotient)
    (a : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))) :
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 (W a (T.theta v)) :=
  actualRightWord_smooth _ (T.smooth v 0 (Metric.mem_ball_self T.radius_pos)) a

theorem scalarWordSpan_le_hcHeckeSpan (T : Realization R Q) :
    scalarWordSpan T ≤ hcHeckeSpan T := by
  apply Submodule.span_le.mpr
  rintro f ⟨⟨v, a⟩, rfl⟩
  apply Submodule.subset_span
  refine ⟨v, 1, a, ?_⟩
  have word_eq (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))) :
      W w (T.theta v) =
        AdelicRightLieWords.actualRightWord F R.A.zeta12 R.A.primitive_zeta12
          w (T.theta v) := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      simp only [KPContActualSphericalRightFieldIdentification.actualRightWord,
        AdelicRightLieWords.actualRightWord]
      rw [ih]
      rfl
  funext g
  simp [KPLiteralRaw.rightAction, word_eq]

end DedekindZetaZeroFree.FourierContinuation.HCGeneration

end

end
