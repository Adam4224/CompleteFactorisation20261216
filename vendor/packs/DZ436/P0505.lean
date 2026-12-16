-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0506
public import DZ436.P0499
public import DZ436.P0427
public import DZ436.P0425
public import DZ436.P0429
public import DZ436.P0507
public import DZ436.P0362
public import DZ436.P0470
public import DZ436.P0502
public import DZ436.P0338

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSector.CompactWeakFormDomain
section










noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContActualCotangentMeasurableFamilies KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContActualCotangentChartRestriction
open KPContActualSectorChartEquivariantInputs KPContSectorLineL2Isometry
open KPContLocalNorm KPContSectorSmoothFramesSupport
open KPContActualCotangentCountableShrinking KPContCotangentActualGenuineTwistIsotropy
open KPContSectorPhaseComponentCharts KPContActualSectorFormWeakLocalization KPCompactInteriorH1
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ} {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ} {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
attribute [local instance 2000] KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU
private theorem measurable_extension {V : Type*} [Zero V] [MeasurableSpace V]
    (a : ActualChart (U:=U) (H:=H)) (f : omega a → V) (hf : Measurable f) :
    Measurable (fun x : Space (3*d F) => liftExtension a f ((baseReindex (F:=F)).symm x)) := by
  classical
  have hg : Measurable (liftExtension a f) := by
    unfold liftExtension
    exact Measurable.dite hf measurable_const (KPContActualGlobalGreen.isOpen_omega_actual a).measurableSet
  exact hg.comp (baseReindex (F:=F)).symm.continuous.measurable

private theorem weakChartData_weakFirst
    (s : BorelL2Sections F ζ hζ U R P H) (W : Family (U:=U) (H:=H))
    (hs : WeakChartData s W) (a : ActualChart (U:=U) (H:=H)) :
    WeakFirst (chartOpens (scalarData a))
      (fun x => WithLp.toLp 2 (fun _ : Fin 1 => scalarCoordinate s a x))
      (fun j x => WithLp.toLp 2 (fun _ : Fin 1 => covariantCoordinate W a x j)) := by
  have hd : 0 < d F := by
    have hp := KPArch.complex_places_of_primitive_twelfth_root F ζ hζ
    rw [show d F = Module.finrank ℚ F / 2 from rfl, ← hp.2.1]
    exact hp.2.2
  apply weakFirst_of_all_interior_balls (3*d F) (by omega)
  · apply measurable_extension
    have he : (sectionFields s.val a) = fun x => (s.val a.component).val
        (labeledA (placeEquiv F ζ hζ) x.val) := by
      funext x
      have hcoe : (isotropyChart a).coefficient s.val x.val =
          (KPCuspGenuineMonodromy.chi F ζ hζ ((isotropyChart a).splitting x.val) : ℂ) *
            (s.val a.component).val ((isotropyChart a).kind.representative •
              labeledA (isotropyChart a).places x.val) := rfl
      rw [sectionFields,hcoe]
      simp [isotropyChart,ChartKind.representative]
    rw [he]
    apply (s.property.1 a.component).comp
    have hc : Continuous (labeledA (placeEquiv F ζ hζ)) := by
      unfold labeledA
      fun_prop
    exact (hc.comp continuous_subtype_val).measurable
  · intro j
    have hm := measurable_extension a (coefficient W a) (W.property.1 a)
    unfold covariantCoordinate
    dsimp only
    rcases (coefficientIndex (F:=F)).symm j with ⟨i,k⟩
    have hcoef (k : Fin 3) : Measurable (fun x => (liftExtension a (coefficient W a)
        ((baseReindex (F:=F)).symm x)) (i,k)) :=
      (continuous_apply (i,k)).measurable.comp ((PiLp.continuous_ofLp 2 _).measurable.comp hm)
    have he : Measurable (fun x : Space (3*d F) => (Real.exp (-((baseReindex (F:=F)).symm x) (i,2)) : ℂ)) := by
      fun_prop
    fin_cases k
    · change Measurable ((fun x => (Real.exp (-((baseReindex (F:=F)).symm x) (i,2)) : ℂ)) *
        (fun x => liftExtension a (coefficient W a) ((baseReindex (F:=F)).symm x) (i,1)))
      exact he.mul (hcoef 1)
    · change Measurable ((fun x => (Real.exp (-((baseReindex (F:=F)).symm x) (i,2)) : ℂ)) *
        (fun x => liftExtension a (coefficient W a) ((baseReindex (F:=F)).symm x) (i,2)))
      exact he.mul (hcoef 2)
    · exact hcoef 0
  · intro B hB
    have hball : InteriorBall a B := ⟨by
        change IsCompact (closure (Metric.ball B.center B.radius))
        rw [closure_ball B.center B.radius_pos.ne']
        exact isCompact_closedBall _ _, hB⟩
    obtain ⟨h,hzero,hfirst⟩ := hs a B hball 1
    refine ⟨h,?_,?_⟩
    · simpa only [KPContLocalEnergy.value,KPContLocalEnergy.zeroIndex,zeroIndex,map_one,Units.val_one,one_mul] using hzero
    · intro j
      have hh := hfirst (KPContLocalEnergy.firstIndex j) j (by simp [KPContLocalEnergy.firstIndex])
      simpa only [KPContLocalEnergy.gradient,map_one,Units.val_one,one_mul] using hh
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContLocalNorm KPCompactInteriorH1
open KPContActualSectorChartEquivariantInputs KPContActualCotangentChartRestriction
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ} {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ} {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
 def actualInverseMetric (a : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H)) :
    InverseMetric (chartOpens (scalarData a)) where
  Q x := Matrix.diagonal (fun j =>
    let ik := (coefficientIndex (F:=F)).symm j
    if ik.2 = 2 then 1 else Real.exp (2 * ((baseReindex (F:=F)).symm x) (ik.1,2)))
  smooth j k := by
    by_cases hjk : j = k
    · subst k
      simp only [Matrix.diagonal_apply_eq]
      split_ifs <;> fun_prop
    · simp only [Matrix.diagonal_apply_ne _ hjk]
      exact contDiffOn_const
  symmetric x hx j k := by
    by_cases hjk : j = k
    · subst k; rfl
    · simp [Matrix.diagonal_apply_ne _ hjk, Matrix.diagonal_apply_ne _ (Ne.symm hjk)]
  positive_definite x hx := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro j
    dsimp only
    split_ifs
    · norm_num
    · exact Real.exp_pos _

 def actualZeroConnection (a : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H)) :
    Connection (r:=1) (chartOpens (scalarData a)) where
  A _ _ := 0
  smooth _ := contDiffOn_const
private theorem actualZeroConnection_unitary (a : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H)) :
    (actualZeroConnection a).IsUnitary := by
  intro x hx j
  simp [actualZeroConnection]

private theorem actualZeroConnection_compatible (a : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H)) :
    (actualZeroConnection a).IsCompatible (scalarData a) := by
  intro γ u hu x hx v
  simp only [smoothCovariantDerivative,actualZeroConnection,zero_apply,
    smul_zero,Finset.sum_const_zero,add_zero]
  let L := (scalarCocycle a γ 0).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hu' : DifferentiableAt ℝ u (action a γ x) :=
    hu.differentiableOn (by simp) (action a γ x)
      ((scalarData a).act_mem γ x hx) |>.differentiableAt
        ((scalarData a).open_chart.mem_nhds ((scalarData a).act_mem γ x hx))
  have ha : DifferentiableAt ℝ (action a γ) x :=
    (scalarData a).smooth_action γ |>.differentiableOn (by simp) x hx
      |>.differentiableAt ((scalarData a).open_chart.mem_nhds hx)
  have hf := L.hasFDerivAt.comp x (hu'.hasFDerivAt.comp x ha.hasFDerivAt)
  have hfe := hf.fderiv
  change fderiv ℝ (fun y => L (u (action a γ y))) x = _ at hfe
  rw [show (fun y => ((scalarData a).cocycle γ y).symm (u ((scalarData a).act γ y))) =
      (fun y => L (u (action a γ y))) from rfl, hfe]
  rfl
private theorem actualInverseMetric_quadratic
    (a : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H))
    (x : E (3*KPContCotangentActualOverlap.d F)) (v : Fin (3*KPContCotangentActualOverlap.d F) → V 1) :
    (actualInverseMetric a).quadratic x v =
      ∑ j, (if ((coefficientIndex (F:=F)).symm j).2 = 2 then 1 else
        Real.exp (2 * ((baseReindex (F:=F)).symm x) (((coefficientIndex (F:=F)).symm j).1,2))) *
        ‖v j‖ ^ 2 := by
  simp only [InverseMetric.quadratic,actualInverseMetric]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.diagonal_apply_eq, inner_self_eq_norm_sq_to_K]
    norm_cast
  · intro k hk hjk
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hjk),zero_mul]
  · simp

open KPContActualCotangentMeasurableFamilies KPContActualSectorTestDifferentialDescent
open KPContActualSectorFormWeakLocalization
 def vec (z : ℂ) : V 1 := WithLp.toLp 2 (fun _ => z)
private theorem vec_norm (z : ℂ) : ‖vec z‖ = ‖z‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp [vec,Real.sqrt_sq (norm_nonneg _)]
private theorem actualInverseMetric_decode
    (a : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H))
    (W : Family (U:=U) (H:=H)) (x : E (3*KPContCotangentActualOverlap.d F)) :
    (actualInverseMetric a).quadratic x (fun j => vec (covariantCoordinate W a x j)) =
      ‖liftExtension a (coefficient W a) ((baseReindex (F:=F)).symm x)‖^2 := by
  rw [actualInverseMetric_quadratic]
  simp_rw [vec_norm]
  rw [← Equiv.sum_comp (coefficientIndex (F:=F)), Fintype.sum_prod_type,
    EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.sum_univ_three,Equiv.symm_apply_apply,covariantCoordinate,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,
    norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow]
  have he (t : ℝ) : Real.exp (2*t) * Real.exp (-t)^2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    convert Real.exp_zero using 2 <;> ring
  simp only [Fin.reduceEq,ite_false,ite_true,one_mul]
  rw [← mul_assoc,← mul_assoc,he]
  simp only [Function.comp_apply,Fin.succ_zero_eq_one,Matrix.cons_val_one,Matrix.cons_val_zero]
  ring

open KPContSectorLineL2Isometry KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
private theorem sum_real_basis {I : Type*} [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (L : EuclideanSpace ℝ I →L[ℝ] ℝ) :
    ∑ i, (L (b i)) ^ 2 = ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I)).symm L‖ ^ 2 := by
  simpa only [InnerProductSpace.toDual_symm_apply] using
    b.sum_sq_inner_left ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I)).symm L)
private theorem sum_complex_basis {I : Type*} [Fintype I] [DecidableEq I]
    (b c : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (L : EuclideanSpace ℝ I →L[ℝ] ℂ) :
    ∑ i, ‖L (b i)‖ ^ 2 = ∑ i, ‖L (c i)‖ ^ 2 := by
  have hRe := (sum_real_basis b (Complex.reCLM.comp L)).trans
    (sum_real_basis c (Complex.reCLM.comp L)).symm
  have hIm := (sum_real_basis b (Complex.imCLM.comp L)).trans
    (sum_real_basis c (Complex.imCLM.comp L)).symm
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at hRe hIm
  simp only [Complex.sq_norm, Complex.normSq_apply, Finset.sum_add_distrib]
  simpa only [pow_two] using congrArg₂ (· + ·) hRe hIm
private theorem sum_vector_basis {I : Type*} [Fintype I] [DecidableEq I]
    (b c : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (L : EuclideanSpace ℝ I →L[ℝ] V 1) :
    ∑ i, ‖L (b i)‖ ^ 2 = ∑ i, ‖L (c i)‖ ^ 2 := by
  have hc := sum_complex_basis b c
    (scalarReindex.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ |>.comp L)
  change (∑ i, ‖scalarReindex.symm (L (b i))‖^2) = (∑ i, ‖scalarReindex.symm (L (c i))‖^2) at hc
  simpa only [LinearIsometryEquiv.norm_map] using hc
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ} {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ} {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem flat_frame_basis (x : Space (3*d F)) (i : Fin (d F)) (k : Fin 3) :
    baseReindex (CotangentLogCoframe.H (d F) ((baseReindex (F:=F)).symm x)
      (EuclideanSpace.basisFun _ ℝ (i,k))) =
      ![coordinateDirection ((coefficientIndex (F:=F)) (i,2)),
        Real.exp (((baseReindex (F:=F)).symm x) (i,2)) • coordinateDirection ((coefficientIndex (F:=F)) (i,0)),
        Real.exp (((baseReindex (F:=F)).symm x) (i,2)) • coordinateDirection ((coefficientIndex (F:=F)) (i,1))] k := by
  apply PiLp.ext
  intro j
  rcases (coefficientIndex (F:=F)).surjective j with ⟨⟨l,m⟩,rfl⟩
  fin_cases k <;> fin_cases m <;> simp [baseReindex,CotangentLogCoframe.H,CotangentLogCoframe.C,
    coordinateDirection,EuclideanSpace.basisFun_apply,PiLp.single_apply,eq_comm]
  all_goals split_ifs <;> simp_all

private theorem actualInverseMetric_frame
    (a : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H))
    (x : Space (3*d F)) (L : Space (3*d F) →L[ℝ] V 1) :
    (actualInverseMetric a).quadratic x (fun j => L (coordinateDirection j)) =
      ∑ k : Fin (d F) × Fin 3,
        ‖L (baseReindex (CotangentLogCoframe.H (d F) ((baseReindex (F:=F)).symm x)
          (EuclideanSpace.basisFun _ ℝ k)))‖^2 := by
  rw [actualInverseMetric_quadratic,← Equiv.sum_comp (coefficientIndex (F:=F)),
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.sum_univ_three,Equiv.symm_apply_apply,Fin.reduceEq,ite_true,ite_false,one_mul,
    flat_frame_basis,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one,
    map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow]
  have he (t : ℝ) : Real.exp t ^ 2 = Real.exp (2*t) := by
    rw [← Real.exp_nat_mul]
    norm_num
  simp only [he]
  ring

private theorem actualInverseMetric_invariant
    (a : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H)) :
    (actualInverseMetric a).IsInvariant (scalarData a) := by
  intro γ x hx T
  let p := (baseReindex (F:=F)).symm x
  let ψ := isotropyArrow a γ
  have hp : p ∈ ψ.domain := by
    change p ∈ (isotropyChart a).omega
    exact a.closure_subset (subset_closure hx)
  let q := KPContCotangentActualGenuineTwistIsotropy.q ψ p hp
  let L : KPContCotangentActualGenuineTwistIsotropy.V F →L[ℝ] V 1 :=
    T.comp ((baseReindex (F:=F)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (CotangentLogCoframe.H (d F) (ψ.psi p)).toContinuousLinearMap)
  have he : ∀ v, fderiv ℝ ψ.psi p (CotangentLogCoframe.H (d F) p v) =
      CotangentLogCoframe.H (d F) (ψ.psi p) (q v) := by
    intro v
    apply (CotangentLogCoframe.C (d F) (ψ.psi p)).injective
    simp only [CotangentLogCoframe.H,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hsum := sum_vector_basis ((EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℝ).map q)
    (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℝ) L
  have ha : fderiv ℝ (action a γ) x =
      (baseReindex (F:=F)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ ψ.psi p).comp (baseReindex (F:=F)).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    have hd := (smooth_metric ψ).1.differentiableOn (by simp) p hp
    have hdo : IsOpen ψ.domain := ψ.isOpen_domain
    have hh := ((baseReindex (F:=F)).hasFDerivAt (x := ψ.psi p)).comp x
      ((hd.differentiableAt (hdo.mem_nhds hp)).hasFDerivAt.comp x
        ((baseReindex (F:=F)).symm.hasFDerivAt (x := x)))
    exact hh.fderiv
  rw [show (fun j => T (fderiv ℝ ((scalarData a).act γ) x (coordinateDirection j))) =
      (fun j => (T.comp (fderiv ℝ (action a γ) x)) (coordinateDirection j)) from rfl,
    actualInverseMetric_frame,actualInverseMetric_frame]
  convert hsum using 1
  · apply Finset.sum_congr rfl
    intro k _
    simp only [ContinuousLinearMap.comp_apply,ha,OrthonormalBasis.map_apply,L]
    change ‖T (baseReindex (fderiv ℝ ψ.psi p ((baseReindex (F:=F)).symm
      (baseReindex (CotangentLogCoframe.H (d F) p (EuclideanSpace.basisFun _ ℝ k))))))‖^2 = _
    rw [LinearIsometryEquiv.symm_apply_apply,he]
    rfl
  · apply Finset.sum_congr rfl
    intro k _
    change ‖T (baseReindex (CotangentLogCoframe.H (d F)
      ((baseReindex (F:=F)).symm (baseReindex (ψ.psi p))) (EuclideanSpace.basisFun _ ℝ k)))‖^2 = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl

private theorem actualFiniteHw
    (a : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H))
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (s : BorelL2Sections F ζ hζ U R P H)
    (hs : sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s)
    (r : SquareFiniteFamily (U:=U) (H:=H)) :
    FiniteHw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
      (fun x => vec (scalarCoordinate s a x))
      (fun j x => vec (covariantCoordinate r.val a x j)) := by
  have hscalar : MemLp (scalarCoordinate s a) 2 (KPContActualSectorChartEquivariantInputs.measure a) :=
    MemLp.ae_eq (KPContActualSectorBallRestriction.scalarProducer_spec a u s hs)
      (Lp.memLp (KPContActualSectorBallRestriction.scalarProducer a u))
  have hsc : Continuous (vec : ℂ → V 1) := by
    unfold vec
    fun_prop
  refine ⟨hscalar.congr_norm (hsc.comp_aestronglyMeasurable hscalar.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => (vec_norm _).symm), ?_⟩
  let G := fun x : Space (3*d F) =>
    ‖liftExtension a (coefficient r.val a) ((baseReindex (F:=F)).symm x)‖^2
  have hG : Measurable G := by
    exact (measurable_extension a (coefficient r.val a) (r.val.property.1 a)).norm.pow_const 2
  have hc := KPContActualCotangentCountableShrinking.every_shrunkChart_properties F ζ hζ U R P H a
  let emb := fun y : a.domain => fromActual (ζ:=ζ) (hζ:=hζ) y.val
  have hem : Measurable emb := by
    apply Continuous.measurable
    unfold emb fromActual labeledAInv
    exact (baseReindex (F:=F)).continuous.comp ((CotangentLogCoframe.A (d F)).symm.continuous.comp
      (continuous_pi fun k => (continuous_apply _).comp continuous_subtype_val))
  have hmap : Measure.map emb a.liftedMeasure = KPContActualSectorChartEquivariantInputs.measure a :=
    lifted_measure_transport (a:=a)
  have hGi : Integrable G (KPContActualSectorChartEquivariantInputs.measure a) := by
    rw [← hmap]
    apply (integrable_map_measure hG.aestronglyMeasurable hem.aemeasurable).mpr
    have hlp := localCoefficient_memLp a r
    have hi := (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
    convert hi using 1
    funext y
    have hy := (KPContActualCotangentPieceHilbertSum.coordinates a y).property
    change ‖liftExtension a (coefficient r.val a) ((baseReindex (F:=F)).symm (emb y))‖^2 =
      ‖localCoefficient a r.val y‖^2
    have hy' : labeledAInv (placeEquiv F ζ hζ) y.val ∈ KPContCotangentOverlapRationalBranches.omega a := hy
    simp only [emb, fromActual,LinearIsometryEquiv.symm_apply_apply,liftExtension,
      localCoefficient,KPContActualCotangentPieceHilbertSum.coordinates]
    rw [dif_pos hy']
  have hw : AEMeasurable (fun x => ENNReal.ofReal (weight a x)) (volume.restrict (chart a)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((scalarData a).smooth_weight.continuousOn.aemeasurable (scalarData a).open_chart.measurableSet)
  have hweighted := (integrable_withDensity_iff (show Measurable (fun x => ENNReal.ofReal (weight a x)) from by
      unfold weight KPArch.volumeDensity KPArch.height toActual labeledA
      fun_prop) (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).mp hGi
  apply hweighted.congr
  filter_upwards [ae_restrict_mem (scalarData a).open_chart.measurableSet] with x hx
  simp only [covariantFirst,actualZeroConnection,zero_apply,add_zero]
  rw [actualInverseMetric_decode,
    ENNReal.toReal_ofReal (show 0 ≤ weight a x from ((scalarData a).positive_weight x hx).le)]
  exact mul_comm _ _

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContLocalNorm KPCompactInteriorH1
 def scalarVector (f : ℂ) : V 1 := WithLp.toLp 2 (fun _ => f)
private theorem scalarVector_norm (f : ℂ) : ‖scalarVector f‖ = ‖f‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp [scalarVector, Real.sqrt_sq (norm_nonneg _)]
 def oneIndex {n : ℕ} (j : Fin n) : MultiIndex n 1 :=
  ⟨fun i => if i = j then ⟨1,by omega⟩ else ⟨0,by omega⟩,by
    simp only [apply_ite Fin.val]
    simp⟩
private theorem one_dirs {n : ℕ} (j : Fin n) : (oneIndex j).directions = [j] := by
  classical
  simp only [MultiIndex.directions, oneIndex, apply_ite Fin.val, Fin.val_one, Fin.val_zero,
    List.replicate_one, List.replicate_zero]
  have hh : ∀ l : List (Fin n), l.flatMap (fun i => if i = j then [i] else []) = l.filter (· = j) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => by_cases hij : i = j <;> simp [hij,ih]
  have hrep (i : Fin n) : List.replicate (if i = j then 1 else 0) i = if i = j then [i] else [] := by
    split_ifs <;> simp
  simp_rw [hrep]
  rw [hh,List.filter_eq]
  simp
private theorem sobolev_weakFirst_on_ball {n : ℕ} (B : LocalBall n) (h : IntegerSobolev B 1) :
    WeakFirst B.toOpens (fun x => scalarVector (h.derivatives ⟨fun _ => 0,by simp⟩ x))
      (fun j x => scalarVector (h.derivatives (oneIndex j) x)) := by
  have localLp (u : BallL2 B) : LocallyL2 B.toOpens (fun x => scalarVector (u x)) := by
    have hm : MemLp (fun x => scalarVector (u x)) 2 (volume.restrict B.carrier) :=
      (Lp.memLp u).congr_norm (by
        have hc : Continuous scalarVector := by
          unfold scalarVector
          fun_prop
        exact hc.comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => (scalarVector_norm (u x)).symm)
    exact ⟨hm.aestronglyMeasurable, fun L hL hLB => hm.mono_measure (Measure.restrict_mono hLB le_rfl)⟩
  refine ⟨localLp _,fun j => localLp _,?_⟩
  intro j ψ a
  have hw := h.weak_derivatives (oneIndex j) ψ
  have hd : (oneIndex j).degree = 1 := by
    simp only [MultiIndex.degree,oneIndex,apply_ite Fin.val,Fin.val_one,Fin.val_zero]
    simp
  simpa only [scalarVector,PiLp.toLp_apply, coordinatePartial, coordinateDirection,
    coordinateDerivative,one_dirs,coordinateDerivativeList,hd,pow_one,neg_mul,one_mul]
    using (show (∫ x in (B.toOpens : Set (E n)), (h.derivatives ⟨fun _ => 0,by simp⟩) x *
      coordinateDerivative (oneIndex j) (fun y => ψ y) x) =
      (-1 : ℂ) ^ (oneIndex j).degree * (∫ x in (B.toOpens : Set (E n)),
        (h.derivatives (oneIndex j)) x * ψ x) from hw)
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
attribute [local instance 2000] KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU
open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings KPContActualSectorTestDifferentialDescent
open KPContActualSectorFormWeakLocalization KPContActualCotangentPieceHilbertSum
open KPContCotangentOverlapRationalBranches KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ} {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ} {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem fields_apply (s : Sections F ζ hζ U R P H)
    (a : ActualChart (U:=U) (H:=H)) (x : omega a) :
    sectionFields s a x = (s a.component).val (labeledA (placeEquiv F ζ hζ) x.val) := by
  have hcoe : (isotropyChart a).coefficient s x.val =
      (KPCuspGenuineMonodromy.chi F ζ hζ ((isotropyChart a).splitting x.val) : ℂ) *
        (s a.component).val
          ((isotropyChart a).kind.representative • labeledA (isotropyChart a).places x.val) := rfl
  rw [sectionFields, hcoe]
  simp [isotropyChart, KPContCotangentActualOverlap.ChartKind.representative]
private theorem norm_toBase (s : Sections F ζ hζ U R P H)
    (a : ActualChart (U:=U) (H:=H)) (y : a.domain) :
    sectionNorm F ζ hζ U R P H s (a.toBase y) = ‖(s a.component).val y.val‖ := by
  rw [show a.toBase y = (H.atlas U).components ⟨a.component, Quotient.mk _ y.val⟩ from
    ((H.atlas U).components_formula a.component _).symm, sectionNorm_component]

private theorem chart_fields_eq_imp_mk_eq
    (s t : BorelL2Sections F ζ hζ U R P H)
    (hfields : ∀ a : ActualChart (U:=U) (H:=H),
      (fun y : a.domain => sectionFields s.val a (coordinates a y)) =ᵐ[a.liftedMeasure]
      (fun y => sectionFields t.val a (coordinates a y))) :
    mk F ζ hζ U R P H s = mk F ζ hζ U R P H t := by
  apply (mk_eq_mk_iff F ζ hζ U R P H s t).mpr
  obtain ⟨cover⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hchart (n : ℕ) : squaredNorm F ζ hζ U R P H (s.val-t.val)
      =ᵐ[(KPContActualSectorCotangentL2.muU F ζ hζ U R P).restrict (cover.chart n).baseDomain] 0 := by
    let a := cover.chart n
    have hcoef : (fun y : a.domain => (s.val a.component).val y.val) =ᵐ[a.liftedMeasure]
        (fun y => (t.val a.component).val y.val) := by
      have he := hfields a
      filter_upwards [he] with y hy
      have hi : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y.val) = y.val := by
        funext k
        simp [labeledA, labeledAInv]
      simpa only [fields_apply, coordinates, hi] using hy
    have hnorm : ∀ᵐ y ∂a.liftedMeasure,
        squaredNorm F ζ hζ U R P H (s.val-t.val) (a.toBase y) = 0 := by
      filter_upwards [hcoef] with y hy
      unfold squaredNorm
      rw [norm_toBase]
      simp [hy]
    rw [← (cover.properties n).exact_pushforward]
    apply (ae_map_iff (cover.properties n).measurable.aemeasurable ?_).mpr hnorm
    exact measurableSet_eq_fun (squaredNorm_measurable F ζ hζ U R P H (s.val-t.val)
      (fun i => by simpa using (s.property.1 i).sub (t.property.1 i))) measurable_const
  have he := (ae_restrict_iUnion_iff (fun n => (cover.chart n).baseDomain)
    (fun x => squaredNorm F ζ hζ U R P H (s.val-t.val) x = 0)).mpr hchart
  rwa [cover.covers, Measure.restrict_univ] at he
private theorem chart_fields_ae_of_mk_eq
    (s t : BorelL2Sections F ζ hζ U R P H)
    (heq : mk F ζ hζ U R P H s = mk F ζ hζ U R P H t)
    (a : ActualChart (U:=U) (H:=H)) :
    (fun y : a.domain => sectionFields s.val a (coordinates a y)) =ᵐ[a.liftedMeasure]
      (fun y => sectionFields t.val a (coordinates a y)) := by
  have hnorm := (mk_eq_mk_iff F ζ hζ U R P H s t).mp heq
  have hc := KPContActualCotangentCountableShrinking.every_shrunkChart_properties F ζ hζ U R P H a
  have hlocal := ae_mono (Measure.restrict_le_self (s:=a.baseDomain)) hnorm
  rw [← hc.exact_pushforward] at hlocal
  have hme : MeasurableSet {x | squaredNorm F ζ hζ U R P H (s.val-t.val) x = 0} :=
    measurableSet_eq_fun (squaredNorm_measurable F ζ hζ U R P H (s.val-t.val)
      (fun i => by simpa using (s.property.1 i).sub (t.property.1 i))) measurable_const
  have hlift := (ae_map_iff hc.measurable.aemeasurable hme).mp hlocal
  filter_upwards [hlift] with y hy
  unfold squaredNorm at hy
  rw [norm_toBase] at hy
  have hval : (s.val a.component).val y.val = (t.val a.component).val y.val := by
    simp only [ENNReal.ofReal_eq_zero, sq_nonpos_iff] at hy
    have hh : (s.val a.component).val y.val - (t.val a.component).val y.val = 0 := by
      apply norm_eq_zero.mp
      simpa using hy
    exact sub_eq_zero.mp hh
  have hi : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y.val) = y.val := by
    funext k
    simp [labeledA,labeledAInv]
  simpa only [fields_apply,coordinates,hi] using hval

private theorem actualProduct_unique (η : CompactMultiplier (U:=U) (H:=H))
    (u v w : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hv : IsActualProduct η u v) (hw : IsActualProduct η u w) : v = w := by
  obtain ⟨s,t,hs,ht,he⟩ := hv
  obtain ⟨s',t',hs',ht',he'⟩ := hw
  apply (sectorLineIsometry F ζ hζ U R P H).injective
  rw [ht,ht']
  apply chart_fields_eq_imp_mk_eq
  intro a
  have hss := chart_fields_ae_of_mk_eq s s' (hs.symm.trans hs') a
  filter_upwards [he a, he' a, hss] with y h1 h2 h3
  rw [h1,h2,h3]

private theorem compact_multiplier_of_converse
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (hc : ∀ (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
      (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)),
      IsCompact K → SupportedAE (H:=H) u K → ActualWeakH1Loc (H:=H) u →
      u ∈ (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure.domain)
    (η : CompactMultiplier (U:=U) (H:=H))
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) (hu : ActualWeakH1Loc (H:=H) u) :
    ∃! v : KPContActualSectorFriedrichsSynthesis.formDomain F ζ hζ U R P H μG hμG hR realization,
      IsActualProduct η u v.val := by
  obtain ⟨v,hprod,hweak,K,hK,hsupp⟩ := compactMultiplier_product_weakH1 η u hu
  refine ⟨⟨v,hc v K hK hsupp hweak⟩,hprod,?_⟩
  intro w hw
  apply Subtype.ext
  exact actualProduct_unique η u w.val v hw hprod

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings
open KPContActualSectorTestDifferentialDescent
open KPContActualSectorFormWeakLocalization

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

variable (F ζ hζ) (U R P H)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

local notation "A" => KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization
local notation "Q" => KPContActualSectorFriedrichsSynthesis.formDomain F ζ hζ U R P H μG hμG hR realization

structure Properties : Prop where

  compact_converse : ∀ (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
      (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)),
    IsCompact K → SupportedAE (H := H) u K → ActualWeakH1Loc (H := H) u →
    ∃ hu : u ∈ (A).closure.domain,
      IsActualWeakGradient (H := H) u ((A).closure ⟨u, hu⟩) ∧
      ∃ φ : ℕ → S_U F ζ hζ U R P H,
        Filter.Tendsto (fun n => iota (φ n)) Filter.atTop (nhds u) ∧
        Filter.Tendsto (fun n => j (D_U (φ n))) Filter.atTop
          (nhds ((A).closure ⟨u, hu⟩))

  compact_multiplier : ∀ (η : CompactMultiplier (U := U) (H := H))
      (u : KPContSectorClosedLpSubspace.H F ζ hζ R U),
    ActualWeakH1Loc (H := H) u →
    ∃! v : Q, IsActualProduct η u (v : KPContSectorClosedLpSubspace.H F ζ hζ R U)

  form_weak_local : ∀ u : Q,
    ActualWeakH1Loc (H := H) (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) ∧
    IsActualWeakGradient (H := H)
      (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) ((A).closure u)

theorem form_weak_local_of_formDomain (u : Q) :
    ActualWeakH1Loc (H := H) (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) ∧
    IsActualWeakGradient (H := H) (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
      ((A).closure u) :=
  let P' := kp_cont_actual_sector_form_weak_localization F ζ hζ μG hμG U R hR P H realization
  ⟨P'.weak_local u, P'.closed_gradient u⟩

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree

end DedekindZetaZeroFree

namespace DedekindZetaZeroFree

open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings
open KPContActualSectorTestDifferentialDescent
open KPContActualSectorFormWeakLocalization KPContActualSectorCompactWeakFormConverse

theorem formDomain_of_smoothTest_limit
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (φ : ℕ → S_U F ζ hζ U R P H)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (G : KPContActualSectorCotangentL2.V F ζ hζ U R P H)
    (hlim : Filter.Tendsto (fun n => iota (φ n)) Filter.atTop (nhds u))
    (hg : Filter.Tendsto (fun n => j (D_U (φ n))) Filter.atTop (nhds G)) :
    ∃ hu : u ∈ (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR
        realization).closure.domain,
      (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR
        realization).closure ⟨u, hu⟩ = G := by
  let A := KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization
  have hclosable : A.IsClosable :=
    (kp_cont_actual_sector_friedrichs_synthesis F ζ hζ μG hμG U R hR P H
      realization).gradient_closable
  have hs : ∀ n, iota (φ n) ∈ A.domain := fun n => LinearMap.mem_range_self iota (φ n)
  let s : ℕ → A.domain := fun n => ⟨iota (φ n), hs n⟩
  have hlim' : Filter.Tendsto
      (fun n => (s n : KPContSectorClosedLpSubspace.H F ζ hζ R U))
      Filter.atTop (nhds u) := hlim
  have hcauchy : CauchySeq (fun n => A (s n)) := by
    simpa only [s, A, KPContActualSectorFriedrichsSynthesis.A_U,
      KPTestOperator.descend_image] using hg.cauchySeq
  obtain ⟨hu, hgrad, _⟩ :=
    closedGradientForm_closure_characterization A hclosable s u hlim' hcauchy
  have hgrad' : Filter.Tendsto (fun n => j (D_U (φ n))) Filter.atTop
      (nhds (A.closure ⟨u, hu⟩)) := by
    simpa only [s, A, KPContActualSectorFriedrichsSynthesis.A_U,
      KPTestOperator.descend_image] using hgrad
  exact ⟨hu, tendsto_nhds_unique hgrad' hg⟩

end DedekindZetaZeroFree

namespace DedekindZetaZeroFree

open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings
open KPContActualSectorTestDifferentialDescent
open KPContActualSectorFormWeakLocalization KPContActualSectorCompactWeakFormConverse
open KPContActualCotangentMeasurableFamilies

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem compact_converse_of_approximation
    (approx : ∀ (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
        (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
        (s : BorelL2Sections F ζ hζ U R P H) (r : SquareFiniteFamily (U := U) (H := H)),
      IsCompact K →
      sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s →
      SupportedAE (H := H) u K → WeakChartData s r.val →
      ∃ φ : ℕ → S_U F ζ hζ U R P H,
        Filter.Tendsto (fun n => iota (φ n)) Filter.atTop (nhds u) ∧
        Filter.Tendsto (fun n => j (D_U (φ n))) Filter.atTop
          (nhds (KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r)))
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K)
    (hsupp : SupportedAE (H := H) u K) (hweak : ActualWeakH1Loc (H := H) u) :
    ∃ hu : u ∈ (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR
        realization).closure.domain,
      IsActualWeakGradient (H := H) u
        ((KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR
          realization).closure ⟨u, hu⟩) ∧
      ∃ φ : ℕ → S_U F ζ hζ U R P H,
        Filter.Tendsto (fun n => iota (φ n)) Filter.atTop (nhds u) ∧
        Filter.Tendsto (fun n => j (D_U (φ n))) Filter.atTop
          (nhds ((KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR
            realization).closure ⟨u, hu⟩)) := by
  obtain ⟨s, r, hs, hW⟩ :=
    KPContActualSectorCompactWeakFormConverse.actualWeakH1Loc_compactSupport_squareFinite
      u K hK hsupp hweak
  obtain ⟨φ, hlim, hgrad⟩ := approx u K s r hK hs hsupp hW
  obtain ⟨hu, hG⟩ := formDomain_of_smoothTest_limit F ζ hζ μG hμG U R hR P H realization
    φ u (KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r) hlim hgrad
  exact ⟨hu, by rw [hG]; exact ⟨s, r, hs, rfl, hW⟩, φ, hlim, by rw [hG]; exact hgrad⟩

end DedekindZetaZeroFree

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPCompactInteriorH1
private theorem invariant_window {n r : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ) (K : Set (E n)) (hK : IsCompact K)
    (hKD : K ⊆ D.chart) (hKin : ∀ γ, ∀ x ∈ K, D.act γ x ∈ K) :
    ∃ O : TopologicalSpace.Opens (E n), K ⊆ O ∧ IsCompact (closure (O : Set (E n))) ∧
      closure (O : Set (E n)) ⊆ D.chart ∧
      ∀ γ, ∀ x ∈ (O : Set (E n)), D.act γ x ∈ O := by
  obtain ⟨W,hWo,hKW,hWsub,hWcompact⟩ :=
    exists_open_between_and_isCompact_closure hK D.open_chart hKD
  let V : Set (E n) := ⋂ γ : Γ, D.chart ∩ D.act γ ⁻¹' W
  have hVo : IsOpen V := isOpen_iInter_of_finite (fun γ =>
    (D.smooth_action γ).continuousOn.isOpen_inter_preimage D.open_chart hWo)
  have hKV : K ⊆ V := by
    intro x hx
    exact Set.mem_iInter.mpr fun γ => ⟨hKD hx, hKW (hKin γ x hx)⟩
  have hVW : V ⊆ W := by
    intro x hx
    have hh := Set.mem_iInter.mp hx (1 : Γ)
    have h := hh.2
    change D.act 1 x ∈ W at h
    simpa only [D.act_one x hh.1] using h
  have hVclose : IsCompact (closure V) := hWcompact.of_isClosed_subset isClosed_closure (closure_mono hVW)
  have hVchart : closure V ⊆ D.chart := (closure_mono hVW).trans hWsub
  refine ⟨⟨V,hVo⟩,hKV,hVclose,hVchart,?_⟩
  intro γ x hx
  change D.act γ x ∈ V
  refine Set.mem_iInter.mpr fun δ => ⟨D.act_mem γ x (Set.mem_iInter.mp hx 1).1, ?_⟩
  change D.act δ (D.act γ x) ∈ W
  rw [← D.act_mul δ γ x (Set.mem_iInter.mp hx 1).1]
  exact (Set.mem_iInter.mp hx (δ*γ)).2
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

open scoped Classical NumberField ContDiff
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContCotangentOverlapRationalBranches
open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContActualSectorChartEquivariantInputs KPContLocalNorm KPCompactInteriorH1
open KPContActualSectorFormWeakLocalization KPContSectorPhaseComponentCharts
open KPContActualSectorTestDifferentialDescent KPContActualCotangentChartRestriction KPContActualCotangentMeasurableFamilies KPContCotangentActualGenuineTwistIsotropy
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem flat_smooth_to_localTest (a : ActualChart (U:=U) (H:=H))
    (h : KPCompactInteriorH1.E (3*d F) → V 1) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hs : tsupport h ⊆ chart a)
    (he : ∀ γ x, x ∈ chart a → h (action a γ x) = scalarCocycle a γ x (h x)) :
    ∃ f : localScalarTests a,
      (∀ x : omega a, f.val x = scalarReindex.symm (h (baseReindex x.val))) ∧
      (∀ x : KPCompactInteriorH1.E (3*d F), liftExtension a f.val (baseReindex.symm x) = scalarReindex.symm (h x)) := by
  let g : KPContCotangentActualOverlap.M F → ℂ := fun x => scalarReindex.symm (h (baseReindex x))
  let f : omega a → ℂ := fun x => g x.val
  have hscalar : ContDiff ℝ ∞ (fun z : V 1 => scalarReindex.symm z) := by
    change ContDiff ℝ ∞ (fun z : V 1 => z 0)
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℂ) 0).contDiff
  have hg : ContDiff ℝ ∞ g := hscalar.comp
      (hh.comp baseReindex.toContinuousLinearEquiv.contDiff)
  have hext : ∀ x : KPContCotangentActualOverlap.M F, liftExtension a f x = g x := by
    intro x
    by_cases hx : x ∈ omega a
    · simp [liftExtension, hx, f]
    · have hz : h (baseReindex x) = 0 := image_eq_zero_of_notMem_tsupport (fun hh => hx (by
        have ht := hs hh
        simpa [chart, toActual, omega] using ht))
      simp [liftExtension, hx, g, hz]
  let L : Set (KPContCotangentActualOverlap.M F) := baseReindex.symm '' tsupport h
  have hL : IsCompact L := hc.image baseReindex.symm.continuous
  have hLω : L ⊆ omega a := by
    rintro x ⟨y,hy,rfl⟩
    simpa [chart, toActual, omega] using hs hy
  have hq : Continuous (q a) := by
    unfold KPContCotangentOverlapRationalBranches.q KPFiniteCuspAtlas.componentMap KPCuspSiegel.projection
    apply continuous_quotient_mk'.comp
    apply Continuous.prodMk _ continuous_const
    unfold labeledA
    fun_prop
  have hlocal : localSupport a f ⊆ q a '' L := by
    apply closure_minimal _ (hL.image hq).isClosed
    rintro y ⟨x,⟨hx,hfx⟩,rfl⟩
    refine ⟨x,?_,rfl⟩
    refine ⟨baseReindex x,subset_tsupport _ ?_,by simp⟩
    intro hz
    exact hfx (by simp [f,g,hz])
  have hbase : q a '' L ⊆ a.baseDomain := by
    rintro y ⟨x,hx,rfl⟩
    refine ⟨⟨labeledA (placeEquiv F ζ hζ) x,hLω hx⟩,rfl⟩
  refine ⟨⟨f,⟨⟨g,hg.contDiffOn,fun _ => rfl⟩,?_,
    (hL.image hq).of_isClosed_subset isClosed_closure hlocal,hlocal.trans hbase⟩⟩,
    fun _ => rfl,?_⟩
  · intro γ x hx
    have ht := he γ (baseReindex x) (by simpa [chart,toActual,omega] using hx)
    have hs' := congrArg scalarReindex.symm ht
    simpa [f,g,action,scalarCocycle,scalarPhase,isotropyArrow,isotropyChart,Arrow.phase,ChartKind.representative] using hs'
  · intro x
    rw [hext]
    simp [g]
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContActualCotangentCountableShrinking KPContCotangentOverlapRationalBranches
open KPContActualCotangentPieceHilbertSum KPContActualSectorFiniteSupportPartition
open KPContCotangentActualOverlap KPContActualSectorTestDifferentialDescent
open scoped BigOperators
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem partition_products_reconstruct {n : ℕ}
    (C : Fin n → ActualChart (U:=U) (H:=H))
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (Q : FinitePartition F ζ hζ U R P H C K O)
    (η : Fin n → CompactMultiplier (U:=U) (H:=H))
    (hη : ∀ i, (η i).val.val = Q.multiplier i)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (v : Fin n → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hv : ∀ i, IsActualProduct (η i) u (v i))
    (hsupp : SupportedAE (H:=H) u K) : ∑ i, v i = u := by
  obtain ⟨s,hs,hzero⟩ := hsupp
  choose si ti hsi hti hprod using hv
  apply (sectorLineIsometry F ζ hζ U R P H).injective
  rw [map_sum,hs]
  have ht : (∑ i, (sectorLineIsometry F ζ hζ U R P H) (v i)) =
      mk F ζ hζ U R P H (∑ i, ti i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hti i
  rw [ht]
  apply chart_fields_eq_imp_mk_eq
  intro a
  have hp := every_shrunkChart_properties F ζ hζ U R P H a
  have hz : ∀ᵐ y ∂a.liftedMeasure, a.toBase y ∉ K →
      sectionFields s.val a (coordinates a y) = 0 := by
    have hh : ∀ᵐ y ∂a.liftedMeasure, a.toBase y ∉ K →
        squaredNorm F ζ hζ U R P H s.val (a.toBase y) = 0 :=
      ae_of_ae_map hp.measurable.aemeasurable (by
        rw [hp.exact_pushforward]
        exact hzero.filter_mono (ae_mono Measure.restrict_le_self))
    filter_upwards [hh] with y hy hnot
    have hn := hy hnot
    simp only [squaredNorm,norm_toBase,ENNReal.ofReal_eq_zero,sq_nonpos_iff] at hn
    have he := norm_eq_zero.mp hn
    have hi : labeledA (placeEquiv F ζ hζ)
        (labeledAInv (placeEquiv F ζ hζ) y.val) = y.val := by
      funext k; simp [labeledA,labeledAInv]
    simpa [fields_apply,coordinates,hi] using he
  have he : ∀ i, ∀ᵐ y ∂a.liftedMeasure,
      sectionFields (ti i).val a (coordinates a y) =
        ((η i).val.val (a.toBase y) : ℂ) * sectionFields s.val a (coordinates a y) := by
    intro i
    have hh := chart_fields_ae_of_mk_eq (si i) s ((hsi i).symm.trans hs) a
    filter_upwards [hprod i a,hh] with y hy hh
    rw [hh] at hy
    have hi : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y.val) = y.val := by
      funext k; simp [labeledA,labeledAInv]
    simpa only [cutoffLift,coordinates,q,hi,ShrunkChart.toBase] using hy
  have heall := (ae_all_iff).mpr he
  filter_upwards [heall,hz] with y hy hz
  have hsum : sectionFields (∑ i, ti i).val a (coordinates a y) =
      ∑ i, sectionFields (ti i).val a (coordinates a y) := by
    simp [fields_apply, Submodule.coe_sum, Finset.sum_apply]
  rw [hsum]
  simp_rw [hy, hη]
  rw [← Finset.sum_mul]
  by_cases hmem : a.toBase y ∈ K
  · have hh : (∑ i, (Q.multiplier i (a.toBase y) : ℂ)) = 1 := by
      exact_mod_cast Q.partition _ (Q.contains_compact hmem)
    rw [hh,one_mul]
  · rw [hz hmem,mul_zero]
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContActualSectorTestDifferentialDescent KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContActualSectorFiniteSupportPartition
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
 def partitionMultiplier {n : ℕ}
    (C : Fin n → ActualChart (U:=U) (H:=H))
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (Q : FinitePartition F ζ hζ U R P H C K O) (i : Fin n) :
    CompactMultiplier (U:=U) (H:=H) :=
  ⟨⟨Q.multiplier i, by
    intro a
    refine ⟨fun x => Q.multiplier i (q a x), ?_, fun _ => rfl⟩
    have hh := Q.smooth i ((H.atlas U).representative a.component)
    have hl : ContDiff ℝ (⊤ : ℕ∞) (labeledA (placeEquiv F ζ hζ)) := by
      exact KPContActualGlobalGreen.contDiff_labeledA
    exact (hh.comp hl).contDiffOn⟩, Q.compact_support i⟩
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPCompactInteriorH1
private theorem compact_invariant_saturation {n r : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ) (L : Set (E n)) (hL : IsCompact L)
    (hLD : L ⊆ D.chart) :
    ∃ K : Set (E n), IsCompact K ∧ L ⊆ K ∧ K ⊆ D.chart ∧
      ∀ γ, ∀ x ∈ K, D.act γ x ∈ K := by
  let K : Set (E n) := ⋃ γ : Γ, D.act γ '' L
  have hK : IsCompact K := isCompact_iUnion (fun γ =>
    hL.image_of_continuousOn ((D.smooth_action γ).continuousOn.mono hLD))
  have hLK : L ⊆ K := by
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨1,x,hx,?_⟩
    exact D.act_one x (hLD hx)
  have hKD : K ⊆ D.chart := by
    intro x hx
    obtain ⟨γ,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    exact D.act_mem γ y (hLD hy)
  refine ⟨K,hK,hLK,hKD,?_⟩
  intro δ x hx
  obtain ⟨γ,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
  apply Set.mem_iUnion.mpr
  exact ⟨δ*γ,y,hy,D.act_mul δ γ y (hLD hy)⟩
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContActualSectorTestDifferentialDescent KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContActualSectorFiniteSupportPartition
open KPContActualSectorChartEquivariantInputs KPContLocalNorm KPCompactInteriorH1
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem partition_flat_window {n : ℕ}
    (C : Fin n → ActualChart (U:=U) (H:=H))
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (Q : FinitePartition F ζ hζ U R P H C K O) (i : Fin n) :
    ∃ L : Set (KPCompactInteriorH1.E (3*d F)), IsCompact L ∧ L ⊆ chart (C i) ∧
      (∀ γ, ∀ x ∈ L, action (C i) γ x ∈ L) ∧
      (∀ x ∈ chart (C i), x ∉ L → Q.multiplier i (q (C i) (baseReindex.symm x)) = 0) ∧
      ∃ N : TopologicalSpace.Opens (KPCompactInteriorH1.E (3*d F)), L ⊆ N ∧
        IsCompact (closure (N : Set (KPCompactInteriorH1.E (3*d F)))) ∧
        closure (N : Set (KPCompactInteriorH1.E (3*d F))) ⊆ chart (C i) ∧
        ∀ γ, ∀ x ∈ (N : Set (KPCompactInteriorH1.E (3*d F))), action (C i) γ x ∈ N := by
  let L₀ : Set (KPCompactInteriorH1.E (3*d F)) :=
    fromActual (ζ:=ζ) (hζ:=hζ) '' tsupport (Q.lift i)
  have hfrom : Continuous (fromActual (F:=F) (ζ:=ζ) (hζ:=hζ)) := by
    unfold fromActual labeledAInv
    fun_prop
  have hcompact : IsCompact L₀ := (Q.lift_compact_support i).image hfrom
  have hLchart : L₀ ⊆ chart (C i) := by
    rintro x ⟨y,hy,rfl⟩
    change toActual (fromActual (ζ:=ζ) (hζ:=hζ) y) ∈ (C i).domain
    have hh : toActual (ζ:=ζ) (hζ:=hζ) (fromActual (ζ:=ζ) (hζ:=hζ) y) = y := by
      simp only [toActual,fromActual,LinearIsometryEquiv.symm_apply_apply]
      funext k; simp [labeledA,labeledAInv]
    rw [hh]
    exact Q.lift_support_subset i hy
  obtain ⟨L,hL,hL₀L,hLD,hLi⟩ := compact_invariant_saturation (scalarData (C i)) L₀ hcompact hLchart
  obtain ⟨N,hLN,hNc,hND,hNi⟩ := invariant_window (scalarData (C i)) L hL hLD hLi
  refine ⟨L,hL,hLD,hLi,?_,N,hLN,hNc,hND,hNi⟩
  intro x hx hxL
  have hxL₀ : x ∉ L₀ := fun hh => hxL (hL₀L hh)
  have ht : toActual (ζ:=ζ) (hζ:=hζ) x ∉ tsupport (Q.lift i) := by
    intro hh
    apply hxL₀
    refine ⟨toActual (ζ:=ζ) (hζ:=hζ) x,hh,?_⟩
    simp only [fromActual,toActual]
    have hh : labeledAInv (placeEquiv F ζ hζ) (labeledA (placeEquiv F ζ hζ) (baseReindex.symm x)) =
        baseReindex.symm x := by
      apply PiLp.ext; intro k; simp [labeledA,labeledAInv]
    rw [hh,LinearIsometryEquiv.apply_symm_apply]
  have hz := image_eq_zero_of_notMem_tsupport ht
  have hr := Q.lift_restriction i ⟨toActual (ζ:=ζ) (hζ:=hζ) x,hx⟩
  exact hr.symm.trans hz
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContActualSectorTestDifferentialDescent KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContSectorLineL2Isometry
open KPContActualCotangentPieceHilbertSum KPContActualSectorChartEquivariantInputs
open KPContLocalNorm KPContCotangentActualGenuineTwistIsotropy
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
attribute [local instance 2000] KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU
private theorem chart_scalar_fromActual (s : BorelL2Sections F ζ hζ U R P H)
    (a : ActualChart (U:=U) (H:=H)) (y : a.domain) :
    scalarCoordinate s a (fromActual (ζ:=ζ) (hζ:=hζ) y.val) = sectionFields s.val a (coordinates a y) := by
  have hi : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y.val) = y.val := by
    funext k; simp [labeledA,labeledAInv]
  simp [scalarCoordinate,fromActual,liftExtension,omega,hi,coordinates]
private theorem scalarCoordinate_measurable (s : BorelL2Sections F ζ hζ U R P H)
    (a : ActualChart (U:=U) (H:=H)) : Measurable (scalarCoordinate s a) := by
  apply measurable_extension
  have he : sectionFields s.val a = fun x => (s.val a.component).val (labeledA (placeEquiv F ζ hζ) x.val) := by
    funext x; exact fields_apply _ _ _
  rw [he]
  apply (s.property.1 a.component).comp
  exact (KPContActualGlobalGreen.contDiff_labeledA.continuous.comp continuous_subtype_val).measurable
private theorem scalarCoordinate_of_product
    (η : CompactMultiplier (U:=U) (H:=H)) (hη : Measurable η.val.val)
    (u v : KPContSectorClosedLpSubspace.H F ζ hζ R U) (hv : IsActualProduct η u v)
    (s t : BorelL2Sections F ζ hζ U R P H)
    (hs : sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s)
    (ht : sectorLineIsometry F ζ hζ U R P H v = mk F ζ hζ U R P H t)
    (a : ActualChart (U:=U) (H:=H)) :
    scalarCoordinate t a =ᵐ[measure a]
      fun x => (η.val.val (KPContCotangentOverlapRationalBranches.q a (baseReindex.symm x)) : ℂ) * scalarCoordinate s a x := by
  obtain ⟨s',t',hs',ht',hprod⟩ := hv
  have hst := chart_fields_ae_of_mk_eq s' s (hs'.symm.trans hs) a
  have htt := chart_fields_ae_of_mk_eq t' t (ht'.symm.trans ht) a
  have hq : Measurable (fun x : KPContLocalNorm.Space (3*d F) =>
      KPContCotangentOverlapRationalBranches.q a (baseReindex.symm x)) := by
    apply Continuous.measurable
    unfold KPContCotangentOverlapRationalBranches.q KPFiniteCuspAtlas.componentMap KPCuspSiegel.projection
    apply continuous_quotient_mk'.comp
    apply Continuous.prodMk _ continuous_const
    exact KPContActualGlobalGreen.contDiff_labeledA.continuous.comp baseReindex.symm.continuous
  unfold KPContActualSectorChartEquivariantInputs.measure
  rw [← lifted_measure_transport (a:=a)]
  apply (ae_map_iff (by
      apply Continuous.aemeasurable
      have hf : Continuous (fromActual (F:=F) (ζ:=ζ) (hζ:=hζ)) := by
        unfold fromActual labeledAInv
        fun_prop
      exact hf.comp continuous_subtype_val : AEMeasurable (fun y : a.domain => fromActual (ζ:=ζ) (hζ:=hζ) y.val) a.liftedMeasure)
    (measurableSet_eq_fun (scalarCoordinate_measurable t a)
      ((Complex.measurable_ofReal.comp (hη.comp hq)).mul (scalarCoordinate_measurable s a)))).mpr
  filter_upwards [hprod a,hst,htt] with y hy h1 h2
  change scalarCoordinate t a (fromActual y.val) =
    (η.val.val (KPContCotangentOverlapRationalBranches.q a (baseReindex.symm (fromActual y.val))) : ℂ) *
      scalarCoordinate s a (fromActual y.val)
  rw [chart_scalar_fromActual,chart_scalar_fromActual]
  rw [← h2,hy,h1]
  simp only [cutoffLift,coordinates,fromActual,LinearIsometryEquiv.symm_apply_apply]
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContActualSectorTestDifferentialDescent KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContSectorLineL2Isometry
open KPContActualCotangentPieceHilbertSum KPContActualSectorChartEquivariantInputs
open KPContLocalNorm KPContCotangentActualGenuineTwistIsotropy KPCompactInteriorH1
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem scalarCoordinate_equivariant (s : BorelL2Sections F ζ hζ U R P H)
    (a : ActualChart (U:=U) (H:=H)) (γ : Gamma a) (x : Space (3*d F)) (hx : x ∈ chart a) :
    scalarReindex (scalarCoordinate s a (action a γ x)) =
      scalarCocycle a γ x (scalarReindex (scalarCoordinate s a x)) := by
  have hp : baseReindex.symm x ∈ omega a := hx
  have ha : (isotropyArrow a γ).psi (baseReindex.symm x) ∈ omega a := KPContActualCotangentMeasurableFamilies.isotropy_mem a γ _ hp
  have he := (unitary_phase (isotropyArrow a γ)).2.2.2 s.val (baseReindex.symm x)
    (KPContActualCotangentMeasurableFamilies.omega_subset_larger a hp)
  have hphase : (isotropyArrow a γ).phase (baseReindex.symm x) =
      (KPCuspGenuineMonodromy.chi F ζ hζ γ.val.2 : ℂ) := by
    simp [Arrow.phase,isotropyArrow,isotropyChart]
  simp only [scalarCoordinate,action,LinearIsometryEquiv.symm_apply_apply,liftExtension,dif_pos hp,dif_pos ha]
  change scalarReindex ((isotropyChart a).coefficient s.val _) = _
  rw [he,hphase]
  simp [scalarCocycle,scalarPhase,sectionFields]
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContActualSectorTestDifferentialDescent KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContSectorLineL2Isometry KPContActualSectorFiniteSupportPartition
open KPContActualCotangentPieceHilbertSum KPContActualSectorChartEquivariantInputs
open KPContLocalNorm KPCompactInteriorH1 KPContActualCotangentMeasurableFamilies

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem partition_localized_weak_data {n : ℕ}
    (C : Fin n → ActualChart (U:=U) (H:=H))
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (Q : FinitePartition F ζ hζ U R P H C K O) (i : Fin n)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) (hu : ActualWeakH1Loc (H:=H) u) :
    ∃ (v : KPContSectorClosedLpSubspace.H F ζ hζ R U)
      (t : BorelL2Sections F ζ hζ U R P H) (r : SquareFiniteFamily (U:=U) (H:=H))
      (L : Set (KPCompactInteriorH1.E (3*d F)))
      (N : TopologicalSpace.Opens (KPCompactInteriorH1.E (3*d F))),
      IsActualProduct (partitionMultiplier C K O Q i) u v ∧
      sectorLineIsometry F ζ hζ U R P H v = mk F ζ hζ U R P H t ∧
      WeakChartData t r.val ∧
      IsCompact L ∧ L ⊆ N ∧ IsCompact (closure (N : Set (KPCompactInteriorH1.E (3*d F)))) ∧
      closure (N : Set (KPCompactInteriorH1.E (3*d F))) ⊆ chart (C i) ∧
      (∀ γ, ∀ x ∈ L, action (C i) γ x ∈ L) ∧
      (∀ γ, ∀ x ∈ (N : Set (KPCompactInteriorH1.E (3*d F))), action (C i) γ x ∈ N) ∧
      (∀ᵐ x ∂volume.restrict (chart (C i)), x ∉ L → scalarCoordinate t (C i) x = 0) ∧
      WeakFirst (chartOpens (scalarData (C i)))
        (fun x => scalarReindex (scalarCoordinate t (C i) x))
        (fun j x => scalarReindex (covariantCoordinate r.val (C i) x j)) ∧
      FiniteHw (chart (C i)) (weight (C i)) (actualInverseMetric (C i)) (actualZeroConnection (C i))
        (fun x => scalarReindex (scalarCoordinate t (C i) x))
        (fun j x => scalarReindex (covariantCoordinate r.val (C i) x j)) := by
  obtain ⟨v,hprod,hv,B,hB,hsupp⟩ := compactMultiplier_product_weakH1 (partitionMultiplier C K O Q i) u hu
  obtain ⟨t,r,ht,hw⟩ := actualWeakH1Loc_compactSupport_squareFinite v B hB hsupp hv
  obtain ⟨L,hL,hLD,hLi,hzero,N,hLN,hNc,hND,hNi⟩ := partition_flat_window C K O Q i
  obtain ⟨s,W,hs,hW⟩ := hu
  have he := scalarCoordinate_of_product (partitionMultiplier C K O Q i) (Q.continuous i).measurable u v hprod s t hs ht (C i)
  have he' := he.filter_mono (weightedMeasure_mutually_absolutelyContinuous
    (chartOpens (scalarData (C i))) (weight (C i)) (scalarData (C i)).smooth_weight
    (scalarData (C i)).positive_weight).2.ae_le
  have hz : ∀ᵐ x ∂volume.restrict (chart (C i)), x ∉ L → scalarCoordinate t (C i) x = 0 := by
    filter_upwards [he',ae_restrict_mem (scalarData (C i)).open_chart.measurableSet] with x hx hxD hxL
    rw [hx]
    change (Q.multiplier i _ : ℂ) * _ = 0
    rw [hzero x hxD hxL]
    simp
  exact ⟨v,t,r,L,N,hprod,ht,hw,hL,hLN,hNc,hND,hLi,hNi,hz,
    weakChartData_weakFirst t r.val hw (C i), actualFiniteHw (C i) v t ht r⟩

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
attribute [local instance 2000] KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU
open KPContActualSectorSmoothTestModules KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualSectorChartEquivariantInputs KPContActualSectorCoordinateNullEquivalence
open KPContActualSectorBallRestriction KPContActualCotangentCountableShrinking

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem lp_norm_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ).toReal := by
  rw [Lp.norm_toLp, ← ENNReal.toReal_pow]
  congr 1
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal))
    (by norm_num) hf.aestronglyMeasurable
  norm_num at h
  rw [h]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_eq_nnnorm]

private theorem scalarProducer_norm_of_supported (a : ActualChart (U:=U) (H:=H))
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hu : SupportedAE (H:=H) u a.baseDomain) : ‖scalarProducer a u‖ = ‖u‖ := by
  obtain ⟨s, hs, hzero⟩ := hu
  have he : scalarProducer a u = (scalar_memLp a s).toLp (scalar s a) := by
    apply Lp.ext
    exact (scalarProducer_spec a u s hs).trans (scalar_memLp a s).coeFn_toLp.symm
  have hm := squaredNorm_measurable F ζ hζ U R P H s.val s.property.1
  have hi : (∫⁻ x, ENNReal.ofReal (‖scalar s a x‖^2) ∂measure a) =
      normIntegral F ζ hζ U R P H s.val := by
    change (∫⁻ x, ENNReal.ofReal (‖scalar s a x‖^2) ∂KPChartL2.weightedMeasure (3*KPContCotangentActualOverlap.d F) (chart a) (weight a)) = _
    rw [← lifted_measure_transport (a:=a)]
    change (∫⁻ x, ENNReal.ofReal (‖scalar s a x‖^2) ∂Measure.map (ActualScalarTransport.emb a) a.liftedMeasure) = _
    rw [(ActualScalarTransport.emb_meas a).lintegral_map]
    have hp : ∀ y : a.domain, ENNReal.ofReal (‖scalar s a (ActualScalarTransport.emb a y)‖^2) =
        squaredNorm F ζ hζ U R P H s.val (a.toBase y) := by
      intro y
      rw [ActualScalarTransport.scalar_pull, squaredNorm,
        ActualScalarTransport.coefficient_norm]
    change (∫⁻ y, ENNReal.ofReal (‖scalar s a (ActualScalarTransport.emb a y)‖^2) ∂a.liftedMeasure) = _
    simp_rw [hp]
    rw [← lintegral_map' hm.aemeasurable (every_shrunkChart_properties F ζ hζ U R P H a).measurable.aemeasurable,
      (every_shrunkChart_properties F ζ hζ U R P H a).exact_pushforward]
    rw [← lintegral_indicator (every_shrunkChart_properties F ζ hζ U R P H a).base_open.measurableSet]
    apply lintegral_congr_ae
    filter_upwards [hzero] with x hx
    by_cases h : x ∈ a.baseDomain
    · simp [h]
    · simp [h, hx h]
  have hn : ‖scalarProducer a u‖^2 = ‖u‖^2 := by
    rw [he, lp_norm_sq, hi]
    rw [← (sectorLineIsometry F ζ hζ U R P H).norm_map u, hs, norm_sq]
  nlinarith [norm_nonneg (scalarProducer a u), norm_nonneg u]

private theorem squaredNorm_sub_zero (s t : Sections F ζ hζ U R P H)
    (x : KPFiniteCuspAtlas.rawXU F ζ hζ U)
    (hs : squaredNorm F ζ hζ U R P H s x = 0)
    (ht : squaredNorm F ζ hζ U R P H t x = 0) :
    squaredNorm F ζ hζ U R P H (s-t) x = 0 := by
  change ENNReal.ofReal (sectionNorm F ζ hζ U R P H s x ^ 2) = 0 at hs
  change ENNReal.ofReal (sectionNorm F ζ hζ U R P H t x ^ 2) = 0 at ht
  have hs0 : sectionNorm F ζ hζ U R P H s x = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hs) (sq_nonneg _))
  have ht0 : sectionNorm F ζ hζ U R P H t x = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp ht) (sq_nonneg _))
  simp only [sectionNorm] at hs0 ht0
  unfold squaredNorm sectionNorm
  generalize hy : (H.atlas U).components.symm x = y at *
  rcases y with ⟨i,y⟩
  induction y using Quotient.inductionOn with
  | h y =>
    simp only [componentNorm, Quotient.lift_mk] at hs0 ht0 ⊢
    have hs' := norm_eq_zero.mp hs0
    have ht' := norm_eq_zero.mp ht0
    simp [hs', ht']

private theorem supportedAE_sub (a : ActualChart (U:=U) (H:=H))
    (u v : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hu : SupportedAE (H:=H) u a.baseDomain)
    (hv : SupportedAE (H:=H) v a.baseDomain) :
    SupportedAE (H:=H) (u-v) a.baseDomain := by
  obtain ⟨s,hs,hzero⟩ := hu
  obtain ⟨t,ht,hzero'⟩ := hv
  refine ⟨s-t, ?_, ?_⟩
  · rw [map_sub, hs, ht, ← map_sub]
  · filter_upwards [hzero,hzero'] with x hx hx'
    intro h
    exact squaredNorm_sub_zero s.val t.val x (hx h) (hx' h)

private theorem scalarProducer_tendsto_of_supported (a : ActualChart (U:=U) (H:=H))
    (f : ℕ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hf : ∀ n, SupportedAE (H:=H) (f n) a.baseDomain)
    (hu : SupportedAE (H:=H) u a.baseDomain)
    (hlim : Filter.Tendsto (fun n => scalarProducer a (f n)) Filter.atTop
      (nhds (scalarProducer a u))) :
    Filter.Tendsto f Filter.atTop (nhds u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  convert hlim using 1
  funext n
  rw [← map_sub]
  exact (scalarProducer_norm_of_supported a (f n-u) (supportedAE_sub a (f n) u (hf n) hu)).symm

open KPContActualSectorTestEmbeddings KPContActualSectorTestDifferentialDescent
private theorem scalarZeroExtension_supportedAE
    (a : ActualChart (U:=U) (H:=H)) (f : localScalarTests a)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    SupportedAE (H:=H) (iota (scalarZeroExtension a f)) a.baseDomain := by
  let g := scalarZeroExtension a f
  have ps := kp_cont_actual_sector_smooth_test_modules F ζ hζ R.adelicHaar R.adelic_isHaar
    U R rfl P H realization
  have hspec := (Classical.choose_spec (scalar_gluing g)).1
  have hcont : Continuous (scalarCovered g).val :=
    (continuous_iff F ζ hζ U R P H (scalarSections g)).mp
      (fun i => (hspec.1 i).continuous)
  let b : BorelL2Scalars F ζ hζ U R :=
    ⟨scalarCovered g, hcont.measurable, scalar_memLp g⟩
  have hb := sectorLineIsometry_representative F ζ hζ U R P H (iota g) b (by rfl)
  have hval : (borelS F ζ hζ U R P H b).val = scalarSections g := by
    change KPContSectorScalarLineAlgebra.S F ζ hζ U R P H (scalarCovered g) = _
    exact ps.covered_realization g
  refine ⟨borelS F ζ hζ U R P H b, hb, Filter.Eventually.of_forall fun x hx => ?_⟩
  rw [hval, squaredNorm]
  have hs : tsupport (sectionNorm F ζ hζ U R P H (scalarSections g)) ⊆ a.baseDomain := by
    rw [← ps.scalar_support, ps.scalar_extension_support]
    exact f.property.2.2.2
  rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))]
  simp

private theorem scalarZeroExtension_tendsto_of_scalarProducer
    (a : ActualChart (U:=U) (H:=H)) (f : ℕ → localScalarTests a)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (hu : SupportedAE (H:=H) u a.baseDomain)
    (hlim : Filter.Tendsto (fun n => scalarProducer a (iota (scalarZeroExtension a (f n))))
      Filter.atTop (nhds (scalarProducer a u))) :
    Filter.Tendsto (fun n => iota (scalarZeroExtension a (f n))) Filter.atTop (nhds u) := by
  exact scalarProducer_tendsto_of_supported a _ u
    (fun n => scalarZeroExtension_supportedAE a (f n) realization) hu hlim

private theorem scalarProducer_zeroExtension_ae
    (a : ActualChart (U:=U) (H:=H)) (f : localScalarTests a)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    scalarProducer a (iota (scalarZeroExtension a f)) =ᵐ[measure a]
      (fun x => liftExtension a f.val ((baseReindex (F:=F)).symm x)) := by
  let g := scalarZeroExtension a f
  have ps := kp_cont_actual_sector_smooth_test_modules F ζ hζ R.adelicHaar R.adelic_isHaar
    U R rfl P H realization
  have hspec := (Classical.choose_spec (scalar_gluing g)).1
  have hcont : Continuous (scalarCovered g).val :=
    (continuous_iff F ζ hζ U R P H (scalarSections g)).mp
      (fun i => (hspec.1 i).continuous)
  let b : BorelL2Scalars F ζ hζ U R :=
    ⟨scalarCovered g, hcont.measurable, scalar_memLp g⟩
  have hb := sectorLineIsometry_representative F ζ hζ U R P H (iota g) b (by rfl)
  have hval : (borelS F ζ hζ U R P H b).val = scalarSections g := by
    change KPContSectorScalarLineAlgebra.S F ζ hζ U R P H (scalarCovered g) = _
    exact ps.covered_realization g
  have hfields : sectionFields (scalarSections g) = g.val := ps.scalar_represented g
  have h := scalarProducer_spec a (iota g) (borelS F ζ hζ U R P H b) hb
  have hg : g.val a = f.val := ps.scalar_restriction_extension a f
  simpa only [scalar, hval, hfields, hg] using h

private theorem scalarZeroExtension_tendsto_of_chartL2
    (a : ActualChart (U:=U) (H:=H)) (f : ℕ → localScalarTests a)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (s : BorelL2Sections F ζ hζ U R P H)
    (hs : sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (hu : SupportedAE (H:=H) u a.baseDomain)
    (hmem : ∀ n, MemLp (fun x => liftExtension a (f n).val ((baseReindex (F:=F)).symm x)) 2 (measure a))
    (hlim : Filter.Tendsto (fun n => (hmem n).toLp
      (fun x => liftExtension a (f n).val ((baseReindex (F:=F)).symm x)))
      Filter.atTop (nhds ((scalar_memLp a s).toLp (scalar s a)))) :
    Filter.Tendsto (fun n => iota (scalarZeroExtension a (f n))) Filter.atTop (nhds u) := by
  apply scalarZeroExtension_tendsto_of_scalarProducer a f u realization hu
  have ht : scalarProducer a u = (scalar_memLp a s).toLp (scalar s a) := by
    apply Lp.ext
    exact (scalarProducer_spec a u s hs).trans (scalar_memLp a s).coeFn_toLp.symm
  have hf : ∀ n, scalarProducer a (iota (scalarZeroExtension a (f n))) =
      (hmem n).toLp (fun x => liftExtension a (f n).val ((baseReindex (F:=F)).symm x)) := by
    intro n
    apply Lp.ext
    exact (scalarProducer_zeroExtension_ae a (f n) realization).trans (hmem n).coeFn_toLp.symm
  simpa only [hf, ht] using hlim

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContActualSectorTestDifferentialDescent KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContSectorLineL2Isometry KPContActualSectorFiniteSupportPartition
open KPContActualSectorChartEquivariantInputs KPContLocalNorm KPCompactInteriorH1
open KPContActualCotangentMeasurableFamilies KPContCotangentActualGenuineTwistIsotropy
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem actual_chart_approximation
    (a : ActualChart (U:=U) (H:=H))
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (s : BorelL2Sections F ζ hζ U R P H) (r : SquareFiniteFamily (U:=U) (H:=H))
    (hs : sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s)
    (hw : WeakChartData s r.val)
    (L : Set (Space (3*d F))) (hL : IsCompact L)
    (hLi : ∀ γ, ∀ x ∈ L, action a γ x ∈ L)
    (N : TopologicalSpace.Opens (Space (3*d F))) (hLN : L ⊆ N)
    (hNc : IsCompact (closure (N : Set (Space (3*d F)))))
    (hND : closure (N : Set (Space (3*d F))) ⊆ chart a)
    (hNi : ∀ γ, ∀ x ∈ (N : Set (Space (3*d F))), action a γ x ∈ N)
    (hz : ∀ᵐ x ∂volume.restrict (chart a), x ∉ L → scalarCoordinate s a x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (h : Space (3*d F) → KPCompactInteriorH1.V 1)
      (herror : FiniteHw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
        (fun x => scalarReindex (scalarCoordinate s a x) - h x)
        (fun j x => scalarReindex (covariantCoordinate r.val a x j) - fderiv ℝ h x (coordinateDirection j)))
      (τ : localScalarTests a),
      ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧
      (∀ x, liftExtension a τ.val (baseReindex.symm x) = (h x) 0) ∧
      Hw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
        (fun x => scalarReindex (scalarCoordinate s a x) - h x)
        (fun j x => scalarReindex (covariantCoordinate r.val a x j) - fderiv ℝ h x (coordinateDirection j)) herror < ε := by
  have hd : 0 < d F := by
    have hp := KPArch.complex_places_of_primitive_twelfth_root F ζ hζ
    rw [show d F = Module.finrank ℚ F / 2 from rfl, ← hp.2.1]
    exact hp.2.2
  obtain ⟨h,he,hsm,hc,ht,heq,hb⟩ := kp_cont_compact_interior_equivariant_h1_approximation
    (3*d F) 1 (by omega) (by omega) (Gamma a) (scalarData a)
    (actualInverseMetric a) (actualZeroConnection a) (actualInverseMetric_invariant a)
    (actualZeroConnection_unitary a) (actualZeroConnection_compatible a)
    L hL hLi N hLN hNc hND hNi
    (fun x => scalarReindex (scalarCoordinate s a x))
    (fun j x => scalarReindex (covariantCoordinate r.val a x j))
    (weakChartData_weakFirst s r.val hw a)
    (by filter_upwards [hz] with x hx hxL; rw [hx hxL]; exact map_zero _)
    (by intro γ; filter_upwards [ae_restrict_mem (scalarData a).open_chart.measurableSet |>.filter_mono
          (withDensity_absolutelyContinuous (volume.restrict (chart a))
            (fun x => ENNReal.ofReal (weight a x))).ae_le] with x hx
        exact scalarCoordinate_equivariant s a γ x hx)
    (actualFiniteHw a u s hs r) ε hε
  obtain ⟨τ,hτ,hflat,hτc,hτs⟩ := smoothChartTest_of_flat a h hsm hc
    (ht.trans (fun x hx => hND (subset_closure hx))) heq
  exact ⟨h,he,τ,hsm,hc,ht,hflat,hb⟩
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContActualSectorTestEmbeddings KPContActualSectorTestDifferentialDescent
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem actual_form_mem_outputs
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hu : u ∈ (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure.domain) :
    IsActualWeakGradient (H:=H) u
      ((KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure ⟨u,hu⟩) ∧
    ∃ φ : ℕ → S_U F ζ hζ U R P H,
      Filter.Tendsto (fun n => iota (φ n)) Filter.atTop (nhds u) ∧
      Filter.Tendsto (fun n => j (D_U (φ n))) Filter.atTop
        (nhds ((KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure ⟨u,hu⟩)) := by
  have hw := (kp_cont_actual_sector_form_weak_localization F ζ hζ μG hμG U R hR P H realization).closed_gradient ⟨u,hu⟩
  obtain ⟨φ,hφ,hD,hE⟩ := (kp_cont_actual_sector_friedrichs_synthesis F ζ hζ μG hμG U R hR P H realization).form_core ⟨u,hu⟩
  exact ⟨hw,φ,hφ,hD⟩
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContActualSectorTestEmbeddings KPContActualSectorTestDifferentialDescent
open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualCotangentPieceHilbertSum KPContCotangentActualOverlap
open KPContCotangentOverlapRationalBranches KPContCotangentActualGenuineTwistIsotropy
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
attribute [local instance 2000] KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

private theorem product_supportedAE_9669
    (η : CompactMultiplier (U:=U) (H:=H))
    (u v : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hv : IsActualProduct η u v)
    (B : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hB : tsupport η.val.val ⊆ B) (hBm : MeasurableSet B) : SupportedAE (H:=H) v B := by
  obtain ⟨s,t,hs,ht,hprod⟩ := hv
  refine ⟨t,ht,?_⟩
  obtain ⟨cover⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hchart (n : ℕ) : ∀ᵐ b ∂(KPContActualSectorCotangentL2.muU F ζ hζ U R P).restrict
      (cover.chart n).baseDomain,
      b ∉ B → squaredNorm F ζ hζ U R P H t.val b = 0 := by
    let a := cover.chart n
    have hlocal : ∀ᵐ y ∂a.liftedMeasure,
        a.toBase y ∉ B → squaredNorm F ζ hζ U R P H t.val (a.toBase y) = 0 := by
      filter_upwards [hprod a] with y hy hnot
      have hi : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y.val) = y.val := by
        funext k; simp [labeledA,labeledAInv]
      have hz : η.val.val (a.toBase y) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hx => hnot (hB hx))
      have hfields : (t.val a.component).val y.val = 0 := by
        change η.val.val (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component) (KPCuspSiegel.projection F _ y.val)) = 0 at hz
        simpa only [fields_apply,coordinates,cutoffLift,hi,KPContCotangentOverlapRationalBranches.q,
          KPContActualCotangentCountableShrinking.ShrunkChart.toBase,hz,
          Complex.ofReal_zero,zero_mul] using hy
      unfold squaredNorm
      rw [norm_toBase,hfields]
      simp
    rw [← (cover.properties n).exact_pushforward]
    apply (ae_map_iff (cover.properties n).measurable.aemeasurable ?_).mpr hlocal
    have hm := squaredNorm_measurable F ζ hζ U R P H t.val t.property.1
    convert hBm.union (measurableSet_eq_fun hm measurable_const) using 1
    ext x
    simp only [Set.mem_union,Set.mem_setOf_eq]
    tauto
  have he := (ae_restrict_iUnion_iff (fun n => (cover.chart n).baseDomain)
    (fun x => x ∉ B → squaredNorm F ζ hζ U R P H t.val x = 0)).mpr hchart
  rwa [cover.covers,Measure.restrict_univ] at he

private theorem form_mem_of_limit_cauchy_9669
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (φ : ℕ → S_U F ζ hζ U R P H)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hlim : Filter.Tendsto (fun n => iota (φ n)) Filter.atTop (nhds u))
    (hC : CauchySeq (fun n => j (D_U (φ n)))) :
    u ∈ (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure.domain := by
  let A := KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization
  have hclosable : A.IsClosable :=
    (kp_cont_actual_sector_friedrichs_synthesis F ζ hζ μG hμG U R hR P H realization).gradient_closable
  let s : ℕ → A.domain := fun n => ⟨iota (φ n), LinearMap.mem_range_self iota (φ n)⟩
  have hC' : CauchySeq (fun n => A (s n)) := by
    simpa only [s,A,KPContActualSectorFriedrichsSynthesis.A_U,KPTestOperator.descend_image] using hC
  exact (closedGradientForm_closure_characterization A hclosable s u hlim hC').choose
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContSectorLineL2Isometry KPContActualCotangentMeasurableFamilies
open KPContCotangentActualOverlap KPCompactInteriorH1 KPContLocalNorm
open KPContActualSectorChartEquivariantInputs KPContActualSectorFiniteSupportPartition
open KPContActualSectorTestEmbeddings KPContActualSectorTestDifferentialDescent
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem finite_partition_form_mem_9669
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    {n : ℕ} (C : Fin n → ActualChart (U:=U) (H:=H))
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (Q : FinitePartition F ζ hζ U R P H C K O)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hsupp : SupportedAE (H:=H) u K)
    (v : Fin n → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hv : ∀ i, IsActualProduct (partitionMultiplier C K O Q i) u (v i))
    (hmem : ∀ i, v i ∈ (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure.domain) :
    u ∈ (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure.domain := by
  have heq : ∑ i, v i = u := partition_products_reconstruct C K O Q
    (partitionMultiplier C K O Q) (fun _ => rfl) u v hv hsupp
  rw [← heq]
  exact Submodule.sum_mem _ (fun i _ => hmem i)
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContSectorLineL2Isometry KPCompactInteriorH1 KPContLocalNorm
open KPContCotangentActualOverlap KPContActualSectorChartEquivariantInputs
open KPContActualSectorTestDifferentialDescent
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

open KPContActualSectorBallRestriction KPContActualSectorCoordinateNullEquivalence
private theorem norm_toLp_l2_9669 {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] (μ : Measure X) (f : X → Y) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, ‖f x‖ ^ (2 : ℕ) ∂μ) := by
  have h := lpNorm_eq_integral_norm_rpow_toReal (μ:=μ) (f:=f)
    (p:=2) (by norm_num) (by norm_num) hf.aestronglyMeasurable
  rw [Lp.norm_toLp,toReal_eLpNorm,h]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← Real.sqrt_eq_rpow]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp only [Real.rpow_ofNat])

private theorem scalar_limit_of_Hw_errors_9669
    (a : ActualChart (U:=U) (H:=H))
    (s : BorelL2Sections F ζ hζ U R P H)
    (r : KPContActualCotangentMeasurableFamilies.SquareFiniteFamily (U:=U) (H:=H))
    (τ : ℕ → localScalarTests a) (h : ℕ → Space (3*d F) → V 1)
    (hext : ∀ n x, liftExtension a (τ n).val (baseReindex.symm x) = (h n x) 0)
    (herr : ∀ n, FiniteHw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
      (fun x => scalarReindex (scalarCoordinate s a x) - h n x)
      (fun j x => scalarReindex (covariantCoordinate r.val a x j) - fderiv ℝ (h n) x (coordinateDirection j)))
    (hsmall : Filter.Tendsto (fun n => Hw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
      (fun x => scalarReindex (scalarCoordinate s a x) - h n x)
      (fun j x => scalarReindex (covariantCoordinate r.val a x j) - fderiv ℝ (h n) x (coordinateDirection j)) (herr n))
      Filter.atTop (nhds 0)) :
    ∃ hmem : ∀ n, MemLp (fun x => liftExtension a (τ n).val (baseReindex.symm x)) 2 (measure a),
      Filter.Tendsto (fun n => (hmem n).toLp (fun x => liftExtension a (τ n).val (baseReindex.symm x)))
        Filter.atTop (nhds ((scalar_memLp a s).toLp (scalar s a))) := by
  let e : ℕ → Space (3*d F) → ℂ := fun n x => scalar s a x - liftExtension a (τ n).val (baseReindex.symm x)
  have he : ∀ n x, e n x = scalarReindex.symm (scalarReindex (scalarCoordinate s a x) - h n x) := by
    intro n x
    rw [map_sub,LinearIsometryEquiv.symm_apply_apply]
    rw [show scalarReindex.symm (h n x) = (h n x) 0 from rfl]
    exact congrArg (fun z => scalar s a x - z) (hext n x)
  have heLp : ∀ n, MemLp (e n) 2 (measure a) := by
    intro n
    have hh := (herr n).1.continuousLinearMap_comp
      scalarReindex.symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact hh.ae_eq (Filter.Eventually.of_forall (fun x => (he n x).symm))
  have hmem : ∀ n, MemLp (fun x => liftExtension a (τ n).val (baseReindex.symm x)) 2 (measure a) := by
    intro n
    convert (scalar_memLp a s).sub (heLp n) using 1
    funext x
    dsimp [e]
    abel
  refine ⟨hmem,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ n, ‖(hmem n).toLp (fun x => liftExtension a (τ n).val (baseReindex.symm x)) -
      (scalar_memLp a s).toLp (scalar s a)‖ =
      l2Norm (measure a) (fun x => scalarReindex (scalarCoordinate s a x) - h n x) (herr n).1 := by
    intro n
    rw [← MemLp.toLp_sub]
    rw [norm_toLp_l2_9669,l2Norm]
    congr 1
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun x => ?_)
    change ‖liftExtension a (τ n).val (baseReindex.symm x) - scalar s a x‖^2 = _
    rw [norm_sub_rev]
    change ‖e n x‖^2 = _
    rw [he,LinearIsometryEquiv.norm_map]
  simp_rw [hnorm]
  apply squeeze_zero (fun n => Real.sqrt_nonneg _) _ hsmall
  intro n
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContSectorLineL2Isometry KPCompactInteriorH1 KPContLocalNorm
open KPContCotangentActualOverlap KPContActualSectorChartEquivariantInputs
open KPContActualSectorTestDifferentialDescent KPContActualSectorTestEmbeddings
open KPContActualCotangentMeasurableFamilies
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem actual_Hw_nonneg_9669 (a : ActualChart (U:=U) (H:=H))
    (f : Space (3*d F) → V 1) (g : Fin (3*d F) → Space (3*d F) → V 1)
    (hf : FiniteHw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a) f g) :
    0 ≤ Hw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a) f g hf :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem chart_form_mem_from_Hw_sequence_9669
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (a : ActualChart (U:=U) (H:=H))
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (s : BorelL2Sections F ζ hζ U R P H) (r : SquareFiniteFamily (U:=U) (H:=H))
    (hs : sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s)
    (hsupp : SupportedAE (H:=H) u a.baseDomain)
    (τ : ℕ → localScalarTests a) (h : ℕ → Space (3*d F) → V 1)
    (hext : ∀ n x, liftExtension a (τ n).val (baseReindex.symm x) = (h n x) 0)
    (herr : ∀ n, FiniteHw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
      (fun x => scalarReindex (scalarCoordinate s a x) - h n x)
      (fun j x => scalarReindex (covariantCoordinate r.val a x j) - fderiv ℝ (h n) x (coordinateDirection j)))
    (hsmall : Filter.Tendsto (fun n => Hw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
      (fun x => scalarReindex (scalarCoordinate s a x) - h n x)
      (fun j x => scalarReindex (covariantCoordinate r.val a x j) - fderiv ℝ (h n) x (coordinateDirection j)) (herr n))
      Filter.atTop (nhds 0))
    (hC : CauchySeq (fun n => j (D_U (scalarZeroExtension a (τ n))))) :
    u ∈ (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure.domain := by
  obtain ⟨hmem,hlim⟩ := scalar_limit_of_Hw_errors_9669 a s r τ h hext herr hsmall
  have hscalar := scalarZeroExtension_tendsto_of_chartL2 a τ u s hs realization hsupp hmem hlim
  exact form_mem_of_limit_cauchy_9669 μG hμG hR realization (fun n => scalarZeroExtension a (τ n)) u hscalar hC
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContSectorLineL2Isometry KPCompactInteriorH1 KPContLocalNorm
open KPContCotangentActualOverlap KPContActualSectorChartEquivariantInputs
open KPContActualSectorTestDifferentialDescent KPContActualSectorTestEmbeddings
open KPContActualCotangentMeasurableFamilies
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem actual_chart_Hw_sequence_9669
    (a : ActualChart (U:=U) (H:=H))
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (s : BorelL2Sections F ζ hζ U R P H) (r : SquareFiniteFamily (U:=U) (H:=H))
    (hs : sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s)
    (hw : WeakChartData s r.val)
    (L : Set (Space (3*d F))) (hL : IsCompact L)
    (hLi : ∀ γ, ∀ x ∈ L, action a γ x ∈ L)
    (N : TopologicalSpace.Opens (Space (3*d F))) (hLN : L ⊆ N)
    (hNc : IsCompact (closure (N : Set (Space (3*d F)))))
    (hND : closure (N : Set (Space (3*d F))) ⊆ chart a)
    (hNi : ∀ γ, ∀ x ∈ (N : Set (Space (3*d F))), action a γ x ∈ N)
    (hz : ∀ᵐ x ∂volume.restrict (chart a), x ∉ L → scalarCoordinate s a x = 0) :
    ∃ (h : ℕ → Space (3*d F) → V 1) (τ : ℕ → localScalarTests a)
      (herr : ∀ n, FiniteHw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
        (fun x => scalarReindex (scalarCoordinate s a x) - h n x)
        (fun j x => scalarReindex (covariantCoordinate r.val a x j) - fderiv ℝ (h n) x (coordinateDirection j))),
      (∀ n, ContDiff ℝ ∞ (h n)) ∧ (∀ n, HasCompactSupport (h n)) ∧
      (∀ n, tsupport (h n) ⊆ N) ∧
      (∀ n x, liftExtension a (τ n).val (baseReindex.symm x) = (h n x) 0) ∧
      Filter.Tendsto (fun n => Hw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
        (fun x => scalarReindex (scalarCoordinate s a x) - h n x)
        (fun j x => scalarReindex (covariantCoordinate r.val a x j) - fderiv ℝ (h n) x (coordinateDirection j)) (herr n))
        Filter.atTop (nhds 0) := by
  have hex (n : ℕ) := actual_chart_approximation a u s r hs hw L hL hLi N hLN hNc hND hNi hz
    (1 / (n+1:ℝ)) (by positivity)
  choose h herr τ hsm hcomp hsub hext hb using hex
  refine ⟨h,τ,herr,hsm,hcomp,hsub,hext,?_⟩
  exact squeeze_zero (fun n => actual_Hw_nonneg_9669 a _ _ (herr n))
    (fun n => (hb n).le) tendsto_one_div_add_atTop_nhds_zero_nat
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContSectorLineL2Isometry KPCompactInteriorH1 KPContLocalNorm
open KPContCotangentActualOverlap KPContActualSectorChartEquivariantInputs
open KPContActualSectorTestDifferentialDescent KPContActualSectorTestEmbeddings
open KPContActualCotangentMeasurableFamilies KPContActualSectorFiniteSupportPartition
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem compact_form_mem_from_local_9669
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (hlocal : ∀ (a : ActualChart (U:=U) (H:=H))
      (v : KPContSectorClosedLpSubspace.H F ζ hζ R U)
      (s : BorelL2Sections F ζ hζ U R P H) (r : SquareFiniteFamily (U:=U) (H:=H)),
      sectorLineIsometry F ζ hζ U R P H v = mk F ζ hζ U R P H s →
      WeakChartData s r.val → SupportedAE (H:=H) v a.baseDomain →
      ∀ (L : Set (Space (3*d F))), IsCompact L →
      (∀ γ, ∀ x ∈ L, action a γ x ∈ L) →
      ∀ (N : TopologicalSpace.Opens (Space (3*d F))), L ⊆ N →
      IsCompact (closure (N : Set (Space (3*d F)))) →
      closure (N : Set (Space (3*d F))) ⊆ chart a →
      (∀ γ, ∀ x ∈ (N : Set (Space (3*d F))), action a γ x ∈ N) →
      (∀ᵐ x ∂volume.restrict (chart a), x ∉ L → scalarCoordinate s a x = 0) →
      v ∈ (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure.domain)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K)
    (hsupp : SupportedAE (H:=H) u K) (hw : ActualWeakH1Loc (H:=H) u) :
    u ∈ (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure.domain := by
  obtain ⟨n,C,hn,hcover,⟨Q⟩⟩ := kp_cont_actual_sector_finite_support_partition
    F ζ hζ U R P H K Set.univ hK isOpen_univ (Set.subset_univ _)
  have hdata := fun i => partition_localized_weak_data C K Set.univ Q i u hw
  choose v s r L N hprod hs hweak hL hLN hNc hND hLi hNi hz hfirst hfin using hdata
  apply finite_partition_form_mem_9669 μG hμG hR realization C K Set.univ Q u hsupp v hprod
  intro i
  have hvSupport : SupportedAE (H:=H) (v i) (C i).baseDomain :=
    product_supportedAE_9669 (partitionMultiplier C K Set.univ Q i) u (v i) (hprod i)
      (C i).baseDomain (fun x hx => (Q.support_subset i hx).1)
      (KPContActualCotangentCountableShrinking.every_shrunkChart_properties F ζ hζ U R P H (C i)).base_open.measurableSet
  exact hlocal (C i) (v i) (s i) (r i) (hs i) (hweak i) hvSupport (L i) (hL i)
    (hLi i) (N i) (hLN i) (hNc i) (hND i) (hNi i) (hz i)
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

noncomputable section
open scoped Classical NumberField ContDiff ContDiff
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContActualSectorTestEmbeddings KPContActualSectorTestDifferentialDescent
open KPContCotangentOverlapRationalBranches KPContCotangentActualOverlap
open KPContActualCotangentMeasurableFamilies KPContActualCotangentPieceHilbertSum
open KPContActualSectorChartEquivariantInputs KPContActualCotangentChartRestriction
open KPContCotangentActualGenuineTwistIsotropy KPContLocalNorm KPCompactInteriorH1
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem port_lp_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = ‖hf.toLp f‖^2 := by
  have h := L2.inner_def (𝕜:=ℂ) (hf.toLp f) (hf.toLp f)
  have hc : inner ℂ (hf.toLp f) (hf.toLp f) = ((‖hf.toLp f‖^2 : ℝ) : ℂ) := by
    convert (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (hf.toLp f)) using 1 <;> norm_cast
  rw [hc] at h
  have he : (∫ x, inner ℂ (hf.toLp f x) (hf.toLp f x) ∂μ) =
      ((∫ x, ‖f x‖^2 ∂μ : ℝ) : ℂ) := by
    calc
      _ = ∫ x, ((‖f x‖^2 : ℝ) : ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with x hx
        simp [hx, inner_self_eq_norm_sq_to_K]
      _ = _ := integral_ofReal
  rw [he] at h
  have hh := congrArg Complex.re h
  simpa only [Complex.ofReal_re] using hh.symm
private theorem scalarZeroExtension_cauchy_of_chartH1
    (a : ActualChart (U:=U) (H:=H)) (f : ℕ → localScalarTests a)
    (L : Set (Space (3*d F))) (hL : IsCompact L) (hLD : L ⊆ chart a)
    (hsm : ∀ n, ContDiff ℝ ∞ (fun x => liftExtension a (f n).val (baseReindex.symm x)))
    (hsupp : ∀ n, tsupport (fun x => liftExtension a (f n).val (baseReindex.symm x)) ⊆ L)
    (hm : ∀ n, MemLp (fun x => liftExtension a (f n).val (baseReindex.symm x)) 2 (measure a))
    (hdm : ∀ n j, MemLp (coordinatePartial j (fun x => liftExtension a (f n).val (baseReindex.symm x))) 2 (measure a))
    (hc : CauchySeq (fun n => (hm n).toLp (fun x => liftExtension a (f n).val (baseReindex.symm x))))
    (hcd : ∀ j, CauchySeq (fun n => (hdm n j).toLp (coordinatePartial j (fun x => liftExtension a (f n).val (baseReindex.symm x))))) :
    CauchySeq (fun n => j (D_U (scalarZeroExtension a (f n)))) := by
  let g : ℕ → Space (3*d F) → ℂ := fun n x => liftExtension a (f n).val (baseReindex.symm x)
  obtain ⟨C,hC,hbound⟩ := scalarZeroExtension_firstJet_bound a L hL hLD
  have hflat (m n : ℕ) : (fun x => liftExtension a (f m-f n).val (baseReindex.symm x)) = g m - g n := by
    funext x
    simp only [g, Pi.sub_apply, liftExtension, Submodule.coe_sub]
    split_ifs <;> simp
  have hsubsupp (m n : ℕ) : tsupport (g m-g n) ⊆ L := by
    rw [sub_eq_add_neg]
    exact (tsupport_add (g m) (-g n)).trans (Set.union_subset (hsupp m) (by simpa using hsupp n))
  have hpartial (m n : ℕ) (k : Fin (3*d F)) :
      coordinatePartial k (g m-g n) = coordinatePartial k (g m)-coordinatePartial k (g n) := by
    funext x
    unfold coordinatePartial
    rw [fderiv_sub ((hsm m).differentiable (by simp) x) ((hsm n).differentiable (by simp) x)]
    rfl
  have hi (m n : ℕ) : Integrable (fun x => ‖(g m-g n) x‖^2 + ∑ k, ‖coordinatePartial k (g m-g n) x‖^2) (measure a) := by
    apply ((hm m).sub (hm n)).integrable_norm_pow (by norm_num) |>.add
    apply integrable_finsetSum
    intro k _
    rw [hpartial]
    exact ((hdm m k).sub (hdm n k)).integrable_norm_pow (by norm_num)
  have he (m n : ℕ) : (∫ x in L, (‖(g m-g n) x‖^2 + ∑ k, ‖coordinatePartial k (g m-g n) x‖^2) ∂measure a) =
      ‖(hm m).toLp (g m)-(hm n).toLp (g n)‖^2 + ∑ k, ‖(hdm m k).toLp (coordinatePartial k (g m))-(hdm n k).toLp (coordinatePartial k (g n))‖^2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
    · rw [integral_add (((hm m).sub (hm n)).integrable_norm_pow (by norm_num)) (by
        apply integrable_finsetSum
        intro k _
        rw [hpartial]
        exact ((hdm m k).sub (hdm n k)).integrable_norm_pow (by norm_num))]
      rw [port_lp_integral (measure a) (g m-g n) ((hm m).sub (hm n)), (hm m).toLp_sub (hm n)]
      congr 1
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro k _
        rw [hpartial, port_lp_integral (measure a) _ ((hdm m k).sub (hdm n k)), (hdm m k).toLp_sub (hdm n k)]
      · intro k _
        rw [hpartial]
        exact ((hdm m k).sub (hdm n k)).integrable_norm_pow (by norm_num)
    · have hz : (g m-g n) x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hsubsupp m n ht))
      have hd : ∀ k, coordinatePartial k (g m-g n) x = 0 := by
        intro k
        apply image_eq_zero_of_notMem_tsupport
        intro ht
        exact hx (hsubsupp m n (tsupport_fderiv_apply_subset ℝ (coordinateDirection k) ht))
      simp [hz, hd]
  have hb (m n : ℕ) : ‖j (D_U (scalarZeroExtension a (f m)))-j (D_U (scalarZeroExtension a (f n)))‖^2 ≤
      C * (‖(hm m).toLp (g m)-(hm n).toLp (g n)‖^2 + ∑ k, ‖(hdm m k).toLp (coordinatePartial k (g m))-(hdm n k).toLp (coordinatePartial k (g n))‖^2) := by
    have h := hbound (f m-f n) (by rw [hflat]; exact hsubsupp m n)
    simp only [show ∀ x, liftExtension a (f m-f n).val (baseReindex.symm x) = (g m-g n) x from congrFun (hflat m n)] at h
    change _ ≤ C * (∫ x in L, (‖(g m-g n) x‖^2 + ∑ k, ‖coordinatePartial k (g m-g n) x‖^2) ∂measure a) at h
    rw [he] at h
    simp only [map_sub] at h
    nlinarith [sq_nonneg ‖iota (scalarZeroExtension a (f m-f n))‖]
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at hc
  simp only [dist_eq_norm] at hc
  have hdlim : ∀ k, Filter.Tendsto (fun p : ℕ × ℕ => ‖(hdm p.1 k).toLp (coordinatePartial k (g p.1))-(hdm p.2 k).toLp (coordinatePartial k (g p.2))‖^2) Filter.atTop (nhds 0) := by
    intro k
    have ht := cauchySeq_iff_tendsto_dist_atTop_0.mp (hcd k)
    simpa only [dist_eq_norm, zero_pow (by norm_num : 2 ≠ 0)] using ht.pow 2
  have hlim := (hc.pow 2).add (tendsto_finsetSum Finset.univ (fun k _ => hdlim k)) |>.const_mul C
  simp only [zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero, mul_zero] at hlim
  have hs := squeeze_zero (fun p : ℕ × ℕ => sq_nonneg ‖j (D_U (scalarZeroExtension a (f p.1)))-j (D_U (scalarZeroExtension a (f p.2)))‖) (fun p => hb p.1 p.2) hlim
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  rw [Real.sqrt_zero] at ht
  convert ht using 1
  funext p
  rw [dist_eq_norm]
  exact (Real.sqrt_sq (norm_nonneg _)).symm
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
open KPContActualSectorSmoothTestModules KPContActualSectorFormWeakLocalization
open KPContSectorLineL2Isometry KPCompactInteriorH1 KPContLocalNorm
open KPContCotangentActualOverlap KPContActualSectorChartEquivariantInputs
open KPContActualSectorTestDifferentialDescent KPContActualSectorTestEmbeddings
open KPContActualCotangentMeasurableFamilies
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem compact_actual_derivatives_memLp
    (a : ActualChart (U:=U) (H:=H)) (C : Set (Space (3*d F)))
    (hC : IsCompact C) (hCD : C ⊆ chart a)
    (f : Space (3*d F) → V 1) (g : Fin (3*d F) → Space (3*d F) → V 1)
    (hw : WeakFirst (chartOpens (scalarData a)) f g)
    (hz : ∀ᵐ x ∂volume.restrict (chart a), x ∉ C → f x = 0) :
    ∀ j, MemLp (g j) 2 (measure a) := by
  have hz' : ∀ᵐ x ∂volume.restrict (chart a), x ∈ chart a \ C → f x = 0 :=
    hz.mono (fun x hx h => hx h.2)
  obtain ⟨hf,hg,_,_,_,_,_,_,he,he'⟩ := compactZeroExtension_properties hC hCD hw hz'
  have h0 : FiniteH0 (chart a) f g :=
    ⟨(hf.mono_measure Measure.restrict_le_self).ae_eq he,
      fun j => ((hg j).mono_measure Measure.restrict_le_self).ae_eq (he' j)⟩
  have hgz : ∀ j, ∀ᵐ x ∂volume.restrict (chart a), x ∉ C → g j x = 0 := by
    intro j
    filter_upwards [weakFirst_zero_off_compact hC hCD hw hz' j,
      ae_restrict_mem (scalarData a).open_chart.measurableSet] with x hx hxD hxC
    exact hx ⟨hxD,hxC⟩
  have ht := (compact_finiteH0_iff_weighted_covariant_memLp (chartOpens (scalarData a))
    C hC hCD (weight a) (scalarData a).smooth_weight (scalarData a).positive_weight
    (actualZeroConnection a) f g h0.1.aestronglyMeasurable
    (fun j => (h0.2 j).aestronglyMeasurable) hz hgz).mp h0
  intro j
  have hh := ht.2 j
  change MemLp (fun x => g j x + (0 : V 1 →L[ℂ] V 1) (f x)) 2 (measure a) at hh
  simpa only [zero_apply,add_zero] using hh

set_option maxHeartbeats 1600000 in
private theorem chart_weighted_derivative_cauchy_from_Hw
    (a : ActualChart (U:=U) (H:=H))
    (s : BorelL2Sections F ζ hζ U R P H) (r : SquareFiniteFamily (U:=U) (H:=H))
    (hw : WeakChartData s r.val)
    (L : Set (Space (3*d F))) (hL : IsCompact L)
    (N : TopologicalSpace.Opens (Space (3*d F))) (hLN : L ⊆ N)
    (hNc : IsCompact (closure (N : Set (Space (3*d F)))))
    (hND : closure (N : Set (Space (3*d F))) ⊆ chart a)
    (hz : ∀ᵐ x ∂volume.restrict (chart a), x ∉ L → scalarCoordinate s a x = 0)
    (τ : ℕ → localScalarTests a) (h : ℕ → Space (3*d F) → V 1)
    (hsm : ∀ n, ContDiff ℝ ∞ (h n)) (hcomp : ∀ n, HasCompactSupport (h n))
    (hsub : ∀ n, tsupport (h n) ⊆ N)
    (hext : ∀ n x, liftExtension a (τ n).val (baseReindex.symm x) = (h n x) 0)
    (herr : ∀ n, FiniteHw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
      (fun x => scalarReindex (scalarCoordinate s a x) - h n x)
      (fun j x => scalarReindex (covariantCoordinate r.val a x j) - fderiv ℝ (h n) x (coordinateDirection j)))
    (hsmall : Filter.Tendsto (fun n => Hw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
      (fun x => scalarReindex (scalarCoordinate s a x) - h n x)
      (fun j x => scalarReindex (covariantCoordinate r.val a x j) - fderiv ℝ (h n) x (coordinateDirection j)) (herr n))
      Filter.atTop (nhds 0)) :
    ∃ hdm : ∀ n j, MemLp (coordinatePartial j (fun x => liftExtension a (τ n).val (baseReindex.symm x))) 2 (measure a),
      ∀ j, CauchySeq (fun n => (hdm n j).toLp (coordinatePartial j (fun x => liftExtension a (τ n).val (baseReindex.symm x)))) := by
  let f := fun x => scalarReindex (scalarCoordinate s a x)
  let g := fun j x => scalarReindex (covariantCoordinate r.val a x j)
  let dh := fun n j x => fderiv ℝ (h n) x (coordinateDirection j)
  let C := closure (N : Set (Space (3*d F)))
  have hLD : L ⊆ chart a := hLN.trans (subset_closure.trans hND)
  have hw' : WeakFirst (chartOpens (scalarData a)) f g := weakChartData_weakFirst s r.val hw a
  have hfz : ∀ᵐ x ∂volume.restrict (chart a), x ∉ L → f x = 0 := by
    filter_upwards [hz] with x hx hxL
    simp only [f,hx hxL,map_zero]
  have gm := compact_actual_derivatives_memLp a L hL hLD f g hw' hfz
  have hm : ∀ n j, MemLp (dh n j) 2 (measure a) := by
    intro n
    apply compact_actual_derivatives_memLp a C hNc hND (h n) (dh n)
    · exact weakFirst_smooth_compactSupport (chartOpens (scalarData a)) (h n) (hsm n) (hcomp n)
        ((hsub n).trans (subset_closure.trans hND))
    · exact Filter.Eventually.of_forall (fun x hx => image_eq_zero_of_notMem_tsupport
        (fun ht => hx (subset_closure (hsub n ht))))
  have hgz := weakFirst_zero_off_compact hL hLD hw' (hfz.mono (fun x hx h => hx h.2))
  obtain ⟨cw,Cw,κ,Λ,M,hcw,hCw,hκ,hΛ,hM,hbounds⟩ :=
    exists_compact_metric_bounds (chartOpens (scalarData a)) C hNc hND (weight a)
      (scalarData a).smooth_weight (scalarData a).positive_weight (actualInverseMetric a) (actualZeroConnection a)
  have hb (n : ℕ) (j : Fin (3*d F)) :
      κ * ‖(gm j).toLp (g j) - (hm n j).toLp (dh n j)‖^2 ≤
      (Hw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
        (fun x => f x-h n x) (fun j x => g j x-dh n j x) (herr n))^2 := by
    have hi := ((gm j).sub (hm n j)).integrable_norm_pow (by norm_num)
    have he : (∫ x, ‖g j x-dh n j x‖^2 ∂measure a) = ‖(gm j).toLp (g j)-(hm n j).toLp (dh n j)‖^2 := by
      rw [← MemLp.toLp_sub, norm_toLp_l2_9669]
      exact (Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _))).symm
    have hwm : AEMeasurable (fun x => ENNReal.ofReal (weight a x)) (volume.restrict (chart a)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((scalarData a).smooth_weight.continuousOn.aemeasurable (scalarData a).open_chart.measurableSet)
    have he' : (∫ x, ‖g j x-dh n j x‖^2 ∂measure a) =
        ∫ x in chart a, weight a x * ‖g j x-dh n j x‖^2 := by
      rw [KPContActualSectorChartEquivariantInputs.measure, KPChartL2.weightedMeasure,
        integral_withDensity_eq_integral_toReal_smul₀ hwm (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (scalarData a).open_chart.measurableSet] with x hx
      rw [ENNReal.toReal_ofReal (show 0 ≤ weight a x from ((scalarData a).positive_weight x hx).le)]
      simp only [smul_eq_mul]
    have hi' : Integrable (fun x => weight a x * ‖g j x-dh n j x‖^2) (volume.restrict (chart a)) := by
      have hmweight : Measurable (fun x => ENNReal.ofReal (weight a x)) := by
        unfold weight KPArch.volumeDensity KPArch.height toActual labeledA
        fun_prop
      have hh := (integrable_withDensity_iff hmweight (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).mp hi
      apply hh.congr
      filter_upwards [ae_restrict_mem (scalarData a).open_chart.measurableSet] with x hx
      rw [ENNReal.toReal_ofReal (show 0 ≤ weight a x from ((scalarData a).positive_weight x hx).le)]
      simp only [Pi.sub_apply]
      ring
    let E := ∫ x in chart a, weight a x * (actualInverseMetric a).quadratic x (fun j => g j x-dh n j x)
    have henergy : Integrable (fun x => weight a x * (actualInverseMetric a).quadratic x (fun j => g j x-dh n j x))
        (volume.restrict (chart a)) := by
      simpa only [covariantFirst,actualZeroConnection,zero_apply,add_zero] using (herr n).2
    have hle : κ * (∫ x, ‖g j x-dh n j x‖^2 ∂measure a) ≤ E := by
      rw [he', ← integral_const_mul]
      apply integral_mono_ae (hi'.const_mul κ) henergy
      filter_upwards [hgz j,ae_restrict_mem (scalarData a).open_chart.measurableSet] with x hx hxD
      have hwpos : 0 ≤ weight a x := ((scalarData a).positive_weight x hxD).le
      by_cases hxC : x ∈ C
      · have hsum : ‖g j x-dh n j x‖^2 ≤ ∑ k, ‖g k x-dh n k x‖^2 :=
          Finset.single_le_sum (f:=fun k => ‖g k x-dh n k x‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        have hh := (hbounds x hxC).2.1 (fun k => g k x-dh n k x)
        have hh' := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsum hκ.le).trans hh.1) hwpos
        nlinarith
      · have hxL : x ∉ L := fun ht => hxC (subset_closure (hLN ht))
        have hzG := hx ⟨hxD,hxL⟩
        have hdh : dh n j x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro ht
          exact hxC (subset_closure (hsub n (tsupport_fderiv_apply_subset ℝ (coordinateDirection j) ht)))
        have hp := (actualInverseMetric a).positive_definite x hxD
        have hn := show 0 ≤ (actualInverseMetric a).quadratic x (fun k => g k x-dh n k x) from by
          rw [actualInverseMetric_quadratic]
          apply Finset.sum_nonneg
          intro k _
          apply mul_nonneg _ (sq_nonneg _)
          split_ifs <;> positivity
        simp only [hzG,hdh,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero]
        exact mul_nonneg hwpos hn
    have hEn : 0 ≤ E := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (scalarData a).open_chart.measurableSet] with x hx
      exact mul_nonneg ((scalarData a).positive_weight x hx).le
        (by rw [actualInverseMetric_quadratic]; apply Finset.sum_nonneg; intro k _
            apply mul_nonneg _ (sq_nonneg _); split_ifs <;> positivity)
    have heHw : Hw (chart a) (weight a) (actualInverseMetric a) (actualZeroConnection a)
        (fun x => f x-h n x) (fun j x => g j x-dh n j x) (herr n) =
        l2Norm (measure a) (fun x => f x-h n x) (herr n).1 + Real.sqrt E := by
      simp only [Hw,covariantFirst,actualZeroConnection,zero_apply,add_zero,E]
    rw [he] at hle
    rw [heHw]
    nlinarith [Real.sqrt_nonneg E,Real.sq_sqrt hEn,
      show 0 ≤ l2Norm (measure a) (fun x => f x-h n x) (herr n).1 from Real.sqrt_nonneg _]
  have ht (j : Fin (3*d F)) : Filter.Tendsto (fun n => (hm n j).toLp (dh n j)) Filter.atTop
      (nhds ((gm j).toLp (g j))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht0 := (hsmall.pow 2).div_const κ
    simp only [zero_pow (by norm_num : 2 ≠ 0),zero_div] at ht0
    have hsq := squeeze_zero (fun n => sq_nonneg ‖(gm j).toLp (g j)-(hm n j).toLp (dh n j)‖)
      (fun n => (le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hb n j)) ht0
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at ht
    convert ht using 1
    funext n
    change ‖(hm n j).toLp (dh n j)-(gm j).toLp (g j)‖ =
      Real.sqrt (‖(gm j).toLp (g j)-(hm n j).toLp (dh n j)‖^2)
    exact (norm_sub_rev _ _).trans (Real.sqrt_sq (norm_nonneg _)).symm
  have hdEq (n : ℕ) (j : Fin (3*d F)) :
      coordinatePartial j (fun x => liftExtension a (τ n).val (baseReindex.symm x)) =
      fun x => scalarReindex.symm (dh n j x) := by
    have he : (fun x => liftExtension a (τ n).val (baseReindex.symm x)) =
        fun x => scalarReindex.symm (h n x) := funext (hext n)
    rw [he]
    funext x
    unfold coordinatePartial dh
    let T := scalarReindex.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    exact congrArg (fun D : Space (3*d F) →L[ℝ] ℂ => D (coordinateDirection j))
      ((T.hasFDerivAt.comp x ((hsm n).differentiable (by simp) x).hasFDerivAt).fderiv)
  have hdm : ∀ n j, MemLp (coordinatePartial j (fun x => liftExtension a (τ n).val (baseReindex.symm x))) 2 (measure a) := by
    intro n j
    rw [hdEq]
    exact (hm n j).continuousLinearMap_comp scalarReindex.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨hdm,fun j => ?_⟩
  have hm' := (gm j).continuousLinearMap_comp scalarReindex.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T := scalarReindex.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hlim := ((T.compLpL 2 (measure a)).continuous.tendsto _).comp (ht j)
  have he (n : ℕ) : (hdm n j).toLp _ =
      (T.compLpL 2 (measure a)) ((hm n j).toLp (dh n j)) := by
    apply Lp.ext
    filter_upwards [(hdm n j).coeFn_toLp, T.coeFn_compLpL ((hm n j).toLp (dh n j)), (hm n j).coeFn_toLp] with x hx hy hz
    rw [hx,hy,hz,hdEq]
    rfl
  have hc := hlim.cauchySeq
  have heq : (fun n => (hdm n j).toLp _) =
      (T.compLpL 2 (measure a)) ∘ (fun n => (hm n j).toLp (dh n j)) := funext he
  rw [heq]
  exact hc
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree
open KPContActualSectorCompactWeakFormConverse

theorem kp_cont_actual_sector_compact_weak_form_converse
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualSectorCompactWeakFormConverse.Properties F ζ hζ U R P H μG hμG hR realization := by
  have hc : ∀ (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
      (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)),
      IsCompact K → KPContActualSectorCompactWeakFormConverse.SupportedAE (H:=H) u K →
      KPContActualSectorFormWeakLocalization.ActualWeakH1Loc (H:=H) u →
      ∃ hu : u ∈ (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure.domain,
        KPContActualSectorFormWeakLocalization.IsActualWeakGradient (H:=H) u
          ((KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure ⟨u,hu⟩) ∧
        ∃ φ : ℕ → KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H,
          Filter.Tendsto (fun n => KPContActualSectorTestEmbeddings.iota (φ n)) Filter.atTop (nhds u) ∧
          Filter.Tendsto (fun n => KPContActualSectorTestEmbeddings.j
            (KPContActualSectorTestDifferentialDescent.D_U (φ n))) Filter.atTop
            (nhds ((KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure ⟨u,hu⟩)) := by
    intro u K hK hsupp hweak
    have hu := compact_form_mem_from_local_9669 μG hμG hR realization
      (fun a v s r hs hw hv L hL hLi N hLN hNc hND hNi hz => by
        obtain ⟨h, τ, herr, hsm, hcomp, hsub, hext, hsmall⟩ :=
          actual_chart_Hw_sequence_9669 a v s r hs hw L hL hLi N hLN hNc hND hNi hz
        apply chart_form_mem_from_Hw_sequence_9669 μG hμG hR realization
          a v s r hs hv τ h hext herr hsmall
        obtain ⟨hmem, hlim⟩ := scalar_limit_of_Hw_errors_9669 a s r τ h hext herr hsmall
        have hsm' : ∀ n, ContDiff ℝ ∞ (fun x =>
            KPContActualSectorTestDifferentialDescent.liftExtension a (τ n).val
              (KPContActualSectorChartEquivariantInputs.baseReindex.symm x)) := by
          intro n
          simp_rw [hext]
          exact (((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ).contDiff).comp (hsm n)
        have hsub' : ∀ n, tsupport (fun x =>
            KPContActualSectorTestDifferentialDescent.liftExtension a (τ n).val
              (KPContActualSectorChartEquivariantInputs.baseReindex.symm x)) ⊆
              closure (N : Set (KPContLocalNorm.Space (3 * KPContCotangentActualOverlap.d F))) := by
          intro n
          simp_rw [hext]
          exact (tsupport_comp_subset (g := fun z : KPCompactInteriorH1.V 1 => z 0)
            (by simp) (h n)).trans ((hsub n).trans subset_closure)
        obtain ⟨hdm, hcd⟩ := chart_weighted_derivative_cauchy_from_Hw
          a s r hw L hL N hLN hNc hND hz τ h hsm hcomp hsub hext herr hsmall
        exact scalarZeroExtension_cauchy_of_chartH1 a τ
          (closure (N : Set (KPContLocalNorm.Space (3 * KPContCotangentActualOverlap.d F))))
          hNc hND hsm' hsub' hmem hdm hlim.cauchySeq hcd) u K hK hsupp hweak
    exact ⟨hu, actual_form_mem_outputs μG hμG hR realization u hu⟩
  refine ⟨hc, ?_, KPContActualSectorCompactWeakFormConverse.form_weak_local_of_formDomain
    F ζ hζ U R P H μG hμG hR realization⟩
  intro η u hweak
  exact KPContActualSectorCompactWeakFormConverse.compact_multiplier_of_converse
    μG hμG hR realization (fun v K hK hs hv => (hc v K hK hs hv).choose) η u hweak

end DedekindZetaZeroFree

end
end
end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.OrbifoldCharts.RightInvariantFieldCoordinates
section








noncomputable section
open scoped Classical NumberField
open Topology

namespace DedekindZetaZeroFree.KPContActualSphericalRightFieldIdentification

open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra
open KPContSectorSmoothFramesSupport KPContSectorQuotientRelationsComparison

variable (F : Type) [Field F] [NumberField F]

def groupCoordinates : KPContLocalNorm.Space (groupDimension F) ≃L[ℝ]
    KPSmoothLocalQuotientCharts.Coordinates F :=
  (EuclideanSpace.equiv _ ℝ).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : LieIndex F => ℝ) (lieEnumeration F))

abbrev baseDimension := Module.finrank ℝ (SymmetricSpace F)

def baseCoordinates : KPContLocalNorm.Space (baseDimension F) ≃L[ℝ]
    SymmetricSpace F :=
  (EuclideanSpace.equiv _ ℝ).trans (Module.finBasis ℝ _).equivFunL.symm

open scoped Manifold ContDiff

@[instance_reducible] def actualLieChartedSpace : ChartedSpace (KPSmoothLocalQuotientCharts.Coordinates F)
    (KPSmoothLocalQuotientCharts.ArchGroup F) :=
  Classical.choose (LocalQuotientCharts.ExponentialHaarFrame.raw_lie_exponential_data F)
@[instance_reducible] def actualLieGroup :
    letI := actualLieChartedSpace F
    LieGroup (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞)
      (KPSmoothLocalQuotientCharts.ArchGroup F) :=
  Classical.choose (Classical.choose_spec
    (LocalQuotientCharts.ExponentialHaarFrame.raw_lie_exponential_data F))
def actualLieData :
    letI := actualLieChartedSpace F
    letI := actualLieGroup F
    HilbertLieExponentialData (KPSmoothLocalQuotientCharts.ArchGroup F)
      (KPSmoothLocalQuotientCharts.Coordinates F) (LieIndex F) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (LocalQuotientCharts.ExponentialHaarFrame.raw_lie_exponential_data F)))
lemma actualLieData_exponential :
    letI := actualLieChartedSpace F
    letI := actualLieGroup F
    (actualLieData F).exponential = KPSmoothLocalQuotientCharts.matrixExp F :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (LocalQuotientCharts.ExponentialHaarFrame.raw_lie_exponential_data F)))).1
lemma actualLieData_basis (b : LieIndex F) :
    letI := actualLieChartedSpace F
    letI := actualLieGroup F
    (actualLieData F).basis b = Pi.single b 1 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (LocalQuotientCharts.ExponentialHaarFrame.raw_lie_exponential_data F)))).2.1 b
lemma chosen_actual_exponential_chart (g : KPSmoothLocalQuotientCharts.ArchGroup F) :
    letI := actualLieChartedSpace F
    letI := actualLieGroup F
    ∃ E : KPSmoothLocalQuotientCharts.ExponentialChart F g,
      ∃ O : OpenPartialHomeomorph (KPSmoothLocalQuotientCharts.Coordinates F)
        (KPSmoothLocalQuotientCharts.ArchGroup F),
      O.toPartialHomeomorph = E.chart ∧
      ContMDiffOn (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
        (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞) O O.source ∧
      ContMDiffOn (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
        (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞) O.symm O.target ∧
      (∀ b, ContDiffOn ℝ (⊤ : ℕ∞)
        (KPSmoothLocalQuotientCharts.rightLieField F E b) E.chart.source) := by
  letI := actualLieChartedSpace F
  letI := actualLieGroup F
  obtain ⟨O, h0, he, hs, hi, hv, _⟩ :=
    PGLExponential.translated_exponential_frame (actualLieData F) g
  refine ⟨⟨O.toPartialHomeomorph, h0, ?_⟩, O, rfl, hs, hi, ?_⟩
  · intro x hx
    exact (he x hx).trans (congrArg (g * ·) (congrFun (actualLieData_exponential F) x))
  · intro b
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun a => deriv (fun t : ℝ => O.symm
        (O a * KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single b 1))) 0) O.source
    simpa only [actualLieData_exponential, actualLieData_basis] using hv b

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

structure LocalSection (i : Fin (H.atlas U).componentCount) (a : SymmetricSpace F)
    (A : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i a) where
  coefficient : SymmetricSpace F → Coefficient F ζ hζ U
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (coefficient x : ℂ)) A.neighborhood
  equivariant : ∀ σ : MulAction.stabilizer
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) a,
    ∀ x ∈ A.neighborhood,
      coefficient ((σ.val : KPCuspArithmetic.PGL2 F) • x) =
        phaseTransport F ζ hζ U (((H.atlas U).line i).rho σ.val) (coefficient x)

def localCoveredScalar {i : Fin (H.atlas U).componentCount} {a : SymmetricSpace F}
    {A : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i a}
    (u : LocalSection F ζ hζ U R P H i a A) :
    (q F ζ hζ U ⁻¹'
      KPContSectorPhaseComponentCharts.baseChartImage F ζ hζ U R P H i a A) → ℂ :=
  fun v => Quotient.lift
    (fun p : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U × A.neighborhood =>
      Quotient.lift
        (fun ε : rootsOfUnity 3 F =>
          (phaseTransport F ζ hζ U ε (u.coefficient p.2.val) : ℂ))
        (by
          intro a b hab
          change QuotientGroup.leftRel
            (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ U) a b at hab
          rw [QuotientGroup.leftRel_apply] at hab
          exact congrArg (fun w : Coefficient F ζ hζ U => (w : ℂ))
            (phaseTransport_level_ambiguity F ζ hζ U b a
              (by simpa [KPContSectorPhaseComponentCharts.centralLevel] using hab)
              (u.coefficient p.2.val)).symm) p.1)
    (by
      intro p q hpq
      change MulAction.orbitRel
        (MulAction.stabilizer
          (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) a)
        (KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U × A.neighborhood) p q at hpq
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hpq
      obtain ⟨σ, hσ⟩ := hpq
      rw [← hσ]
      obtain ⟨m, y⟩ := q
      set ρ : rootsOfUnity 3 F := ((H.atlas U).line i).rho σ.val with hρdef
      have hcoe : u.coefficient ((σ.val : KPCuspArithmetic.PGL2 F) • (y : SymmetricSpace F)) =
          phaseTransport F ζ hζ U ρ (u.coefficient y.val) :=
        u.equivariant σ y.val y.property
      refine Quotient.inductionOn m (fun ε => ?_)
      letI := KPContSectorPhaseComponentCharts.instMulActionChartProduct F ζ hζ U R P H i a A
      have hcs := KPContSectorPhaseComponentCharts.chartProduct_smul F ζ hζ U R P H i a A σ
        (ε : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U) y
      have hpair : σ • ((ε :
            KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U), y) =
          (Quotient.mk _ (ε * ρ⁻¹),
            ⟨(σ.val : KPCuspArithmetic.PGL2 F) • (y : SymmetricSpace F), by
              have h2 : ((σ • ((ε :
                  KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U), y)).2 :
                    SymmetricSpace F) = (σ.val : KPCuspArithmetic.PGL2 F) • (y : SymmetricSpace F) := by
                simpa using congrArg (fun z => z.2) hcs
              rw [← h2]
              exact (σ • ((ε :
                KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U), y)).2.property⟩) := by
        apply Prod.ext
        · exact (congrArg Prod.fst hcs : (σ • ((ε :
                KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U), y)).1 =
              (ε : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U) *
                KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ρ⁻¹)
        · apply Subtype.ext
          simpa using congrArg (fun z => z.2) hcs
      rw [hpair]
      simp only [Quotient.lift_mk]
      rw [hcoe, phaseTransport_apply, phaseTransport_apply, phaseTransport_apply]
      have hchi : (chi F ζ hζ (ε * ρ⁻¹) : ℂ) * (chi F ζ hζ ρ : ℂ) = (chi F ζ hζ ε : ℂ) := by
        rw [chi_coe, chi_coe, chi_coe, ← Units.val_mul, ← map_mul]
        congr 1
        group
      rw [← mul_assoc, hchi])
    ((KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H i a A).symm v)

def sectionGroupLift {i : Fin (H.atlas U).componentCount} {a : SymmetricSpace F}
    {A : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i a}
    (u : LocalSection F ζ hζ U R P H i a A) : ActualCover F ζ hζ → ℂ := fun g =>
  if hg : piTilde F ζ hζ U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) ∈
      q F ζ hζ U ⁻¹'
        KPContSectorPhaseComponentCharts.baseChartImage F ζ hζ U R P H i a A then
    localCoveredScalar F ζ hζ U R P H u ⟨_, hg⟩
  else 0

structure GroupChart where
  groupCenter : KPSmoothLocalQuotientCharts.ArchGroup F
  finiteRepresentative : FiniteCover F ζ hζ
  exponential : KPSmoothLocalQuotientCharts.ExponentialChart F groupCenter
  T : KPContLocalNorm.LocalBall (groupDimension F)
  zero_mem : (0 : KPContLocalNorm.Space (groupDimension F)) ∈ T.carrier
  closure_source : groupCoordinates F '' closure T.carrier ⊆ exponential.chart.source
  component : Fin (H.atlas U).componentCount
  rationalComparison : KPCuspArithmetic.PGL2 F
  phase : rootsOfUnity 3 F
  levelComparison : U.toOpenSubgroup
  finite_comparison :
    KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ rationalComparison * finiteRepresentative =
      KPCuspGenuineMonodromy.central F ζ hζ phase *
        (H.atlas U).representative component * levelComparison
  baseCenter : SymmetricSpace F
  baseCenter_actual : baseCenter = rationalComparison •
    KPMsFixedHaarDisintegration.archBasepoint F groupCenter
  A : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H component baseCenter
  baseBall : KPContLocalNorm.LocalBall (baseDimension F)
  baseBall_inside : baseCoordinates F '' closure baseBall.carrier ⊆ A.neighborhood
  image_inside : ∀ x ∈ closure T.carrier,
    (baseCoordinates F).symm (rationalComparison •
      KPMsFixedHaarDisintegration.archBasepoint F
        (exponential.chart (groupCoordinates F x))) ∈ baseBall.carrier

  inverse_smooth :
    letI := actualLieChartedSpace F
    ∃ E : OpenPartialHomeomorph (KPSmoothLocalQuotientCharts.Coordinates F)
        (KPSmoothLocalQuotientCharts.ArchGroup F),
      E.toPartialHomeomorph = exponential.chart ∧
      ContMDiffOn (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
        (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞) E.symm E.target

namespace GroupChart

variable {F ζ hζ U R P H}

def groupLift (D : GroupChart F ζ hζ U R P H)
    (x : KPContLocalNorm.Space (groupDimension F)) : ActualCover F ζ hζ :=
  KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (D.exponential.chart (groupCoordinates F x)) * D.finiteRepresentative

def π (D : GroupChart F ζ hζ U R P H) :
    KPContLocalNorm.Space (groupDimension F) → KPContLocalNorm.Space (baseDimension F) :=
  fun x => (baseCoordinates F).symm (D.rationalComparison •
    KPMsFixedHaarDisintegration.archBasepoint F
      (D.exponential.chart (groupCoordinates F x)))

def frame (D : GroupChart F ζ hζ U R P H) :
    KPContLocalNorm.Space (groupDimension F) → ℂ :=
  fun _ => (chi F ζ hζ D.phase : ℂ)

def fields (D : GroupChart F ζ hζ U R P H) : Fin (groupDimension F) →
    KPContLocalNorm.Space (groupDimension F) → KPContLocalNorm.Space (groupDimension F) :=
  fun b x => (groupCoordinates F).symm
    (KPSmoothLocalQuotientCharts.rightLieField F D.exponential
      (lieEnumeration F b) (groupCoordinates F x))

lemma π_inside_actual_chart (D : GroupChart F ζ hζ U R P H)
    (x : KPContLocalNorm.Space (groupDimension F)) (hx : x ∈ D.T.carrier) :
    baseCoordinates F (D.π x) ∈ D.A.neighborhood := by
  exact D.baseBall_inside ⟨D.π x,
    subset_closure (D.image_inside x (subset_closure hx)), rfl⟩

def sectionExpression (D : GroupChart F ζ hζ U R P H)
    (u : LocalSection F ζ hζ U R P H D.component D.baseCenter D.A) :
    KPContLocalNorm.Space (baseDimension F) → ℂ :=
  fun x => (u.coefficient (baseCoordinates F x) : ℂ)

def piece (D : GroupChart F ζ hζ U R P H)
    (K : Set (KPContLocalNorm.Space (groupDimension F))) : Set (ActualCover F ζ hζ) :=
  {g | ∃ x ∈ K, ∃ u : U.toOpenSubgroup,
    g = D.groupLift x * ((u : FiniteCover F ζ hζ) : ActualCover F ζ hζ)}

end GroupChart

structure Identification (D : GroupChart F ζ hζ U R P H) : Prop where
  relatively_compact : IsCompact (closure D.T.carrier)
  π_smooth : ContDiffOn ℝ (⊤ : ℕ∞) D.π D.T.carrier
  frame_smooth : ContDiffOn ℝ (⊤ : ℕ∞) D.frame D.T.carrier
  frame_unitary : ∀ x ∈ D.T.carrier, ‖D.frame x‖ = 1
  fields_smooth : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (D.fields b) D.T.carrier
  actual_base_chart : ∀ (x : KPContLocalNorm.Space (groupDimension F)) (hx : x ∈ D.T.carrier),
    piTilde F ζ hζ U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (D.groupLift x)) =
      (KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H
        D.component D.baseCenter D.A
        (Quotient.mk _ (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U D.phase,
          (⟨baseCoordinates F (D.π x), D.π_inside_actual_chart x hx⟩ : D.A.neighborhood)))).val
  scalar_pullback : ∀ u : LocalSection F ζ hζ U R P H D.component D.baseCenter D.A,
    ∀ x ∈ D.T.carrier,
      sectionGroupLift F ζ hζ U R P H u (D.groupLift x) =
        KPContRightJets.scalarLift D.π D.frame (D.sectionExpression u) x

  global_scalar_pullback : ∀ f : GenuineCoveredScalars F ζ hζ U,
    IsSmoothCovered F ζ hζ U f → ∀ x ∈ D.T.carrier,
      f.val (piTilde F ζ hζ U
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (D.groupLift x))) =
      KPContRightJets.scalarLift D.π D.frame
        (fun y => (S F ζ hζ U R P H f D.component).val (baseCoordinates F y)) x
  scalar_smooth : ∀ u : LocalSection F ζ hζ U R P H D.component D.baseCenter D.A,
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => sectionGroupLift F ζ hζ U R P H u (D.groupLift x)) D.T.carrier
  right_differential : ∀ (f : ActualCover F ζ hζ → ℂ),
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (D.groupLift x)) D.T.carrier →
    ∀ b, ∀ x ∈ D.T.carrier,
      actualRight F ζ hζ b f (D.groupLift x) =
        fderiv ℝ (fun y => f (D.groupLift y)) x (D.fields b x)
  right_iteration : ∀ (f : ActualCover F ζ hζ → ℂ),
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (D.groupLift x)) D.T.carrier →
    ∀ w, ∀ x ∈ D.T.carrier,
      actualRightWord F ζ hζ w f (D.groupLift x) =
        KPContRightJets.rightWord D.fields w (fun y => f (D.groupLift y)) x
  compact_image : ∀ K : Set (KPContLocalNorm.Space (groupDimension F)),
    IsCompact K → K ⊆ D.T.carrier →
      IsCompact (D.π '' K) ∧ D.π '' K ⊆ D.baseBall.carrier

section IdentificationProof
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
open scoped Matrix.Norms.Operator

local instance matrixOperatorNormedAddCommGroup : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.linftyOpNormedAddCommGroup

local instance matrixOperatorNormedSpace : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.linftyOpNormedSpace

private lemma variable_origin_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (fun x => (A x : Matrix (Fin 2) (Fin 2) ℂ))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => KPArch.action (A x) (0, 0)) := by
  have he (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j) :=
    (PGLComplex.entry i j).contDiff.comp hA
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun x => KPArch.actionDenominator (A x) (0, 0)) := by
    simp only [KPArch.actionDenominator, KPArch.height, Real.exp_zero, one_pow,
      mul_one, mul_zero, zero_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact (((Complex.reCLM.contDiff.comp (he 1 1)).mul
        (Complex.reCLM.contDiff.comp (he 1 1))).add
      ((Complex.imCLM.contDiff.comp (he 1 1)).mul
        (Complex.imCLM.contDiff.comp (he 1 1)))).add
      (((Complex.reCLM.contDiff.comp (he 1 0)).mul
        (Complex.reCLM.contDiff.comp (he 1 0))).add
        ((Complex.imCLM.contDiff.comp (he 1 0)).mul
          (Complex.imCLM.contDiff.comp (he 1 0))))
  have hdet : ContDiff ℝ (⊤ : ℕ∞) (fun x => ‖(A x : Matrix (Fin 2) (Fin 2) ℂ).det‖) := by
    apply ContDiff.norm (𝕜 := ℝ)
    · simp only [Matrix.det_fin_two]
      exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
    · exact fun x => (A x).det_ne_zero
  unfold KPArch.action
  apply ContDiff.prodMk
  · simp only [KPArch.height, Real.exp_zero, one_pow, Complex.ofReal_one, mul_one,
      mul_zero, zero_add]
    simp only [div_eq_mul_inv]
    apply ContDiff.mul
    · exact ((he 0 1).mul (Complex.conjCLE.contDiff.comp (he 1 1))).add
        ((he 0 0).mul (Complex.conjCLE.contDiff.comp (he 1 0)))
    · simpa only [Function.comp_def, Pi.inv_apply, Complex.ofRealCLM_apply, Complex.ofReal_inv] using
        Complex.ofRealCLM.contDiff.comp (hd.inv
          (fun x => (KPArch.actionDenominator_pos (A x) (0, 0)).ne'))
  · apply ContDiff.log
    · exact (hdet.mul contDiff_const).div hd
        (fun x => (KPArch.actionDenominator_pos (A x) (0, 0)).ne')
    · intro x
      exact (div_pos (mul_pos (norm_pos_iff.mpr (A x).det_ne_zero)
        (Real.exp_pos _)) (KPArch.actionDenominator_pos (A x) (0, 0))).ne'
private lemma lieMatrix_smooth (w : NumberField.InfinitePlace F) :
    ContDiff ℝ (⊤ : ℕ∞) (KPSmoothLocalQuotientCharts.lieMatrix F · w) := by
  let L : KPSmoothLocalQuotientCharts.Coordinates F →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun a => KPSmoothLocalQuotientCharts.lieMatrix F a w
      map_add' := by
        intro a b
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [KPSmoothLocalQuotientCharts.lieMatrix] <;> apply Complex.ext <;> simp [add_comm]
      map_smul' := by
        intro r a
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [KPSmoothLocalQuotientCharts.lieMatrix] <;> apply Complex.ext <;> simp [add_comm] }
  exact L.toContinuousLinearMap.contDiff

 lemma exponential_base_smooth (g : KPSmoothLocalQuotientCharts.ArchGroup F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a => KPMsFixedHaarDisintegration.archBasepoint F
      (g * KPSmoothLocalQuotientCharts.matrixExp F a)) := by
  apply contDiff_pi.mpr
  intro i
  let w := KPCusp.complexPlace F i
  let A : KPSmoothLocalQuotientCharts.Coordinates F → Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    fun a => (g w).out * ((NormedSpace.isUnit_exp
      (KPSmoothLocalQuotientCharts.lieMatrix F a w)).unit)
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun a => (A a : Matrix (Fin 2) (Fin 2) ℂ)) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun a => (g w).out.val *
      NormedSpace.exp (KPSmoothLocalQuotientCharts.lieMatrix F a w))
    have hex : ContDiff ℝ (⊤ : ℕ∞) (fun a =>
        NormedSpace.exp (KPSmoothLocalQuotientCharts.lieMatrix F a w)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro a
      exact ((NormedSpace.exp_analytic (𝕂 := ℝ)
        (KPSmoothLocalQuotientCharts.lieMatrix F a w)).contDiffAt).comp a
        ((lieMatrix_smooth w).contDiffAt)
    exact contDiff_const.mul hex
  have hp (a) : (g * KPSmoothLocalQuotientCharts.matrixExp F a) w =
      Matrix.ProjGenLinGroup.mk (A a) := by
    simp only [Pi.mul_apply, KPSmoothLocalQuotientCharts.matrixExp, A, map_mul]
    exact congrArg (· * _) (Quotient.out_eq (g w)).symm
  have he : (fun a => KPMsFixedHaarDisintegration.archBasepoint F
      (g * KPSmoothLocalQuotientCharts.matrixExp F a) i) =
        (fun a => KPArch.action (A a) (0, 0)) := by
    funext a
    change KPArch.action ((g * KPSmoothLocalQuotientCharts.matrixExp F a) w).out (0, 0) = _
    rw [hp]
    exact KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.projective_action_mk
      (A a) (0, 0)
  rw [he]
  exact variable_origin_smooth A hA

namespace GroupChart
lemma π_smooth (D : GroupChart F ζ hζ U R P H) :
    ContDiffOn ℝ (⊤ : ℕ∞) D.π D.T.carrier := by
  have hs := (baseCoordinates F).symm.contDiff.comp
    ((CoreChartLocalizers.CutoffConstruction.StabilizerLinearization.rational_action_contDiff
      F D.rationalComparison).comp (exponential_base_smooth D.groupCenter)) |>.comp
        (groupCoordinates F).contDiff
  apply hs.contDiffOn.congr
  intro x hx
  rw [π, D.exponential.exponential_formula (groupCoordinates F x)
    (D.closure_source ⟨x, subset_closure hx, rfl⟩)]
  rfl

lemma actual_base_chart (D : GroupChart F ζ hζ U R P H)
    (x : KPContLocalNorm.Space (groupDimension F)) (hx : x ∈ D.T.carrier) :
    piTilde F ζ hζ U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (D.groupLift x)) =
      (KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H
        D.component D.baseCenter D.A
        (Quotient.mk _ (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U D.phase,
          (⟨baseCoordinates F (D.π x), D.π_inside_actual_chart x hx⟩ : D.A.neighborhood)))).val := by
  rw [groupLift, piTilde_quotientMap, KPContSectorPhaseComponentCharts.coveredChart_mk]
  apply Quotient.sound
  refine ⟨D.rationalComparison, D.levelComparison⁻¹, ?_, ?_⟩
  · simp [π]
  · rw [D.finite_comparison]
    simp
lemma scalar_pullback (D : GroupChart F ζ hζ U R P H)
    (u : LocalSection F ζ hζ U R P H D.component D.baseCenter D.A)
    (x : KPContLocalNorm.Space (groupDimension F)) (hx : x ∈ D.T.carrier) :
    sectionGroupLift F ζ hζ U R P H u (D.groupLift x) =
      KPContRightJets.scalarLift D.π D.frame (D.sectionExpression u) x := by
  let p : KPContSectorPhaseComponentCharts.CoveredChartDomain F ζ hζ U R P H
      D.component D.baseCenter D.A := Quotient.mk _
      (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U D.phase,
        (⟨baseCoordinates F (D.π x), D.π_inside_actual_chart x hx⟩ : D.A.neighborhood))
  let v := KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H
      D.component D.baseCenter D.A p
  have hv : piTilde F ζ hζ U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (D.groupLift x)) = v.val :=
    D.actual_base_chart x hx
  have hm : piTilde F ζ hζ U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (D.groupLift x)) ∈
      q F ζ hζ U ⁻¹' KPContSectorPhaseComponentCharts.baseChartImage F ζ hζ U R P H
        D.component D.baseCenter D.A := hv.symm ▸ v.property
  rw [sectionGroupLift, dif_pos hm]
  have he : (⟨_, hm⟩ : q F ζ hζ U ⁻¹'
      KPContSectorPhaseComponentCharts.baseChartImage F ζ hζ U R P H D.component D.baseCenter D.A) = v :=
    Subtype.ext hv
  rw [he]
  simp only [localCoveredScalar, v, Homeomorph.symm_apply_apply]
  simp only [p, KPContSectorPhaseComponentCharts.phaseClass, Quotient.lift_mk,
    phaseTransport_apply, KPContRightJets.scalarLift, frame, sectionExpression]
  rfl

lemma global_scalar_pullback (D : GroupChart F ζ hζ U R P H)
    (f : GenuineCoveredScalars F ζ hζ U)
    (x : KPContLocalNorm.Space (groupDimension F)) (hx : x ∈ D.T.carrier) :
    f.val (piTilde F ζ hζ U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (D.groupLift x))) =
      KPContRightJets.scalarLift D.π D.frame
        (fun y => (S F ζ hζ U R P H f D.component).val (baseCoordinates F y)) x := by
  rw [D.actual_base_chart x hx, KPContSectorPhaseComponentCharts.coveredChart_mk,
    ← z_mk, f.property]
  simp only [KPContRightJets.scalarLift, frame, S_apply]

lemma relatively_compact (D : GroupChart F ζ hζ U R P H) :
    IsCompact (closure D.T.carrier) := by
  rw [KPContLocalNorm.LocalBall.carrier, closure_ball _ D.T.radius_pos.ne']
  exact isCompact_closedBall _ _

lemma frame_smooth (D : GroupChart F ζ hζ U R P H) :
    ContDiffOn ℝ (⊤ : ℕ∞) D.frame D.T.carrier := contDiffOn_const

lemma frame_unitary (D : GroupChart F ζ hζ U R P H)
    (x : KPContLocalNorm.Space (groupDimension F)) : ‖D.frame x‖ = 1 :=
  chi_norm F ζ hζ D.phase

lemma compact_image (D : GroupChart F ζ hζ U R P H)
    (hπ : ContDiffOn ℝ (⊤ : ℕ∞) D.π D.T.carrier)
    (K : Set (KPContLocalNorm.Space (groupDimension F)))
    (hK : IsCompact K) (hKT : K ⊆ D.T.carrier) :
    IsCompact (D.π '' K) ∧ D.π '' K ⊆ D.baseBall.carrier := by
  refine ⟨hK.image_of_continuousOn (hπ.continuousOn.mono hKT), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact D.image_inside x (subset_closure (hKT hx))

lemma scalar_smooth (D : GroupChart F ζ hζ U R P H)
    (hπ : ContDiffOn ℝ (⊤ : ℕ∞) D.π D.T.carrier)
    (u : LocalSection F ζ hζ U R P H D.component D.baseCenter D.A) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => sectionGroupLift F ζ hζ U R P H u (D.groupLift x)) D.T.carrier := by
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => baseCoordinates F (D.π x)) D.T.carrier :=
    (baseCoordinates F).contDiff.comp_contDiffOn hπ
  have hs := u.smooth.comp hp (fun x hx => D.π_inside_actual_chart x hx)
  apply (D.frame_smooth.mul hs).congr
  intro x hx
  exact D.scalar_pullback u x hx
lemma fields_smooth (D : GroupChart F ζ hζ U R P H)
    (hs : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞)
      (KPSmoothLocalQuotientCharts.rightLieField F D.exponential b) D.exponential.chart.source)
    (b : Fin (groupDimension F)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (D.fields b) D.T.carrier := by
  apply (groupCoordinates F).symm.contDiff.comp_contDiffOn
  exact (hs (lieEnumeration F b)).comp (groupCoordinates F).contDiff.contDiffOn
    (fun x hx => D.closure_source ⟨x, subset_closure hx, rfl⟩)

lemma right_iteration_of_differential (D : GroupChart F ζ hζ U R P H)
    (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (D.fields b) D.T.carrier)
    (hd : ∀ (f : KPContSectorCoveredQuotientVocabulary.ActualCover F ζ hζ → ℂ),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (D.groupLift x)) D.T.carrier →
      ∀ b, ∀ x ∈ D.T.carrier,
        actualRight F ζ hζ b f (D.groupLift x) =
          fderiv ℝ (fun y => f (D.groupLift y)) x (D.fields b x))
    (f : KPContSectorCoveredQuotientVocabulary.ActualCover F ζ hζ → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (D.groupLift x)) D.T.carrier)
    (w : List (Fin (groupDimension F))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => actualRightWord F ζ hζ w f (D.groupLift x)) D.T.carrier ∧
    (∀ x ∈ D.T.carrier, actualRightWord F ζ hζ w f (D.groupLift x) =
      KPContRightJets.rightWord D.fields w (fun y => f (D.groupLift y)) x) := by
  induction w with
  | nil => exact ⟨hf, fun _ _ => rfl⟩
  | cons b w ih =>
    have hs := (ih.1.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply (hfields b)
    have he : ∀ x ∈ D.T.carrier,
        actualRightWord F ζ hζ (b :: w) f (D.groupLift x) =
          fderiv ℝ (fun y => actualRightWord F ζ hζ w f (D.groupLift y)) x (D.fields b x) :=
      hd (actualRightWord F ζ hζ w f) ih.1 b
    refine ⟨hs.congr he, ?_⟩
    intro x hx
    rw [he x hx, KPContRightJets.rightWord]
    congr 1
    exact Filter.EventuallyEq.fderiv_eq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨D.T.carrier,
        Metric.isOpen_ball.mem_nhds hx, ih.2⟩)
private lemma inverse_curve (D : GroupChart F ζ hζ U R P H)
    (O : OpenPartialHomeomorph (KPSmoothLocalQuotientCharts.Coordinates F)
      (KPSmoothLocalQuotientCharts.ArchGroup F))
    (he : O.toPartialHomeomorph = D.exponential.chart)
    (hi : letI := actualLieChartedSpace F
      ContMDiffOn (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
        (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞) O.symm O.target)
    (b : Fin (groupDimension F)) (x : KPSmoothLocalQuotientCharts.Coordinates F)
    (hx : x ∈ D.exponential.chart.source) :
    DifferentiableAt ℝ (fun t : ℝ => D.exponential.chart.symm
        (D.exponential.chart x * KPSmoothLocalQuotientCharts.matrixExp F
          (t • Pi.single (lieEnumeration F b) 1))) 0 := by
  letI := actualLieChartedSpace F
  letI := actualLieGroup F
  have hsx : x ∈ O.source := he.symm ▸ hx
  have hex0 : KPSmoothLocalQuotientCharts.matrixExp F 0 = 1 := by
    simpa only [actualLieData_exponential] using (actualLieData F).exponential_zero
  have ht : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞)
      (fun t : ℝ => O x * KPSmoothLocalQuotientCharts.matrixExp F
        (t • Pi.single (lieEnumeration F b) 1)) := by
    have hex : ContMDiff (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
        (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞)
        (KPSmoothLocalQuotientCharts.matrixExp F) := by
      simpa only [actualLieData_exponential] using (actualLieData F).exponential_smooth
    exact contMDiff_const.mul (hex.comp ((contDiff_id.smul contDiff_const).contMDiff))
  have h0 : O x * KPSmoothLocalQuotientCharts.matrixExp F
      ((0 : ℝ) • Pi.single (lieEnumeration F b) 1) ∈ O.target := by
    simpa only [zero_smul, hex0, mul_one] using O.map_source hsx
  have hs := (hi.contMDiffAt (O.open_target.mem_nhds h0)).comp 0 ht.contMDiffAt
  rw [← he]
  exact hs.contDiffAt.differentiableAt (by simp)

private lemma fields_smooth_of_inverse (D : GroupChart F ζ hζ U R P H)
    (O : OpenPartialHomeomorph (KPSmoothLocalQuotientCharts.Coordinates F)
      (KPSmoothLocalQuotientCharts.ArchGroup F))
    (he : O.toPartialHomeomorph = D.exponential.chart)
    (hi : letI := actualLieChartedSpace F
      ContMDiffOn (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
        (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞) O.symm O.target) :
    ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (D.fields b) D.T.carrier := by
  letI := actualLieChartedSpace F
  letI := actualLieGroup F
  have hex : ContMDiff (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
      (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞)
      (KPSmoothLocalQuotientCharts.matrixExp F) := by
    simpa only [actualLieData_exponential] using (actualLieData F).exponential_smooth
  have hex0 : KPSmoothLocalQuotientCharts.matrixExp F 0 = 1 := by
    simpa only [actualLieData_exponential] using (actualLieData F).exponential_zero
  have hO : ContMDiffOn (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
      (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞) O O.source := by
    apply ((contMDiff_const (c := D.groupCenter)).mul hex).contMDiffOn.congr
    intro a ha
    have h : a ∈ D.exponential.chart.source := he ▸ ha
    have hf := D.exponential.exponential_formula a h
    rw [← he] at hf
    exact hf
  apply D.fields_smooth
  intro b
  unfold KPSmoothLocalQuotientCharts.rightLieField
  rw [← he]
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (fun a => deriv (fun t : ℝ => O.symm
      (O a * KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single b 1))) 0) O.source
  intro a ha
  let f : KPSmoothLocalQuotientCharts.Coordinates F → ℝ →
      KPSmoothLocalQuotientCharts.Coordinates F := fun x t => O.symm
        (O x * KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single b 1))
  have hEa := hO.contMDiffAt (O.open_source.mem_nhds ha)
  have hEi := hi.contMDiffAt (O.open_target.mem_nhds (O.map_source ha))
  have hprod : ContMDiffAt ((𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)).prod (𝓘(ℝ, ℝ)))
      (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞)
      (Function.uncurry f) (a, 0) := by
    have hx := hEa.comp (a, (0 : ℝ))
      (contMDiffAt_fst (I := 𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (J := 𝓘(ℝ, ℝ)))
    have ht : ContMDiffAt ((𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)).prod (𝓘(ℝ, ℝ)))
        (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞)
        (fun p : KPSmoothLocalQuotientCharts.Coordinates F × ℝ => p.2 • Pi.single b 1) (a, 0) :=
      (contMDiffAt_snd (I := 𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (J := 𝓘(ℝ, ℝ))).smul
        (contMDiffAt_const (I := (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)).prod (𝓘(ℝ, ℝ)))
          (I' := 𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (c := Pi.single b 1))
    exact hEi.comp_of_eq (hx.mul (hex.contMDiffAt.comp (a, (0 : ℝ)) ht))
      (by simp [hex0])
  have hd := ContMDiffAt.mfderiv (m := (⊤ : ℕ∞)) f
    (fun _ : KPSmoothLocalQuotientCharts.Coordinates F => (0 : ℝ))
    hprod contMDiffAt_const (by simp)
  simp +unfoldPartialApp only [inTangentCoordinates,
    inCoordinates_tangent_bundle_core_model_space] at hd
  have hd' := hd.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  have hd'' : ContMDiffAt (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
      (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞)
      (fun x => deriv (f x) 0) a := by
    convert hd' using 1
    funext x
    rw [mfderiv_eq_fderiv]
    rfl
  exact hd''.contDiffAt.contDiffWithinAt
private lemma differential_of_inverse (D : GroupChart F ζ hζ U R P H)
    (hopen : IsOpen D.exponential.chart.target)
    (hcurve : ∀ b x, x ∈ D.exponential.chart.source →
      DifferentiableAt ℝ (fun t : ℝ => D.exponential.chart.symm
        (D.exponential.chart x * KPSmoothLocalQuotientCharts.matrixExp F
          (t • Pi.single (lieEnumeration F b) 1))) 0)
    (f : ActualCover F ζ hζ → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (D.groupLift x)) D.T.carrier)
    (b : Fin (groupDimension F)) (x : KPContLocalNorm.Space (groupDimension F))
    (hx : x ∈ D.T.carrier) : actualRight F ζ hζ b f (D.groupLift x) =
      fderiv ℝ (fun y => f (D.groupLift y)) x (D.fields b x) := by
  let y := groupCoordinates F x
  have hy : y ∈ D.exponential.chart.source := D.closure_source ⟨x, subset_closure hx, rfl⟩
  let c : ℝ → KPSmoothLocalQuotientCharts.Coordinates F := fun t => D.exponential.chart.symm
    (D.exponential.chart y * KPSmoothLocalQuotientCharts.matrixExp F
      (t • Pi.single (lieEnumeration F b) 1))
  have hex0 : KPSmoothLocalQuotientCharts.matrixExp F 0 = 1 := by
    obtain ⟨C, L, A, he, _, _⟩ :=
      LocalQuotientCharts.ExponentialHaarFrame.raw_lie_exponential_data F
    have he' : A.exponential = KPSmoothLocalQuotientCharts.matrixExp F := he
    simpa only [he'] using A.exponential_zero
  have hc0 : c 0 = y := by
    simp only [c, zero_smul, hex0, mul_one]
    exact D.exponential.chart.left_inv hy
  have hc : HasDerivAt c (KPSmoothLocalQuotientCharts.rightLieField F D.exponential
      (lieEnumeration F b) y) 0 := (hcurve b y hy).hasDerivAt
  let z : ℝ → KPContLocalNorm.Space (groupDimension F) := fun t => (groupCoordinates F).symm (c t)
  have hz0 : z 0 = x := by simp [z, hc0, y]
  have hz : HasDerivAt z (D.fields b x) 0 :=
    (groupCoordinates F).symm.hasFDerivAt.comp_hasDerivAt 0 hc
  have hfd : HasFDerivAt (fun y => f (D.groupLift y))
      (fderiv ℝ (fun y => f (D.groupLift y)) x) (z 0) := by
    rw [hz0]
    exact (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt 0 hz
  have hsource : ∀ᶠ t in 𝓝 (0 : ℝ), D.exponential.chart y *
      KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (lieEnumeration F b) 1) ∈
        D.exponential.chart.target := by
    obtain ⟨C, L, A, he, _, _⟩ :=
      LocalQuotientCharts.ExponentialHaarFrame.raw_lie_exponential_data F
    letI := C
    letI := L
    have hm : Continuous (KPSmoothLocalQuotientCharts.matrixExp F) := by
      have he' : A.exponential = KPSmoothLocalQuotientCharts.matrixExp F := he
      simpa only [he'] using A.exponential_smooth.continuous
    have ht : Continuous (fun t : ℝ => D.exponential.chart y *
      KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (lieEnumeration F b) 1)) :=
        continuous_const.mul (hm.comp (continuous_id.smul continuous_const))
    have h0 : D.exponential.chart y *
        KPSmoothLocalQuotientCharts.matrixExp F ((0 : ℝ) • Pi.single (lieEnumeration F b) 1) ∈
        D.exponential.chart.target := by simpa only [zero_smul, hex0, mul_one] using D.exponential.chart.map_source hy
    exact ht.continuousAt.eventually (hopen.mem_nhds h0)
  have heq : (fun t => f (D.groupLift x * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (lieEnumeration F b) 1)))) =ᶠ[𝓝 0]
        (fun t => f (D.groupLift (z t))) := by
    filter_upwards [hsource] with t ht
    congr 1
    dsimp [groupLift, z, c, y]
    rw [ContinuousLinearEquiv.apply_symm_apply, D.exponential.chart.right_inv ht]
    rw [(KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    have hc := KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.insertion_commutes_cover
      F ζ hζ (KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (lieEnumeration F b) 1))
      D.finiteRepresentative
    rw [mul_assoc, ← hc.eq, ← mul_assoc]
  exact (hcomp.congr_of_eventuallyEq heq).deriv

lemma fields_smooth_actual (D : GroupChart F ζ hζ U R P H) :
    ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (D.fields b) D.T.carrier := by
  obtain ⟨O, he, hi⟩ := D.inverse_smooth
  exact D.fields_smooth_of_inverse O he hi

lemma right_differential (D : GroupChart F ζ hζ U R P H)
    (f : ActualCover F ζ hζ → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (D.groupLift x)) D.T.carrier)
    (b : Fin (groupDimension F)) (x : KPContLocalNorm.Space (groupDimension F))
    (hx : x ∈ D.T.carrier) :
    actualRight F ζ hζ b f (D.groupLift x) =
      fderiv ℝ (fun y => f (D.groupLift y)) x (D.fields b x) := by
  obtain ⟨O, he, hi⟩ := D.inverse_smooth
  have ho : IsOpen D.exponential.chart.target := he ▸ O.open_target
  exact D.differential_of_inverse ho (fun b y hy => D.inverse_curve O he hi b y hy) f hf b x hx

lemma identification (D : GroupChart F ζ hζ U R P H) :
    Identification F ζ hζ U R P H D := by
  refine
    { relatively_compact := D.relatively_compact
      π_smooth := D.π_smooth
      frame_smooth := D.frame_smooth
      frame_unitary := fun x _ => D.frame_unitary x
      fields_smooth := D.fields_smooth_actual
      actual_base_chart := D.actual_base_chart
      scalar_pullback := D.scalar_pullback
      global_scalar_pullback := fun f _ => D.global_scalar_pullback f
      scalar_smooth := D.scalar_smooth D.π_smooth
      right_differential := D.right_differential
      right_iteration := ?_
      compact_image := D.compact_image D.π_smooth }
  intro f hf w
  exact (D.right_iteration_of_differential D.fields_smooth_actual
    D.right_differential f hf w).2

end GroupChart

open scoped Manifold ContDiff

end IdentificationProof

section GeometricExistence
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

lemma groupDimension_pos : 0 < groupDimension F := by
  exact Fintype.card_pos
include ζ hζ in
lemma baseDimension_pos : 0 < baseDimension F := by
  have hd := KPCuspLogShape.dimension_pos F (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).1
  letI : Nonempty (Fin (KPCuspLogShape.dimension F)) := ⟨⟨0, hd⟩⟩
  exact Module.finrank_pos
lemma finite_comparison_exists (c : FiniteCover F ζ hζ) :
    ∃ i : Fin (H.atlas U).componentCount, ∃ γ : KPCuspArithmetic.PGL2 F,
      ∃ ε : rootsOfUnity 3 F, ∃ u : U.toOpenSubgroup,
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * c =
        KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i * u := by
  obtain ⟨⟨i, y⟩, hy⟩ := (H.atlas U).components.surjective
    (Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
      ((fun _ => (0,0)), c))
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  rw [(H.atlas U).components_formula] at hy
  obtain ⟨γ, ε, u, _, hc⟩ := Quotient.exact hy
  change c = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
    KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i * u at hc
  refine ⟨i, γ⁻¹, ε, u, ?_⟩
  rw [hc, map_inv]
  group
lemma chart_at_split (g : KPSmoothLocalQuotientCharts.ArchGroup F)
    (c : FiniteCover F ζ hζ) :
    ∃ D : GroupChart F ζ hζ U R P H,
      D.groupLift 0 = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ g * c := by
  obtain ⟨i, γ, ε, u, hfinite⟩ := finite_comparison_exists F ζ hζ U R P H c
  let a : SymmetricSpace F := γ • KPMsFixedHaarDisintegration.archBasepoint F g
  obtain ⟨A⟩ := KPContSectorPhaseComponentCharts.orbifoldChart_exists F ζ hζ U R P H i a
  letI := actualLieChartedSpace F
  letI := actualLieGroup F
  obtain ⟨E, O, he, _, hi, _⟩ := chosen_actual_exponential_chart F g
  let z := (baseCoordinates F).symm a
  have hn : (baseCoordinates F ⁻¹' A.neighborhood) ∈ 𝓝 z :=
    (baseCoordinates F).continuous.continuousAt.preimage_mem_nhds
      (A.isOpen.mem_nhds (by simpa [z] using A.center_mem))
  obtain ⟨r, hr, hrc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let B : KPContLocalNorm.LocalBall (baseDimension F) :=
    ⟨baseDimension_pos F ζ hζ, z, r, hr⟩
  have hb : baseCoordinates F '' closure B.carrier ⊆ A.neighborhood := by
    rintro _ ⟨x, hx, rfl⟩
    apply hrc
    simpa only [KPContLocalNorm.LocalBall.carrier, B, closure_ball _ hr.ne'] using hx
  let p : KPContLocalNorm.Space (groupDimension F) → KPContLocalNorm.Space (baseDimension F) :=
    fun x => (baseCoordinates F).symm (γ • KPMsFixedHaarDisintegration.archBasepoint F
      (O (groupCoordinates F x)))
  have hex0 : KPSmoothLocalQuotientCharts.matrixExp F 0 = 1 := by
    simpa only [actualLieData_exponential] using (actualLieData F).exponential_zero
  have hO0 : O 0 = g := by
    have hh := E.exponential_formula 0 E.zero_mem
    rw [← he] at hh
    change O 0 = g * KPSmoothLocalQuotientCharts.matrixExp F 0 at hh
    simpa only [hex0, mul_one] using hh
  have hp0 : p 0 = z := by simp [p, hO0, z, a]
  have hs0 : (0 : KPContLocalNorm.Space (groupDimension F)) ∈
      groupCoordinates F ⁻¹' O.source := by simpa only [Set.mem_preimage, map_zero, he] using E.zero_mem
  have hsopen : IsOpen (groupCoordinates F ⁻¹' O.source) :=
    O.open_source.preimage (groupCoordinates F).continuous
  have hp : ContinuousAt p 0 := by
    apply (baseCoordinates F).symm.continuous.continuousAt.comp
    apply (CoreChartLocalizers.CutoffConstruction.StabilizerLinearization.rational_action_contDiff
      F γ).continuous.continuousAt.comp
    apply (KPContSectorArchSphericalFibers.archBasepoint_continuous F).continuousAt.comp
    exact (O.continuousOn.continuousAt (O.open_source.mem_nhds (by simpa using hs0))).comp
      (groupCoordinates F).continuous.continuousAt
  have hpB : p ⁻¹' B.carrier ∈ 𝓝 (0 : KPContLocalNorm.Space (groupDimension F)) :=
    hp.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa [B, hp0, KPContLocalNorm.LocalBall.carrier] using hr))
  obtain ⟨s, hs, hsc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (hsopen.mem_nhds hs0) hpB)
  let T : KPContLocalNorm.LocalBall (groupDimension F) := ⟨groupDimension_pos F, 0, s, hs⟩
  have ht : closure T.carrier ⊆ groupCoordinates F ⁻¹' O.source ∩ p ⁻¹' B.carrier := by
    simpa only [T, KPContLocalNorm.LocalBall.carrier, closure_ball _ hs.ne'] using hsc
  let D : GroupChart F ζ hζ U R P H :=
    { groupCenter := g
      finiteRepresentative := c
      exponential := E
      T := T
      zero_mem := by simpa [T, KPContLocalNorm.LocalBall.carrier] using hs
      closure_source := by
        rintro _ ⟨x, hx, rfl⟩
        rw [← he]
        exact (ht hx).1
      component := i
      rationalComparison := γ
      phase := ε
      levelComparison := u
      finite_comparison := hfinite
      baseCenter := a
      baseCenter_actual := rfl
      A := A
      baseBall := B
      baseBall_inside := hb
      image_inside := by
        intro x hx
        rw [← he]
        exact (ht hx).2
      inverse_smooth := ⟨O, he, hi⟩ }
  refine ⟨D, ?_⟩
  change KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (E.chart (groupCoordinates F 0)) * c = _
  rw [map_zero, ← he]
  change KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (O 0) * c = _
  rw [hO0]
lemma chart_at_point (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :
    ∃ D : GroupChart F ζ hζ U R P H, D.groupLift 0 = g := by
  obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  let v := e.symm g
  have hf : v.2.val ∈ FiniteCover F ζ hζ := by
    change v.2.val ∈ KPFiniteCuspAtlas.FiniteCover F ζ hζ
    rw [← KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_finiteSubgroup_eq F ζ hζ]
    exact v.2.property
  obtain ⟨D, hD⟩ := chart_at_split F ζ hζ U R P H v.1 ⟨v.2.val, hf⟩
  refine ⟨D, hD.trans ?_⟩
  exact (he v.1 v.2).symm.trans (e.apply_symm_apply g)

end GeometricExistence

section CompactRefinement
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

namespace GroupChart
lemma groupLift_continuous (D : GroupChart F ζ hζ U R P H) :
    ContinuousOn D.groupLift D.T.carrier := by
  have he : ContinuousOn (fun x => D.exponential.chart (groupCoordinates F x)) D.T.carrier :=
    D.exponential.chart.continuousOn.comp (groupCoordinates F).continuous.continuousOn
      (fun x hx => D.closure_source ⟨x, subset_closure hx, rfl⟩)
  exact (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.continuousOn).comp
    he (fun _ _ => Set.mem_univ _)).mul_const _
lemma piece_compact (D : GroupChart F ζ hζ U R P H)
    (K : Set (KPContLocalNorm.Space (groupDimension F))) (hK : IsCompact K)
    (hKT : K ⊆ D.T.carrier) : IsCompact (D.piece K) := by
  have hu : IsCompact (Set.univ : Set U.toOpenSubgroup) := by
    exact isCompact_iff_compactSpace.mp U.isCompact |>.isCompact_univ
  have heq : D.piece K = (fun p : KPContLocalNorm.Space (groupDimension F) × U.toOpenSubgroup =>
      D.groupLift p.1 * ((p.2 : FiniteCover F ζ hζ) : ActualCover F ζ hζ)) ''
      (K ×ˢ Set.univ) := by
    ext g
    constructor
    · rintro ⟨x, hx, u, rfl⟩
      exact ⟨(x,u), ⟨hx, Set.mem_univ _⟩, rfl⟩
    · rintro ⟨⟨x,u⟩, ⟨hx,_⟩, rfl⟩
      exact ⟨x, hx, u, rfl⟩
  rw [heq]
  apply (hK.prod hu).image_of_continuousOn
  exact ((D.groupLift_continuous.mono hKT).comp continuous_fst.continuousOn
    (fun p (hp : p ∈ K ×ˢ (Set.univ : Set U.toOpenSubgroup)) => hp.1)).mul
      ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd).continuousOn
lemma piece_nhds (D : GroupChart F ζ hζ U R P H)
    (K : Set (KPContLocalNorm.Space (groupDimension F)))
    (hK0 : K ∈ 𝓝 (0 : KPContLocalNorm.Space (groupDimension F)))
    (hKT : K ⊆ D.T.carrier) : D.piece K ∈ 𝓝 (D.groupLift 0) := by
  obtain ⟨O, heO, _⟩ := D.inverse_smooth
  have hex : ∃ e : (KPSmoothLocalQuotientCharts.ArchGroup F × FiniteCover F ζ hζ) ≃ₜ*
      ActualCover F ζ hζ,
      ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c := by
    have hsub := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_finiteSubgroup_eq F ζ hζ
    have hh := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
    rw [hsub] at hh
    obtain ⟨e,he,_⟩ := hh
    exact ⟨e,he⟩
  obtain ⟨e,he⟩ := hex
  let V := O '' (groupCoordinates F '' K)
  have hs : groupCoordinates F '' K ⊆ O.source := by
    rintro _ ⟨x, hx, rfl⟩
    have hh := D.closure_source ⟨x, subset_closure (hKT hx), rfl⟩
    simpa only [← heO] using hh
  have hcoord : groupCoordinates F '' K ∈ 𝓝 (groupCoordinates F 0) :=
    (groupCoordinates F).toHomeomorph.isOpenMap.image_mem_nhds hK0
  have hV : V ∈ 𝓝 (O (groupCoordinates F 0)) := by
    rw [← O.map_nhds_eq (hs ⟨0, mem_of_mem_nhds hK0, rfl⟩)]
    apply Filter.mem_map.mpr
    exact Filter.mem_of_superset hcoord (Set.subset_preimage_image _ _)
  have hU : (fun u : FiniteCover F ζ hζ => D.finiteRepresentative * u) ''
      (U.toOpenSubgroup : Set (FiniteCover F ζ hζ)) ∈ 𝓝 D.finiteRepresentative := by
    have h := (Homeomorph.mulLeft D.finiteRepresentative).isOpenMap _ U.toOpenSubgroup.isOpen
    apply h.mem_nhds
    exact ⟨1, U.toOpenSubgroup.one_mem, mul_one _⟩
  have hprod := Filter.prod_mem_prod hV hU
  have himg : e '' (V ×ˢ ((fun u : FiniteCover F ζ hζ => D.finiteRepresentative * u) ''
      (U.toOpenSubgroup : Set (FiniteCover F ζ hζ)))) ∈
      𝓝 (e (O (groupCoordinates F 0), D.finiteRepresentative)) := by
    exact e.toHomeomorph.isOpenMap.image_mem_nhds (by simpa only [nhds_prod_eq] using hprod)
  have hcenter : e (O (groupCoordinates F 0), D.finiteRepresentative) = D.groupLift 0 := by
    rw [he]
    rw [groupLift, ← heO]
    rfl
  rw [hcenter] at himg
  apply Filter.mem_of_superset himg
  rintro g ⟨⟨a,c⟩, ⟨ha,hc⟩, rfl⟩
  obtain ⟨v, ⟨x,hx,rfl⟩, rfl⟩ := ha
  obtain ⟨u, hu, rfl⟩ := hc
  refine ⟨x,hx,⟨u,hu⟩,?_⟩
  rw [he, groupLift, ← heO]
  change _ = (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (O (groupCoordinates F x)) *
    (D.finiteRepresentative : ActualCover F ζ hζ)) * (u : ActualCover F ζ hζ)
  simp only [Subgroup.coe_mul, mul_assoc]
lemma compact_piece_nhds (D : GroupChart F ζ hζ U R P H) :
    ∃ K : Set (KPContLocalNorm.Space (groupDimension F)),
      IsCompact K ∧ K ⊆ D.T.carrier ∧ IsCompact (D.piece K) ∧
      D.piece K ∈ 𝓝 (D.groupLift 0) := by
  obtain ⟨r,hr,hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Metric.isOpen_ball.mem_nhds D.zero_mem)
  let K := Metric.closedBall (0 : KPContLocalNorm.Space (groupDimension F)) r
  exact ⟨K, isCompact_closedBall _ _, hrT,
    D.piece_compact K (isCompact_closedBall _ _) hrT,
    D.piece_nhds K (Metric.closedBall_mem_nhds _ hr) hrT⟩
end GroupChart

variable (F ζ hζ U R P H)

end CompactRefinement

end DedekindZetaZeroFree.KPContActualSphericalRightFieldIdentification

namespace DedekindZetaZeroFree

open KPContActualSphericalRightFieldIdentification

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Iwasawa.LocalSmoothFrame
section









noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPContinuation.ChamberJetGeometry

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 abbrev B := KPSmoothActualFlowData.B F
 abbrev X := B F → ℝ

open scoped Manifold ContDiff Matrix.Norms.Operator
open Topology Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open KPContActualSphericalRightFieldIdentification
private theorem section_smooth (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    letI := actualLieChartedSpace F
    ContMDiff (𝓘(ℝ, KPContSectorCoveredQuotientVocabulary.SymmetricSpace F))
      (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞)
      (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ) := by
  letI := actualLieChartedSpace F
  let S := KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ
  have hc : Continuous S := KPContSectorArchSphericalFibers.section_continuous F ζ hζ
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨hc.continuousAt,?_⟩
  have hchart (a : KPSmoothLocalQuotientCharts.ArchGroup F) :
      chartAt (KPSmoothLocalQuotientCharts.Coordinates F) a =
        (LocalQuotientCharts.ExponentialHaarFrame.rawAffineChart F a).symm :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (LocalQuotientCharts.ExponentialHaarFrame.raw_lie_exponential_data F)))).2.2 a
  have hraw (a b : KPSmoothLocalQuotientCharts.ArchGroup F) :
      (LocalQuotientCharts.ExponentialHaarFrame.rawAffineChart F a).symm b =
        (LocalQuotientCharts.ExponentialHaarFrame.coordinateReindex F).symm
          ((PGLComplex.productCoordinatesFlatten (NumberField.InfinitePlace F))
            (fun w => PGLComplex.affineChart.symm ((a w)⁻¹ * b w))) := rfl
  have hd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y => fun w => PGLComplex.affineChart.symm ((S x w)⁻¹ * S y w)) x := by
    apply contDiffAt_pi.mpr
    intro w
    let a := (S x w).out
    let M := fun y => a⁻¹ * KPContSectorArchSphericalFibers.sectionGL F ζ hζ y w
    have hM (y) : Matrix.ProjGenLinGroup.mk (M y) = (S x w)⁻¹ * S y w := by
      simp only [M, map_mul, map_inv]
      rw [show Matrix.ProjGenLinGroup.mk a = S x w from Quotient.out_eq _]
      rfl
    have ht : Matrix.ProjGenLinGroup.mk (M x) ∈ PGLComplex.affineTarget := by
      rw [hM]; simpa using PGLComplex.one_mem_affineTarget
    have hden : (M x).val 0 0 ≠ 0 := by
      obtain ⟨z,hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp
        ((Quotient.out_eq (Matrix.ProjGenLinGroup.mk (M x))).symm)
      change (Matrix.ProjGenLinGroup.mk (M x)).out.val 0 0 ≠ 0 at ht
      rw [← hz] at ht
      simpa [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal] using ht
    let m := fun y => a⁻¹.val * KPContSectorArchSphericalFibers.sectionMatrix F ζ hζ y w
    have hm (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun y => m y i j) := by
      simp only [m, Matrix.mul_apply, Fin.sum_univ_two,
        KPContSectorArchSphericalFibers.sectionMatrix_formula]
      have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun y : KPFiniteCuspAtlas.SymmetricSpace F =>
        (y (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).2) := by fun_prop
      have he := Complex.ofRealCLM.contDiff.comp hproj.exp
      fin_cases j
      · change ContDiff ℝ (⊤ : ℕ∞) (fun y : KPFiniteCuspAtlas.SymmetricSpace F => a⁻¹.val i 0 *
          (Real.exp (y (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).2 : ℂ) + a⁻¹.val i 1 * 0)
        simpa only [mul_zero, add_zero, Function.comp_def, Complex.ofRealCLM_apply] using! contDiff_const.mul he
      · change ContDiff ℝ (⊤ : ℕ∞) (fun y : KPFiniteCuspAtlas.SymmetricSpace F => a⁻¹.val i 0 *
          (y (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).1 + a⁻¹.val i 1 * 1)
        exact (contDiff_const.mul (by fun_prop)).add contDiff_const
    have hme (y) : (M y).val = m y := rfl
    have hrat : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => PGLComplex.matrixRatios (m y)) x := by
      have hr (i j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => m y i j / m y 0 0) x :=
        by
        simpa only [div_eq_mul_inv] using!
          (hm i j).contDiffAt.mul ((hm 0 0).contDiffAt.inv (hme x ▸ hden))
      apply contDiffAt_pi.mpr
      intro i
      fin_cases i <;> simp only [PGLComplex.matrixRatios, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      · exact (Complex.reCLM.contDiff.comp_contDiffAt x (hr 1 1)).sub contDiffAt_const
      · exact Complex.imCLM.contDiff.comp_contDiffAt x (hr 1 1)
      · exact Complex.reCLM.contDiff.comp_contDiffAt x (hr 0 1)
      · exact Complex.imCLM.contDiff.comp_contDiffAt x (hr 0 1)
      · exact Complex.reCLM.contDiff.comp_contDiffAt x (hr 1 0)
      · exact Complex.imCLM.contDiff.comp_contDiffAt x (hr 1 0)
    apply hrat.congr_of_eventuallyEq
    have hn' : ∀ᶠ y in 𝓝 x, Matrix.ProjGenLinGroup.mk (M y) ∈ PGLComplex.affineTarget := by
      have hcc : ContinuousAt (fun y => (S x w)⁻¹ * S y w) x :=
        continuousAt_const.mul ((continuous_apply w).continuousAt.comp hc.continuousAt)
      have hh := hcc.preimage_mem_nhds (PGLComplex.affineChart.open_target.mem_nhds
        (by rw [PGLComplex.affineChart_target]; simpa using PGLComplex.one_mem_affineTarget))
      filter_upwards [hh] with y hy
      simpa only [hM, PGLComplex.affineChart_target, Set.mem_preimage] using hy
    filter_upwards [hn'] with y hy
    rw [← hM, PGLComplex.affineChart_symm_apply _ hy, PGLComplex.matrixRatios_mk, hme]
  have hfinal := (LocalQuotientCharts.ExponentialHaarFrame.coordinateReindex F).symm.contDiff.comp_contDiffAt x
    ((PGLComplex.productCoordinatesFlatten (NumberField.InfinitePlace F)).contDiff.comp_contDiffAt x hd)
  have hself {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] :
      (𝓘(ℝ,V)).toPartialEquiv = PartialEquiv.refl V := by ext <;> rfl
  simp only [extChartAt, OpenPartialHomeomorph.extend, hself, PartialEquiv.trans_refl,
    chartAt_self_eq, hchart]
  change ContDiffWithinAt ℝ (⊤ : ℕ∞)
    (fun y => (LocalQuotientCharts.ExponentialHaarFrame.rawAffineChart F (S x)).symm
      (S y)) _ x
  simpa only [hraw, Function.comp_def] using hfinal.contDiffWithinAt

private theorem frame_words
    (c : KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ)
    (g : KPSmoothLocalQuotientCharts.ArchGroup F)
    (E : OpenPartialHomeomorph (KPSmoothLocalQuotientCharts.Coordinates F)
      (KPSmoothLocalQuotientCharts.ArchGroup F))
    (hE : ∀ y ∈ E.source, E y = g * KPSmoothLocalQuotientCharts.matrixExp F y)
    (hEi : letI := actualLieChartedSpace F
      ContMDiffOn (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
        (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞) E.symm E.target)
    (v : LieIndex F → KPSmoothLocalQuotientCharts.Coordinates F → KPSmoothLocalQuotientCharts.Coordinates F)
    (hv : ∀ b y, v b y = deriv (fun t : ℝ => E.symm (E y *
      KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single b 1))) 0)
    (hvs : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (v b) E.source) :
    let r := LocalQuotientCharts.ExponentialHaarFrame.coordinateReindex F
    let e := KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource.actualBasisReindex F
    let O := r.symm ⁻¹' E.source
    let ℓ := fun x : X F => KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (E (r.symm x)) * c.val
    let fields := fun b x => r (v (e.symm b) (r.symm x))
    ∀ u, KPMsGreenFlux.Smooth F ζ hζ u →
      ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ ℓ) O ∧ ∀ w x, x ∈ O →
        KPContActualChamberNormalSeries.rightWord F ζ hζ w u (ℓ x) =
          RightFrame.PullbackWords.directionalWord fields w (u ∘ ℓ) x := by
  dsimp only
  let r := LocalQuotientCharts.ExponentialHaarFrame.coordinateReindex F
  let e := KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource.actualBasisReindex F
  let O := r.symm ⁻¹' E.source
  let ℓ := fun x : X F => KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (E (r.symm x)) * c.val
  let fields := fun b x => r (v (e.symm b) (r.symm x))
  have hO : IsOpen O := E.open_source.preimage r.symm.continuous
  have hfs : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) O := fun b =>
    r.contDiff.comp_contDiffOn ((hvs (e.symm b)).comp r.symm.contDiff.contDiffOn (fun _ hx => hx))
  intro u hu
  have hus : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ ℓ) O := by
    apply (hu.2 (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ g * c.val)).contDiffOn.congr
    intro x hx
    dsimp only [Function.comp_def, ℓ]
    rw [hE _ hx]
    rw [(KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    rw [← KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource.actual_exponential_coordinate_reindex F,
      r.apply_symm_apply]
    have hc := KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.insertion_commutes_cover
      F ζ hζ (KPSmoothActualFlowData.exponential F x) c
    rw [mul_assoc, hc.eq, ← mul_assoc]
  have hd : ∀ (f : KPContActualChamberNormalSeries.G F ζ hζ → ℂ),
      ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ ℓ) O → ∀ b x, x ∈ O →
        KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 f (ℓ x) =
          fderiv ℝ (f ∘ ℓ) x (fields b x) := by
    intro f hf b x hx
    letI := actualLieChartedSpace F
    letI := actualLieGroup F
    let y := r.symm x
    let curve := fun t : ℝ => E y * KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (e.symm b) 1)
    have hex : ContMDiff (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
        (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞)
        (KPSmoothLocalQuotientCharts.matrixExp F) := by
      simpa only [actualLieData_exponential] using (actualLieData F).exponential_smooth
    have hex0 : KPSmoothLocalQuotientCharts.matrixExp F 0 = 1 := by
      simpa only [actualLieData_exponential] using (actualLieData F).exponential_zero
    have hcurve : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
        (⊤ : ℕ∞) curve := contMDiff_const.mul (hex.comp ((contDiff_id.smul contDiff_const).contMDiff))
    have h0 : curve 0 = E y := by simp [curve,hex0]
    have hymem : y ∈ E.source := hx
    have htarget : curve 0 ∈ E.target := h0 ▸ E.map_source hymem
    have hinv : DifferentiableAt ℝ (fun t => E.symm (curve t)) 0 :=
      ((hEi.contMDiffAt (E.open_target.mem_nhds htarget)).comp 0 hcurve.contMDiffAt).contDiffAt.differentiableAt (by simp)
    let z := fun t : ℝ => r (E.symm (curve t))
    have hz0 : z 0 = x := by dsimp [z]; rw [h0,E.left_inv hymem,r.apply_symm_apply]
    have hz : HasDerivAt z (fields b x) 0 := by
      have hh := r.hasFDerivAt.comp_hasDerivAt 0 hinv.hasDerivAt
      simpa only [fields, z, hv, y, curve, Function.comp_def, ContinuousLinearEquiv.coe_coe] using! hh
    have hfd : HasFDerivAt (f ∘ ℓ) (fderiv ℝ (f ∘ ℓ) x) (z 0) := by
      rw [hz0]
      exact ((hf x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
    have heq : (fun t => f (ℓ x * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F b t))) =ᶠ[𝓝 0] (fun t => (f ∘ ℓ) (z t)) := by
      have hn := hcurve.continuous.continuousAt.preimage_mem_nhds (E.open_target.mem_nhds htarget)
      filter_upwards [hn] with t ht
      congr 1
      dsimp [ℓ,z,Function.comp_def]
      rw [r.symm_apply_apply, E.right_inv ht]
      dsimp [curve]
      rw [(KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
      have hc := KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.insertion_commutes_cover
        F ζ hζ (KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (e.symm b) 1)) c
      rw [KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource.actual_frame_ray_eq_flow,
        e.apply_symm_apply] at hc ⊢
      rw [mul_assoc, ← hc.eq, ← mul_assoc]
    exact ((hfd.comp_hasDerivAt 0 hz).congr_of_eventuallyEq heq).deriv
  refine ⟨hus, ?_⟩
  intro w
  have hi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => KPContActualChamberNormalSeries.rightWord F ζ hζ w u (ℓ x)) O ∧
      ∀ x ∈ O, KPContActualChamberNormalSeries.rightWord F ζ hζ w u (ℓ x) =
        RightFrame.PullbackWords.directionalWord fields w (u ∘ ℓ) x := by
    induction w with
    | nil => exact ⟨hus,fun _ _ => rfl⟩
    | cons b w ih =>
      have hsm := (ih.1.fderiv_of_isOpen hO (by simp)).clm_apply (hfs b)
      have he : ∀ x ∈ O, KPContActualChamberNormalSeries.rightWord F ζ hζ (b :: w) u (ℓ x) =
          fderiv ℝ (fun y => KPContActualChamberNormalSeries.rightWord F ζ hζ w u (ℓ y)) x (fields b x) :=
        hd _ ih.1 b
      refine ⟨hsm.congr he,?_⟩
      intro x hx
      rw [he x hx]
      change _ = fderiv ℝ (RightFrame.PullbackWords.directionalWord fields w (u ∘ ℓ)) x (fields b x)
      rw [(Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨O,hO.mem_nhds hx,ih.2⟩))]
  exact hi.2

theorem local_iwasawa_frame
    (c : KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ)
    (z₀ : KPContSectorCoveredQuotientVocabulary.SymmetricSpace F) :
    ∃ (O : Set (X F)) (V : Set (KPContSectorCoveredQuotientVocabulary.SymmetricSpace F))
      (ℓ : X F → KPContActualChamberNormalSeries.G F ζ hζ)
      (ψ : KPContSectorCoveredQuotientVocabulary.SymmetricSpace F → X F)
      (fields : B F → X F → X F),
      IsOpen O ∧ IsOpen V ∧ z₀ ∈ V ∧
      ContinuousOn ℓ O ∧ ContDiffOn ℝ (⊤ : ℕ∞) ψ V ∧ Set.MapsTo ψ V O ∧
      (∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) O) ∧
      (∀ x ∈ O, ∃ e : Module.Basis (B F) ℝ (X F), ∀ b, e b = fields b x) ∧
      (∀ z ∈ V, ℓ (ψ z) =
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) * c.val) ∧
      (∀ (u : KPContActualChamberNormalSeries.G F ζ hζ → ℂ),
        KPMsGreenFlux.Smooth F ζ hζ u →
        ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ ℓ) O ∧
        ∀ w x, x ∈ O →
          KPContActualChamberNormalSeries.rightWord F ζ hζ w u (ℓ x) =
            RightFrame.PullbackWords.directionalWord fields w (u ∘ ℓ) x) := by
  letI := actualLieChartedSpace F
  letI := actualLieGroup F
  let S := KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ
  let g := S z₀
  obtain ⟨E,h0,hE,hEs,hEi,hvs,hbasis⟩ :=
    PGLExponential.translated_exponential_frame (actualLieData F) g
  let r := LocalQuotientCharts.ExponentialHaarFrame.coordinateReindex F
  let e := KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource.actualBasisReindex F
  let O := r.symm ⁻¹' E.source
  let V := S ⁻¹' E.target
  let ℓ := fun x : X F => KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (E (r.symm x)) * c.val
  let ψ := fun z => r (E.symm (S z))
  let v := fun b y => deriv (fun t : ℝ => E.symm (E y *
    KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single b 1))) 0
  let fields := fun b x => r (v (e.symm b) (r.symm x))
  have hEx (y) (hy : y ∈ E.source) : E y = g * KPSmoothLocalQuotientCharts.matrixExp F y := by
    simpa only [actualLieData_exponential] using hE y hy
  have hvg : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (v b) E.source := by
    intro b
    simpa only [v, actualLieData_exponential, actualLieData_basis] using hvs b
  have hvb (y) (hy : y ∈ E.source) : ∃ b : Module.Basis (LieIndex F) ℝ
      (KPSmoothLocalQuotientCharts.Coordinates F), ∀ i, b i = v i y := by
    simpa only [v, actualLieData_exponential, actualLieData_basis] using hbasis y hy
  have hS : ContMDiff (𝓘(ℝ, KPContSectorCoveredQuotientVocabulary.SymmetricSpace F))
      (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞) S := section_smooth F ζ hζ
  have hV : IsOpen V := E.open_target.preimage hS.continuous
  have hEg : E 0 = g := by
    rw [hE 0 h0, (actualLieData F).exponential_zero, mul_one]
  refine ⟨O,V,ℓ,ψ,fields,E.open_source.preimage r.symm.continuous,hV,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change g ∈ E.target
    rw [← hEg]
    exact E.map_source h0
  · exact (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.continuousOn).comp
      (E.continuousOn.comp r.symm.continuous.continuousOn (fun _ hx => hx))
      (fun _ _ => Set.mem_univ _)).mul_const c.val
  · exact r.contDiff.comp_contDiffOn ((hEi.comp hS.contMDiffOn (fun _ hz => hz)).contDiffOn)
  · intro z hz
    change r.symm (r (E.symm (S z))) ∈ E.source
    rw [r.symm_apply_apply]
    exact E.map_target hz
  · intro b
    exact r.contDiff.comp_contDiffOn ((hvg (e.symm b)).comp r.symm.contDiff.contDiffOn (fun _ hx => hx))
  · intro x hx
    obtain ⟨b,hb⟩ := hvb (r.symm x) hx
    refine ⟨(b.map r.toLinearEquiv).reindex e,?_⟩
    intro i
    simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
    rw [hb]
  · intro z hz
    dsimp [ℓ,ψ]
    rw [r.symm_apply_apply,E.right_inv hz]
  · exact frame_words F ζ hζ c g E hEx hEi v (fun _ _ => rfl) hvg

end DedekindZetaZeroFree.KPContinuation.ChamberJetGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.MovingCharts.LocalExponentialInverse
section







noncomputable section
open scoped Classical NumberField Topology ContDiff Matrix.Norms.Elementwise

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMovingLocal

open KPContLocalNorm

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

set_option backward.isDefEq.respectTransparency false in
private theorem partial_jets_smooth
    {A E B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : A × E → B) (S : Set (A × E)) (hS : IsOpen S)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S) (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : A × E => iteratedFDeriv ℝ n (fun y => f (p.1,y)) p.2) S := by
  induction n with
  | zero => simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E B).symm.contDiff.comp_contDiffOn hf
  | succ n ih =>
    intro p hp
    let J := fun q : A × E => iteratedFDeriv ℝ n (fun y => f (q.1,y)) q.2
    have hJ : ContDiffAt ℝ (⊤ : ℕ∞) J p := ih.contDiffAt (hS.mem_nhds hp)
    have hJJ : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : (A × E) × E => J (q.1.1,q.2)) (p,p.2) := by
      simpa only [Function.comp_def] using hJ.comp (p,p.2)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hD : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : A × E => fderiv ℝ (fun y => J (q.1,y)) q.2) p :=
      hJJ.fderiv contDiffAt_snd (by simp)
    simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def, J] using
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) B).symm.contDiff.comp_contDiffAt p hD).contDiffWithinAt

private lemma domain_open : IsOpen (archDomain F) := by
  have he : archDomain F = ⋂ w, {x : ArchCoordinates F | x w 1 ≠ 0} := by
    ext x; simp [archDomain]
  rw [he]
  exact isOpen_iInter_of_finite (fun _ => isOpen_ne_fun (by fun_prop) continuous_const)

private lemma actual_split :
    ∃ e : (KPSmoothLocalQuotientCharts.ArchGroup F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ* G F ζ hζ,
      ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c := by
  have hsub := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_finiteSubgroup_eq F ζ hζ
  have hh := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  rw [hsub] at hh
  obtain ⟨e,he,_⟩ := hh
  exact ⟨e,he⟩

open scoped Manifold

 def archParam (y : ArchCoordinates F) : KPSmoothLocalQuotientCharts.ArchGroup F :=
  fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (y w))

private lemma param_split
    (e : (KPSmoothLocalQuotientCharts.ArchGroup F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ* G F ζ hζ)
    (he : ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c)
    (y : ArchCoordinates F) : e.symm (archChart F ζ hζ y) = (archParam F y,1) := by
  apply e.injective
  rw [e.apply_symm_apply, he, Subgroup.coe_one, mul_one]
  exact KPLiteralChamber.right_insertion F ζ hζ y

private lemma param_continuous (ζ : F) (hζ : IsPrimitiveRoot ζ 12) : ContinuousOn (archParam F) (archDomain F) := by
  obtain ⟨e,he⟩ := actual_split F ζ hζ
  have hc := (continuous_fst.comp e.symm.continuous).comp_continuousOn
    (ActualMovingCompact.archChart_continuousOn F ζ hζ)
  exact hc.congr (fun y _ => congrArg Prod.fst (param_split F ζ hζ e he y).symm)

private lemma target_mk (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Matrix.ProjGenLinGroup.mk M ∈ PGLComplex.affineTarget ↔ M.val 0 0 ≠ 0 := by
  obtain ⟨z,hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp
    ((Quotient.out_eq (Matrix.ProjGenLinGroup.mk M)).symm)
  change (Matrix.ProjGenLinGroup.mk M).out.val 0 0 ≠ 0 ↔ _
  rw [← hz]
  simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal]

set_option backward.isDefEq.respectTransparency false in
private lemma param_smooth (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    letI := KPContActualSphericalRightFieldIdentification.actualLieChartedSpace F
    ContMDiffOn (𝓘(ℝ, ArchCoordinates F)) (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
      (⊤ : ℕ∞) (archParam F) (archDomain F) := by
  letI := KPContActualSphericalRightFieldIdentification.actualLieChartedSpace F
  intro x hx
  have hc : ContinuousAt (archParam F) x := (param_continuous F ζ hζ).continuousAt ((domain_open F).mem_nhds hx)
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_iff.mpr
  refine ⟨hc,?_⟩
  have hchart (a : KPSmoothLocalQuotientCharts.ArchGroup F) :
      chartAt (KPSmoothLocalQuotientCharts.Coordinates F) a =
        (LocalQuotientCharts.ExponentialHaarFrame.rawAffineChart F a).symm :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (LocalQuotientCharts.ExponentialHaarFrame.raw_lie_exponential_data F)))).2.2 a
  have hraw (a b : KPSmoothLocalQuotientCharts.ArchGroup F) :
      (LocalQuotientCharts.ExponentialHaarFrame.rawAffineChart F a).symm b =
        (LocalQuotientCharts.ExponentialHaarFrame.coordinateReindex F).symm
          ((PGLComplex.productCoordinatesFlatten (NumberField.InfinitePlace F))
            (fun w => PGLComplex.affineChart.symm ((a w)⁻¹ * b w))) := rfl
  have hd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : ArchCoordinates F => fun w => PGLComplex.affineChart.symm
        ((archParam F x w)⁻¹ * archParam F y w)) x := by
    apply contDiffAt_pi.mpr
    intro w
    let a := (archParam F x w).out
    let M : ArchCoordinates F → Matrix.GeneralLinearGroup (Fin 2) ℂ :=
      fun y => a⁻¹ * KPLiteralChamber.rightMatrix (y w)
    have hM (y) : Matrix.ProjGenLinGroup.mk (M y) = (archParam F x w)⁻¹ * archParam F y w := by
      simp only [M, map_mul, map_inv]
      rw [show Matrix.ProjGenLinGroup.mk a = archParam F x w from Quotient.out_eq _]
      rfl
    have ht : Matrix.ProjGenLinGroup.mk (M x) ∈ PGLComplex.affineTarget := by
      rw [hM]; simpa using PGLComplex.one_mem_affineTarget
    have hden : (M x).val 0 0 ≠ 0 := (target_mk _).mp ht
    let m : ArchCoordinates F → Matrix (Fin 2) (Fin 2) ℂ := fun y =>
      a⁻¹.val * !![y w 1 + y w 0 * y w 2, y w 0; y w 2, 1]
    have hm : ContDiff ℝ (⊤ : ℕ∞) m := by
      apply contDiff_pi.mpr; intro i; apply contDiff_pi.mpr; intro j
      simp only [m, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases j <;> simp <;> fun_prop
    have hme : ∀ᶠ y in 𝓝 x, (M y).val = m y := by
      filter_upwards [(domain_open F).mem_nhds hx] with y hy
      simp only [M, Units.val_mul, m, KPLiteralChamber.rightMatrix_val _ (hy w)]
    have hmx : m x = (M x).val := hme.self_of_nhds.symm
    have hrat : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => PGLComplex.matrixRatios (m y)) x :=
      (PGLComplex.contDiffAt_matrixRatios _ (hmx ▸ hden)).comp x hm.contDiffAt
    apply hrat.congr_of_eventuallyEq
    have hmt : ∀ᶠ y in 𝓝 x, Matrix.ProjGenLinGroup.mk (M y) ∈ PGLComplex.affineTarget := by
      have hc' : ContinuousAt (fun y => (archParam F x w)⁻¹ * archParam F y w) x :=
        continuousAt_const.mul ((continuous_apply w).continuousAt.comp hc)
      have hh := hc'.preimage_mem_nhds (PGLComplex.affineChart.open_target.mem_nhds
        (by rw [PGLComplex.affineChart_target]; simpa using PGLComplex.one_mem_affineTarget))
      filter_upwards [hh] with y hy
      simpa only [hM, PGLComplex.affineChart_target, Set.mem_preimage] using hy
    filter_upwards [hme,hmt] with y hy hyt
    rw [← hM, PGLComplex.affineChart_symm_apply _ hyt, PGLComplex.matrixRatios_mk, hy]
  have hfinal := (LocalQuotientCharts.ExponentialHaarFrame.coordinateReindex F).symm.contDiff.comp_contDiffAt x
    ((PGLComplex.productCoordinatesFlatten (NumberField.InfinitePlace F)).contDiff.comp_contDiffAt x hd)
  have hself {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] :
      (𝓘(ℝ,V)).toPartialEquiv = PartialEquiv.refl V := by ext <;> rfl
  simp only [extChartAt, OpenPartialHomeomorph.extend, hself, PartialEquiv.trans_refl,
    chartAt_self_eq, hchart]
  change ContDiffWithinAt ℝ (⊤ : ℕ∞)
    (fun y => (LocalQuotientCharts.ExponentialHaarFrame.rawAffineChart F (archParam F x)).symm
      (archParam F y)) _ x
  simpa only [hraw, Function.comp_def] using hfinal.contDiffWithinAt

theorem moving_inverse_local (g : G F ζ hζ) (x : ArchCoordinates F)
    (hx : x ∈ archDomain F) :
    ∃ e : (KPSmoothLocalQuotientCharts.ArchGroup F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ* G F ζ hζ,
      (∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c) ∧
    ∃ Q : KPContActualSphericalRightFieldIdentification.GroupChart F ζ hζ U R P H,
    ∃ W : Set (G F ζ hζ × ArchCoordinates F), IsOpen W ∧ (g,x) ∈ W ∧
      W ⊆ Set.univ ×ˢ archDomain F ∧
    ∃ τ : G F ζ hζ × ArchCoordinates F → Space (KPContActualSphericalRightFieldIdentification.groupDimension F),
      (∀ p, τ p = (KPContActualSphericalRightFieldIdentification.groupCoordinates F).symm
        (Q.exponential.chart.symm (e.symm (p.1 * archChart F ζ hζ p.2)).1)) ∧
      τ (g,x) = 0 ∧ ContinuousOn τ W ∧ Set.MapsTo τ W Q.T.carrier ∧
      (∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => τ (a,y)) {y | (a,y) ∈ W}) ∧
      (∀ n, ContinuousOn (fun p : G F ζ hζ × ArchCoordinates F =>
        iteratedFDeriv ℝ n (fun y => τ (p.1,y)) p.2) W) ∧
      ∀ p ∈ W, ∃ v : U.toOpenSubgroup,
        p.1 * archChart F ζ hζ p.2 = Q.groupLift (τ p) *
          ((v : KPFiniteCuspAtlas.FiniteCover F ζ hζ) : G F ζ hζ) := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨e,he⟩ := actual_split F ζ hζ
  let b := e.symm (g * archChart F ζ hζ x)
  obtain ⟨Q,hQ⟩ := KPContActualSphericalRightFieldIdentification.chart_at_split F ζ hζ U R P H b.1 b.2
  obtain ⟨O,hO,hOi⟩ := Q.inverse_smooth
  have hOf (y) : O y = Q.exponential.chart y := congrArg (fun E => E y) hO
  have hOif (a) : O.symm a = Q.exponential.chart.symm a := congrArg (fun E => E.symm a) hO
  let c := KPContActualSphericalRightFieldIdentification.groupCoordinates F
  let τ : G F ζ hζ × ArchCoordinates F → Space (KPContActualSphericalRightFieldIdentification.groupDimension F) :=
    fun p => c.symm (O.symm (e.symm (p.1 * archChart F ζ hζ p.2)).1)
  let f : G F ζ hζ × ArchCoordinates F → G F ζ hζ := fun p => p.1 * archChart F ζ hζ p.2
  let D : Set (G F ζ hζ × ArchCoordinates F) := Set.univ ×ˢ archDomain F
  have hD : IsOpen D := isOpen_univ.prod (domain_open F)
  have hf : ContinuousOn f D := continuous_fst.continuousOn.mul
    ((ActualMovingCompact.archChart_continuousOn F ζ hζ).comp continuous_snd.continuousOn
      (fun _ hp => hp.2))
  have hsource : c '' Q.T.carrier ⊆ O.source := by
    rintro _ ⟨t,ht,rfl⟩
    simpa only [← hO] using Q.closure_source ⟨t,subset_closure ht,rfl⟩
  let A := O '' (c '' Q.T.carrier)
  have hA : IsOpen A := O.isOpen_image_of_subset_source
    (c.toHomeomorph.isOpenMap _ Metric.isOpen_ball) hsource
  let L := (Homeomorph.mulLeft Q.finiteRepresentative) '' (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
  have hL : IsOpen L := (Homeomorph.mulLeft Q.finiteRepresentative).isOpenMap _ U.toOpenSubgroup.isOpen
  let W := D ∩ f ⁻¹' (e '' (A ×ˢ L))
  have hW : IsOpen W := hf.isOpen_inter_preimage hD (e.toHomeomorph.isOpenMap _ (hA.prod hL))
  have hb : e (O (c 0), Q.finiteRepresentative) = e b := by
    rw [he, hOf]
    change Q.groupLift 0 = e b
    exact hQ.trans (he b.1 b.2).symm
  have hb' : (O (c 0), Q.finiteRepresentative) = b := e.injective hb
  have hWgx : (g,x) ∈ W := by
    refine ⟨⟨Set.mem_univ _,hx⟩, ?_⟩
    refine ⟨(O (c 0),Q.finiteRepresentative),⟨?_,?_⟩,?_⟩
    · exact ⟨c 0,⟨0,Q.zero_mem,rfl⟩,rfl⟩
    · exact ⟨1,U.toOpenSubgroup.one_mem,mul_one _⟩
    · rw [hb]; exact e.apply_symm_apply _
  have hτ0 : τ (g,x) = 0 := by
    change c.symm (O.symm b.1) = 0
    rw [← hb']
    rw [O.left_inv (hsource ⟨0,Q.zero_mem,rfl⟩), c.symm_apply_apply]
  have hτmap : Set.MapsTo τ W Q.T.carrier := by
    rintro p ⟨_,z,hz,hzp⟩
    obtain ⟨a,⟨t,ht,rfl⟩,ha⟩ := hz.1
    have hep : (e.symm (f p)).1 = O (c t) := by rw [← hzp, e.symm_apply_apply]; exact ha.symm
    change c.symm (O.symm (e.symm (f p)).1) ∈ Q.T.carrier
    rw [hep, O.left_inv (hsource ⟨t,ht,rfl⟩), c.symm_apply_apply]
    exact ht
  have hτcont : ContinuousOn τ W := by
    apply c.symm.continuous.comp_continuousOn
    apply O.symm.continuousOn.comp
    · exact (continuous_fst.comp e.symm.continuous).continuousOn.comp (hf.mono Set.inter_subset_left)
        (fun _ _ => Set.mem_univ _)
    · rintro p ⟨_,z,hz,hzp⟩
      obtain ⟨a,ha,ha'⟩ := hz.1
      have hep : (e.symm (f p)).1 = O a := by rw [← hzp, e.symm_apply_apply]; exact ha'.symm
      change (e.symm (f p)).1 ∈ O.target
      rw [hep]
      exact O.map_source (hsource ha)
  have hfactor : ∀ p ∈ W, ∃ v : U.toOpenSubgroup,
      p.1 * archChart F ζ hζ p.2 = Q.groupLift (τ p) *
        ((v : KPFiniteCuspAtlas.FiniteCover F ζ hζ) : G F ζ hζ) := by
    rintro p ⟨_,⟨a,k⟩,⟨ha,hk⟩,hepk⟩
    obtain ⟨z,⟨t,ht,rfl⟩,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hk
    refine ⟨⟨v,hv⟩,?_⟩
    have hτ : τ p = t := by
      change c.symm (O.symm (e.symm (f p)).1) = t
      rw [← hepk, e.symm_apply_apply, O.left_inv (hsource ⟨t,ht,rfl⟩), c.symm_apply_apply]
    rw [hτ]
    change f p = Q.groupLift t * (v : G F ζ hζ)
    rw [← hepk, he]
    simp only [KPContActualSphericalRightFieldIdentification.GroupChart.groupLift,
      Subgroup.coe_mul, mul_assoc, hOf, c]
    rfl
  refine ⟨e,he,Q,W,hW,hWgx,Set.inter_subset_left,τ,?_,hτ0,hτcont,hτmap,?_,?_,hfactor⟩
  · intro p; simp only [τ, c, hOif]
  · letI := KPContActualSphericalRightFieldIdentification.actualLieChartedSpace F
    letI := KPContActualSphericalRightFieldIdentification.actualLieGroup F
    intro a y hy
    have heq (z) : (e.symm (a * archChart F ζ hζ z)).1 = (e.symm a).1 * archParam F z := by
      rw [map_mul, param_split F ζ hζ e he]; rfl
    have hin : (e.symm (f (a,y))).1 ∈ O.target := by
      obtain ⟨z,hz,hzp⟩ := hy.2
      obtain ⟨b,hb,hba⟩ := hz.1
      rw [← hzp, e.symm_apply_apply, ← hba]
      exact O.map_source (hsource hb)
    have hp : ContMDiffAt (𝓘(ℝ, ArchCoordinates F))
        (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞)
        (fun z => (e.symm a).1 * archParam F z) y :=
      contMDiffAt_const.mul ((param_smooth F ζ hζ).contMDiffAt ((domain_open F).mem_nhds hy.1.2))
    have hi := hOi.contMDiffAt (O.open_target.mem_nhds (by simpa only [f,heq] using hin))
    have hh := (hi.comp y hp).contDiffAt
    simpa only [τ, Function.comp_def, heq] using (c.symm.contDiff.comp_contDiffAt y hh).contDiffWithinAt
  · letI := KPContActualSphericalRightFieldIdentification.actualLieChartedSpace F
    letI := KPContActualSphericalRightFieldIdentification.actualLieGroup F
    intro n p hp
    let ρ : G F ζ hζ → KPSmoothLocalQuotientCharts.ArchGroup F := fun a => (e.symm a).1
    have hρ : Continuous ρ := continuous_fst.comp e.symm.continuous
    have heq (a) (z) : (e.symm (a * archChart F ζ hζ z)).1 = ρ a * archParam F z := by
      rw [map_mul, param_split F ζ hζ e he]; rfl
    let E := chartAt (KPSmoothLocalQuotientCharts.Coordinates F) (ρ p.1)
    have hEp : ρ p.1 ∈ E.source := mem_chart_source _ _
    let J : KPSmoothLocalQuotientCharts.Coordinates F × ArchCoordinates F → Space (KPContActualSphericalRightFieldIdentification.groupDimension F) :=
      fun q => c.symm (O.symm (E.symm q.1 * archParam F q.2))
    let S : Set (KPSmoothLocalQuotientCharts.Coordinates F × ArchCoordinates F) :=
      (E.target ×ˢ archDomain F) ∩ {q | E.symm q.1 * archParam F q.2 ∈ O.target}
    have hS : IsOpen S := by
      have hc : ContinuousOn (fun q : KPSmoothLocalQuotientCharts.Coordinates F × ArchCoordinates F =>
          E.symm q.1 * archParam F q.2) (E.target ×ˢ archDomain F) :=
        (E.symm.continuousOn.comp continuous_fst.continuousOn
          (fun p (h : p ∈ E.target ×ˢ archDomain F) => h.1)).mul
          ((param_continuous F ζ hζ).comp continuous_snd.continuousOn
            (fun p (h : p ∈ E.target ×ˢ archDomain F) => h.2))
      exact hc.isOpen_inter_preimage (E.open_target.prod (domain_open F)) O.open_target
    have hJ : ContDiffOn ℝ (⊤ : ℕ∞) J S := by
      intro q hq
      have hE : ContMDiffAt (𝓘(ℝ,KPSmoothLocalQuotientCharts.Coordinates F))
          (𝓘(ℝ,KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞) E.symm q.1 :=
        contMDiffOn_chart_symm.contMDiffAt (E.open_target.mem_nhds hq.1.1)
      have hP := (param_smooth F ζ hζ).contMDiffAt ((domain_open F).mem_nhds hq.1.2)
      have hmul := (hE.comp q contDiffAt_fst.contMDiffAt).mul (hP.comp q contDiffAt_snd.contMDiffAt)
      have hi := hOi.contMDiffAt (O.open_target.mem_nhds hq.2)
      exact (c.symm.contDiff.comp_contDiffAt q ((hi.comp q hmul).contDiffAt)).contDiffWithinAt
    let ψ : G F ζ hζ × ArchCoordinates F → KPSmoothLocalQuotientCharts.Coordinates F × ArchCoordinates F :=
      fun q => (E (ρ q.1),q.2)
    have hψ : ContinuousAt ψ p := by
      have hr : ContinuousAt (fun q : G F ζ hζ × ArchCoordinates F => ρ q.1) p :=
        hρ.continuousAt.comp continuousAt_fst
      have hcE : ContinuousAt E (ρ p.1) := E.continuousOn.continuousAt (E.open_source.mem_nhds hEp)
      exact (hcE.comp (f := fun q : G F ζ hζ × ArchCoordinates F => ρ q.1) hr).prodMk continuousAt_snd
    have hin : ρ p.1 * archParam F p.2 ∈ O.target := by
      obtain ⟨z,hz,hzp⟩ := hp.2
      obtain ⟨b,hb,hba⟩ := hz.1
      have hh : (e.symm (f p)).1 ∈ O.target := by
        rw [← hzp, e.symm_apply_apply, ← hba]
        exact O.map_source (hsource hb)
      simpa only [f, heq] using hh
    have hψS : ψ p ∈ S := by
      refine ⟨⟨E.map_source (mem_chart_source _ _),hp.1.2⟩,?_⟩
      change E.symm (E (ρ p.1)) * archParam F p.2 ∈ O.target
      rw [E.left_inv hEp]
      exact hin
    have hj := (partial_jets_smooth J S hS hJ n).continuousOn.continuousAt (hS.mem_nhds hψS)
    have hcomp := hj.comp hψ
    have hn : ∀ᶠ q in 𝓝 p, ρ q.1 ∈ E.source :=
      (hρ.continuousAt.comp continuousAt_fst).preimage_mem_nhds
        (E.open_source.mem_nhds (mem_chart_source _ _))
    have hn' : ∀ᶠ q in 𝓝 p,
        iteratedFDeriv ℝ n (fun y => τ (q.1,y)) q.2 =
          iteratedFDeriv ℝ n (fun y => J ((ψ q).1,y)) (ψ q).2 := by
      filter_upwards [hn] with q hq
      have hefun : (fun y => τ (q.1,y)) = (fun y => J ((ψ q).1,y)) := by
        funext y
        simp only [τ, J, ψ, heq, E.left_inv hq]
      rw [hefun]
    exact (hcomp.congr_of_eventuallyEq hn').continuousWithinAt

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMovingLocal

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ComplexParameterMajorants
section







section

namespace DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory Set Filter
open scoped ContDiff Matrix.Norms.Elementwise Real Topology

noncomputable def rowRatio (g : ComplexGL2) : ℝ :=
  ‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ / bottomRowNormSq g

noncomputable def bottomRowLine (g : ComplexGL2) : ComplexProjectiveLine :=
  if (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 then projectiveInfinity 0
  else projectiveOpen
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)

end DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant

theorem halfPlane_neighborhood (s₀ : ℂ) (hs₀ : -(1 / 6 : ℝ) < s₀.re) :
    ∃ ε δ b R : ℝ, 0 < ε ∧ 0 < δ ∧ 0 ≤ R ∧
      1 + δ < 4 / 3 + 2 * b ∧
      Metric.ball s₀ ε ⊆ {s : ℂ | -(1 / 6 : ℝ) < s.re} ∧
      ∀ s ∈ Metric.ball s₀ ε, b ≤ s.re ∧ ‖s‖ ≤ R := by
  set ε : ℝ := (s₀.re + 1 / 6) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  set b : ℝ := s₀.re - ε with hb
  have hb_gt : -(1 / 6 : ℝ) < b := by rw [hb, hε]; linarith
  have hδpos : 0 < 1 / 3 + 2 * b := by linarith
  refine ⟨ε, (1 / 3 + 2 * b) / 2, b, ‖s₀‖ + ε,
    hεpos, by linarith, by positivity, by linarith, ?_, ?_⟩
  · intro s hs
    rw [Metric.mem_ball] at hs
    have hdist : ‖s - s₀‖ < ε := by rwa [dist_eq_norm] at hs
    have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      have := RCLike.abs_re_le_norm (s - s₀)
      simpa using this
    have hnorm : 0 ≤ ‖s - s₀‖ := norm_nonneg _
    have hlower : s₀.re - ‖s - s₀‖ ≤ s.re := by
      have := (abs_le.mp h1).1
      linarith
    have hbs : b < s.re := by rw [hb]; linarith
    exact lt_trans hb_gt hbs
  · intro s hs
    rw [Metric.mem_ball] at hs
    have hdist : ‖s - s₀‖ < ε := by rwa [dist_eq_norm] at hs
    have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      have := RCLike.abs_re_le_norm (s - s₀)
      simpa using this
    have hb_le : b ≤ s.re := by
      have hnorm : 0 ≤ ‖s - s₀‖ := norm_nonneg _
      have : s₀.re - ‖s - s₀‖ ≤ s.re := by
        have := (abs_le.mp h1).1
        linarith
      rw [hb]; linarith
    refine ⟨hb_le, ?_⟩
    have : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
      calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
    linarith

end DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant

end

section

namespace DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory Set Filter
open scoped ContDiff Matrix.Norms.Elementwise Real Topology

structure CompactPicture where
  toFun : ComplexProjectiveLine → ℂ
  open_smooth : ContDiff ℝ ∞ (toFun ∘ projectiveOpen)
  infinity_smooth : ContDiff ℝ ∞ (toFun ∘ projectiveInfinity)

instance : CoeFun CompactPicture (fun _ => ComplexProjectiveLine → ℂ) :=
  ⟨CompactPicture.toFun⟩

noncomputable def sourceSeminorm (j : ℕ) (φ : CompactPicture) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ q : ℕ, q ≤ j ∧ ∃ z : ℂ,
    z ∈ Metric.closedBall (0 : ℂ) 1 ∧
      (r = ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖ ∨
       r = ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖)})

lemma sourceSeminorm_bddAbove (j : ℕ) (φ : CompactPicture) :
    BddAbove ({0} ∪ {r : ℝ | ∃ q : ℕ, q ≤ j ∧ ∃ z : ℂ,
      z ∈ Metric.closedBall (0 : ℂ) 1 ∧
        (r = ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖ ∨
         r = ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖)}) := by
  have hb : ∀ q : ℕ, BddAbove
      ((fun z : ℂ => ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖) '' Metric.closedBall 0 1 ∪
       (fun z : ℂ => ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖) '' Metric.closedBall 0 1) := by
    intro q
    apply BddAbove.union
    · exact (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
        (φ.open_smooth.continuous_iteratedFDeriv (by simp)).norm.continuousOn
    · exact (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
        (φ.infinity_smooth.continuous_iteratedFDeriv (by simp)).norm.continuousOn
  have hfin : BddAbove (⋃ q ∈ Finset.range (j + 1),
      ((fun z : ℂ => ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖) '' Metric.closedBall 0 1 ∪
       (fun z : ℂ => ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖) '' Metric.closedBall 0 1)) := by
    exact (Finset.finite_toSet _).bddAbove_biUnion.mpr (fun q _ => hb q)
  apply BddAbove.union bddAbove_singleton
  apply hfin.mono
  rintro r ⟨q, hq, z, hz, hr⟩
  apply mem_iUnion₂.mpr
  refine ⟨q, Finset.mem_range.mpr (by omega), ?_⟩
  rcases hr with rfl | rfl
  · exact Or.inl ⟨z, hz, rfl⟩
  · exact Or.inr ⟨z, hz, rfl⟩

lemma sourceSeminorm_nonneg (j : ℕ) (φ : CompactPicture) : 0 ≤ sourceSeminorm j φ := by
  unfold sourceSeminorm
  exact le_csSup (sourceSeminorm_bddAbove j φ) (Or.inl (mem_singleton 0))

lemma norm_iteratedFDeriv_open_le_sourceSeminorm (j q : ℕ) (hq : q ≤ j)
    (φ : CompactPicture) (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) :
    ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖ ≤ sourceSeminorm j φ := by
  unfold sourceSeminorm
  exact le_csSup (sourceSeminorm_bddAbove j φ) (Or.inr ⟨q, hq, z, hz, Or.inl rfl⟩)

lemma norm_iteratedFDeriv_infinity_le_sourceSeminorm (j q : ℕ) (hq : q ≤ j)
    (φ : CompactPicture) (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) :
    ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖ ≤ sourceSeminorm j φ := by
  unfold sourceSeminorm
  exact le_csSup (sourceSeminorm_bddAbove j φ) (Or.inr ⟨q, hq, z, hz, Or.inr rfl⟩)

noncomputable def forwardSection (s : ℂ) (φ : CompactPicture) (g : ComplexGL2) : ℂ :=
  Complex.exp (((4 / 3 : ℂ) + 2 * s) * (Real.log (rowRatio g) : ℂ)) *
    φ (bottomRowLine g)

 lemma ratio_wn (x : ℂ) :
    rowRatio (weyl * upperUnipotent x) = (1 + ‖x‖ ^ 2)⁻¹ := by
  unfold rowRatio bottomRowNormSq weyl upperUnipotent
  simp [Matrix.GeneralLinearGroup.det, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]

structure CompactGroupChart (n : ℕ) where
  domain : Set (Fin n → ℝ)
  domain_open : IsOpen domain
  closedSet : Set (Fin n → ℝ)
  closedSet_compact : IsCompact closedSet
  closedSet_subset : closedSet ⊆ domain
  lift : (Fin n → ℝ) → ComplexSU2
  lift_smooth : ContDiffOn ℝ ∞
    (fun u => (lift u : Matrix (Fin 2) (Fin 2) ℂ)) domain

structure ChartDifferentialOperator (n j : ℕ) (U : Set (Fin n → ℝ)) where
  coefficient : (q : Fin (j + 1)) → (Fin q.val → Fin n) → (Fin n → ℝ) → ℂ
  coefficient_smooth : ∀ (q : Fin (j + 1)) (a : Fin q.val → Fin n),
    ContDiffOn ℝ ∞ (coefficient q a) U

noncomputable def ChartDifferentialOperator.apply {n j : ℕ} {U : Set (Fin n → ℝ)}
    (D : ChartDifferentialOperator n j U) (f : (Fin n → ℝ) → ℂ)
    (u : Fin n → ℝ) : ℂ :=
  ∑ q : Fin (j + 1), ∑ a : Fin q.val → Fin n,
    D.coefficient q a u * iteratedFDeriv ℝ q.val f u
      (fun i => Pi.single (a i) (1 : ℝ))

noncomputable def planarEnvelope (p : ℝ) (x : ℂ) : ℝ :=
  Real.rpow (1 + ‖x‖ ^ 2) (-p)

noncomputable def planarHaar (h : ℝ) : Measure ℂ :=
  ENNReal.ofReal h • euclideanArea

private lemma radial_rpow_integral (p : ℝ) (hp : 1 < p) :
    ∫ r in Set.Ioi (0 : ℝ), r * (1 + r ^ 2) ^ (-p) = 1 / (2 * (p - 1)) := by
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hne : (2 * (1 - p)) ≠ 0 := by linarith
  set g : ℝ → ℝ := fun r => (1 + r ^ 2) ^ (1 - p) / (2 * (1 - p)) with hgdef
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (x * (1 + x ^ 2) ^ (-p)) x := by
    intro x _
    have hxpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have hd1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add 1)
    have hf : HasDerivAt (fun y : ℝ => y ^ (1 - p))
        ((1 - p) * (1 + x ^ 2) ^ ((1 - p) - 1)) (1 + x ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
    have hd2 : HasDerivAt (fun r : ℝ => (1 + r ^ 2) ^ (1 - p))
        ((1 - p) * (1 + x ^ 2) ^ ((1 - p) - 1) * (2 * x)) x :=
      HasDerivAt.comp (h := fun r : ℝ => 1 + r ^ 2) (hh₂ := hf) (hh := hd1)
    have hd3 : HasDerivAt (fun r : ℝ => (1 + r ^ 2) ^ (1 - p) / (2 * (1 - p)))
        (((1 - p) * (1 + x ^ 2) ^ ((1 - p) - 1) * (2 * x)) / (2 * (1 - p))) x :=
      hd2.div_const (2 * (1 - p))
    have heq : ((1 - p) * (1 + x ^ 2) ^ ((1 - p) - 1) * (2 * x)) / (2 * (1 - p))
        = x * (1 + x ^ 2) ^ (-p) := by
      rw [show (1 - p - 1 : ℝ) = -p by ring]
      rw [div_eq_iff hne]
      ring
    have hgfun : (fun r : ℝ => (1 + r ^ 2) ^ (1 - p) / (2 * (1 - p))) = g := by
      funext r; rw [hgdef]
    rwa [hgfun, heq] at hd3
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), (0 : ℝ) ≤ x * (1 + x ^ 2) ^ (-p) := by
    intro x hx
    have hx1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
    exact mul_nonneg hx.le (Real.rpow_nonneg hx1.le _)
  have htend : Tendsto g atTop (𝓝 0) := by
    have hbase : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1
        (by simpa using tendsto_rpow_atTop (show (0 : ℝ) < 2 by norm_num))
    have h1 : Tendsto (fun r : ℝ => (1 + r ^ 2) ^ (-(p - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hp1).comp hbase
    have h2 : Tendsto (fun r : ℝ => (1 + r ^ 2) ^ (-(p - 1)) / (2 * (1 - p)))
        atTop (𝓝 0) := by
      simpa using h1.div_const (2 * (1 - p))
    have hg' : g = fun r : ℝ => (1 + r ^ 2) ^ (-(p - 1)) / (2 * (1 - p)) := by
      funext r
      rw [hgdef, show (1 - p : ℝ) = -(p - 1) by ring]
    rwa [hg']
  have hmain := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend
  rw [hmain, show g 0 = 1 / (2 * (1 - p)) by simp [hgdef]]
  rw [show (1 - p : ℝ) = -(p - 1) by ring]
  field_simp
  ring

 lemma planarEnvelope_volume_integral (p : ℝ) (hp : 1 < p) :
    ∫ x : ℂ, planarEnvelope p x = π / (p - 1) := by
  have hrad := radial_rpow_integral p hp
  have h2pi : ∫ _ in Set.Ioo (-π) π, (1 : ℝ) = 2 * π := by
    rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_real_Ioo_of_le (a := -π) (b := π) (by linarith [Real.pi_nonneg]),
      sub_neg_eq_add, ← two_mul, smul_eq_mul, mul_one, mul_comm]
  calc
    ∫ x : ℂ, planarEnvelope p x
        = ∫ x : ℂ, (1 + ‖x‖ ^ 2) ^ (-p) := rfl
    _ = ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
          q.1 • ((1 + ‖Complex.polarCoord.symm q‖ ^ 2) ^ (-p)) := by
          rw [← Complex.integral_comp_polarCoord_symm (f := fun x : ℂ => (1 + ‖x‖ ^ 2) ^ (-p))]
          rfl
    _ = ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
          q.1 * ((1 + q.1 ^ 2) ^ (-p)) := by
          refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
          intro q hq
          have hq1 : (0 : ℝ) < q.1 := Set.mem_Ioi.mp hq.1
          simp only [Complex.norm_polarCoord_symm, smul_eq_mul]
          rw [abs_of_pos hq1]
    _ = (∫ r in Set.Ioi (0 : ℝ), r * (1 + r ^ 2) ^ (-p)) *
          ∫ _ in Set.Ioo (-π) π, (1 : ℝ) := by
          rw [Measure.volume_eq_prod ℝ ℝ,
            ← setIntegral_prod_mul (fun r : ℝ => r * (1 + r ^ 2) ^ (-p))
              (fun _ => (1 : ℝ)) (Set.Ioi (0 : ℝ)) (Set.Ioo (-π) π)]
          refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
          intro q _
          simp only [Pi.one_apply, mul_one]
    _ = π / (p - 1) := by
          rw [hrad, h2pi]
          field_simp

private lemma planarEnvelope_volume_integrable (p : ℝ) (hp : 1 < p) :
    Integrable (planarEnvelope p) (volume : Measure ℂ) := by
  by_contra h
  have hval := planarEnvelope_volume_integral p hp
  rw [integral_undef h] at hval
  have hpos : (0 : ℝ) < π / (p - 1) := by positivity
  linarith

theorem planarEnvelope_integrable (h p : ℝ) (hh : 0 < h) (hp : 1 < p) :
    Integrable (planarEnvelope p) (planarHaar h) := by
  rw [planarHaar, euclideanArea]
  exact (integrable_smul_measure (c := ENNReal.ofReal h)
    (ENNReal.ofReal_ne_zero_iff.mpr hh) ENNReal.ofReal_ne_top).mpr
    (planarEnvelope_volume_integrable p hp)

private lemma rowRatio_pos (g : ComplexGL2) : 0 < rowRatio g := by
  have hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 :=
    (Matrix.GeneralLinearGroup.det g).ne_zero
  have hr : 0 < bottomRowNormSq g := by
    unfold bottomRowNormSq
    by_contra hn
    have he : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = 0 :=
      le_antisymm (le_of_not_gt hn) (by positivity)
    have h0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖]
    have h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖]
    apply hdet
    simp [Matrix.det_fin_two, h0, h1]
  exact div_pos (norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det g).ne_zero) hr

 lemma forwardSection_real_formula (t : ℝ) (φ : CompactPicture) (g : ComplexGL2) :
    forwardSection (t : ℂ) φ g = sphericalFunction (positiveParameter + t) g * φ (bottomRowLine g) := by
  unfold forwardSection sphericalFunction
  change Complex.exp (((4 / 3 : ℂ) + 2 * (t : ℂ)) * (Real.log (rowRatio g) : ℂ)) * _ =
    (((rowRatio g) ^ (1 + 2 * (positiveParameter + t)) : ℝ) : ℂ) * _
  rw [Real.rpow_def_of_pos (rowRatio_pos g) (1 + 2 * (positiveParameter + t))]
  rw [Complex.ofReal_exp]
  congr 2
  push_cast
  norm_num [positiveParameter]
  ring

private lemma bottomRowLine_upper (a d : ℂˣ) (b : ℂ) (g : ComplexGL2) :
    bottomRowLine (upperTriangular a d b * g) = bottomRowLine g := by
  have hup : (upperTriangular a d b : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(a : ℂ), b; 0, (d : ℂ)] := rfl
  unfold bottomRowLine
  rw [Matrix.GeneralLinearGroup.coe_mul, hup]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, d.ne_zero]
  split_ifs
  · rfl
  · congr 1
    exact mul_div_mul_left _ _ d.ne_zero

private lemma bottomRowLine_wn (x : ℂ) :
    bottomRowLine (weyl * upperUnipotent x) = projectiveOpen x := by
  unfold bottomRowLine weyl upperUnipotent
  simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma bottomRowLine_lower (u : ℂ) :
    bottomRowLine (lowerUnipotent u) = projectiveInfinity u := by
  by_cases hu : u = 0
  · subst u
    simp [bottomRowLine, lowerUnipotent]
  · have hlo : (lowerUnipotent u : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; u, 1] := rfl
    unfold bottomRowLine
    rw [hlo]
    simp [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, hu]
    exact (projective_chart_transition u hu).symm

theorem forwardSection_real_mem (t : ℝ) (φ : CompactPicture) :
    forwardSection (t : ℂ) φ ∈ principalSeriesSubmodule (positiveParameter + t) := by
  have hs := (sphericalSection (positiveParameter + t)).property
  change HasCovariance (positiveParameter + t) (sphericalFunction (positiveParameter + t)) ∧
    ContDiff ℝ ∞ (openCoordinate (sphericalFunction (positiveParameter + t))) ∧
    ContDiff ℝ ∞ (infinityCoordinate (sphericalFunction (positiveParameter + t))) at hs
  change HasCovariance (positiveParameter + t) (forwardSection (t : ℂ) φ) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro a d b g
    rw [forwardSection_real_formula, forwardSection_real_formula,
      hs.1 a d b g, bottomRowLine_upper]
    ring
  · have he : openCoordinate (forwardSection (t : ℂ) φ) =
        fun x => openCoordinate (sphericalFunction (positiveParameter + t)) x *
          (φ ∘ projectiveOpen) x := by
      funext x
      simp [openCoordinate, forwardSection_real_formula, bottomRowLine_wn]
    rw [he]
    exact hs.2.1.mul φ.open_smooth
  · have he : infinityCoordinate (forwardSection (t : ℂ) φ) =
        fun u => infinityCoordinate (sphericalFunction (positiveParameter + t)) u *
          (φ ∘ projectiveInfinity) u := by
      funext u
      simp [infinityCoordinate, forwardSection_real_formula, bottomRowLine_lower]
    rw [he]
    exact hs.2.2.mul φ.infinity_smooth

structure CompactMatrixChart (n : ℕ) where
  domain : Set (Fin n → ℝ)
  domain_open : IsOpen domain
  closedSet : Set (Fin n → ℝ)
  closedSet_compact : IsCompact closedSet
  closedSet_subset : closedSet ⊆ domain
  lift : (Fin n → ℝ) → ComplexGL2
  lift_smooth : ContDiffOn ℝ ∞
    (fun u => (lift u : Matrix (Fin 2) (Fin 2) ℂ)) domain

noncomputable def mixedReconstructedDerivative {n j : ℕ}
    (chart : CompactMatrixChart n)
    (D : ChartDifferentialOperator n j chart.domain) (m : ℕ)
    (s : ℂ) (φ : CompactPicture) (x : ℂ) (u : Fin n → ℝ) : ℂ :=
  iteratedDeriv m (fun t : ℂ =>
    D.apply (fun v =>
      forwardSection t φ (weyl * upperUnipotent x * chart.lift v)) u) s

theorem compact_g_local_halfPlane_majorant (s₀ : ℂ)
    (hs₀ : -(1 / 6 : ℝ) < s₀.re) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      Metric.ball s₀ ε ⊆ {s : ℂ | -(1 / 6 : ℝ) < s.re} ∧
      ∀ (n j : ℕ) (chart : CompactMatrixChart n)
        (D : ChartDifferentialOperator n j chart.domain) (m : ℕ),
        ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (s : ℂ) (φ : CompactPicture) (x : ℂ)
          (u : Fin n → ℝ), s ∈ Metric.ball s₀ ε → u ∈ chart.closedSet →
            ‖mixedReconstructedDerivative chart D m s φ x u‖ ≤
              C * sourceSeminorm N φ * planarEnvelope (1 + δ) x := by
  obtain ⟨ε, δ, b, R, hε, hδ, hR, hp, hball, hb⟩ :=
    RepresentationTheory.KPComplexIntertwinerParameterMajorant.halfPlane_neighborhood s₀ hs₀
  refine ⟨ε, δ, hε, hδ, hball, ?_⟩
  intro n j chart D m
  obtain ⟨C, N, hC, hc⟩ :=
    RepresentationTheory.KPComplexIntertwinerParameterMajorant.compact_matrix_weighted_bound n j
      chart.domain chart.closedSet chart.domain_open chart.closedSet_compact
      chart.closedSet_subset chart.lift chart.lift_smooth D.coefficient D.coefficient_smooth
      m R b (1 + δ) hR hp
  refine ⟨C, N, hC, ?_⟩
  intro s φ x u hs hu
  exact hc s φ φ.open_smooth φ.infinity_smooth x u (hb s hs).2 (hb s hs).1 hu

end DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant

end

end
