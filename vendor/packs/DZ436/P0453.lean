-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0449

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.ChartRestriction
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentChartRestriction

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualCotangentCountableShrinking
open KPContActualCotangentMeasurableFamilies
open KPContActualCotangentIntrinsicHilbertIntegral
open KPContActualCotangentPieceHilbertSum
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentActualOverlap
open KPContCotangentOverlapRationalBranches

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (cover : CountableCover F ζ hζ U R P H)
variable (a : ShrunkChart F ζ hζ U R P H)

def fullPiece : KPMeasurableLocalL2.Piece (localData a) where
  set := Set.univ
  measurableSet := MeasurableSet.univ
  invariant _ _ := Iff.rfl

def Q : Submodule ℂ (Lp (E F) 2 a.liftedMeasure) :=
  KPMeasurableLocalL2.Q (localData a) (fullPiece a)

instance qInnerProductSpace : InnerProductSpace ℂ (Q a) :=
  KPMeasurableLocalL2.Q_innerProductSpace (localData a) (fullPiece a)

instance qCompleteSpace : CompleteSpace (Q a) :=
  KPMeasurableLocalL2.Q_completeSpace (localData a) (fullPiece a)

def localCoefficient (r : Family (U := U) (H := H)) (y : a.domain) : E F :=
  coefficient r a (coordinates a y)

private lemma q_coordinates (y : a.domain) :
    KPContCotangentOverlapRationalBranches.q a (coordinates a y).val = a.toBase y := by
  have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    intro z; funext k; simp [labeledA, labeledAInv]
  simp only [ShrunkChart.toBase, KPContCotangentOverlapRationalBranches.q, coordinates]
  rw [hi]

private theorem localCoefficient_covariant (r : Family (U := U) (H := H))
    (γ : Gamma a) (y : a.domain) :
    localCoefficient a r (actualActionEquiv a γ y) =
      actualTensor a γ y (localCoefficient a r y) := by
  have hcov := (r.property).2.1 a γ (coordinates a y).val (coordinates a y).property
  simp only [localCoefficient, actualTensor]
  rw [show coordinates a (actualActionEquiv a γ y) =
      ⟨(isotropyArrow a γ).psi (coordinates a y).val,
        isotropy_mem a γ (coordinates a y).val (coordinates a y).property⟩
      from Subtype.ext (coordinates_action a γ y)]
  exact hcov

theorem localCoefficient_memLp (r : SquareFiniteFamily (U := U) (H := H)) :
    MemLp (localCoefficient a r.val) 2 a.liftedMeasure := by
  have hmeas : Measurable (localCoefficient a r.val) :=
    ((r.val.property).1 a).comp (coordinates_continuous a).measurable
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hnn : ∀ y, ‖(‖localCoefficient a r.val y‖ ^ 2 : ℝ)‖ₑ =
      (normSquare r.val (a.toBase y) : ℝ≥0∞) := by
    intro y
    have h1 : ‖(‖localCoefficient a r.val y‖ ^ 2 : ℝ)‖ₑ =
        (‖localCoefficient a r.val y‖₊ : ℝ≥0∞) ^ 2 := by
      have h : ‖(‖localCoefficient a r.val y‖ ^ 2 : ℝ)‖ₑ =
          ENNReal.ofReal (‖localCoefficient a r.val y‖ ^ 2) :=
        Real.enorm_eq_ofReal (r := ‖localCoefficient a r.val y‖ ^ 2) (sq_nonneg _)
      rw [h, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm (x := localCoefficient a r.val y),
        enorm_eq_nnnorm]
    rw [h1, ← q_coordinates a y, normSquare_chart]
    rfl
  simp only [hnn]
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  calc ∫⁻ y, (normSquare r.val (a.toBase y) : ℝ≥0∞) ∂a.liftedMeasure
      = ∫⁻ b, (normSquare r.val b : ℝ≥0∞) ∂(Measure.map a.toBase a.liftedMeasure) :=
        (lintegral_map' (f := fun b => (normSquare r.val b : ℝ≥0∞)) (g := a.toBase)
          (μ := a.liftedMeasure) (measurable_normSquare r.val).coe_nnreal_ennreal.aemeasurable
          hP.measurable.aemeasurable).symm
    _ = ∫⁻ b, (normSquare r.val b : ℝ≥0∞) ∂
          ((baseMeasure (R := R) (P := P) (U := U)).restrict a.baseDomain) := by
        rw [hP.exact_pushforward]
    _ ≤ ∫⁻ b, (normSquare r.val b : ℝ≥0∞) ∂
          (baseMeasure (R := R) (P := P) (U := U)) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ b, ENNReal.ofReal (normSquare r.val b : ℝ) ∂
          (baseMeasure (R := R) (P := P) (U := U)) := by
        simp only [ENNReal.ofReal_coe_nnreal]
    _ < ⊤ := r.property

def familyLp (r : SquareFiniteFamily (U := U) (H := H)) : Lp (E F) 2 a.liftedMeasure :=
  (localCoefficient_memLp a r).toLp (localCoefficient a r.val)

theorem familyLp_mem_Q (r : SquareFiniteFamily (U := U) (H := H)) :
    familyLp a r ∈ Q a := by
  show KPMeasurableLocalL2.SupportedCovariant (localData a) (fullPiece a) (familyLp a r)
  refine ⟨?_, ?_⟩
  · intro γ
    have hcoe := MemLp.coeFn_toLp (localCoefficient_memLp a r)
    have hact := (action_preserving a γ).quasiMeasurePreserving.ae hcoe
    filter_upwards [hcoe, hact] with y hy hyact
    show (familyLp a r) (actualActionEquiv a γ y) =
      actualTensor a γ y ((familyLp a r) y)
    simp only [familyLp]
    rw [hyact, hy, localCoefficient_covariant a r.val γ y]
  · filter_upwards with y hy
    exact absurd (Set.mem_univ y) hy

def familyQ (r : SquareFiniteFamily (U := U) (H := H)) : Q a :=
  ⟨familyLp a r, familyLp_mem_Q a r⟩

private theorem familyQ_inner_eq_integral (r s : SquareFiniteFamily (U := U) (H := H)) :
    inner ℂ (familyQ a r) (familyQ a s) =
      ∫ x in a.baseDomain, pair r.val s.val x
        ∂(baseMeasure (R := R) (P := P) (U := U)) := by
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  have h1 : inner ℂ (familyQ a r) (familyQ a s) =
      ∫ y, inner ℂ ((familyQ a r : Lp (E F) 2 a.liftedMeasure) y)
        ((familyQ a s : Lp (E F) 2 a.liftedMeasure) y) ∂a.liftedMeasure :=
    KPMeasurableLocalL2.Q_inner_eq_integral (localData a) (fullPiece a) (familyQ a r) (familyQ a s)
  rw [h1]
  rw [integral_congr_ae (show (fun y => inner ℂ ((familyQ a r : Lp (E F) 2 a.liftedMeasure) y)
        ((familyQ a s : Lp (E F) 2 a.liftedMeasure) y))
        =ᵐ[a.liftedMeasure] (fun y => pair r.val s.val (a.toBase y)) from by
    filter_upwards [MemLp.coeFn_toLp (localCoefficient_memLp a r),
      MemLp.coeFn_toLp (localCoefficient_memLp a s)] with y hy1 hy2
    change inner ℂ (familyLp a r y) (familyLp a s y) = pair r.val s.val (a.toBase y)
    simp only [familyLp]
    rw [hy1, hy2, ← q_coordinates a y, pair_chart]
    rfl)]
  rw [(integral_map (μ := a.liftedMeasure) (φ := a.toBase) hP.measurable.aemeasurable
    (measurable_pair r.val s.val).aestronglyMeasurable).symm]
  rw [hP.exact_pushforward]

private theorem familyQ_norm_sq_eq_integral (r : SquareFiniteFamily (U := U) (H := H)) :
    ‖familyQ a r‖ ^ 2 = ∫ x in a.baseDomain, (normSquare r.val x : ℝ)
      ∂(baseMeasure (R := R) (P := P) (U := U)) := by
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  have hint : Integrable (fun x => pair r.val r.val x)
      ((baseMeasure (R := R) (P := P) (U := U)).restrict a.baseDomain) :=
    (integrable_pair r r).mono_measure Measure.restrict_le_self
  calc ‖familyQ a r‖ ^ 2
      = RCLike.re (inner ℂ (familyQ a r) (familyQ a r)) :=
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (familyQ a r)
    _ = RCLike.re (∫ x in a.baseDomain, pair r.val r.val x
          ∂(baseMeasure (R := R) (P := P) (U := U))) := by
        rw [familyQ_inner_eq_integral a r r]
    _ = ∫ x in a.baseDomain, RCLike.re (pair r.val r.val x)
          ∂(baseMeasure (R := R) (P := P) (U := U)) := (integral_re hint).symm
    _ = ∫ x in a.baseDomain, (normSquare r.val x : ℝ)
          ∂(baseMeasure (R := R) (P := P) (U := U)) := by
      refine integral_congr_ae ?_
      have hpt : ∀ᵐ x ∂((baseMeasure (R := R) (P := P) (U := U)).restrict a.baseDomain),
          RCLike.re (pair r.val r.val x) = (normSquare r.val x : ℝ) := by
        rw [MeasureTheory.ae_restrict_iff' hP.base_measurable]
        filter_upwards with b hb
        obtain ⟨y, rfl⟩ := hb
        rw [← q_coordinates a y, pair_chart, normSquare_chart,
          ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)
            (coefficient r.val a (coordinates a y))]
        push_cast
        rfl
      exact hpt

private theorem localCoefficient_ae_eq (r s : SquareFiniteFamily (U := U) (H := H))
    (hrs : AeEquivalent r.val s.val) :
    localCoefficient a r.val =ᵐ[a.liftedMeasure] localCoefficient a s.val := by
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  have hbase : ∀ᵐ x ∂(Measure.map a.toBase a.liftedMeasure),
      normSquare (r.val - s.val) x = 0 := by
    rw [hP.exact_pushforward]
    exact ae_mono Measure.restrict_le_self hrs
  have hlift := ae_of_ae_map hP.measurable.aemeasurable hbase
  filter_upwards [hlift] with y hy
  rw [← q_coordinates a y, normSquare_chart] at hy
  have hz : coefficient (r.val - s.val) a (coordinates a y) = 0 := by
    simpa using hy
  change localCoefficient a r.val y - localCoefficient a s.val y = 0 at hz
  exact sub_eq_zero.mp hz

 theorem familyQ_ae_eq (r s : SquareFiniteFamily (U := U) (H := H))
    (hrs : AeEquivalent r.val s.val) : familyQ a r = familyQ a s := by
  apply Subtype.ext
  apply Lp.ext
  exact (MemLp.coeFn_toLp (localCoefficient_memLp a r)).trans
    ((localCoefficient_ae_eq a r s hrs).trans
      (MemLp.coeFn_toLp (localCoefficient_memLp a s)).symm)

 theorem familyQ_add (r s : SquareFiniteFamily (U := U) (H := H)) :
    familyQ a (r + s) = familyQ a r + familyQ a s := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (localCoefficient_memLp a (r + s)),
    MemLp.coeFn_toLp (localCoefficient_memLp a r),
    MemLp.coeFn_toLp (localCoefficient_memLp a s),
    Lp.coeFn_add (familyLp a r) (familyLp a s)] with y hsum hr hs hadd
  change familyLp a (r + s) y = (familyLp a r + familyLp a s) y
  rw [hadd]
  simp only [familyLp, Pi.add_apply]
  rw [hsum, hr, hs]
  rfl

 theorem familyQ_smul (c : ℂ) (r : SquareFiniteFamily (U := U) (H := H)) :
    familyQ a (c • r) = c • familyQ a r := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (localCoefficient_memLp a (c • r)),
    MemLp.coeFn_toLp (localCoefficient_memLp a r),
    Lp.coeFn_smul c (familyLp a r)] with y hsmul hr hcoe
  change familyLp a (c • r) y = (c • familyLp a r) y
  rw [hcoe]
  simp only [familyLp, Pi.smul_apply]
  rw [hsmul, hr]
  rfl

def restrictionLinear : IntrinsicHilbert cover →ₗ[ℂ] Q a where
  toFun := Quotient.lift (familyQ a) (by
    intro r s hrs
    apply familyQ_ae_eq a r s
    have heq : toAeQuotient r = toAeQuotient s := by
      change Quotient.mk _ r = Quotient.mk _ s
      exact Quotient.sound hrs
    exact (toAeQuotient_eq_iff r s).mp heq)
  map_add' := by
    intro v w
    obtain ⟨r, rfl⟩ := toAeQuotient_surjective (intrinsicClass cover v)
    obtain ⟨s, rfl⟩ := toAeQuotient_surjective (intrinsicClass cover w)
    erw [← toAeQuotient_add r s]
    exact familyQ_add a r s
  map_smul' := by
    intro c v
    obtain ⟨r, rfl⟩ := toAeQuotient_surjective (intrinsicClass cover v)
    erw [← toAeQuotient_smul c r]
    exact familyQ_smul a c r

theorem restrictionLinear_norm_le (v : IntrinsicHilbert cover) :
    ‖restrictionLinear cover a v‖ ≤ ‖v‖ := by
  obtain ⟨r, hr⟩ := toAeQuotient_surjective (intrinsicClass cover v)
  have hres : restrictionLinear cover a v = familyQ a r := by
    have hv : v = toAeQuotient r := by rw [hr]; rfl
    rw [hv]
    rfl
  have hsq : ‖restrictionLinear cover a v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [hres, familyQ_norm_sq_eq_integral a r,
      KPContActualCotangentIntrinsicHilbertIntegral.norm_sq_eq_integral cover v r hr]
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun x => NNReal.coe_nonneg _)
      (integrable_normSquare r)
  nlinarith [norm_nonneg (restrictionLinear cover a v), norm_nonneg v]

def res : IntrinsicHilbert cover →L[ℂ] Q a :=
  (restrictionLinear cover a).mkContinuous 1 (by
    intro v
    simpa only [one_mul] using restrictionLinear_norm_le cover a v)

theorem res_eq_familyQ (v : IntrinsicHilbert cover)
    (r : SquareFiniteFamily (U := U) (H := H))
    (hr : toAeQuotient r = intrinsicClass cover v) :
    res cover a v = familyQ a r := by
  have hv : v = toAeQuotient (R := R) (U := U) (H := H) r := by
    rw [hr]
    rfl
  rw [hv]
  rfl

theorem res_represented (v : IntrinsicHilbert cover)
    (r : SquareFiniteFamily (U := U) (H := H))
    (hr : toAeQuotient r = intrinsicClass cover v) :
    (fun y => (res cover a v : Lp (E F) 2 a.liftedMeasure) y) =ᵐ[a.liftedMeasure]
      localCoefficient a r.val := by
  rw [res_eq_familyQ cover a v r hr]
  exact MemLp.coeFn_toLp (localCoefficient_memLp a r)

theorem res_norm_le (v : IntrinsicHilbert cover) : ‖res cover a v‖ ≤ ‖v‖ := by
  calc ‖res cover a v‖ ≤ ‖res cover a‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖v‖ := by
      gcongr
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    _ = ‖v‖ := one_mul _

theorem res_inner_eq_integral (v w : IntrinsicHilbert cover)
    (r s : SquareFiniteFamily (U := U) (H := H))
    (hr : toAeQuotient r = intrinsicClass cover v)
    (hs : toAeQuotient s = intrinsicClass cover w) :
    inner ℂ (res cover a v) (res cover a w) =
      ∫ x in a.baseDomain, pair r.val s.val x
        ∂(KPContActualCotangentMeasurableFamilies.baseMeasure (R := R) (P := P) (U := U)) := by
  rw [res_eq_familyQ cover a v r hr, res_eq_familyQ cover a w s hs]
  exact familyQ_inner_eq_integral a r s

theorem res_norm_sq_eq_integral (v : IntrinsicHilbert cover)
    (r : SquareFiniteFamily (U := U) (H := H))
    (hr : toAeQuotient r = intrinsicClass cover v) :
    ‖res cover a v‖ ^ 2 = ∫ x in a.baseDomain, (normSquare r.val x : ℝ)
      ∂(KPContActualCotangentMeasurableFamilies.baseMeasure (R := R) (P := P) (U := U)) := by
  rw [res_eq_familyQ cover a v r hr]
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  have hint : Integrable (fun x => pair r.val r.val x)
      ((baseMeasure (R := R) (P := P) (U := U)).restrict a.baseDomain) :=
    (integrable_pair r r).mono_measure Measure.restrict_le_self
  calc ‖familyQ a r‖ ^ 2
      = RCLike.re (inner ℂ (familyQ a r) (familyQ a r)) :=
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (familyQ a r)
    _ = RCLike.re (∫ x in a.baseDomain, pair r.val r.val x
          ∂(baseMeasure (R := R) (P := P) (U := U))) := by
        rw [familyQ_inner_eq_integral a r r]
    _ = ∫ x in a.baseDomain, RCLike.re (pair r.val r.val x)
          ∂(baseMeasure (R := R) (P := P) (U := U)) := (integral_re hint).symm
    _ = ∫ x in a.baseDomain, (normSquare r.val x : ℝ)
          ∂(baseMeasure (R := R) (P := P) (U := U)) := by
      refine integral_congr_ae ?_
      have hpt : ∀ᵐ x ∂((baseMeasure (R := R) (P := P) (U := U)).restrict a.baseDomain),
          RCLike.re (pair r.val r.val x) = (normSquare r.val x : ℝ) := by
        rw [MeasureTheory.ae_restrict_iff' hP.base_measurable]
        filter_upwards with b hb
        obtain ⟨y, rfl⟩ := hb
        rw [← q_coordinates a y, pair_chart, normSquare_chart,
          ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)
            (coefficient r.val a (coordinates a y))]
        push_cast
        rfl
      exact hpt

theorem original_normalization :
    a.liftedMeasure =
      ((H.disintegration U).componentWeight a.component /
        (Nat.card a.Isotropy : ℝ≥0∞)) •
      Measure.comap (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F)
        ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict a.domain) := rfl

def coefficientIndex : (Fin (d F) × Fin 3) ≃ Fin (3 * d F) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

def coefficientReindex : E F ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (3 * d F)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (coefficientIndex (F := F))

def euclideanData : KPMeasurableLocalL2.Data a.domain
    (EuclideanSpace ℂ (Fin (3 * d F))) (Gamma a) where
  measure := a.liftedMeasure
  action := actualActionEquiv a
  action_one := (localData a).action_one
  action_mul := (localData a).action_mul
  invariant_measure := action_preserving a
  tensor γ y := ((coefficientReindex (F := F)).symm.trans (actualTensor a γ y)).trans
    (coefficientReindex (F := F))
  measurable_tensor := by
    intro γ
    simp only [LinearIsometryEquiv.trans_apply]
    have h1 : Measurable (fun p : a.domain × EuclideanSpace ℂ (Fin (3 * d F)) =>
        (p.1, (coefficientReindex (F := F)).symm p.2)) :=
      measurable_fst.prodMk ((coefficientReindex (F := F)).symm.toContinuousLinearEquiv.continuous.measurable.comp measurable_snd)
    have h2 : Measurable (fun p : a.domain × EuclideanSpace ℂ (Fin (3 * d F)) =>
        actualTensor a γ p.1 ((coefficientReindex (F := F)).symm p.2)) := by
      simpa only [Function.comp_def, Function.comp_apply] using (tensor_measurable a γ).comp h1
    exact (coefficientReindex (F := F)).toContinuousLinearEquiv.continuous.measurable.comp h2
  tensor_one := by
    intro y
    ext v
    simp [LinearIsometryEquiv.trans_apply, tensor_one a y]
  tensor_mul := by
    intro γ δ y v
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [tensor_mul a γ δ y]

def euclideanFullPiece : KPMeasurableLocalL2.Piece (euclideanData a) where
  set := Set.univ
  measurableSet := MeasurableSet.univ
  invariant _ _ := Iff.rfl

def EuclideanQ : Submodule ℂ (Lp (EuclideanSpace ℂ (Fin (3 * d F))) 2 a.liftedMeasure) :=
  KPMeasurableLocalL2.Q (euclideanData a) (euclideanFullPiece a)

instance euclideanQInnerProductSpace : InnerProductSpace ℂ (EuclideanQ a) :=
  KPMeasurableLocalL2.Q_innerProductSpace (euclideanData a) (euclideanFullPiece a)

def reindexQ : Q a ≃ₗᵢ[ℂ] EuclideanQ a where
  toFun f := ⟨(coefficientReindex (F := F)).toContinuousLinearEquiv.toContinuousLinearMap.compLp
    (f : Lp (E F) 2 a.liftedMeasure), by
      let L := (coefficientReindex (F := F)).toContinuousLinearEquiv.toContinuousLinearMap
      have hf : KPMeasurableLocalL2.SupportedCovariant (localData a) (fullPiece a) f.val := f.property
      change KPMeasurableLocalL2.SupportedCovariant (euclideanData a) (euclideanFullPiece a) (L.compLp f.val)
      refine ⟨?_, ?_⟩
      · intro γ
        have heq := L.coeFn_compLp f.val
        have hact := (action_preserving a γ).quasiMeasurePreserving.ae heq
        filter_upwards [heq, hact, hf.1 γ] with y hy hyact hcov
        change L.compLp f.val (actualActionEquiv a γ y) =
          ((coefficientReindex (F := F)).symm.trans (actualTensor a γ y)).trans
            (coefficientReindex (F := F)) (L.compLp f.val y)
        rw [hyact, hy]
        change coefficientReindex (F := F) (f.val (actualActionEquiv a γ y)) = _
        change f.val (actualActionEquiv a γ y) = actualTensor a γ y (f.val y) at hcov
        rw [hcov]
        simp [L, LinearIsometryEquiv.trans_apply]
      · filter_upwards with y hy
        exact absurd (Set.mem_univ y) hy⟩
  invFun f := ⟨(coefficientReindex (F := F)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp
    (f : Lp (EuclideanSpace ℂ (Fin (3 * d F))) 2 a.liftedMeasure), by
      let L := (coefficientReindex (F := F)).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hf : KPMeasurableLocalL2.SupportedCovariant (euclideanData a) (euclideanFullPiece a) f.val := f.property
      change KPMeasurableLocalL2.SupportedCovariant (localData a) (fullPiece a) (L.compLp f.val)
      refine ⟨?_, ?_⟩
      · intro γ
        have heq := L.coeFn_compLp f.val
        have hact := (action_preserving a γ).quasiMeasurePreserving.ae heq
        filter_upwards [heq, hact, hf.1 γ] with y hy hyact hcov
        change L.compLp f.val (actualActionEquiv a γ y) = actualTensor a γ y (L.compLp f.val y)
        rw [hyact, hy]
        change (coefficientReindex (F := F)).symm (f.val (actualActionEquiv a γ y)) = _
        change f.val (actualActionEquiv a γ y) =
          ((coefficientReindex (F := F)).symm.trans (actualTensor a γ y)).trans
            (coefficientReindex (F := F)) (f.val y) at hcov
        rw [hcov]
        simp [L, LinearIsometryEquiv.trans_apply]
      · filter_upwards with y hy
        exact absurd (Set.mem_univ y) hy⟩
  left_inv := by
    intro f
    apply Subtype.ext
    apply Lp.ext
    let L := (coefficientReindex (F := F)).toContinuousLinearEquiv.toContinuousLinearMap
    let M := (coefficientReindex (F := F)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    filter_upwards [M.coeFn_compLp (L.compLp f.val), L.coeFn_compLp f.val] with y hy hz
    change M.compLp (L.compLp f.val) y = f.val y
    rw [hy, hz]
    exact (coefficientReindex (F := F)).symm_apply_apply _
  right_inv := by
    intro f
    apply Subtype.ext
    apply Lp.ext
    let L := (coefficientReindex (F := F)).toContinuousLinearEquiv.toContinuousLinearMap
    let M := (coefficientReindex (F := F)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    filter_upwards [L.coeFn_compLp (M.compLp f.val), M.coeFn_compLp f.val] with y hy hz
    change L.compLp (M.compLp f.val) y = f.val y
    rw [hy, hz]
    exact (coefficientReindex (F := F)).apply_symm_apply _
  map_add' := by
    intro f g
    apply Subtype.ext
    exact map_add ((coefficientReindex (F := F)).toContinuousLinearEquiv.toContinuousLinearMap.compLpₗ 2 a.liftedMeasure) f.val g.val
  map_smul' := by
    intro c f
    apply Subtype.ext
    exact map_smul ((coefficientReindex (F := F)).toContinuousLinearEquiv.toContinuousLinearMap.compLpₗ 2 a.liftedMeasure) c f.val
  norm_map' := by
    intro f
    let L := (coefficientReindex (F := F)).toContinuousLinearEquiv.toContinuousLinearMap
    change ‖L.compLp f.val‖ = ‖f.val‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [L.coeFn_compLp f.val] with y hy
    rw [hy]
    exact (coefficientReindex (F := F)).norm_map _

def resEuclidean : IntrinsicHilbert cover →L[ℂ] EuclideanQ a :=
  (reindexQ a).toContinuousLinearEquiv.toContinuousLinearMap.comp (res cover a)

theorem resEuclidean_represented (v : IntrinsicHilbert cover)
    (r : SquareFiniteFamily (U := U) (H := H))
    (hr : toAeQuotient r = intrinsicClass cover v) :
    (fun y => (resEuclidean cover a v :
      Lp (EuclideanSpace ℂ (Fin (3 * d F))) 2 a.liftedMeasure) y) =ᵐ[a.liftedMeasure]
      (fun y => coefficientReindex (F := F) (localCoefficient a r.val y)) := by
  let L := (coefficientReindex (F := F)).toContinuousLinearEquiv.toContinuousLinearMap
  have hres := res_represented cover a v r hr
  have heq := L.coeFn_compLp (res cover a v).val
  filter_upwards [heq, hres] with y hy hz
  change L.compLp (res cover a v).val y = _
  rw [hy, hz]
  rfl

theorem resEuclidean_norm (v : IntrinsicHilbert cover) :
    ‖resEuclidean cover a v‖ = ‖res cover a v‖ := by
  exact LinearIsometryEquiv.norm_map (reindexQ a) (res cover a v)

end DedekindZetaZeroFree.KPContActualCotangentChartRestriction

namespace DedekindZetaZeroFree

open KPContActualCotangentCountableShrinking KPContActualCotangentMeasurableFamilies
open KPContActualCotangentIntrinsicHilbertIntegral KPContActualCotangentChartRestriction
open KPContCotangentActualGenuineTwistIsotropy

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.ChartZeroExtension
section






noncomputable section
open scoped Classical NumberField ENNReal ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentChartZeroExtension

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualCotangentCountableShrinking
open KPContActualCotangentMeasurableFamilies
open KPContActualCotangentIntrinsicHilbertIntegral
open KPContActualCotangentPieceHilbertSum
open KPContActualCotangentChartRestriction
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentActualOverlap
open KPContCotangentOverlapRationalBranches

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (cover : CountableCover F ζ hζ U R P H)
variable (a : ShrunkChart F ζ hζ U R P H)

def PointwiseEquivariant (f : a.domain → E F) : Prop :=
  ∀ (γ : Gamma a) (y : a.domain),
    f (actualActionEquiv a γ y) = actualTensor a γ y (f y)

private theorem q_coordinates_ext (y : a.domain) :
    KPContCotangentOverlapRationalBranches.q a (coordinates a y).val = a.toBase y := by
  have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    intro z; funext k; simp [labeledA, labeledAInv]
  simp only [ShrunkChart.toBase, KPContCotangentOverlapRationalBranches.q,
    coordinates, Subtype.coe_mk]
  rw [hi]

 def directEnumeration (b a : ShrunkChart F ζ hζ U R P H) :
    KPContCotangentCorrectedNullEquivalence.NonsingularEnumeration2 b a :=
  KPContCotangentCorrectedNullEquivalence.withNonsingularity2
    (Classical.choice (enumeration_exists b a))

 theorem directDomainExists (b a : ShrunkChart F ζ hζ U R P H) (x : omega b)
    (h : q b x.val ∈ a.baseDomain) :
    ∃ k, x.val ∈ ((directEnumeration b a).branch k).domain := by
  have hm : x.val ∈ ⋃ k, ((directEnumeration b a).branch k).domain := by
    rw [(directEnumeration b a).covers]
    exact ⟨x.property, h⟩
  exact Set.mem_iUnion.mp hm

def extendedFields (f : a.domain → E F) : ChartFields F ζ hζ U R P H :=
  fun b x =>
    if h : q b x.val ∈ a.baseDomain then
      let k := Nat.find (directDomainExists b a x h)
      let e := (directEnumeration b a).branch k
      let he : x.val ∈ e.domain := Nat.find_spec (directDomainExists b a x h)
      let y : omega a := ⟨e.psi x.val,
        ((directEnumeration b a).properties k).target_subset ⟨x.val, he, rfl⟩⟩
      (e.transport x.val he).symm
        (f (KPContActualCotangentPieceReconstruction.originalPoint a y))
    else 0

private theorem originalPoint_coordinates_ext (y : a.domain) :
    KPContActualCotangentPieceReconstruction.originalPoint a (coordinates a y) = y := by
  apply Subtype.ext
  funext k
  simp [KPContActualCotangentPieceReconstruction.originalPoint, coordinates, labeledA, labeledAInv]

private theorem coordinates_originalPoint_ext (x : omega a) :
    coordinates a (KPContActualCotangentPieceReconstruction.originalPoint a x) = x := by
  apply Subtype.ext
  simp [KPContActualCotangentPieceReconstruction.originalPoint, coordinates, labeledA, labeledAInv]

 def localAmbient (f : a.domain → E F) (x : KPContCotangentActualOverlap.M F) : E F :=
  if hx : x ∈ omega a then
    f (KPContActualCotangentPieceReconstruction.originalPoint a ⟨x, hx⟩) else 0

private theorem localAmbient_covariant (f : a.domain → E F)
    (he : PointwiseEquivariant a f) (γ : Gamma a) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ omega a) :
    localAmbient a f ((isotropyArrow a γ).psi x) =
      T (isotropyArrow a γ) x
        (KPContActualCotangentMeasurableFamilies.omega_subset_larger a hx) (localAmbient a f x) := by
  let y := KPContActualCotangentPieceReconstruction.originalPoint a ⟨x, hx⟩
  have hxy : coordinates a y = ⟨x, hx⟩ := coordinates_originalPoint_ext a ⟨x, hx⟩
  have hact : KPContActualCotangentPieceReconstruction.originalPoint a
      ⟨(isotropyArrow a γ).psi x, isotropy_mem a γ x hx⟩ = actualActionEquiv a γ y := by
    apply_fun coordinates a
    · rw [coordinates_originalPoint_ext]
      apply Subtype.ext
      rw [coordinates_action, hxy]
    · intro u v huv
      simpa only [originalPoint_coordinates_ext] using
        congrArg (KPContActualCotangentPieceReconstruction.originalPoint a) huv
  simp only [localAmbient, dite_eq_left hx, dite_eq_left (isotropy_mem a γ x hx)]
  rw [hact, he γ y]
  simp only [actualTensor, hxy]
  rfl

 def sourceCover : CountableCover F ζ hζ U R P H :=
  let c := Classical.choice (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  { chart := fun n => match n with | 0 => a | k+1 => c.chart k
    properties := fun n => match n with
      | 0 => every_shrunkChart_properties F ζ hζ U R P H a
      | k+1 => c.properties k
    covers := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro z hz
      have hz' : z ∈ ⋃ n, (c.chart n).baseDomain := by rw [c.covers]; exact hz
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz'
      exact Set.mem_iUnion.mpr ⟨n+1, hn⟩ }

 def sourceSequence (f : a.domain → E F) : ℕ → KPContCotangentActualOverlap.M F → E F
  | 0 => localAmbient a f
  | _+1 => fun _ => 0

private theorem source_transport (f : a.domain → E F) (he : PointwiseEquivariant a f) :
    KPContActualCotangentTransportChoiceAlgebra.Properties (sourceCover a) (sourceSequence a f) := by
  apply kp_cont_actual_cotangent_transport_choice_algebra F ζ hζ
    R.adelicHaar R.adelic_isHaar U R rfl P H
  intro n γ x hx
  cases n with
  | zero => exact localAmbient_covariant a f he γ x hx
  | succ n => exact (map_zero _).symm

 lemma q_actualBranch {a b : ShrunkChart F ζ hζ U R P H}
    (e : ActualBranch a b) (x : KPContCotangentActualOverlap.M F) : q b (e.arrow.psi x) = q a x := by
  rcases a with ⟨i, ca, oa, da, dao, dac, das, dai⟩
  rcases b with ⟨j, cb, ob, db, dbo, dbc, dbs, dbi⟩
  rcases e with ⟨h, e, hs, ht, hl⟩
  dsimp at h
  subst j
  unfold KPContCotangentOverlapRationalBranches.q
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i))
  simp only [Arrow.psi, coordinateMap, targetChart, isotropyChart,
    ChartKind.representative, inv_one, one_mul, mul_one]
  have ha (v : KPCuspGenuineMonodromy.SymmetricSpace F) :
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) v) = v := by
    funext k
    simp [labeledA, labeledAInv]
  rw [ha]
  apply Quotient.sound
  exact ⟨e.gamma, rfl⟩

private theorem extendedFields_at_branch (f : a.domain → E F)
    (he : PointwiseEquivariant a f) (b : ShrunkChart F ζ hζ U R P H)
    (e : ActualBranch b a) (x : omega b) (hx : x.val ∈ e.arrow.domain) :
    extendedFields a f b x =
      KPContActualCotangentTransportChoiceAlgebra.inverseTransport (some e) (localAmbient a f) x.val hx := by
  have hbase : q b x.val ∈ a.baseDomain := by
    rw [← q_actualBranch e x.val]
    let y : omega a := ⟨e.arrow.psi x.val, e.target_shrinking hx⟩
    have hq := q_coordinates_ext a (KPContActualCotangentPieceReconstruction.originalPoint a y)
    rw [coordinates_originalPoint_ext] at hq
    rw [hq]
    exact Set.mem_range_self _
  simp only [extendedFields, dite_eq_left hbase]
  let k := Nat.find (directDomainExists b a x hbase)
  let d := (directEnumeration b a).branch k
  have hd : x.val ∈ d.domain := Nat.find_spec (directDomainExists b a x hbase)
  have ht : d.psi x.val ∈ omega a :=
    ((directEnumeration b a).properties k).target_subset ⟨x.val, hd, rfl⟩
  change (d.transport x.val hd).symm
    (f (KPContActualCotangentPieceReconstruction.originalPoint a ⟨d.psi x.val, ht⟩)) = _
  have hc := (source_transport a f he).choice_independent b 0 d (some e) x.val hd hx
  change (d.transport x.val hd).symm (localAmbient a f (d.psi x.val)) = _ at hc
  rw [localAmbient, dite_eq_left ht] at hc
  exact hc

 theorem continuous_labeledA_placeEquiv : Continuous (labeledA (placeEquiv F ζ hζ)) := by
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous

 def identityBranch (a : ShrunkChart F ζ hζ U R P H) : ActualBranch a a where
  component_eq := rfl
  arrow := { KPContCotangentActualOverlap.identity (isotropyChart a) with
    domain := omega a
    isOpen_domain := continuous_labeledA_placeEquiv.isOpen_preimage _ a.domain_open
    source := KPContActualCotangentMeasurableFamilies.omega_subset_larger a
    target := by
      intro x hx
      change (KPContCotangentActualOverlap.identity (isotropyChart a)).psi x ∈ (isotropyChart a).omega
      rw [KPContCotangentActualGroupoidIdentities.identity_psi]
      exact KPContActualCotangentMeasurableFamilies.omega_subset_larger a hx }
  source_shrinking := Set.Subset.refl _
  target_shrinking := by
    intro x hx
    change (KPContCotangentActualOverlap.identity (isotropyChart a)).psi x ∈ omega a
    rwa [KPContCotangentActualGroupoidIdentities.identity_psi]
  target_larger := by
    intro x hx
    change (KPContCotangentActualOverlap.identity (isotropyChart a)).psi x ∈ (isotropyChart a).omega
    rw [KPContCotangentActualGroupoidIdentities.identity_psi]
    exact KPContActualCotangentMeasurableFamilies.omega_subset_larger a hx

theorem extendedFields_source (f : a.domain → E F)
    (hf : Measurable f) (he : PointwiseEquivariant a f) (y : a.domain) :
    extendedFields a f a (coordinates a y) = f y := by
  rw [extendedFields_at_branch a f he a (identityBranch a) (coordinates a y)
    (coordinates a y).property]
  change (T (identityBranch a).arrow (coordinates a y).val (coordinates a y).property).symm
    (localAmbient a f ((identityBranch a).arrow.psi (coordinates a y).val)) = _
  have hpsi : (identityBranch a).arrow.psi = (identity (isotropyChart a)).psi := rfl
  rw [hpsi, KPContCotangentActualGroupoidIdentities.identity_psi]
  have hT : T (identityBranch a).arrow (coordinates a y).val (coordinates a y).property =
      T (identity (isotropyChart a)) (coordinates a y).val
        (KPContActualCotangentMeasurableFamilies.omega_subset_larger a (coordinates a y).property) := by
    apply LinearIsometryEquiv.ext
    intro v
    rfl
  rw [hT, T_identity]
  change localAmbient a f (coordinates a y).val = f y
  rw [localAmbient, dite_eq_left (coordinates a y).property, originalPoint_coordinates_ext]

theorem extendedFields_overlap (f : a.domain → E F)
    (hf : Measurable f) (he : PointwiseEquivariant a f)
    (b : ShrunkChart F ζ hζ U R P H) (e : ActualBranch b a)
    (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.arrow.domain) :
    extendedFields a f b ⟨x, e.source_shrinking hx⟩ =
      (T e.arrow x hx).symm
        (f (KPContActualCotangentPieceReconstruction.originalPoint a
          ⟨e.arrow.psi x, e.target_shrinking hx⟩)) := by
  rw [extendedFields_at_branch a f he b e ⟨x, e.source_shrinking hx⟩ hx]
  dsimp only [KPContActualCotangentTransportChoiceAlgebra.inverseTransport,
    Branch.transport, Branch.psi]
  rw [localAmbient, dite_eq_left (e.target_shrinking hx)]

theorem extendedFields_zero_off (f : a.domain → E F)
    (b : ShrunkChart F ζ hζ U R P H) (x : omega b)
    (hx : KPContCotangentOverlapRationalBranches.q b x.val ∉ a.baseDomain) :
    extendedFields a f b x = 0 := by
  simp only [extendedFields]
  exact dite_eq_right hx

 lemma measurable_q (a : ShrunkChart F ζ hζ U R P H) : Measurable (q a) := by
  have hcm : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative a.component)) := by
    have he : KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component) =
        (H.atlas U).components ∘ Sigma.mk a.component := by
      funext x; exact ((H.atlas U).components_formula a.component x).symm
    rw [he]
    exact ((H.atlas U).components.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk).continuous
  have hproj : Measurable (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)) :=
    measurable_quotient_mk''
  have hcomp : q a = KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
      ∘ KPCuspSiegel.projection F (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
      ∘ labeledA (placeEquiv F ζ hζ) := rfl
  rw [hcomp]
  exact hcm.measurable.comp (hproj.comp continuous_labeledA_placeEquiv.measurable)

private lemma T_apply_twisted {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) i}
    (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) (v : E F) :
    T ψ x hx v = twistedOperator ψ x v :=
  congrArg (fun (f : E F →L[ℂ] E F) => f v) (T_toContinuousLinearMap ψ x hx)

private lemma T_symm_coord {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) i}
    (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) (w : E F)
    (k : Fin (d F) × Fin 3) :
    (T ψ x hx).symm w k =
      inner ℂ (twistedOperator ψ x (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k)) w := by
  have hb : T ψ x hx (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k)
      = twistedOperator ψ x (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k) :=
    T_apply_twisted ψ x hx _
  have h1 : (T ψ x hx).symm w k
      = inner ℂ ((EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k)) ((T ψ x hx).symm w) := by
    simpa using (EuclideanSpace.basisFun_inner (ι := Fin (d F) × Fin 3) (𝕜 := ℂ)
      ((T ψ x hx).symm w) k).symm
  rw [h1, ← inner_conj_symm]
  conv_lhs =>
    rw [← (T ψ x hx).symm_apply_apply (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k),
      LinearIsometryEquiv.inner_map_map (T ψ x hx).symm w
        (T ψ x hx (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k))]
  rw [inner_conj_symm, hb]

private theorem continuous_originalPoint_ext :
    Continuous (KPContActualCotangentPieceReconstruction.originalPoint a) := by
  exact continuous_labeledA_placeEquiv.comp continuous_subtype_val |>.subtype_mk _

private theorem measurable_localAmbient (f : a.domain → E F) (hf : Measurable f) :
    Measurable (localAmbient a f) := by
  exact Measurable.dite (hf.comp (continuous_originalPoint_ext a).measurable) measurable_const
    (continuous_labeledA_placeEquiv.isOpen_preimage _ a.domain_open).measurableSet

private theorem measurable_branch_inverse (f : a.domain → E F) (hf : Measurable f)
    (b : ShrunkChart F ζ hζ U R P H) (k : ℕ) :
    Measurable (fun x : ((directEnumeration b a).branch k).domain =>
      KPContActualCotangentTransportChoiceAlgebra.inverseTransport
        ((directEnumeration b a).branch k) (localAmbient a f) x.val x.property) := by
  let e := (directEnumeration b a).branch k
  have hp := (directEnumeration b a).properties k
  change Measurable (fun x : e.domain =>
    KPContActualCotangentTransportChoiceAlgebra.inverseTransport e (localAmbient a f) x.val x.property)
  cases he : e with
  | none =>
    change Measurable (fun x : (∅ : Set (KPContCotangentActualOverlap.M F)) => _)
    exact Subsingleton.measurable
  | some e' =>
    change Measurable (fun x : e'.arrow.domain =>
      (T e'.arrow x.val x.property).symm (localAmbient a f (e'.arrow.psi x.val)))
    have hψ : Continuous (fun x : e'.arrow.domain => e'.arrow.psi x.val) := by
      have hs : ContinuousOn e.psi e.domain := hp.smooth.continuousOn
      rw [he] at hs
      exact continuousOn_iff_continuous_restrict.mp hs
    have ht : Continuous (fun x : e'.arrow.domain => twistedOperator e'.arrow x.val) :=
      continuousOn_iff_continuous_restrict.mp (smooth_operators e'.arrow).2.continuousOn
    suffices hm : Measurable (fun x : e'.arrow.domain =>
        WithLp.ofLp ((T e'.arrow x.val x.property).symm (localAmbient a f (e'.arrow.psi x.val)))) from
      (WithLp.measurable_toLp 2 _).comp hm
    apply measurable_pi_iff.mpr
    intro j
    have hcoord : (fun x : e'.arrow.domain =>
        (T e'.arrow x.val x.property).symm (localAmbient a f (e'.arrow.psi x.val)) j) =
        (fun x : e'.arrow.domain => inner ℂ
          (twistedOperator e'.arrow x.val (EuclideanSpace.basisFun _ ℂ j))
          (localAmbient a f (e'.arrow.psi x.val))) := by
      funext x
      exact T_symm_coord e'.arrow x.val x.property _ j
    rw [hcoord]
    exact (ht.clm_apply continuous_const).measurable.inner
      ((measurable_localAmbient a f hf).comp hψ.measurable)

set_option maxHeartbeats 800000 in
private theorem measurable_extendedFields (f : a.domain → E F) (hf : Measurable f)
    (b : ShrunkChart F ζ hζ U R P H) : Measurable (extendedFields a f b) := by
  let S : Set (omega b) := {x | q b x.val ∈ a.baseDomain}
  have hS : MeasurableSet S := ((measurable_q b).comp measurable_subtype_coe)
    (every_shrunkChart_properties F ζ hζ U R P H a).base_measurable
  let branchValue (k : ℕ) (x : S) : E F :=
    if hx : x.val.val ∈ ((directEnumeration b a).branch k).domain then
      KPContActualCotangentTransportChoiceAlgebra.inverseTransport
        ((directEnumeration b a).branch k) (localAmbient a f) x.val.val hx else 0
  have hm : ∀ k, Measurable (branchValue k) := by
    intro k
    let D : Set S := {x | x.val.val ∈ ((directEnumeration b a).branch k).domain}
    have hD : MeasurableSet D := (measurable_subtype_coe.comp measurable_subtype_coe)
      ((directEnumeration b a).properties k).source_open.measurableSet
    have hinc : Measurable (fun x : D =>
        (⟨x.val.val.val, x.property⟩ : ((directEnumeration b a).branch k).domain)) :=
      (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_subtype_coe)).subtype_mk
    have hpos : Measurable (fun x : D =>
        KPContActualCotangentTransportChoiceAlgebra.inverseTransport
          ((directEnumeration b a).branch k) (localAmbient a f) x.val.val.val x.property) :=
      (measurable_branch_inverse a f hf b k).comp hinc
    exact Measurable.dite hpos (measurable_const (a := (0 : E F))) hD
  have hfind : Measurable (fun x : S =>
      branchValue (Nat.find (directDomainExists b a x.val x.property)) x) :=
    Measurable.find hm (fun k => (measurable_subtype_coe.comp measurable_subtype_coe)
      ((directEnumeration b a).properties k).source_open.measurableSet)
      (fun x => directDomainExists b a x.val x.property)
  have hchosen : Measurable (fun x : S => extendedFields a f b x.val) := by
    convert hfind using 1
    funext x
    symm
    dsimp only [branchValue]
    rw [dite_eq_left (Nat.find_spec (directDomainExists b a x.val x.property))]
    dsimp only [extendedFields]
    rw [dite_eq_left (show q b x.val.val ∈ a.baseDomain from x.property)]
    dsimp only [KPContActualCotangentTransportChoiceAlgebra.inverseTransport]
    rw [localAmbient, dite_eq_left
      (((directEnumeration b a).properties _).target_subset
        ⟨x.val.val, Nat.find_spec (directDomainExists b a x.val x.property), rfl⟩)]
  convert (Measurable.dite hchosen (measurable_const (a := (0 : E F))) hS) using 1
  funext x
  by_cases hx : x ∈ S
  · rw [dite_eq_left hx]
  · rw [dite_eq_right hx]
    exact extendedFields_zero_off a f b x hx

private theorem extendedFields_selected (f : a.domain → E F)
    (b : ShrunkChart F ζ hζ U R P H) (x : omega b)
    (hb : q b x.val ∈ a.baseDomain) :
    extendedFields a f b x =
      KPContActualCotangentTransportChoiceAlgebra.inverseTransport
        ((directEnumeration b a).branch (Nat.find (directDomainExists b a x hb)))
        (localAmbient a f) x.val (Nat.find_spec (directDomainExists b a x hb)) := by
  dsimp only [extendedFields]
  rw [dite_eq_left hb]
  dsimp only [KPContActualCotangentTransportChoiceAlgebra.inverseTransport]
  rw [localAmbient, dite_eq_left (((directEnumeration b a).properties _).target_subset
    ⟨x.val, Nat.find_spec (directDomainExists b a x hb), rfl⟩)]

private theorem extendedFields_covariant (f : a.domain → E F)
    (he : PointwiseEquivariant a f) (b c : ShrunkChart F ζ hζ U R P H)
    (e : ActualBranch b c) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.arrow.domain) :
    extendedFields a f c ⟨e.arrow.psi x, e.target_shrinking hx⟩ =
      T e.arrow x hx (extendedFields a f b ⟨x, e.source_shrinking hx⟩) := by
  let y : omega c := ⟨e.arrow.psi x, e.target_shrinking hx⟩
  let z : omega b := ⟨x, e.source_shrinking hx⟩
  by_cases hb : q b x ∈ a.baseDomain
  · have hc : q c y.val ∈ a.baseDomain := by rwa [q_actualBranch e x]
    let j := Nat.find (directDomainExists c a y hc)
    let k := Nat.find (directDomainExists b a z hb)
    have hj : y.val ∈ ((directEnumeration c a).branch j).domain :=
      Nat.find_spec (directDomainExists c a y hc)
    have hk : z.val ∈ ((directEnumeration b a).branch k).domain :=
      Nat.find_spec (directDomainExists b a z hb)
    have hmix := (source_transport a f he).mixed_charts b c 0 (some e)
      ((directEnumeration b a).branch k) ((directEnumeration c a).branch j) x hx hk hj
    have hleft := extendedFields_selected a f c y hc
    have hright := extendedFields_selected a f b z hb
    rw [hleft, hright]
    exact hmix
  · have hc : q c y.val ∉ a.baseDomain := by rwa [q_actualBranch e x]
    rw [extendedFields_zero_off a f c y hc, extendedFields_zero_off a f b z hb, map_zero]

 def isotropyBranch (a : ShrunkChart F ζ hζ U R P H) (γ : Gamma a) :
    ActualBranch a a where
  component_eq := rfl
  arrow := { isotropyArrow a γ with
    domain := omega a
    isOpen_domain := by
      exact (continuous_labeledA_placeEquiv.isOpen_preimage _ a.domain_open)
    source := KPContActualCotangentMeasurableFamilies.omega_subset_larger a
    target := fun x hx => (isotropyArrow a γ).target
      (KPContActualCotangentMeasurableFamilies.omega_subset_larger a hx) }
  source_shrinking := Set.Subset.refl _
  target_shrinking := fun x hx => isotropy_mem a γ x hx
  target_larger := fun x hx => (isotropyArrow a γ).target
    (KPContActualCotangentMeasurableFamilies.omega_subset_larger a hx)

theorem extendedFields_isFamily (f : a.domain → E F)
    (hf : Measurable f) (he : PointwiseEquivariant a f) :
    IsMeasurableCotangentFamily (extendedFields a f) := by
  refine ⟨measurable_extendedFields a f hf, ?_, extendedFields_covariant a f he⟩
  intro b γ x hx
  have h := extendedFields_covariant a f he b b (isotropyBranch b γ) x hx
  convert h using 1
  · rfl
  · apply congrArg (fun t : E F ≃ₗᵢ[ℂ] E F => t (extendedFields a f b ⟨x, hx⟩))
    apply LinearIsometryEquiv.ext
    intro v
    rfl

def extendedFamily (f : a.domain → E F)
    (hf : Measurable f) (he : PointwiseEquivariant a f) : Family (U := U) (H := H) :=
  ⟨extendedFields a f, extendedFields_isFamily a f hf he⟩

private theorem base_lift_exists (z : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (b : ShrunkChart F ζ hζ U R P H) (x : omega b), q b x.val = z := by
  let c := Classical.choice
    (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hz : z ∈ ⋃ n, (c.chart n).baseDomain := by rw [c.covers]; trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
  obtain ⟨y, hy⟩ := Set.mem_range.mp hn
  exact ⟨c.chart n, coordinates (c.chart n) y, (q_coordinates_ext (c.chart n) y).trans hy⟩

private theorem extended_normSquare_off (f : a.domain → E F)
    (hf : Measurable f) (he : PointwiseEquivariant a f)
    (z : KPFiniteCuspAtlas.rawXU F ζ hζ U) (hz : z ∉ a.baseDomain) :
    normSquare (extendedFamily a f hf he) z = 0 := by
  obtain ⟨b, x, hx⟩ := base_lift_exists z
  rw [← hx, normSquare_chart]
  change ‖extendedFields a f b x‖₊ ^ 2 = 0
  rw [extendedFields_zero_off a f b x (by rwa [hx])]
  simp

theorem extendedFamily_square_integral (f : a.domain → E F)
    (hf : Measurable f) (he : PointwiseEquivariant a f) :
    (∫⁻ x, ENNReal.ofReal ((normSquare (extendedFamily a f hf he) x : ℝ))
      ∂(KPContActualCotangentMeasurableFamilies.baseMeasure (R := R) (P := P) (U := U))) =
    ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂a.liftedMeasure := by
  let r := extendedFamily a f hf he
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  have hpull : ∀ y : a.domain,
      ENNReal.ofReal (normSquare r (a.toBase y) : ℝ) = ENNReal.ofReal (‖f y‖ ^ 2) := by
    intro y
    rw [← q_coordinates_ext a y, normSquare_chart]
    change ENNReal.ofReal (↑(‖extendedFields a f a (coordinates a y)‖₊ ^ 2) : ℝ) = _
    rw [extendedFields_source a f hf he y]
    rfl
  calc
    _ = ∫⁻ z in a.baseDomain, ENNReal.ofReal (normSquare r z : ℝ) ∂baseMeasure := by
      symm
      apply setLIntegral_eq_of_support_subset
      intro z hz
      by_contra hnot
      exact hz (by simp [r, extended_normSquare_off a f hf he z hnot])
    _ = ∫⁻ z, ENNReal.ofReal (normSquare r z : ℝ) ∂Measure.map a.toBase a.liftedMeasure := by
      rw [hP.exact_pushforward]
    _ = ∫⁻ y, ENNReal.ofReal (normSquare r (a.toBase y) : ℝ) ∂a.liftedMeasure :=
      lintegral_map' ((measurable_normSquare r).coe_nnreal_real.ennreal_ofReal.aemeasurable)
        hP.measurable.aemeasurable
    _ = _ := lintegral_congr (hpull)

theorem extendedFamily_squareFinite (f : a.domain → E F)
    (hf : Measurable f) (he : PointwiseEquivariant a f)
    (hLp : MemLp f 2 a.liftedMeasure) : squareFinite (extendedFamily a f hf he) := by
  unfold squareFinite
  rw [extendedFamily_square_integral]
  have hint := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hLp
  have hfin := hasFiniteIntegral_iff_enorm.mp hint.2
  simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hfin

def extendedSquareFamily (f : a.domain → E F)
    (hf : Measurable f) (he : PointwiseEquivariant a f)
    (hLp : MemLp f 2 a.liftedMeasure) : SquareFiniteFamily (U := U) (H := H) :=
  ⟨extendedFamily a f hf he, extendedFamily_squareFinite a f hf he hLp⟩

def localRepresentative (f : Q a) : a.domain → E F :=
  KPMeasurableLocalL2.representative (localData a) (fullPiece a) f

theorem localRepresentative_measurable (f : Q a) : Measurable (localRepresentative a f) :=
  (KPMeasurableLocalL2.representative_spec (localData a) (fullPiece a) f).1

theorem localRepresentative_equivariant (f : Q a) :
    PointwiseEquivariant a (localRepresentative a f) :=
  (KPMeasurableLocalL2.representative_spec (localData a) (fullPiece a) f).2.2.2

theorem localRepresentative_memLp (f : Q a) :
    MemLp (localRepresentative a f) 2 a.liftedMeasure :=
  KPMeasurableLocalL2.representative_memLp (localData a) (fullPiece a) f

def extensionRepresentative (f : Q a) : SquareFiniteFamily (U := U) (H := H) :=
  extendedSquareFamily a (localRepresentative a f)
    (localRepresentative_measurable a f) (localRepresentative_equivariant a f)
    (localRepresentative_memLp a f)

private theorem extendedFamily_sub (f g : a.domain → E F)
    (hf : Measurable f) (hg : Measurable g)
    (he : PointwiseEquivariant a f) (hge : PointwiseEquivariant a g) :
    extendedFamily a f hf he - extendedFamily a g hg hge =
      extendedFamily a (f - g) (hf.sub hg) (by
        intro γ y
        change f _ - g _ = actualTensor a γ y (f y - g y)
        rw [he, hge, map_sub]) := by
  apply Subtype.ext
  funext b x
  change extendedFields a f b x - extendedFields a g b x = extendedFields a (f - g) b x
  unfold extendedFields
  by_cases hx : q b x.val ∈ a.baseDomain
  · simp only [dite_eq_left hx, Pi.sub_apply, map_sub]
  · simp only [dite_eq_right hx, sub_zero]

 theorem extendedFamily_ae (f g : a.domain → E F)
    (hf : Measurable f) (hg : Measurable g)
    (he : PointwiseEquivariant a f) (hge : PointwiseEquivariant a g)
    (hfg : f =ᵐ[a.liftedMeasure] g) :
    AeEquivalent (extendedFamily a f hf he) (extendedFamily a g hg hge) := by
  have hsub : PointwiseEquivariant a (f-g) := by
    intro γ y
    change f _ - g _ = actualTensor a γ y (f y - g y)
    rw [he γ y, hge γ y, map_sub]
  have hint : (∫⁻ z, ENNReal.ofReal (normSquare
      (extendedFamily a (f-g) (hf.sub hg) hsub) z : ℝ)
        ∂(baseMeasure (R := R) (P := P) (U := U))) = 0 := by
    rw [extendedFamily_square_integral a (f-g) (hf.sub hg) hsub]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hfg] with y hy
    simp [hy]
  have hz := (lintegral_eq_zero_iff
    (measurable_normSquare _).coe_nnreal_real.ennreal_ofReal).mp hint
  unfold AeEquivalent
  rw [extendedFamily_sub]
  filter_upwards [hz] with z hz
  change ENNReal.ofReal (normSquare (extendedFamily a (f-g) (hf.sub hg) hsub) z : ℝ) = 0 at hz
  simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.coe_eq_zero] using hz

 theorem extendedFamily_add (f g : a.domain → E F)
    (hf : Measurable f) (hg : Measurable g)
    (he : PointwiseEquivariant a f) (hge : PointwiseEquivariant a g) :
    extendedFamily a (f+g) (hf.add hg) (by
      intro γ y
      change f _ + g _ = actualTensor a γ y (f y + g y)
      rw [he, hge, map_add]) = extendedFamily a f hf he + extendedFamily a g hg hge := by
  apply Subtype.ext
  funext b x
  change extendedFields a (f+g) b x = extendedFields a f b x + extendedFields a g b x
  unfold extendedFields
  by_cases hx : q b x.val ∈ a.baseDomain
  · simp only [dite_eq_left hx, Pi.add_apply, map_add]
  · simp only [dite_eq_right hx, add_zero]

 theorem extendedFamily_smul (c : ℂ) (f : a.domain → E F)
    (hf : Measurable f) (he : PointwiseEquivariant a f) :
    extendedFamily a (c • f) (hf.const_smul c) (by
      intro γ y
      change c • f _ = actualTensor a γ y (c • f y)
      rw [he, map_smul]) = c • extendedFamily a f hf he := by
  apply Subtype.ext
  funext b x
  change extendedFields a (c • f) b x = c • extendedFields a f b x
  unfold extendedFields
  by_cases hx : q b x.val ∈ a.baseDomain
  · simp only [dite_eq_left hx, Pi.smul_apply, map_smul]
  · simp only [dite_eq_right hx, smul_zero]

def extensionLinear : Q a →ₗ[ℂ] IntrinsicHilbert cover where
  toFun f := (intrinsicClass cover).symm (toAeQuotient (extensionRepresentative a f))
  map_add' := by
    intro f g
    apply (intrinsicClass cover).injective
    change toAeQuotient (extensionRepresentative a (f+g)) =
      toAeQuotient (extensionRepresentative a f) + toAeQuotient (extensionRepresentative a g)
    rw [← toAeQuotient_add, toAeQuotient_eq_iff]
    let rf := localRepresentative a f
    let rg := localRepresentative a g
    have hae : localRepresentative a (f+g) =ᵐ[a.liftedMeasure] rf + rg := by
      filter_upwards [(KPMeasurableLocalL2.representative_spec (localData a) (fullPiece a) (f+g)).2.1,
        (KPMeasurableLocalL2.representative_spec (localData a) (fullPiece a) f).2.1,
        (KPMeasurableLocalL2.representative_spec (localData a) (fullPiece a) g).2.1,
        Lp.coeFn_add (f : Lp (E F) 2 a.liftedMeasure) (g : Lp (E F) 2 a.liftedMeasure)] with y h1 h2 h3 h4
      exact h1.trans (h4.trans (congrArg₂ (·+·) h2.symm h3.symm))
    have h := extendedFamily_ae a _ _ (localRepresentative_measurable a (f+g))
      ((localRepresentative_measurable a f).add (localRepresentative_measurable a g))
      (localRepresentative_equivariant a (f+g)) (by
        intro γ y
        change localRepresentative a f _ + localRepresentative a g _ =
          actualTensor a γ y (localRepresentative a f y + localRepresentative a g y)
        rw [localRepresentative_equivariant a f, localRepresentative_equivariant a g, map_add]) hae
    rw [extendedFamily_add a _ _ (localRepresentative_measurable a f)
      (localRepresentative_measurable a g) (localRepresentative_equivariant a f)
      (localRepresentative_equivariant a g)] at h
    exact h
  map_smul' := by
    intro c f
    apply (intrinsicClass cover).injective
    change toAeQuotient (extensionRepresentative a (c • f)) = c • toAeQuotient (extensionRepresentative a f)
    rw [← toAeQuotient_smul, toAeQuotient_eq_iff]
    have hae : localRepresentative a (c • f) =ᵐ[a.liftedMeasure] c • localRepresentative a f := by
      filter_upwards [(KPMeasurableLocalL2.representative_spec (localData a) (fullPiece a) (c • f)).2.1,
        (KPMeasurableLocalL2.representative_spec (localData a) (fullPiece a) f).2.1,
        Lp.coeFn_smul c (f : Lp (E F) 2 a.liftedMeasure)] with y h1 h2 h3
      exact h1.trans (h3.trans (congrArg (c • ·) h2.symm))
    have h := extendedFamily_ae a _ _ (localRepresentative_measurable a (c • f))
      ((localRepresentative_measurable a f).const_smul c)
      (localRepresentative_equivariant a (c • f)) (by
        intro γ y
        change c • localRepresentative a f _ = actualTensor a γ y (c • localRepresentative a f y)
        rw [localRepresentative_equivariant a f, map_smul]) hae
    rw [extendedFamily_smul a c _ (localRepresentative_measurable a f)
      (localRepresentative_equivariant a f)] at h
    exact h

theorem extensionLinear_norm (f : Q a) : ‖extensionLinear cover a f‖ = ‖f‖ := by
  let r := extensionRepresentative a f
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  have hnorm : ‖extensionLinear cover a f‖ ^ 2 =
      ∫ y, ‖localRepresentative a f y‖ ^ 2 ∂a.liftedMeasure := by
    rw [norm_sq_eq_integral cover (extensionLinear cover a f) r rfl]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := a.baseDomain)
      (fun z hz => by simp [r, extensionRepresentative, extendedSquareFamily,
        extended_normSquare_off a _ _ _ z hz])]
    rw [← hP.exact_pushforward]
    rw [integral_map hP.measurable.aemeasurable
      (measurable_normSquare r.val).coe_nnreal_real.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with y
    rw [← q_coordinates_ext a y, normSquare_chart]
    change (↑(‖extendedFields a (localRepresentative a f) a (coordinates a y)‖₊ ^ 2) : ℝ) = _
    rw [extendedFields_source a _ (localRepresentative_measurable a f)
      (localRepresentative_equivariant a f) y]
    rfl
  have hlocal : ‖f‖ ^ 2 = ∫ y, ‖localRepresentative a f y‖ ^ 2 ∂a.liftedMeasure := by
    have hi := KPMeasurableLocalL2.Q_integrable_inner (localData a) (fullPiece a) f f
    change Integrable (fun y => inner ℂ ((f : Lp (E F) 2 a.liftedMeasure) y)
      ((f : Lp (E F) 2 a.liftedMeasure) y)) a.liftedMeasure at hi
    calc
      ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) :=
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f
      _ = RCLike.re (∫ y, inner ℂ ((f : Lp (E F) 2 a.liftedMeasure) y)
          ((f : Lp (E F) 2 a.liftedMeasure) y) ∂a.liftedMeasure) :=
        congrArg RCLike.re (KPMeasurableLocalL2.Q_inner_eq_integral (localData a) (fullPiece a) f f)
      _ = _ := by
        rw [← integral_re hi]
        apply integral_congr_ae
        filter_upwards [(KPMeasurableLocalL2.representative_spec (localData a) (fullPiece a) f).2.1]
          with y hy
        change localRepresentative a f y = (f : Lp (E F) 2 a.liftedMeasure) y at hy
        rw [← hy]
        exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  nlinarith [norm_nonneg (extensionLinear cover a f), norm_nonneg f]

def ext : Q a →ₗᵢ[ℂ] IntrinsicHilbert cover where
  __ := extensionLinear cover a
  norm_map' := extensionLinear_norm cover a

theorem ext_represented (f : Q a) :
    intrinsicClass cover (ext cover a f) = toAeQuotient (extensionRepresentative a f) :=
  rfl

theorem res_ext (f : Q a) : res cover a (ext cover a f) = f := by
  rw [res_eq_familyQ cover a (ext cover a f) (extensionRepresentative a f)
    (ext_represented cover a f).symm]
  apply Subtype.ext
  apply Lp.ext
  have hsrc : localCoefficient a (extensionRepresentative a f).val =
      localRepresentative a f := by
    funext y
    exact extendedFields_source a (localRepresentative a f)
      (localRepresentative_measurable a f) (localRepresentative_equivariant a f) y
  filter_upwards [MemLp.coeFn_toLp (localCoefficient_memLp a (extensionRepresentative a f)),
    (KPMeasurableLocalL2.representative_spec (localData a) (fullPiece a) f).2.1,
    Filter.Eventually.of_forall (fun y => congrFun hsrc y)] with y h1 h2 h3
  change (familyLp a (extensionRepresentative a f)) y =
    (f : Lp (E F) 2 a.liftedMeasure) y
  simp only [familyLp]
  rw [h1, h3]
  exact h2

theorem ext_inner_eq_integral (f : Q a) (v : IntrinsicHilbert cover)
    (r s : SquareFiniteFamily (U := U) (H := H))
    (hr : toAeQuotient r = intrinsicClass cover (ext cover a f))
    (hs : toAeQuotient s = intrinsicClass cover v) :
    inner ℂ (ext cover a f) v = ∫ x in a.baseDomain, pair r.val s.val x
      ∂(KPContActualCotangentMeasurableFamilies.baseMeasure (R := R) (P := P) (U := U)) := by
  rw [inner_eq_integral cover (ext cover a f) v r s hr hs]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  have hae : AeEquivalent r.val (extensionRepresentative a f).val :=
    (toAeQuotient_eq_iff r (extensionRepresentative a f)).mp
      (hr.trans (ext_represented cover a f))
  filter_upwards [hae] with z hz hnot
  obtain ⟨b, x, hx⟩ := base_lift_exists z
  have hn : ‖coefficient r.val b x -
      coefficient (extensionRepresentative a f).val b x‖₊ ^ 2 = 0 := by
    rw [← hx, normSquare_chart] at hz
    exact hz
  have hcoef : coefficient r.val b x = coefficient (extensionRepresentative a f).val b x := by
    have hnorm : ‖coefficient r.val b x - coefficient (extensionRepresentative a f).val b x‖₊ = 0 :=
      (sq_eq_zero_iff).mp hn
    exact sub_eq_zero.mp (nnnorm_eq_zero.mp hnorm)
  rw [← hx, pair_chart, hcoef]
  change inner ℂ (extendedFields a (localRepresentative a f) b x) (coefficient s.val b x) = 0
  rw [extendedFields_zero_off a _ b x (by rwa [hx]), inner_zero_left]

theorem ext_inner (f : Q a) (v : IntrinsicHilbert cover) :
    inner ℂ (ext cover a f) v = inner ℂ f (res cover a v) := by
  obtain ⟨s, hs⟩ := toAeQuotient_surjective (U := U) (H := H) v
  have hr : toAeQuotient (extensionRepresentative a f) =
      intrinsicClass cover (ext cover a f) := (ext_represented cover a f).symm
  rw [ext_inner_eq_integral cover a f v (extensionRepresentative a f) s hr hs]
  rw [← res_inner_eq_integral cover a (ext cover a f) v (extensionRepresentative a f) s hr hs,
    res_ext]

def indicatorFamily (r : Family (U := U) (H := H)) : Family (U := U) (H := H) :=
  ⟨fun b x => if KPContCotangentOverlapRationalBranches.q b x.val ∈ a.baseDomain
    then coefficient r b x else 0, by
    refine ⟨?_, ?_, ?_⟩
    · intro b
      exact Measurable.ite (((measurable_q b).comp measurable_subtype_coe)
        (every_shrunkChart_properties F ζ hζ U R P H a).base_measurable)
        (r.property.1 b) measurable_const
    · intro b γ x hx
      have hq : KPContCotangentOverlapRationalBranches.q b
          ((isotropyArrow b γ).psi x) = KPContCotangentOverlapRationalBranches.q b x :=
        q_actualBranch (isotropyBranch b γ) x
      have hcoe := r.property.2.1 b γ x hx
      change (if KPContCotangentOverlapRationalBranches.q b ((isotropyArrow b γ).psi x)
          ∈ a.baseDomain then
            coefficient r b ⟨(isotropyArrow b γ).psi x, isotropy_mem b γ x hx⟩ else 0) =
        T (isotropyArrow b γ) x
          (KPContActualCotangentMeasurableFamilies.omega_subset_larger b hx)
          (if KPContCotangentOverlapRationalBranches.q b x ∈ a.baseDomain
            then coefficient r b ⟨x, hx⟩ else 0)
      rw [hq]
      by_cases h : KPContCotangentOverlapRationalBranches.q b x ∈ a.baseDomain
      · rw [if_pos h, if_pos h]
        exact hcoe
      · rw [if_neg h, if_neg h, map_zero]
    · intro b c e x hx
      have hq : KPContCotangentOverlapRationalBranches.q c (e.arrow.psi x)
          = KPContCotangentOverlapRationalBranches.q b x := q_actualBranch e x
      have hcoe := r.property.2.2 b c e x hx
      change (if KPContCotangentOverlapRationalBranches.q c (e.arrow.psi x)
          ∈ a.baseDomain then
            coefficient r c ⟨e.arrow.psi x, e.target_shrinking hx⟩ else 0) =
        T e.arrow x hx
          (if KPContCotangentOverlapRationalBranches.q b x ∈ a.baseDomain
            then coefficient r b ⟨x, e.source_shrinking hx⟩ else 0)
      rw [hq]
      by_cases h : KPContCotangentOverlapRationalBranches.q b x ∈ a.baseDomain
      · rw [if_pos h, if_pos h]
        exact hcoe
      · rw [if_neg h, if_neg h, map_zero]⟩

 theorem coefficient_indicatorFamily (r : Family (U := U) (H := H))
    (b : ShrunkChart F ζ hζ U R P H) (x : omega b) :
    coefficient (indicatorFamily a r) b x =
      if KPContCotangentOverlapRationalBranches.q b x.val ∈ a.baseDomain
        then coefficient r b x else 0 := rfl

theorem indicatorFamily_squareFinite (r : SquareFiniteFamily (U := U) (H := H)) :
    squareFinite (indicatorFamily a r.val) := by
  have hle : ∀ z, normSquare (indicatorFamily a r.val) z ≤ normSquare r.val z := by
    intro z
    obtain ⟨b, x, hx⟩ := base_lift_exists z
    rw [← hx, normSquare_chart (indicatorFamily a r.val) b x, normSquare_chart r.val b x]
    by_cases h : KPContCotangentOverlapRationalBranches.q b x.val ∈ a.baseDomain
    · rw [show coefficient (indicatorFamily a r.val) b x = coefficient r.val b x from by
        simp only [coefficient, indicatorFamily]
        exact ite_eq_left h]
    · rw [show coefficient (indicatorFamily a r.val) b x = 0 from by
        simp only [coefficient, indicatorFamily]
        exact ite_eq_right h]
      simp
  unfold squareFinite
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) r.property
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  exact ENNReal.coe_le_coe.mpr (hle z)

def indicatorSquareFamily (r : SquareFiniteFamily (U := U) (H := H)) :
    SquareFiniteFamily (U := U) (H := H) :=
  ⟨indicatorFamily a r.val, indicatorFamily_squareFinite a r⟩

 theorem indicatorFamily_add (r s : Family (U := U) (H := H)) :
    indicatorFamily a (r + s) = indicatorFamily a r + indicatorFamily a s := by
  apply Subtype.ext
  funext b x
  show (if KPContCotangentOverlapRationalBranches.q b x.val ∈ a.baseDomain
      then coefficient (r + s) b x else 0) =
    (if KPContCotangentOverlapRationalBranches.q b x.val ∈ a.baseDomain
      then coefficient r b x else 0) +
    (if KPContCotangentOverlapRationalBranches.q b x.val ∈ a.baseDomain
      then coefficient s b x else 0)
  by_cases h : KPContCotangentOverlapRationalBranches.q b x.val ∈ a.baseDomain
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    show coefficient (r + s) b x = coefficient r b x + coefficient s b x
    rfl
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]

 theorem indicatorFamily_smul (c : ℂ) (r : Family (U := U) (H := H)) :
    indicatorFamily a (c • r) = c • indicatorFamily a r := by
  apply Subtype.ext
  funext b x
  show (if KPContCotangentOverlapRationalBranches.q b x.val ∈ a.baseDomain
      then coefficient (c • r) b x else 0) =
    c • (if KPContCotangentOverlapRationalBranches.q b x.val ∈ a.baseDomain
      then coefficient r b x else 0)
  by_cases h : KPContCotangentOverlapRationalBranches.q b x.val ∈ a.baseDomain
  · rw [ite_eq_left h, ite_eq_left h]
    show coefficient (c • r) b x = c • coefficient r b x
    rfl
  · rw [ite_eq_right h, ite_eq_right h, smul_zero]

def cutoff : IntrinsicHilbert cover →ₗ[ℂ] IntrinsicHilbert cover where
  toFun := Quotient.lift (fun r =>
    (intrinsicClass cover).symm (toAeQuotient (indicatorSquareFamily a r))) (by
    intro r s hrs
    have hae : AeEquivalent r.val s.val :=
      (toAeQuotient_eq_iff (U := U) (H := H) r s).mp
        (Quotient.sound hrs : toAeQuotient (U := U) (H := H) r = toAeQuotient s)
    show toAeQuotient (indicatorSquareFamily a r) = toAeQuotient (indicatorSquareFamily a s)
    rw [toAeQuotient_eq_iff]
    refine (aeEquivalent_iff_all_charts (U := U) (H := H) _ _).mpr fun b => ?_
    filter_upwards [(aeEquivalent_iff_all_charts (U := U) (H := H) r.val s.val).mp hae b]
      with x hx
    show coefficient (indicatorFamily a r.val) b x = coefficient (indicatorFamily a s.val) b x
    by_cases h : KPContCotangentOverlapRationalBranches.q b x.val ∈ a.baseDomain
    · rw [coefficient_indicatorFamily, coefficient_indicatorFamily, ite_eq_left h, ite_eq_left h]
      exact hx
    · rw [coefficient_indicatorFamily, coefficient_indicatorFamily, ite_eq_right h,
        ite_eq_right h])
  map_add' := by
    intro v w
    obtain ⟨r, hr⟩ := toAeQuotient_surjective (U := U) (H := H) v
    obtain ⟨s, hs⟩ := toAeQuotient_surjective (U := U) (H := H) w
    change toAeQuotient (U := U) (H := H) r = v at hr
    change toAeQuotient (U := U) (H := H) s = w at hs
    rw [← hr, ← hs]
    have hab : (toAeQuotient (U := U) (H := H) (r+s) : IntrinsicHilbert cover) =
        toAeQuotient r + toAeQuotient s := toAeQuotient_add r s
    erw [← hab]
    change toAeQuotient (indicatorSquareFamily a (r+s)) =
      toAeQuotient (indicatorSquareFamily a r) + toAeQuotient (indicatorSquareFamily a s)
    rw [← toAeQuotient_add]
    congr 1
    apply Subtype.ext
    exact indicatorFamily_add a r.val s.val
  map_smul' := by
    intro c v
    obtain ⟨r, hr⟩ := toAeQuotient_surjective (U := U) (H := H) v
    change toAeQuotient (U := U) (H := H) r = v at hr
    rw [← hr]
    have hsm : (toAeQuotient (U := U) (H := H) (c • r) : IntrinsicHilbert cover) =
        c • toAeQuotient r := toAeQuotient_smul c r
    erw [← hsm]
    change toAeQuotient (indicatorSquareFamily a (c • r)) = c • toAeQuotient (indicatorSquareFamily a r)
    rw [← toAeQuotient_smul]
    congr 1
    apply Subtype.ext
    exact indicatorFamily_smul a c r.val

theorem cutoff_represented (v : IntrinsicHilbert cover)
    (r : SquareFiniteFamily (U := U) (H := H))
    (hr : toAeQuotient r = intrinsicClass cover v) :
    intrinsicClass cover (cutoff cover a v) = toAeQuotient (indicatorSquareFamily a r) := by
  have hv : v = toAeQuotient r := hr.symm
  rw [hv]
  rfl

private theorem supported_ae_from_local (r s : Family (U := U) (H := H))
    (hr : ∀ b (x : omega b), q b x.val ∉ a.baseDomain → coefficient r b x = 0)
    (hs : ∀ b (x : omega b), q b x.val ∉ a.baseDomain → coefficient s b x = 0)
    (hae : localCoefficient a r =ᵐ[a.liftedMeasure] localCoefficient a s) :
    AeEquivalent r s := by
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  have hoff : ∀ z, z ∉ a.baseDomain → normSquare (r-s) z = 0 := by
    intro z hz
    obtain ⟨b, x, hx⟩ := base_lift_exists z
    rw [← hx, normSquare_chart]
    change ‖coefficient r b x - coefficient s b x‖₊ ^ 2 = 0
    rw [hr b x (by rwa [hx]), hs b x (by rwa [hx])]
    simp
  have hi : (∫⁻ z, (normSquare (r-s) z : ℝ≥0∞)
      ∂(baseMeasure (R := R) (P := P) (U := U))) = 0 := by
    rw [← setLIntegral_eq_of_support_subset (s := a.baseDomain) (by
      intro z hz
      by_contra hn
      exact hz (by simp [hoff z hn]))]
    rw [← hP.exact_pushforward, lintegral_map'
      (measurable_normSquare (r-s)).coe_nnreal_ennreal.aemeasurable hP.measurable.aemeasurable]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hae] with y hy
    rw [← q_coordinates_ext a y, normSquare_chart]
    change (↑(‖localCoefficient a r y - localCoefficient a s y‖₊ ^ 2) : ℝ≥0∞) = 0
    simp [hy]
  have hz := (lintegral_eq_zero_iff (measurable_normSquare (r-s)).coe_nnreal_ennreal).mp hi
  filter_upwards [hz] with z hz
  change (normSquare (r-s) z : ℝ≥0∞) = 0 at hz
  exact ENNReal.coe_eq_zero.mp hz

theorem ext_res (v : IntrinsicHilbert cover) :
    ext cover a (res cover a v) = cutoff cover a v := by
  obtain ⟨s, hs⟩ := toAeQuotient_surjective (U := U) (H := H) v
  change toAeQuotient s = intrinsicClass cover v at hs
  apply (intrinsicClass cover).injective
  rw [ext_represented, cutoff_represented cover a v s hs, toAeQuotient_eq_iff]
  apply supported_ae_from_local a
  · intro b x hx
    exact extendedFields_zero_off a _ b x hx
  · intro b x hx
    change coefficient (indicatorFamily a s.val) b x = 0
    rw [coefficient_indicatorFamily, ite_eq_right hx]
  · have hres := res_eq_familyQ cover a v s hs
    have hrep := (KPMeasurableLocalL2.representative_spec (localData a) (fullPiece a) (res cover a v)).2.1
    have hcoef := MemLp.coeFn_toLp (localCoefficient_memLp a s)
    filter_upwards [hrep, hcoef] with y hy hz
    change localRepresentative a (res cover a v) y = (res cover a v : Lp (E F) 2 a.liftedMeasure) y at hy
    have hval : (res cover a v : Lp (E F) 2 a.liftedMeasure) = familyLp a s := congrArg Subtype.val hres
    rw [hval] at hy
    have hl := hy.trans hz
    change extendedFields a (localRepresentative a (res cover a v)) a (coordinates a y) =
      coefficient (indicatorFamily a s.val) a (coordinates a y)
    rw [extendedFields_source a _ (localRepresentative_measurable a _) (localRepresentative_equivariant a _),
      coefficient_indicatorFamily, ite_eq_left (by rw [q_coordinates_ext]; exact Set.mem_range_self y)]
    exact hl

theorem ext_any_representative (f : Q a) (g : a.domain → E F)
    (hg : Measurable g) (he : PointwiseEquivariant a g)
    (hLp : MemLp g 2 a.liftedMeasure)
    (hgf : g =ᵐ[a.liftedMeasure] (f : Lp (E F) 2 a.liftedMeasure)) :
    intrinsicClass cover (ext cover a f) =
      toAeQuotient (extendedSquareFamily a g hg he hLp) := by
  rw [ext_represented, toAeQuotient_eq_iff]
  apply extendedFamily_ae a _ g (localRepresentative_measurable a f) hg
    (localRepresentative_equivariant a f) he
  exact ((KPMeasurableLocalL2.representative_spec (localData a) (fullPiece a) f).2.1).trans hgf.symm

def liftField (f : omega a → E F) : a.domain → E F := fun y => f (coordinates a y)

def ambientField (b : ShrunkChart F ζ hζ U R P H) (f : omega b → E F) : KPContCotangentActualOverlap.M F → E F :=
  fun x => if hx : x ∈ omega b then f ⟨x, hx⟩ else 0

private theorem liftedMeasure_isFiniteMeasure : IsFiniteMeasure a.liftedMeasure := by
  letI := KPContSectorFixedMeasureLocalFiniteness.sphericalMeasure_finiteOnCompacts
    F ζ hζ R P U
  let proj : KPCuspGenuineMonodromy.SymmetricSpace F →
      KPFiniteCuspAtlas.rawXU F ζ hζ U :=
    fun z => (H.atlas U).components ⟨a.component, Quotient.mk _ z⟩
  have hc : Continuous proj :=
    (H.atlas U).components.continuous.comp (continuous_sigmaMk.comp continuous_quot_mk)
  have hK := a.closure_compact.image hc
  have hsub : a.baseDomain ⊆ proj '' closure a.domain := by
    rintro x ⟨y, rfl⟩
    refine ⟨y.val, subset_closure y.property, ?_⟩
    change (H.atlas U).components ⟨a.component, Quotient.mk _ y.val⟩ = _
    rw [(H.atlas U).components_formula]
    rfl
  haveI : IsFiniteMeasure
      ((KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict a.baseDomain) :=
    ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact (measure_mono hsub).trans_lt hK.measure_lt_top⟩
  have hp := every_shrunkChart_properties F ζ hζ U R P H a
  haveI : IsFiniteMeasure (Measure.map a.toBase a.liftedMeasure) := by
    rw [hp.exact_pushforward]
    exact inferInstance
  exact Measure.isFiniteMeasure_of_map hp.measurable.aemeasurable

theorem compact_continuous_memLp (f : omega a → E F)
    (K : Set (KPContCotangentActualOverlap.M F)) (hK : IsCompact K) (hKa : K ⊆ omega a)
    (hfK : tsupport f ⊆ Subtype.val ⁻¹' K) (hc : Continuous f) :
    MemLp (liftField a f) 2 a.liftedMeasure := by
  haveI := liftedMeasure_isFiniteMeasure (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) a
  have hKrange : K ⊆ Set.range (Subtype.val : omega a → KPContCotangentActualOverlap.M F) :=
    fun x hx => ⟨⟨x, hKa hx⟩, rfl⟩
  have hKpre : IsCompact (Subtype.val ⁻¹' K : Set (omega a)) :=
    (Topology.IsInducing.isCompact_preimage_iff
      (Topology.IsInducing.subtypeVal) hKrange).2 hK
  have hts : tsupport (liftField a f) ⊆ coordinates a ⁻¹' tsupport f := by
    rw [tsupport, tsupport]
    refine closure_minimal ?_ (isClosed_closure.preimage (coordinates_continuous a))
    intro z hz
    exact subset_closure hz
  suffices ∃ C, ∀ y, ‖liftField a f y‖ ≤ C by
    obtain ⟨C, hC⟩ := this
    exact MemLp.of_bound ((hc.comp (coordinates_continuous a)).measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall hC)
  rcases Set.eq_empty_or_nonempty (Subtype.val ⁻¹' K : Set (omega a)) with hemp | hne
  · refine ⟨0, fun y => ?_⟩
    have hz : liftField a f y = 0 := by
      by_contra hne'
      have h1 : coordinates a y ∈ Subtype.val ⁻¹' K := hfK (hts (subset_closure hne'))
      rw [hemp] at h1
      exact h1
    rw [hz, norm_zero]
  · obtain ⟨z₀, hz₀, hmax⟩ := hKpre.exists_isMaxOn hne hc.continuousOn.norm
    refine ⟨‖f z₀‖, fun y => ?_⟩
    by_cases hy : y ∈ tsupport (liftField a f)
    · have h1 : coordinates a y ∈ Subtype.val ⁻¹' K := hfK (hts hy)
      exact hmax h1
    · have hz : liftField a f y = 0 := by
        by_contra hne'
        exact hy (subset_closure hne')
      rw [hz, norm_zero]
      exact norm_nonneg _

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

private theorem compactImage (K : Set (KPContCotangentActualOverlap.M F)) (hK : IsCompact K) : IsClosed (q a '' K) :=
  (hK.image (continuous_q a)).isClosed

private theorem extension_zero_off_compact (f : omega a → E F) (K : Set (KPContCotangentActualOverlap.M F))
    (hfK : tsupport f ⊆ Subtype.val ⁻¹' K)
    (b : ShrunkChart F ζ hζ U R P H) (x : omega b) (hx : q b x.val ∉ q a '' K) :
    extendedFields a (liftField a f) b x = 0 := by
  by_cases hb : q b x.val ∈ a.baseDomain
  · dsimp only [extendedFields]
    rw [dite_eq_left hb]
    let k := Nat.find (directDomainExists b a x hb)
    let e := (directEnumeration b a).branch k
    have he : x.val ∈ e.domain := Nat.find_spec (directDomainExists b a x hb)
    have ht : e.psi x.val ∈ omega a := ((directEnumeration b a).properties k).target_subset ⟨x.val, he, rfl⟩
    have hz : f ⟨e.psi x.val, ht⟩ = 0 := by
      by_contra hn
      have hk := hfK (subset_closure hn)
      apply hx
      exact ⟨e.psi x.val, hk, ((directEnumeration b a).properties k).quotient_compatibility x.val he⟩
    change (e.transport x.val he).symm (liftField a f
      (KPContActualCotangentPieceReconstruction.originalPoint a ⟨e.psi x.val, ht⟩)) = 0
    rw [liftField, coordinates_originalPoint_ext, hz, map_zero]
  · exact extendedFields_zero_off a _ b x hb

private theorem extended_norm_support (f : omega a → E F) (K : Set (KPContCotangentActualOverlap.M F))
    (hK : IsCompact K) (hfK : tsupport f ⊆ Subtype.val ⁻¹' K)
    (hf : Measurable (liftField a f)) (he : PointwiseEquivariant a (liftField a f)) :
    tsupport (normSquare (extendedFamily a (liftField a f) hf he)) ⊆ q a '' K := by
  apply closure_minimal _ (compactImage a K hK)
  intro z hz
  by_contra hn
  obtain ⟨b, x, hx⟩ := base_lift_exists z
  apply hz
  rw [← hx, normSquare_chart]
  change ‖extendedFields a (liftField a f) b x‖₊ ^ 2 = 0
  rw [extension_zero_off_compact a f K hfK b x (by rwa [hx])]
  simp

private theorem continuous_branch_inverse (f : omega a → E F) (hc : Continuous f)
    (b : ShrunkChart F ζ hζ U R P H) (k : ℕ) :
    Continuous (fun x : ((directEnumeration b a).branch k).domain =>
      KPContActualCotangentTransportChoiceAlgebra.inverseTransport
        ((directEnumeration b a).branch k) (localAmbient a (liftField a f)) x.val x.property) := by
  let e := (directEnumeration b a).branch k
  have hp := (directEnumeration b a).properties k
  change Continuous (fun x : e.domain =>
    KPContActualCotangentTransportChoiceAlgebra.inverseTransport e (localAmbient a (liftField a f)) x.val x.property)
  cases he : e with
  | none =>
    change Continuous (fun x : (∅ : Set (KPContCotangentActualOverlap.M F)) => _)
    exact continuous_of_discreteTopology
  | some e' =>
    have hψ : Continuous (fun x : e'.arrow.domain => e'.arrow.psi x.val) := by
      have hs : ContinuousOn e.psi e.domain := hp.smooth.continuousOn
      rw [he] at hs
      exact continuousOn_iff_continuous_restrict.mp hs
    have ht : Continuous (fun x : e'.arrow.domain => twistedOperator e'.arrow x.val) :=
      continuousOn_iff_continuous_restrict.mp (smooth_operators e'.arrow).2.continuousOn
    have hfc : Continuous (fun x : e'.arrow.domain => f ⟨e'.arrow.psi x.val, e'.target_shrinking x.property⟩) :=
      hc.comp (hψ.subtype_mk _)
    suffices hm : Continuous (fun x : e'.arrow.domain =>
        WithLp.ofLp ((T e'.arrow x.val x.property).symm
          (f ⟨e'.arrow.psi x.val, e'.target_shrinking x.property⟩))) by
      change Continuous (fun x : e'.arrow.domain =>
        (T e'.arrow x.val x.property).symm (localAmbient a (liftField a f) (e'.arrow.psi x.val)))
      convert (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d F) × Fin 3 => ℂ)).symm.continuous.comp hm using 1
      funext x
      dsimp only [KPContActualCotangentTransportChoiceAlgebra.inverseTransport, Branch.transport, Branch.psi]
      rw [localAmbient, dite_eq_left (e'.target_shrinking x.property), liftField, coordinates_originalPoint_ext]
      rfl
    apply continuous_pi
    intro j
    convert (ht.clm_apply continuous_const).inner hfc using 1
    funext x
    exact T_symm_coord e'.arrow x.val x.property _ j

private theorem continuous_extended_compact (f : omega a → E F) (K : Set (KPContCotangentActualOverlap.M F))
    (hK : IsCompact K) (hKa : K ⊆ omega a) (hfK : tsupport f ⊆ Subtype.val ⁻¹' K)
    (hc : Continuous f) (he : PointwiseEquivariant a (liftField a f))
    (b : ShrunkChart F ζ hζ U R P H) : Continuous (extendedFields a (liftField a f) b) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hb : q b x.val ∈ a.baseDomain
  · let k := Nat.find (directDomainExists b a x hb)
    let e := (directEnumeration b a).branch k
    have hx : x.val ∈ e.domain := Nat.find_spec (directDomainExists b a x hb)
    let S : Set (omega b) := Subtype.val ⁻¹' e.domain
    have hS : IsOpen S := ((directEnumeration b a).properties k).source_open.preimage continuous_subtype_val
    have hinc : Continuous (fun z : S => (⟨z.val.val, z.property⟩ : e.domain)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hl : Continuous (fun z : S => extendedFields a (liftField a f) b z.val) := by
      convert (continuous_branch_inverse a f hc b k).comp hinc using 1
      funext z
      change extendedFields a (liftField a f) b z.val =
        KPContActualCotangentTransportChoiceAlgebra.inverseTransport e
          (localAmbient a (liftField a f)) z.val.val z.property
      have hat : ∀ (d : Branch b a) (w : omega b) (hw : w.val ∈ d.domain),
          extendedFields a (liftField a f) b w =
            KPContActualCotangentTransportChoiceAlgebra.inverseTransport d
              (localAmbient a (liftField a f)) w.val hw := by
        intro d w hw
        cases d with
        | none => exact False.elim hw
        | some d => exact extendedFields_at_branch a _ he b d w hw
      exact hat e z.val z.property
    exact (continuousOn_iff_continuous_restrict.mpr hl).continuousAt (hS.mem_nhds hx)
  · have hx : q b x.val ∉ q a '' K := by
      rintro ⟨z, hz, heq⟩
      apply hb
      have hq := q_coordinates_ext a (KPContActualCotangentPieceReconstruction.originalPoint a ⟨z, hKa hz⟩)
      rw [coordinates_originalPoint_ext] at hq
      rw [← heq, hq]
      exact Set.mem_range_self _
    have hn : ∀ᶠ z : omega b in 𝓝 x, q b z.val ∉ q a '' K :=
      ((compactImage a K hK).isOpen_compl.preimage ((continuous_q b).comp continuous_subtype_val)).mem_nhds hx
    apply (continuousAt_const (y := (0 : E F))).congr_of_eventuallyEq
    filter_upwards [hn] with z hz
    exact extension_zero_off_compact a f K hfK b z hz

theorem compact_continuous_extension (f : omega a → E F)
    (K : Set (KPContCotangentActualOverlap.M F)) (hK : IsCompact K) (hKa : K ⊆ omega a)
    (hfK : tsupport f ⊆ Subtype.val ⁻¹' K) (hc : Continuous f)
    (he : PointwiseEquivariant a (liftField a f)) :
    ∃ (qf : Q a) (r : SquareFiniteFamily (U := U) (H := H)),
      (liftField a f =ᵐ[a.liftedMeasure] (qf : Lp (E F) 2 a.liftedMeasure)) ∧
      toAeQuotient r = intrinsicClass cover (ext cover a qf) ∧
      (∀ b x, coefficient r.val b x = extendedFields a (liftField a f) b x) ∧
      tsupport (normSquare r.val) ⊆ KPContCotangentOverlapRationalBranches.q a '' K ∧
      (∀ b : ShrunkChart F ζ hζ U R P H, Continuous (coefficient r.val b)) := by
  have hg : Measurable (liftField a f) := (hc.comp (coordinates_continuous a)).measurable
  have hlp := compact_continuous_memLp a f K hK hKa hfK hc
  let qf : Q a := ⟨hlp.toLp (liftField a f), by
    refine ⟨?_, ?_⟩
    · intro γ
      have hae := MemLp.coeFn_toLp hlp
      have hact := (action_preserving a γ).quasiMeasurePreserving.ae hae
      filter_upwards [hae, hact] with y hy hyact
      change (hlp.toLp (liftField a f)) (actualActionEquiv a γ y) =
        actualTensor a γ y ((hlp.toLp (liftField a f)) y)
      rw [hyact, hy, he]
    · filter_upwards with y hy
      exact absurd (Set.mem_univ y) hy⟩
  have hgf : liftField a f =ᵐ[a.liftedMeasure] (qf : Lp (E F) 2 a.liftedMeasure) :=
    (MemLp.coeFn_toLp hlp).symm
  refine ⟨qf, extendedSquareFamily a (liftField a f) hg he hlp, hgf,
    (ext_any_representative cover a qf _ hg he hlp hgf).symm, ?_, ?_, ?_⟩
  · intro b x
    rfl
  · exact extended_norm_support a f K hK hfK hg he
  · exact continuous_extended_compact a f K hK hKa hfK hc he

end DedekindZetaZeroFree.KPContActualCotangentChartZeroExtension

namespace DedekindZetaZeroFree

open KPContActualCotangentCountableShrinking KPContActualCotangentMeasurableFamilies
open KPContActualCotangentIntrinsicHilbertIntegral KPContActualCotangentChartRestriction
open KPContActualCotangentChartZeroExtension KPContCotangentActualGenuineTwistIsotropy
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContActualCotangentPieceHilbertSum

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Cotangent.IntrinsicL2Space
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorCotangentL2

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualCotangentCountableShrinking
open KPContActualCotangentMeasurableFamilies
open KPContActualCotangentIntrinsicHilbertIntegral
open KPContActualCotangentChartRestriction
open KPContActualCotangentChartZeroExtension
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentActualOverlap
open KPContCotangentOverlapRationalBranches

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def chosenCover : CountableCover F ζ hζ U R P H :=
  Classical.choice (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2

abbrev V := IntrinsicHilbert (chosenCover F ζ hζ U R P H)

abbrev muU := KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U

abbrev intrinsicClass : V F ζ hζ U R P H ≃ₗ[ℂ] CotangentAeQuotient (U := U) (H := H) :=
  KPContActualCotangentIntrinsicHilbertIntegral.intrinsicClass (chosenCover F ζ hζ U R P H)

def ofFamily : SquareFiniteFamily (U := U) (H := H) →ₗ[ℂ] V F ζ hζ U R P H :=
  (intrinsicClass F ζ hζ U R P H).symm.toLinearMap.comp toAeQuotient

theorem ofFamily_surjective : Function.Surjective (ofFamily F ζ hζ U R P H) := by
  exact (intrinsicClass F ζ hζ U R P H).symm.surjective.comp toAeQuotient_surjective

theorem ofFamily_eq_iff (r s : SquareFiniteFamily (U := U) (H := H)) :
    ofFamily F ζ hζ U R P H r = ofFamily F ζ hζ U R P H s ↔
      AeEquivalent r.val s.val := by
  change (intrinsicClass F ζ hζ U R P H).symm (toAeQuotient r) =
    (intrinsicClass F ζ hζ U R P H).symm (toAeQuotient s) ↔ _
  rw [(intrinsicClass F ζ hζ U R P H).symm.injective.eq_iff]
  exact toAeQuotient_eq_iff r s

example : InnerProductSpace ℂ (V F ζ hζ U R P H) := inferInstance
example : CompleteSpace (V F ζ hζ U R P H) := inferInstance

def restriction (a : ShrunkChart F ζ hζ U R P H) :
    V F ζ hζ U R P H →L[ℂ] EuclideanQ a :=
  resEuclidean (chosenCover F ζ hζ U R P H) a

def zeroExtension (a : ShrunkChart F ζ hζ U R P H) :
    EuclideanQ a →ₗᵢ[ℂ] V F ζ hζ U R P H :=
  (ext (chosenCover F ζ hζ U R P H) a).comp (reindexQ a).symm.toLinearIsometry

structure Properties : Prop where

  intrinsic : KPContActualCotangentIntrinsicHilbertIntegral.Properties
    (chosenCover F ζ hζ U R P H)
  family_surjective : Function.Surjective (ofFamily F ζ hζ U R P H)
  family_equality : ∀ r s : SquareFiniteFamily (U := U) (H := H),
    ofFamily F ζ hζ U R P H r = ofFamily F ζ hζ U R P H s ↔ AeEquivalent r.val s.val
  all_chart_equality : ∀ r s : SquareFiniteFamily (U := U) (H := H),
    ofFamily F ζ hζ U R P H r = ofFamily F ζ hζ U R P H s ↔
      ∀ a : ShrunkChart F ζ hζ U R P H,
        ∀ᵐ x ∂chartMeasure a, coefficient r.val a x = coefficient s.val a x

  inner_integral : ∀ (v w : V F ζ hζ U R P H)
      (r s : SquareFiniteFamily (U := U) (H := H)),
    ofFamily F ζ hζ U R P H r = v → ofFamily F ζ hζ U R P H s = w →
      inner ℂ v w = ∫ x, pair r.val s.val x ∂muU F ζ hζ U R P
  norm_integral : ∀ (v : V F ζ hζ U R P H)
      (r : SquareFiniteFamily (U := U) (H := H)),
    ofFamily F ζ hζ U R P H r = v →
      ‖v‖ ^ 2 = ∫ x, (normSquare r.val x : ℝ) ∂muU F ζ hζ U R P

  chart_pushforward : ∀ a : ShrunkChart F ζ hζ U R P H,
    Measure.map a.toBase a.liftedMeasure = (muU F ζ hζ U R P).restrict a.baseDomain
  chart_normalization : ∀ a : ShrunkChart F ζ hζ U R P H,
    a.liftedMeasure =
      ((H.disintegration U).componentWeight a.component / (Nat.card a.Isotropy : ℝ≥0∞)) •
        Measure.comap (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F)
          ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict a.domain)
  restriction_closed : ∀ a : ShrunkChart F ζ hζ U R P H,
    IsClosed (EuclideanQ a : Set (Lp (EuclideanSpace ℂ (Fin (3 * d F))) 2 a.liftedMeasure))
  restriction_contraction : ∀ (a : ShrunkChart F ζ hζ U R P H) (v : V F ζ hζ U R P H),
    ‖restriction F ζ hζ U R P H a v‖ ≤ ‖v‖
  restriction_represented : ∀ (a : ShrunkChart F ζ hζ U R P H)
      (v : V F ζ hζ U R P H) (r : SquareFiniteFamily (U := U) (H := H)),
    ofFamily F ζ hζ U R P H r = v →
      (fun y => (restriction F ζ hζ U R P H a v :
        Lp (EuclideanSpace ℂ (Fin (3 * d F))) 2 a.liftedMeasure) y) =ᵐ[a.liftedMeasure]
          (fun y => coefficientReindex (F := F) (localCoefficient a r.val y))
  restriction_inner : ∀ (a : ShrunkChart F ζ hζ U R P H)
      (v w : V F ζ hζ U R P H) (r s : SquareFiniteFamily (U := U) (H := H)),
    ofFamily F ζ hζ U R P H r = v → ofFamily F ζ hζ U R P H s = w →
      inner ℂ (restriction F ζ hζ U R P H a v) (restriction F ζ hζ U R P H a w) =
        ∫ x in a.baseDomain, pair r.val s.val x ∂muU F ζ hζ U R P
  restriction_norm : ∀ (a : ShrunkChart F ζ hζ U R P H)
      (v : V F ζ hζ U R P H) (r : SquareFiniteFamily (U := U) (H := H)),
    ofFamily F ζ hζ U R P H r = v →
      ‖restriction F ζ hζ U R P H a v‖ ^ 2 =
        ∫ x in a.baseDomain, (normSquare r.val x : ℝ) ∂muU F ζ hζ U R P
  restriction_extension : ∀ (a : ShrunkChart F ζ hζ U R P H) (f : EuclideanQ a),
    restriction F ζ hζ U R P H a (zeroExtension F ζ hζ U R P H a f) = f
  extension_restriction : ∀ (a : ShrunkChart F ζ hζ U R P H) (v : V F ζ hζ U R P H),
    zeroExtension F ζ hζ U R P H a (restriction F ζ hζ U R P H a v) =
      cutoff (chosenCover F ζ hζ U R P H) a v
  extension_adjoint : ∀ (a : ShrunkChart F ζ hζ U R P H)
      (f : EuclideanQ a) (v : V F ζ hζ U R P H),
    inner ℂ (zeroExtension F ζ hζ U R P H a f) v =
      inner ℂ f (restriction F ζ hζ U R P H a v)
  extension_local_integral : ∀ (a : ShrunkChart F ζ hζ U R P H)
      (f : EuclideanQ a) (v : V F ζ hζ U R P H)
      (g : a.domain → EuclideanSpace ℂ (Fin (3 * d F)))
      (r : SquareFiniteFamily (U := U) (H := H)),
    MemLp g 2 a.liftedMeasure →
    g =ᵐ[a.liftedMeasure] (f : Lp (EuclideanSpace ℂ (Fin (3 * d F))) 2 a.liftedMeasure) →
    ofFamily F ζ hζ U R P H r = v →
      inner ℂ (zeroExtension F ζ hζ U R P H a f) v =
        ∫ y, inner ℂ (g y) (coefficientReindex (F := F) (localCoefficient a r.val y))
          ∂a.liftedMeasure

  measurable_extension : ∀ (a : ShrunkChart F ζ hζ U R P H) (g : a.domain → E F)
      (hg : Measurable g) (he : PointwiseEquivariant a g) (hLp : MemLp g 2 a.liftedMeasure),
    ∃ v : V F ζ hζ U R P H,
      v = ofFamily F ζ hζ U R P H (extendedSquareFamily a g hg he hLp) ∧
      (fun y => (restriction F ζ hζ U R P H a v :
        Lp (EuclideanSpace ℂ (Fin (3 * d F))) 2 a.liftedMeasure) y) =ᵐ[a.liftedMeasure]
          (fun y => coefficientReindex (F := F) (g y)) ∧
      (∀ (b : ShrunkChart F ζ hζ U R P H) (x : omega b),
        KPContCotangentOverlapRationalBranches.q b x.val ∉ a.baseDomain →
          extendedFields a g b x = 0)

  compact_continuous_extension : ∀ (a : ShrunkChart F ζ hζ U R P H)
      (f : omega a → E F) (K : Set (KPContCotangentActualOverlap.M F)),
    IsCompact K → K ⊆ omega a → tsupport f ⊆ Subtype.val ⁻¹' K → Continuous f →
    PointwiseEquivariant a (liftField a f) →
      MemLp (liftField a f) 2 a.liftedMeasure ∧
      ∃ (qf : Q a) (r : SquareFiniteFamily (U := U) (H := H)),
        liftField a f =ᵐ[a.liftedMeasure] (qf : Lp (E F) 2 a.liftedMeasure) ∧
        ofFamily F ζ hζ U R P H r =
          zeroExtension F ζ hζ U R P H a (reindexQ a qf) ∧
        (∀ b x, coefficient r.val b x = extendedFields a (liftField a f) b x) ∧
        tsupport (normSquare r.val) ⊆ KPContCotangentOverlapRationalBranches.q a '' K ∧
        (∀ b : ShrunkChart F ζ hζ U R P H, Continuous (coefficient r.val b))

  transitions_unitary : ∀ (i : Fin (H.atlas U).componentCount)
      (a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i)
      (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) (v w : E F),
    inner ℂ (T ψ x hx v) (T ψ x hx w) = inner ℂ v w

  isotropy_fixed : ∀ (a : ShrunkChart F ζ hζ U R P H) (x : KPContCotangentActualOverlap.M F)
      (hx : x ∈ (isotropyChart a).omega) (v : E F),
    v ∈ Fixed a x hx ↔ ∀ γ : Gamma a,
      (gammaMulAction a).smul γ x = x → T (isotropyArrow a γ) x hx v = v
  zero_isotropy_retained : ∀ (a : ShrunkChart F ζ hζ U R P H) (x : KPContCotangentActualOverlap.M F)
      (hx : x ∈ (isotropyChart a).omega) (ε : rootsOfUnity 3 F),
    KPCuspGenuineMonodromy.central F ζ hζ ε ∈ U.toOpenSubgroup →
    (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) ≠ 1 → Fixed a x hx = ⊥

end DedekindZetaZeroFree.KPContActualSectorCotangentL2

namespace DedekindZetaZeroFree

theorem kp_cont_actual_sector_cotangent_l2
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualSectorCotangentL2.Properties F ζ hζ U R P H := by
  let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  have hI := kp_cont_actual_cotangent_intrinsic_hilbert_integral
    F ζ hζ μG hμG U R hR P H cover
  open KPContActualSectorCotangentL2 KPContActualCotangentChartRestriction
    KPContActualCotangentChartZeroExtension KPContActualCotangentIntrinsicHilbertIntegral
    KPContActualCotangentMeasurableFamilies KPContCotangentActualGenuineTwistIsotropy in
    refine
      { intrinsic := hI
        family_surjective := ofFamily_surjective F ζ hζ U R P H
        family_equality := ofFamily_eq_iff F ζ hζ U R P H
        all_chart_equality := ?_
        inner_integral := ?_
        norm_integral := ?_
        chart_pushforward := ?_
        chart_normalization := ?_
        restriction_closed := ?_
        restriction_contraction := ?_
        restriction_represented := ?_
        restriction_inner := ?_
        restriction_norm := ?_
        restriction_extension := ?_
        extension_restriction := ?_
        extension_adjoint := ?_
        extension_local_integral := ?_
        measurable_extension := ?_
        compact_continuous_extension := ?_
        transitions_unitary := ?_
        isotropy_fixed := ?_
        zero_isotropy_retained := ?_ }
  · intro r s
    exact (KPContActualSectorCotangentL2.ofFamily_eq_iff F ζ hζ U R P H r s).trans
      (KPContActualCotangentMeasurableFamilies.aeEquivalent_iff_all_charts r.val s.val)
  · intro v w r s hr hs
    exact hI.inner_integral v w r s hr hs
  · intro v r hr
    exact hI.norm_integral v r hr
  · intro a
    exact (KPContActualCotangentCountableShrinking.every_shrunkChart_properties
      F ζ hζ U R P H a).exact_pushforward
  · intro a
    exact KPContActualCotangentChartRestriction.original_normalization a
  · intro a
    exact KPMeasurableLocalL2.Q_isClosed
      (KPContActualCotangentChartRestriction.euclideanData a)
      (KPContActualCotangentChartRestriction.euclideanFullPiece a)
  · intro a v
    change ‖KPContActualCotangentChartRestriction.resEuclidean cover a v‖ ≤ ‖v‖
    rw [KPContActualCotangentChartRestriction.resEuclidean_norm]
    exact KPContActualCotangentChartRestriction.res_norm_le cover a v
  · intro a v r hr
    exact KPContActualCotangentChartRestriction.resEuclidean_represented cover a v r hr
  · intro a v w r s hr hs
    change inner ℂ
      (KPContActualCotangentChartRestriction.reindexQ a
        (KPContActualCotangentChartRestriction.res cover a v))
      (KPContActualCotangentChartRestriction.reindexQ a
        (KPContActualCotangentChartRestriction.res cover a w)) = _
    exact (LinearIsometryEquiv.inner_map_map (KPContActualCotangentChartRestriction.reindexQ a)
      (KPContActualCotangentChartRestriction.res cover a v)
      (KPContActualCotangentChartRestriction.res cover a w)).trans
        (KPContActualCotangentChartRestriction.res_inner_eq_integral cover a v w r s hr hs)
  · intro a v r hr
    change ‖KPContActualCotangentChartRestriction.resEuclidean cover a v‖ ^ 2 = _
    rw [KPContActualCotangentChartRestriction.resEuclidean_norm]
    exact KPContActualCotangentChartRestriction.res_norm_sq_eq_integral cover a v r hr
  · intro a f
    change KPContActualCotangentChartRestriction.reindexQ a
      (KPContActualCotangentChartRestriction.res cover a
        (KPContActualCotangentChartZeroExtension.ext cover a
          ((KPContActualCotangentChartRestriction.reindexQ a).symm f))) = f
    rw [KPContActualCotangentChartZeroExtension.res_ext, LinearIsometryEquiv.apply_symm_apply]
  · intro a v
    change KPContActualCotangentChartZeroExtension.ext cover a
      ((KPContActualCotangentChartRestriction.reindexQ a).symm
        (KPContActualCotangentChartRestriction.reindexQ a
          (KPContActualCotangentChartRestriction.res cover a v))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact KPContActualCotangentChartZeroExtension.ext_res cover a v
  · intro a f v
    change inner ℂ (KPContActualCotangentChartZeroExtension.ext cover a
      ((KPContActualCotangentChartRestriction.reindexQ a).symm f)) v =
      inner ℂ f (KPContActualCotangentChartRestriction.reindexQ a
        (KPContActualCotangentChartRestriction.res cover a v))
    rw [KPContActualCotangentChartZeroExtension.ext_inner]
    exact (LinearIsometryEquiv.inner_map_eq_flip
      (KPContActualCotangentChartRestriction.reindexQ a).symm f
      (KPContActualCotangentChartRestriction.res cover a v))
  · intro a f v g r hg hgf hr
    have hAdj : inner ℂ (KPContActualSectorCotangentL2.zeroExtension F ζ hζ U R P H a f) v =
        inner ℂ f (KPContActualSectorCotangentL2.restriction F ζ hζ U R P H a v) := by
      change inner ℂ (KPContActualCotangentChartZeroExtension.ext cover a
        ((KPContActualCotangentChartRestriction.reindexQ a).symm f)) v =
        inner ℂ f (KPContActualCotangentChartRestriction.reindexQ a
          (KPContActualCotangentChartRestriction.res cover a v))
      rw [KPContActualCotangentChartZeroExtension.ext_inner]
      exact (LinearIsometryEquiv.inner_map_eq_flip
        (KPContActualCotangentChartRestriction.reindexQ a).symm f
        (KPContActualCotangentChartRestriction.res cover a v))
    rw [hAdj]
    refine (KPMeasurableLocalL2.Q_inner_eq_integral
      (KPContActualCotangentChartRestriction.euclideanData a)
      (KPContActualCotangentChartRestriction.euclideanFullPiece a)
      f (KPContActualSectorCotangentL2.restriction F ζ hζ U R P H a v)).trans ?_
    apply integral_congr_ae
    filter_upwards [hgf,
      KPContActualCotangentChartRestriction.resEuclidean_represented cover a v r hr]
      with y hy hz
    exact congrArg₂ (inner ℂ) hy.symm hz
  · intro a g hg he hLp
    let r := KPContActualCotangentChartZeroExtension.extendedSquareFamily a g hg he hLp
    refine ⟨KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r, rfl, ?_, ?_⟩
    · have hres := KPContActualCotangentChartRestriction.resEuclidean_represented
        cover a (KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r) r rfl
      filter_upwards [hres] with y hy
      exact hy.trans (congrArg (KPContActualCotangentChartRestriction.coefficientReindex (F := F))
        (KPContActualCotangentChartZeroExtension.extendedFields_source a g hg he y))
    · exact KPContActualCotangentChartZeroExtension.extendedFields_zero_off a g
  · intro a f K hK hKa hfK hc he
    refine ⟨KPContActualCotangentChartZeroExtension.compact_continuous_memLp
      a f K hK hKa hfK hc, ?_⟩
    obtain ⟨qf, r, hqf, hr, hcoef, hsupp, hcont⟩ :=
      KPContActualCotangentChartZeroExtension.compact_continuous_extension
        cover a f K hK hKa hfK hc he
    refine ⟨qf, r, hqf, ?_, hcoef, hsupp, hcont⟩
    change KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r =
      KPContActualCotangentChartZeroExtension.ext cover a
        ((KPContActualCotangentChartRestriction.reindexQ a).symm
          (KPContActualCotangentChartRestriction.reindexQ a qf))
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hr
  · intro i a b ψ x hx v w
    exact KPContCotangentActualGenuineTwistIsotropy.T_inner ψ x hx v w
  · intro a x hx v
    exact KPContCotangentActualGenuineTwistIsotropy.mem_Fixed_iff a x hx v
  · intro a x hx ε hε hχ
    exact KPContCotangentActualGenuineTwistIsotropy.Fixed_eq_bot_of_central_phase a ε hε hχ x hx

end DedekindZetaZeroFree

end

end
