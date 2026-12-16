-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0549
public import DZ436.P0274
public import DZ436.P0442
public import DZ436.P0545
public import DZ436.P0515
public import DZ436.P0366
public import DZ436.P0481
public import DZ436.P0572
public import DZ436.P0362
public import DZ436.P0370
public import DZ436.P0519
public import DZ436.P0407
public import DZ436.P0468
public import DZ436.P0394
public import DZ436.P0395
public import DZ436.P0526
public import DZ436.P0556
public import DZ436.P0254
public import DZ436.P0567
public import DZ436.P0279
public import DZ436.P0323

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.RadialJetRegularity
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem branch_measurable {Q : AdmissibleFlatSources R} (P : Packet R Q) (v : R.A.UnitQuotient) :
    Measurable (P.branch v) := by
  let D := R.probe.correction
  have hc : Continuous (R.A.correctionLS D.Λ D.G D.η_id) := by
    unfold SArithmeticData.correctionLS SArithmeticData.ideleSInverseProduct
    have hθ := SArithmeticData.CorrectionAssembly.correctionTheta_continuous R.A
      D.Λ D.G D.η_id D.Λ_continuous D.G_continuous D.eta_continuous
    apply Continuous.mul
    · apply continuous_finsetProd
      intro w hw
      exact (hθ.comp ((SArithmeticData.CorrectionTopology.infinite_embedding_continuous w).comp
        ((continuous_apply w).comp continuous_fst))).inv
    · apply continuous_finsetProd
      intro p hp
      exact (hθ.comp ((SArithmeticData.CorrectionTopology.finite_embedding_continuous p.val).comp
        ((continuous_apply p).comp continuous_snd))).inv
  have hh := finiteClass_measurable R (fun q => R.σ
    ((D.H (QuotientGroup.mk' R.A.sixthPowers
      (R.A.diagonal (R.probe.unitReps.representative v).val)) q : Fˣ) : F))
  have hh' : Measurable (fun y : R.A.G => R.σ
      ((R.A.H_S (R.A.diagonal (R.probe.unitReps.representative v).val) y : Fˣ) : F)) := by
    simpa only [D.H_actual] using hh
  have h := (continuous_subtype_val.comp hc).measurable.mul hh'
  have he : P.branch v = (fun y : R.A.G =>
      (R.A.correctionLS D.Λ D.G D.η_id y : ℂ) *
      R.σ ((R.A.H_S (R.A.diagonal (R.probe.unitReps.representative v).val) y : Fˣ) : F)) :=
    funext (P.branch_global v)
  rw [he]
  exact h

theorem sheet_radial_contDiff {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (P : Packet R Q) (v : R.A.UnitQuotient) (κ : R.A.V) (y : R.A.G1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => T.sheetIntegrand P v κ
      (y.val * R.A.radialSection (Real.exp t) (Real.exp_pos t))) := by
  have hs := (fourier_chart_contDiffOn T v (diagonal R y.val)
    (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)).comp
      ((uniformCoordinates_smooth R).contDiffOn (s := Set.univ))
      (fun t _ => uniformCoordinates_mem R t)
  rw [contDiffOn_univ] at hs
  have he : (fun t => T.sheetIntegrand P v κ
      (y.val * R.A.radialSection (Real.exp t) (Real.exp_pos t))) =
      (fun t => sheetPhase R κ y.val * P.branch v y.val * fourier R Q.dq (T.theta v)
        (diagonal R y.val * archChart F R.A.zeta12 R.A.primitive_zeta12 (uniformCoordinates R t) *
          KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)) := by
    funext t
    change sheetPhase R κ _ * P.branch v _ * _ = _
    rw [sheetPhase_uniform_radial, branch_uniform_radial, diagonal_uniform_radial]
  rw [he]
  exact contDiff_const.mul hs

theorem sheet_radial_measurable {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (P : Packet R Q) (v : R.A.UnitQuotient) (κ : R.A.V) :
    letI : MeasurableSpace R.A.G1 := borel _
    Measurable (fun p : R.A.G1 × ℝ => T.sheetIntegrand P v κ
      (p.1.val * R.A.radialSection (Real.exp p.2) (Real.exp_pos p.2))) := by
  letI : MeasurableSpace R.A.G1 := borel _
  letI : BorelSpace R.A.G1 := ⟨rfl⟩
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completion := fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (R.A.complex_place w)).toHomeomorph.secondCountableTopology
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completionˣ :=
    fun w => Units.isEmbedding_val₀.secondCountableTopology
  letI : ∀ p : R.A.Sf, SecondCountableTopology (p.val.adicCompletion F)ˣ :=
    fun p => Units.isEmbedding_val₀.secondCountableTopology
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  have hr : Continuous (fun t : ℝ => R.A.radialSection (Real.exp t) (Real.exp_pos t)) :=
    R.A.continuous_radialSection.comp (Real.continuous_exp.subtype_mk Real.exp_pos)
  have hy : Continuous (fun p : R.A.G1 × ℝ =>
      p.1.val * R.A.radialSection (Real.exp p.2) (Real.exp_pos p.2)) :=
    (continuous_subtype_val.comp continuous_fst).mul (hr.comp continuous_snd)
  have hp : Measurable (fun p : R.A.G1 × ℝ => sheetPhase R κ
      (p.1.val * R.A.radialSection (Real.exp p.2) (Real.exp_pos p.2))) :=
    (sheetPhase_measurable R κ).comp hy.measurable
  have hb : Measurable (fun p : R.A.G1 × ℝ => P.branch v
      (p.1.val * R.A.radialSection (Real.exp p.2) (Real.exp_pos p.2))) :=
    (branch_measurable R P v).comp hy.measurable
  have hf : Continuous (fun p : R.A.G1 × ℝ => fourier R Q.dq (T.theta v)
      (diagonal R (p.1.val * R.A.radialSection (Real.exp p.2) (Real.exp_pos p.2)) *
        KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)) :=
    (fourier_continuous T v).comp (((diagonal_continuous R).comp hy).mul continuous_const)
  exact (hp.mul hb).mul hf.measurable

theorem sheet_radial_jets_aestronglyMeasurable {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (P : Packet R Q) (v : R.A.UnitQuotient) (κ : R.A.V) (j : ℕ) (hj : j ≤ 2) (u : ℝ) :
    letI : MeasurableSpace R.A.G1 := borel _
    AEStronglyMeasurable (fun y : R.A.G1 => iteratedDeriv j
      (fun t => T.sheetIntegrand P v κ
        (y.val * R.A.radialSection (Real.exp t) (Real.exp_pos t))) u) R.probe.domain.measure := by
  letI : MeasurableSpace R.A.G1 := borel _
  have hm := SourceSheet.Differentiation.ParameterDerivatives.iterated_two_measurable_of_measurable
    (fun (y : R.A.G1) t => T.sheetIntegrand P v κ
      (y.val * R.A.radialSection (Real.exp t) (Real.exp_pos t)))
    (sheet_radial_measurable R T P v κ)
    (fun y => (sheet_radial_contDiff R T P v κ y).of_le (by simp)) j hj
  exact (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.RadialJetsAndLocalNorms
section








noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def radialSheetIntegrand (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)
    (v : R.A.UnitQuotient) (κ : R.A.V) (u : ℝ) (y : R.A.G1) : ℂ :=
  C.realization.sheetIntegrand C.packet v κ
    (y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u))

theorem radial_sheet_integrand_regular (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) :
    (∀ v κ y, ContDiff ℝ 2 (fun u => radialSheetIntegrand R C v κ u y)) ∧
    (∀ v κ (j : ℕ), j ≤ 2 → ∀ u : ℝ,
      letI : MeasurableSpace R.A.G1 := borel _;
      AEStronglyMeasurable (fun y : R.A.G1 =>
        iteratedDeriv j (fun t => radialSheetIntegrand R C v κ t y) u)
        R.probe.domain.measure) := by
  constructor
  · intro v κ y
    exact (SheetRescaling.sheet_radial_contDiff R C.realization C.packet v κ y).of_le (by simp)
  · intro v κ j hj u
    exact SheetRescaling.sheet_radial_jets_aestronglyMeasurable R C.realization C.packet v κ j hj u

def normalizedLocalWeylValue (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) (v : R.A.UnitQuotient)
    (p : KPHilbert.Place F) (z : (KPHilbert.Completion F p)ˣ) : ℂ :=
  fourier R C.sources.dq (C.realization.theta v)
    (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
      (KPRationalAdelicSplitting.localIdele F p z) *
      KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 p
          (KPRationalAdelicSplitting.WCoordinates F R.A.zeta12 R.A.primitive_zeta12 p))) /
    fourier R C.sources.dq (C.realization.theta v) 1

theorem first_root_forward_period_ne_zero (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) (v : R.A.UnitQuotient) :
    fourier R C.sources.dq (C.realization.theta v) 1 ≠ 0 := by
  have hd : diagonal R 1 = 1 := by
    have ha : KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 1 = 1 := by
      apply RestrictedProduct.ext
      intro p
      simp [KPRationalAdelicSplitting.ATuple, KPRationalAdelicSplitting.ACoordinates]
    simp [diagonal, localIdele, KPRationalAdelicSplitting.localIdele,
      KPRationalAdelicSplitting.pglA, KPRationalAdelicSplitting.A, ha]
  have hf := C.forward v 1
  rw [hd] at hf
  rw [hf]
  exact C.packet.forwardProfile_one_ne_zero v

def localWeylArchJet (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) (v : R.A.UnitQuotient)
    (w : InfinitePlace F) (j : ℕ) (z : w.Completionˣ) : ℂ :=
  iteratedDeriv j (fun t : ℝ => normalizedLocalWeylValue R C v (Sum.inl w)
    (z * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) 0

def sheetProductPowerMajorant (R : PrincipalMellin.ActualRecipe S η)
    (M A : ℝ) (y : R.A.G) : ℝ :=
  (∏ p : R.A.Sf,
    ThetaRawSheetEnvelope.WeightedWhittakerSheets.finitePowerMajorant M
      ‖(y.2 p : p.val.adicCompletion F)‖) *
    ∏ w : InfinitePlace F,
      ThetaRawSheetEnvelope.WeightedWhittakerSheets.archPowerMajorant A
        (‖(y.1 w : w.Completion)‖ ^ 2)

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.LogJetTransport
section







noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField MeasureTheory KPCplxRotatedRapidDecay
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def selectedComplexWeyl (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) (v : R.A.UnitQuotient)
    (w : InfinitePlace F) (z : ℂˣ) : ℂ :=
  ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
    (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (R.A.complex_place w)).symm.toMonoidHom z)

theorem archJet_complex_transport (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) (v : R.A.UnitQuotient)
    (w : InfinitePlace F) (j : ℕ) (z : w.Completionˣ) :
    ThetaExpansion.localWeylArchJet R C v w j z =
      ((InfinitePlace.nrComplexPlaces F : ℝ)⁻¹ : ℂ) ^ j *
        ((logarithmicDerivative^[j]) (selectedComplexWeyl R C v w))
          (Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom z) := by
  have hmap (z : w.Completionˣ) :
      Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (R.A.complex_place w)).symm.toMonoidHom
        (Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom z) = z := by
    apply Units.ext
    change (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (R.A.complex_place w)).symm
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w))
        (z : w.Completion)) = (z : w.Completion)
    exact RingEquiv.symm_apply_apply _ _
  have heq (t : ℝ) :
      ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
        (z * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w) =
      selectedComplexWeyl R C v w
        (logarithmicRadialFlow (t / (InfinitePlace.nrComplexPlaces F : ℝ))
          (Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom z)) := by
    rw [← SArithmeticData.radialSection_complex_flow R.A w t z]
    unfold selectedComplexWeyl
    rw [hmap]
  unfold ThetaExpansion.localWeylArchJet
  simp_rw [heq]
  exact iteratedDeriv_logarithmicRadialFlow_div _ _ j _

lemma archJet_norm_le_complex_jet (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) (v : R.A.UnitQuotient)
    (w : InfinitePlace F) (j : ℕ) (z : w.Completionˣ) :
    ‖ThetaExpansion.localWeylArchJet R C v w j z‖ ≤
      ‖((logarithmicDerivative^[j]) (selectedComplexWeyl R C v w))
        (Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom z)‖ := by
  have hr : (1 : ℝ) ≤ InfinitePlace.nrComplexPlaces F := by
    exact_mod_cast R.A.nrComplexPlaces_pos
  rw [archJet_complex_transport, norm_mul, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith :
      0 ≤ (InfinitePlace.nrComplexPlaces F : ℝ))]
  have hi : (InfinitePlace.nrComplexPlaces F : ℝ)⁻¹ ≤ 1 :=
    (inv_le_one₀ (by linarith : 0 < (InfinitePlace.nrComplexPlaces F : ℝ))).mpr hr
  have hp : (InfinitePlace.nrComplexPlaces F : ℝ)⁻¹ ^ j ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (by linarith)) hi
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (one_mul _)

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.FrozenTensor
section






noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)

structure FrozenTensor (v : R.A.UnitQuotient) where
  level : RestrictedTensorSimple.Level C.factorization.bad
  component : ∀ p : level.val, actualLocal R C.factorization.finiteData p
  frozen : level.val = C.factorization.bad
  selected : C.factorization.selected v =
    RestrictedTensorSimple.stageInclusion _ C.factorization.references C.factorization.bad level
      (PiTensorProduct.tprod ℂ component)

def frozenTensor (v : R.A.UnitQuotient) : FrozenTensor R C v :=
  let s := (C.factorization.selected_frozen_stage v).choose
  let x := (C.factorization.selected_frozen_stage v).choose_spec.choose
  ⟨s, x, (C.factorization.selected_frozen_stage v).choose_spec.choose_spec.1,
    (C.factorization.selected_frozen_stage v).choose_spec.choose_spec.2⟩

variable {R C}

theorem FrozenTensor.function_eq {v : R.A.UnitQuotient} (X : FrozenTensor R C v) :
    C.factorization.coreMap
      (RestrictedTensorSimple.stageInclusion _ C.factorization.references C.factorization.bad
        X.level (PiTensorProduct.tprod ℂ X.component)) = C.realization.theta v := by
  rw [← X.selected]
  exact C.factorization.selected_eq v

theorem FrozenTensor.forward_exact {v : R.A.UnitQuotient} (X : FrozenTensor R C v) :
    fourier R C.sources.dq (C.realization.theta v) 1 =
      ∏ p : X.level.val, C.factorization.ell p (X.component p) := by
  rw [← X.function_eq]
  exact C.factorization.product_exact X.level X.component

theorem FrozenTensor.local_forward_ne_zero {v : R.A.UnitQuotient}
    (X : FrozenTensor R C v) (p : X.level.val) :
    C.factorization.ell p (X.component p) ≠ 0 := by
  have hn : (∏ p : X.level.val, C.factorization.ell p (X.component p)) ≠ 0 := by
    rw [← X.forward_exact]
    exact ThetaExpansion.first_root_forward_period_ne_zero R C v
  exact (Finset.prod_ne_zero_iff.mp hn) p (Finset.mem_univ p)

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.NormalizedFiniteWeylPeriods
section






noncomputable section
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)

theorem finite_translate_period
    (s : RestrictedTensorSimple.Level C.factorization.bad)
    (x : ∀ p : s.val, actualLocal R C.factorization.finiteData p)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    fourier R C.sources.dq
      (C.factorization.coreMap (RestrictedTensorSimple.stageInclusion _
        C.factorization.references C.factorization.bad s (PiTensorProduct.tprod ℂ x)))
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12
          (Sum.inr q) a)) =
    ∏ p : s.val, C.factorization.ell p
      (Function.update x ⟨Sum.inr q, hq⟩
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
          R.A.primitive_zeta12 q (C.factorization.finiteData q).inducing
          (C.factorization.finiteData q).inducing.polarization
          (C.factorization.finiteData q).haar (C.factorization.finiteData q).haar_integer
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
          (x ⟨Sum.inr q, hq⟩)) p) := by
  rw [← C.factorization.product_exact s]
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards [] with t
  rw [C.factorization.finite_intertwining q a s hq x]
  simp only [mul_one]

theorem selected_tensor_nonzero (v : R.A.UnitQuotient)
    (s : RestrictedTensorSimple.Level C.factorization.bad)
    (x : ∀ p : s.val, actualLocal R C.factorization.finiteData p)
    (hx : C.factorization.selected v = RestrictedTensorSimple.stageInclusion _
      C.factorization.references C.factorization.bad s (PiTensorProduct.tprod ℂ x)) :
    ∀ p : s.val, C.factorization.ell p (x p) ≠ 0 := by
  have h := ThetaExpansion.first_root_forward_period_ne_zero R C v
  rw [← C.factorization.selected_eq v, hx, C.factorization.product_exact] at h
  exact fun p => (Finset.prod_ne_zero_iff.mp h) p (Finset.mem_univ p)

theorem normalized_update_product {I : Type*} [Fintype I]
    (f : I → ℂ) (i : I) (b : ℂ) (hf : ∀ j, f j ≠ 0) :
    (∏ j, Function.update f i b j) / (∏ j, f j) = b / f i := by
  classical
  rw [Finset.prod_update_of_mem (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, f j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hf j)
  simp only [Finset.sdiff_singleton_eq_erase]
  field_simp

theorem selected_finite_ratio (v : R.A.UnitQuotient)
    (s : RestrictedTensorSimple.Level C.factorization.bad)
    (x : ∀ p : s.val, actualLocal R C.factorization.finiteData p)
    (hx : C.factorization.selected v = RestrictedTensorSimple.stageInclusion _
      C.factorization.references C.factorization.bad s (PiTensorProduct.tprod ℂ x))
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    fourier R C.sources.dq (C.realization.theta v)
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12
          (Sum.inr q) a)) /
      fourier R C.sources.dq (C.realization.theta v) 1 =
    C.factorization.ell (Sum.inr q)
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
        R.A.primitive_zeta12 q (C.factorization.finiteData q).inducing
        (C.factorization.finiteData q).inducing.polarization
        (C.factorization.finiteData q).haar (C.factorization.finiteData q).haar_integer
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
        (x ⟨Sum.inr q, hq⟩)) /
      C.factorization.ell (Sum.inr q) (x ⟨Sum.inr q, hq⟩) := by
  have hn := selected_tensor_nonzero R C v s x hx
  rw [← C.factorization.selected_eq v, hx, finite_translate_period,
    C.factorization.product_exact]
  have hu : (fun p : s.val => C.factorization.ell p
      (Function.update x ⟨Sum.inr q, hq⟩
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
          R.A.primitive_zeta12 q (C.factorization.finiteData q).inducing
          (C.factorization.finiteData q).inducing.polarization
          (C.factorization.finiteData q).haar (C.factorization.finiteData q).haar_integer
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
          (x ⟨Sum.inr q, hq⟩)) p)) =
      Function.update (fun p : s.val => C.factorization.ell p (x p)) ⟨Sum.inr q, hq⟩
        (C.factorization.ell (Sum.inr q)
          (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
            R.A.primitive_zeta12 q (C.factorization.finiteData q).inducing
            (C.factorization.finiteData q).inducing.polarization
            (C.factorization.finiteData q).haar (C.factorization.finiteData q).haar_integer
            (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
            (x ⟨Sum.inr q, hq⟩))) := by
    funext p
    by_cases hp : p = ⟨Sum.inr q, hq⟩
    · subst p; simp
    · simp [Function.update_of_ne hp]
  rw [hu]
  convert normalized_update_product (fun p : s.val => C.factorization.ell p (x p))
    ⟨Sum.inr q, hq⟩
    (C.factorization.ell (Sum.inr q)
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
        R.A.primitive_zeta12 q (C.factorization.finiteData q).inducing
        (C.factorization.finiteData q).inducing.polarization
        (C.factorization.finiteData q).haar (C.factorization.finiteData q).haar_integer
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
        (x ⟨Sum.inr q, hq⟩))) hn using 1
  · congr 1
    apply Finset.prod_congr
    · ext p; simp
    · intro p hp
      by_cases he : p = ⟨Sum.inr q, hq⟩
      · subst p; simp
      · simp only [Function.update_apply]
        split_ifs with h <;> simp_all
  · exact hq

theorem dependent_prod_update {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
    (f : ∀ i, V i → ℂ) (x : ∀ i, V i) (i : I) (b : V i) :
    (∏ j, f j (Function.update x i b j)) =
      f i b * ∏ j ∈ Finset.univ.erase i, f j (x j) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => f j (Function.update x i b j)) (Finset.mem_univ i)]
  rw [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact congrArg (f j) (Function.update_of_ne (Finset.mem_erase.mp hj).1 b x)

theorem localWeylValue_eq (v : R.A.UnitQuotient)
    (s : RestrictedTensorSimple.Level C.factorization.bad)
    (x : ∀ p : s.val, actualLocal R C.factorization.finiteData p)
    (hx : C.factorization.selected v = RestrictedTensorSimple.stageInclusion _
      C.factorization.references C.factorization.bad s (PiTensorProduct.tprod ℂ x))
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val) (z : (q.adicCompletion F)ˣ) :
    ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr q) z =
    C.factorization.ell (Sum.inr q)
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
        R.A.primitive_zeta12 q (C.factorization.finiteData q).inducing
        (C.factorization.finiteData q).inducing.polarization
        (C.factorization.finiteData q).haar (C.factorization.finiteData q).haar_integer
        (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) z *
          KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
        (x ⟨Sum.inr q, hq⟩)) /
      C.factorization.ell (Sum.inr q) (x ⟨Sum.inr q, hq⟩) := by
  have ha := KPRationalAdelicSplitting.A_local F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) z
  unfold ThetaExpansion.normalizedLocalWeylValue KPRationalAdelicSplitting.pglA
  rw [ha, ← map_mul, ← map_mul]
  have h := selected_finite_ratio R C v s x hx q hq
    (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) z *
      KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
  simpa only [map_mul, KPRationalAdelicSplitting.WCoordinates,
    KPPGLLocalCover.A, KPPGLLocalCover.W] using h

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.CompactPeriod
section






noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {N : TraceHaarTransport R} {C : JointDigitDescentSources R N}

lemma FrozenTensor.arch_mem {v : R.A.UnitQuotient} (X : FrozenTensor R C v)
    (w : InfinitePlace F) : Sum.inl w ∈ X.level.val := by
  rw [X.frozen, C.factorization.bad_exact]
  exact Or.inl ⟨w, rfl⟩

def FrozenTensor.compactUpdate {v : R.A.UnitQuotient} (X : FrozenTensor R C v)
    (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2) :
    ∀ p : X.level.val, actualLocal R C.factorization.finiteData p :=
  Function.update X.component ⟨Sum.inl w, X.arch_mem w⟩
    (KPGlobalResidualConstruction.complexCoreSU2Action k
      (X.component ⟨Sum.inl w, X.arch_mem w⟩))

lemma FrozenTensor.compact_function {v : R.A.UnitQuotient} (X : FrozenTensor R C v)
    (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2) (g : Group R) :
    C.factorization.coreMap
      (RestrictedTensorSimple.stageInclusion _ C.factorization.references C.factorization.bad
        X.level (PiTensorProduct.tprod ℂ (X.compactUpdate w k))) g =
      C.realization.theta v
        (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k) := by
  rw [FrozenTensor.compactUpdate, C.factorization.complex_intertwining, X.function_eq]

lemma FrozenTensor.compact_period_integrable {v : R.A.UnitQuotient}
    (X : FrozenTensor R C v) (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2) :
    Integrable (fun t => C.realization.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out t) *
        KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k) *
        star (adelicTraceQuotientCharacter F t : ℂ)) C.sources.dq :=
  C.factorization.period_integrable v _

lemma FrozenTensor.compact_period_exact {v : R.A.UnitQuotient}
    (X : FrozenTensor R C v) (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2) :
    MomentSources.fourier R C.sources.dq (C.realization.theta v)
      (KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k) =
      ∏ p : X.level.val, C.factorization.ell p (X.compactUpdate w k p) := by
  have hi := X.compact_period_integrable w k
  rw [← C.factorization.product_exact X.level (X.compactUpdate w k)]
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [mul_one, X.compact_function]

theorem FrozenTensor.compact_normalized_single {v : R.A.UnitQuotient}
    (X : FrozenTensor R C v) (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2) :
    MomentSources.fourier R C.sources.dq (C.realization.theta v)
        (KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k) /
      MomentSources.fourier R C.sources.dq (C.realization.theta v) 1 =
      C.factorization.ell (Sum.inl w) (X.compactUpdate w k ⟨Sum.inl w, X.arch_mem w⟩) /
        C.factorization.ell (Sum.inl w) (X.component ⟨Sum.inl w, X.arch_mem w⟩) := by
  rw [X.compact_period_exact, X.forward_exact, ← Finset.prod_div_distrib]
  exact Finset.prod_eq_single (s := Finset.univ)
    (f := fun p : X.level.val => C.factorization.ell p (X.compactUpdate w k p) /
      C.factorization.ell p (X.component p)) ⟨Sum.inl w, X.arch_mem w⟩ (by
      intro p _ hp
      rw [FrozenTensor.compactUpdate, Function.update_of_ne hp]
      exact div_self (X.local_forward_ne_zero p)) (by simp)

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.FinitePeriod
section






noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {N : TraceHaarTransport R} {C : JointDigitDescentSources R N}

def finiteLift (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) : Group R :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)

theorem FrozenTensor.finite_mem {v : R.A.UnitQuotient} (X : FrozenTensor R C v)
    (q : R.A.Sf) : Sum.inr q.val ∈ X.level.val := by
  rw [X.frozen, C.factorization.bad_exact]
  exact Or.inr ⟨q.val, rfl, q.property⟩

def FrozenTensor.finiteUpdate {v : R.A.UnitQuotient} (X : FrozenTensor R C v)
    (q : R.A.Sf)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val)) :
    ∀ p : X.level.val, actualLocal R C.factorization.finiteData p :=
  Function.update X.component ⟨Sum.inr q.val, X.finite_mem q⟩
    (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
      q.val (C.factorization.finiteData q.val).inducing
      (C.factorization.finiteData q.val).inducing.polarization
      (C.factorization.finiteData q.val).haar (C.factorization.finiteData q.val).haar_integer
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) a)
      (X.component ⟨Sum.inr q.val, X.finite_mem q⟩))

theorem FrozenTensor.finite_function {v : R.A.UnitQuotient} (X : FrozenTensor R C v)
    (q : R.A.Sf)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val))
    (g : Group R) :
    C.factorization.coreMap
      (RestrictedTensorSimple.stageInclusion _ C.factorization.references C.factorization.bad
        X.level (PiTensorProduct.tprod ℂ (X.finiteUpdate q a))) g =
      C.realization.theta v (g * finiteLift q.val a) := by
  rw [FrozenTensor.finiteUpdate, C.factorization.finite_intertwining]
  rw [X.function_eq]
  rfl

theorem FrozenTensor.finite_period_integrable {v : R.A.UnitQuotient}
    (X : FrozenTensor R C v) (q : R.A.Sf)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val)) :
    Integrable (fun t => C.realization.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out t) *
        finiteLift q.val a) * star (adelicTraceQuotientCharacter F t : ℂ)) C.sources.dq :=
  C.factorization.period_integrable v (finiteLift q.val a)

theorem FrozenTensor.finite_period_exact {v : R.A.UnitQuotient}
    (X : FrozenTensor R C v) (q : R.A.Sf)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val)) :
    fourier R C.sources.dq (C.realization.theta v) (finiteLift q.val a) =
      ∏ p : X.level.val, C.factorization.ell p (X.finiteUpdate q a p) := by
  have hi := X.finite_period_integrable q a
  rw [← C.factorization.product_exact X.level (X.finiteUpdate q a)]
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [mul_one, X.finite_function]

theorem FrozenTensor.finite_normalized_product {v : R.A.UnitQuotient}
    (X : FrozenTensor R C v) (q : R.A.Sf)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val)) :
    fourier R C.sources.dq (C.realization.theta v) (finiteLift q.val a) /
        fourier R C.sources.dq (C.realization.theta v) 1 =
      ∏ p : X.level.val,
        C.factorization.ell p (X.finiteUpdate q a p) /
          C.factorization.ell p (X.component p) := by
  rw [X.finite_period_exact, X.forward_exact, Finset.prod_div_distrib]

theorem FrozenTensor.finite_normalized_single {v : R.A.UnitQuotient}
    (X : FrozenTensor R C v) (q : R.A.Sf)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val)) :
    fourier R C.sources.dq (C.realization.theta v) (finiteLift q.val a) /
        fourier R C.sources.dq (C.realization.theta v) 1 =
      C.factorization.ell (Sum.inr q.val)
        (X.finiteUpdate q a ⟨Sum.inr q.val, X.finite_mem q⟩) /
          C.factorization.ell (Sum.inr q.val)
            (X.component ⟨Sum.inr q.val, X.finite_mem q⟩) := by
  rw [X.finite_normalized_product]
  exact Finset.prod_eq_single (s := Finset.univ)
    (f := fun p : X.level.val => C.factorization.ell p (X.finiteUpdate q a p) /
      C.factorization.ell p (X.component p)) ⟨Sum.inr q.val, X.finite_mem q⟩ (by
      intro p _ hp
      rw [FrozenTensor.finiteUpdate, Function.update_of_ne hp]
      exact div_self (X.local_forward_ne_zero p)) (by simp)

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.SlotWord
section






noncomputable section
open scoped Classical
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

theorem independent_slot_word {I : Type*} [DecidableEq I] {V : I → Type*}
    {G : Type*} [Group G] {E : Type*}
    (T : (∀ i, V i) → G → E) (L : ∀ i, V i → V i) (a : I → G)
    (h : ∀ i x g, T (Function.update x i (L i (x i))) g = T x (g * a i))
    (l : List I) (hl : l.Nodup) (x : ∀ i, V i) (g : G) :
    T (fun i => if i ∈ l then L i (x i) else x i) g =
      T x (g * (l.reverse.map a).prod) := by
  induction l generalizing x g with
  | nil => simp
  | cons i l ih =>
    have hi : i ∉ l := (List.nodup_cons.mp hl).1
    have hl' := (List.nodup_cons.mp hl).2
    let y := Function.update x i (L i (x i))
    have he : (fun j => if j ∈ i :: l then L j (x j) else x j) =
        (fun j => if j ∈ l then L j (y j) else y j) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [y,hi]
      · simp [List.mem_cons, hj, y, Function.update_of_ne hj]
    rw [he, ih hl' y]
    change T (Function.update x i (L i (x i))) _ = _
    rw [h]
    simp only [List.reverse_cons, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, mul_assoc]

theorem list_single_product {I J : Type*} [DecidableEq I] [DecidableEq J]
    {G : J → Type*} [∀ j, Group (G j)] (e : I → J) (he : Function.Injective e)
    (a : ∀ i, G (e i)) (l : List I) (hl : l.Nodup) (i : I) :
    ((l.map (fun i => Pi.mulSingle (e i) (a i))).prod) (e i) =
      if i ∈ l then a i else 1 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    have hn := List.nodup_cons.mp hl
    by_cases hu : u = i
    · subst u
      have hz : (l.map (fun u => Pi.mulSingle (e u) (a u) (e i))).prod = 1 := by
        apply List.prod_eq_one
        intro b hb
        obtain ⟨u,hu,hb⟩ := List.mem_map.mp hb
        rw [← hb]
        apply Pi.mulSingle_eq_of_ne
        intro h
        have hui : u = i := he h.symm
        exact hn.1 (hui ▸ hu)
      simp only [List.map_cons,List.prod_cons,Pi.mul_apply,Pi.mulSingle_eq_same,
        List.mem_cons_self,ite_true]
      have heval : (l.map (fun u => Pi.mulSingle (e u) (a u))).prod (e i) =
          (l.map (fun u => Pi.mulSingle (e u) (a u) (e i))).prod := by
        exact (map_list_prod (Pi.evalMonoidHom G (e i)) _).trans (by simp only [List.map_map]; rfl)
      rw [heval,hz,mul_one]
    · simp only [List.map_cons,List.prod_cons,Pi.mul_apply,
        Pi.mulSingle_eq_of_ne (he.ne (Ne.symm hu)),one_mul,ih hn.2,List.mem_cons]
      simp only [Ne.symm hu, false_or]

theorem list_single_product_off {I J : Type*} [DecidableEq J] {G : J → Type*}
    [∀ j, Group (G j)] (e : I → J) (a : ∀ i, G (e i)) (l : List I)
    (j : J) (hj : ∀ i ∈ l, j ≠ e i) :
    ((l.map (fun i => Pi.mulSingle (e i) (a i))).prod) j = 1 := by
  change (Pi.evalMonoidHom G j) ((l.map (fun i => Pi.mulSingle (e i) (a i))).prod) = 1
  rw [map_list_prod]
  simp only [List.map_map]
  change (l.map (fun i => Pi.mulSingle (e i) (a i) j)).prod = 1
  apply List.prod_eq_one
  intro b hb
  obtain ⟨i,hi,hb⟩ := List.mem_map.mp hb
  rw [← hb]
  exact Pi.mulSingle_eq_of_ne (hj i hi) _

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.CompactTensorWord
section








noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField MeasureTheory KPAdelicCoverRestrictedProduct
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {N : TraceHaarTransport R} {C : JointDigitDescentSources R N}

def mixedRaw (k : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2)
    (a : ∀ q : KPFinitePlace F,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (p : KPHilbert.Place F) : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p :=
  match p with
  | Sum.inl w => KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
      (Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm.toRingHom
        (KPCplxCharacterHaar.complexSU2Embedding (k w)))
  | Sum.inr q => a q

def mixedAction (k : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2)
    (a : ∀ q : KPFinitePlace F,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (p : KPHilbert.Place F) : actualLocal R C.factorization.finiteData p →
      actualLocal R C.factorization.finiteData p :=
  match p with
  | Sum.inl w => KPGlobalResidualConstruction.complexCoreSU2Action (k w)
  | Sum.inr q => KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
      q (C.factorization.finiteData q).inducing (C.factorization.finiteData q).inducing.polarization
      (C.factorization.finiteData q).haar (C.factorization.finiteData q).haar_integer
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) (a q))

theorem mixed_intertwining (k : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2)
    (a : ∀ q : KPFinitePlace F,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (s : RestrictedTensorSimple.Level C.factorization.bad) (p : s.val)
    (x : ∀ p : s.val, actualLocal R C.factorization.finiteData p) (g : Group R) :
    C.factorization.coreMap (RestrictedTensorSimple.stageInclusion _ C.factorization.references
      C.factorization.bad s (PiTensorProduct.tprod ℂ
        (Function.update x p (mixedAction (C := C) k a p.val (x p))))) g =
    C.factorization.coreMap (RestrictedTensorSimple.stageInclusion _ C.factorization.references
      C.factorization.bad s (PiTensorProduct.tprod ℂ x))
      (g * scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (localInjection F R.A.zeta12 R.A.primitive_zeta12 p.val (mixedRaw (R := R) k a p.val))) := by
  rcases p with ⟨p,hp⟩
  cases p with
  | inl w => exact C.factorization.complex_intertwining w (k w) s hp x g
  | inr q => exact C.factorization.finite_intertwining q (a q) s hp x g

theorem FrozenTensor.mixed_word_exact {v : R.A.UnitQuotient} (X : FrozenTensor R C v)
    (k : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2)
    (a : ∀ q : KPFinitePlace F,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    fourier R C.sources.dq (C.realization.theta v)
      ((Finset.univ.toList.map (fun p : X.level.val =>
        scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (localInjection F R.A.zeta12 R.A.primitive_zeta12 p.val (mixedRaw (R := R) k a p.val)))).prod) =
      ∏ p : X.level.val, C.factorization.ell p (mixedAction (C := C) k a p.val (X.component p)) := by
  let T := fun x => C.factorization.coreMap (RestrictedTensorSimple.stageInclusion _
    C.factorization.references C.factorization.bad X.level (PiTensorProduct.tprod ℂ x))
  let L := fun p : X.level.val => mixedAction (C := C) k a p.val
  let A := fun p : X.level.val => scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (localInjection F R.A.zeta12 R.A.primitive_zeta12 p.val (mixedRaw (R := R) k a p.val))
  have ht (g : Group R) := independent_slot_word T L A
    (mixed_intertwining k a X.level) Finset.univ.toList.reverse
      (List.nodup_reverse.mpr (Finset.nodup_toList _)) X.component g
  simp only [List.mem_reverse,Finset.mem_toList,Finset.mem_univ,ite_true,List.reverse_reverse] at ht
  have hf : T (fun p => L p (X.component p)) =
      fun g => C.realization.theta v (g * (Finset.univ.toList.map A).prod) := by
    funext g
    rw [ht]
    exact congrFun X.function_eq _
  have hi := C.factorization.product_integrable X.level (fun p => L p (X.component p))
  rw [← C.factorization.product_exact X.level (fun p => L p (X.component p))]
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards with q
  rw [show C.factorization.coreMap (RestrictedTensorSimple.stageInclusion _
    C.factorization.references C.factorization.bad X.level
      (PiTensorProduct.tprod ℂ (fun p => L p (X.component p)))) = T (fun p => L p (X.component p)) from rfl,
    hf,mul_one]

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.ProductJets
section






noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open scoped Classical

def jetSum (f : ℝ → ℂ) (u : ℝ) : ℝ :=
  ∑ j : Fin 3, ‖iteratedDeriv j.val f u‖

lemma jetSum_nonneg (f : ℝ → ℂ) (u : ℝ) : 0 ≤ jetSum f u := by
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_jet_le (f : ℝ → ℂ) (u : ℝ) {j : ℕ} (hj : j ≤ 2) :
    ‖iteratedDeriv j f u‖ ≤ jetSum f u := by
  exact Finset.single_le_sum (fun a _ => norm_nonneg (iteratedDeriv a.val f u))
    (Finset.mem_univ (⟨j, by omega⟩ : Fin 3))

lemma norm_mul_jet_le (f g : ℝ → ℂ) (u A B : ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfj : ∀ j : ℕ, j ≤ 2 → ‖iteratedDeriv j f u‖ ≤ A)
    (hgj : ∀ j : ℕ, j ≤ 2 → ‖iteratedDeriv j g u‖ ≤ B)
    (j : ℕ) (hj : j ≤ 2) :
    ‖iteratedDeriv j (fun t => f t * g t) u‖ ≤ 4 * A * B := by
  have hb (k l : ℕ) (hk : k ≤ 2) (hl : l ≤ 2) :
      ‖iteratedDeriv k f u * iteratedDeriv l g u‖ ≤ A * B := by
    rw [norm_mul]
    exact mul_le_mul (hfj k hk) (hgj l hl) (norm_nonneg _) hA
  interval_cases j
  · simpa using (hb 0 0 (by omega) (by omega)).trans
      (show A * B ≤ 4 * A * B by nlinarith [mul_nonneg hA hB])
  · have he : iteratedDeriv 1 (fun t => f t * g t) u =
        iteratedDeriv 1 f u * iteratedDeriv 0 g u +
          iteratedDeriv 0 f u * iteratedDeriv 1 g u := by
      rw [iteratedDeriv_fun_mul (hf.of_le (by norm_num)).contDiffAt
        (hg.of_le (by norm_num)).contDiffAt]
      simp [Finset.sum_range_succ]
      ring
    rw [he]
    have ht := norm_add_le (iteratedDeriv 1 f u * iteratedDeriv 0 g u)
      (iteratedDeriv 0 f u * iteratedDeriv 1 g u)
    nlinarith [hb 1 0 (by omega) (by omega), hb 0 1 (by omega) (by omega), mul_nonneg hA hB]
  · have he : iteratedDeriv 2 (fun t => f t * g t) u =
        iteratedDeriv 2 f u * iteratedDeriv 0 g u +
          2 * (iteratedDeriv 1 f u * iteratedDeriv 1 g u) +
            iteratedDeriv 0 f u * iteratedDeriv 2 g u := by
      rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]
      simp [Finset.sum_range_succ]
      ring
    rw [he]
    have ht := (norm_add_le
      (iteratedDeriv 2 f u * iteratedDeriv 0 g u +
        2 * (iteratedDeriv 1 f u * iteratedDeriv 1 g u))
      (iteratedDeriv 0 f u * iteratedDeriv 2 g u)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    have hn : ‖(2 : ℂ) * (iteratedDeriv 1 f u * iteratedDeriv 1 g u)‖ =
        2 * ‖iteratedDeriv 1 f u * iteratedDeriv 1 g u‖ := by
      rw [norm_mul]; norm_num
    rw [hn] at ht
    nlinarith [hb 2 0 (by omega) (by omega), hb 1 1 (by omega) (by omega),
      hb 0 2 (by omega) (by omega)]

theorem norm_prod_jet_le {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (u : ℝ) (j : ℕ) (hj : j ≤ 2) :
    ‖iteratedDeriv j (fun t => ∏ i ∈ s, f i t) u‖ ≤
      4 ^ s.card * ∏ i ∈ s, jetSum (f i) u := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    interval_cases j <;> simp [iteratedDeriv_succ]
  | @insert a s ha ih =>
    have hfs : ContDiff ℝ 2 (fun t => ∏ i ∈ s, f i t) := by
      exact contDiff_prod (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hn : 0 ≤ 4 ^ s.card * ∏ i ∈ s, jetSum (f i) u :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => jetSum_nonneg (f i) u)
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hb := norm_mul_jet_le (f a) (fun t => ∏ i ∈ s, f i t) u
      (jetSum (f a) u) (4 ^ s.card * ∏ i ∈ s, jetSum (f i) u)
      (hf a (Finset.mem_insert_self _ _)) hfs (jetSum_nonneg (f a) u) hn
      (fun k hk => norm_jet_le (f a) u hk)
      (fun k hk => ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) k hk) j hj
    exact hb.trans_eq (by rw [pow_succ]; ring)

theorem norm_uniform_product_jet_le {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (u : ℝ) (j : ℕ) (hj : j ≤ 2) :
    ‖iteratedDeriv j (fun t => ∏ i, f i t) u‖ ≤
      4 ^ Fintype.card ι * ∑ a : ι → Fin 3, ∏ i, ‖iteratedDeriv (a i).val (f i) u‖ := by
  have h := norm_prod_jet_le Finset.univ f (fun i _ => hf i) u j hj
  simpa only [Finset.card_univ, jetSum, Fintype.prod_sum] using h

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.Normalization
section






noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)

lemma diagonal_one : diagonal R 1 = 1 := by
  have ha : KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 1 = 1 := by
    apply RestrictedProduct.ext
    intro p
    simp [KPRationalAdelicSplitting.ATuple, KPRationalAdelicSplitting.ACoordinates]
  simp [diagonal, MomentSources.localIdele, KPRationalAdelicSplitting.localIdele,
    KPRationalAdelicSplitting.pglA, KPRationalAdelicSplitting.A, ha]

theorem forward_period_value (v : R.A.UnitQuotient) :
    MomentSources.fourier R C.sources.dq (C.realization.theta v) 1 =
      (KThird (4 * Real.pi) : ℂ) ^ Fintype.card (InfinitePlace F) := by
  have hf := C.forward v 1
  rw [diagonal_one] at hf
  rw [hf]
  unfold Packet.forwardProfile
  have hcut : ∀ p : R.A.Sf, (1 : R.A.G).2 p ∈ C.packet.cutoff p :=
    fun p => (C.packet.cutoff p).one_mem
  rw [if_pos hcut]
  simp [Packet.scale, DHCubic.angular]

theorem forward_scalar_pos :
    0 < KThird (4 * Real.pi) ^ Fintype.card (InfinitePlace F) := by
  exact pow_pos (KThird_pos _ (by positivity)) _

theorem forward_period_norm (v : R.A.UnitQuotient) :
    ‖MomentSources.fourier R C.sources.dq (C.realization.theta v) 1‖ =
      KThird (4 * Real.pi) ^ Fintype.card (InfinitePlace F) := by
  rw [forward_period_value, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (KThird_pos _ (by positivity))]

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.RadialPhase
section






set_option synthInstance.maxHeartbeats 160000

noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)

lemma class_eq_one_of_finite_eq_one (z : R.A.G) (hz : ∀ p : R.A.Sf, z.2 p = 1) :
    QuotientGroup.mk' R.A.sixthPowers z = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  choose r hr using (fun w : InfinitePlace F =>
    R.A.infinite_unit_isPower w 6 (Or.inr (Or.inr rfl)) (z.1 w))
  refine ⟨(r, 1), ?_⟩
  apply Prod.ext
  · funext w
    exact hr w
  · funext p
    simpa using (hz p).symm

lemma uniform_class (u : ℝ) :
    QuotientGroup.mk' R.A.sixthPowers
      (R.A.radialSection (Real.exp u) (Real.exp_pos u)) = 1 := by
  exact class_eq_one_of_finite_eq_one R _ (fun p => by simp [SArithmeticData.radialSection])

lemma uniform_branch (v : R.A.UnitQuotient) (u : ℝ) :
    C.packet.branch v (R.A.radialSection (Real.exp u) (Real.exp_pos u)) = 1 := by
  rw [C.packet.branch_exact v _ (fun p => by
    simpa [SArithmeticData.radialSection] using (C.packet.cutoff p).one_mem)]
  apply Finset.prod_eq_one
  intro w _
  have hp : 0 < (Real.exp u) ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) :=
    Real.rpow_pos_of_pos (Real.exp_pos u) _
  have he : InfinitePlace.Completion.extensionEmbedding w
      ((R.A.radialSection (Real.exp u) (Real.exp_pos u)).1 w : w.Completion) =
      (((Real.exp u) ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ)))) : ℝ) := by
    change (InfinitePlace.Completion.extensionEmbedding w)
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm
        (↑(Real.rpow (Real.exp u) (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ)))) : ℂ)) = _
    rw [← InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply (R.A.complex_place w),
      RingEquiv.apply_symm_apply]
    rfl
  rw [he]
  have hang : DHCubic.angular
      (↑(Real.rpow (Real.exp u) (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ)))) : ℂ) = 1 := by
    have hang_pos (a : ℝ) (ha : 0 < a) : DHCubic.angular (a : ℂ) = 1 := by
      unfold DHCubic.angular
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      simp [ha.ne']
    exact hang_pos _ (Real.rpow_pos_of_pos (Real.exp_pos u) _)
  change DHCubic.angular (↑(Real.rpow (Real.exp u)
    (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ)))) : ℂ) ^ C.packet.exponents v w = 1
  rw [hang, one_zpow]

def phase (v : R.A.UnitQuotient) (κ : R.A.V) (z : R.A.G) : ℂ :=
  (if κ * (QuotientGroup.mk' R.A.sixthPowers z)⁻¹ ∈ R.probe.correction.B then 1 else 0) *
    (R.σ ((R.probe.correction.H κ (QuotientGroup.mk' R.A.sixthPowers z) : Fˣ) : F) ^ 2)⁻¹ *
      C.packet.branch v z

lemma phase_radial (v : R.A.UnitQuotient) (κ : R.A.V) (z : R.A.G) (u : ℝ) :
    phase R C v κ (z * R.A.radialSection (Real.exp u) (Real.exp_pos u)) =
      phase R C v κ z := by
  unfold phase
  have hc : QuotientGroup.mk' R.A.sixthPowers
      (z * R.A.radialSection (Real.exp u) (Real.exp_pos u)) =
      QuotientGroup.mk' R.A.sixthPowers z := by
    rw [map_mul, uniform_class]
    exact mul_one (QuotientGroup.mk' R.A.sixthPowers z)
  rw [hc, map_mul, uniform_branch, mul_one]

lemma root_norm (h : rootsOfUnity 6 F) : ‖R.σ ((h : Fˣ) : F)‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := 6) _ (by norm_num)
  rw [← map_pow, ← Units.val_pow_eq_pow_val]
  have hh : (h : Fˣ) ^ 6 = 1 := (mem_rootsOfUnity _ _).mp h.property
  rw [hh]
  simp

lemma branch_norm (v : R.A.UnitQuotient) (z : R.A.G) : ‖C.packet.branch v z‖ = 1 := by
  rw [C.packet.branch_global, norm_mul, Circle.norm_coe, root_norm, one_mul]

lemma phase_norm_le_one (v : R.A.UnitQuotient) (κ : R.A.V) (z : R.A.G) :
    ‖phase R C v κ z‖ ≤ 1 := by
  unfold phase
  have hh : ‖R.σ ((R.probe.correction.H κ (QuotientGroup.mk' R.A.sixthPowers z) : Fˣ) : F)‖ = 1 := by
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective R.A.sixthPowers κ
    rw [← hx, R.probe.correction.H_actual]
    exact root_norm R (R.A.H_S x z)
  rw [norm_mul, norm_mul, norm_inv, norm_pow, hh, branch_norm]
  split_ifs <;> norm_num

theorem radialIntegrand_eq (v : R.A.UnitQuotient) (κ : R.A.V) (y : R.A.G1) :
    (fun u => ThetaExpansion.radialSheetIntegrand R C v κ u y) =
      fun u => phase R C v κ y.val *
        MomentSources.fourier R C.sources.dq (C.realization.theta v)
          (diagonal R (y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u)) *
            KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12) := by
  funext u
  change phase R C v κ (y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u)) * _ = _
  rw [phase_radial]

theorem radialIntegrand_jet_le (v : R.A.UnitQuotient) (κ : R.A.V) (y : R.A.G1)
    (j : ℕ) (u : ℝ) :
    ‖iteratedDeriv j (fun t => ThetaExpansion.radialSheetIntegrand R C v κ t y) u‖ ≤
      ‖iteratedDeriv j (fun t =>
        MomentSources.fourier R C.sources.dq (C.realization.theta v)
          (diagonal R (y.val * R.A.radialSection (Real.exp t) (Real.exp_pos t)) *
            KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)) u‖ := by
  rw [radialIntegrand_eq, iteratedDeriv_const_mul_field, norm_mul]
  exact (mul_le_mul_of_nonneg_right (phase_norm_le_one R C v κ y.val) (norm_nonneg _)).trans_eq
    (one_mul _)

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorProduct.UniformFlow
section






noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport
open MomentSources NumberField
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)

lemma uniform_exp_add (t u : ℝ) :
    R.A.radialSection (Real.exp (t + u)) (Real.exp_pos _) =
      R.A.radialSection (Real.exp t) (Real.exp_pos _) *
        R.A.radialSection (Real.exp u) (Real.exp_pos _) := by
  simpa only [Real.exp_add] using
    R.A.radialSection_mul _ _ (Real.exp_pos t) (Real.exp_pos u)

theorem archJet_rebase (v : R.A.UnitQuotient) (w : InfinitePlace F)
    (z : w.Completionˣ) (u : ℝ) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
      (z * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) u =
    ThetaExpansion.localWeylArchJet R C v w j
      (z * (R.A.radialSection (Real.exp u) (Real.exp_pos u)).1 w) := by
  unfold ThetaExpansion.localWeylArchJet
  have he : (fun t : ℝ => ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
      ((z * (R.A.radialSection (Real.exp u) (Real.exp_pos u)).1 w) *
        (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) =
      fun t : ℝ => ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
        (z * (R.A.radialSection (Real.exp (t + u)) (Real.exp_pos (t + u))).1 w) := by
    funext t
    rw [uniform_exp_add]
    simp only [Prod.fst_mul, Pi.mul_apply]
    congr 1
    ac_rfl
  rw [he]
  have h := congrFun (iteratedDeriv_comp_add_const j
    (fun t : ℝ => ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
      (z * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) u) 0
  simpa only [zero_add] using h.symm

theorem finite_value_radial (v : R.A.UnitQuotient) (p : R.A.Sf) (z : R.A.G) (u : ℝ) :
    ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val)
      ((z * R.A.radialSection (Real.exp u) (Real.exp_pos u)).2 p) =
    ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inr p.val) (z.2 p) := by
  have he : (z * R.A.radialSection (Real.exp u) (Real.exp_pos u)).2 p = z.2 p := by
    change z.2 p * 1 = z.2 p
    exact mul_one _
  rw [he]

theorem arch_product_jet_le (v : R.A.UnitQuotient) (z : R.A.G)
    (hf : ∀ w : InfinitePlace F, ContDiff ℝ 2 (fun t : ℝ =>
      ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
        (z.1 w * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)))
    (u : ℝ) (j : ℕ) (hj : j ≤ 2) :
    ‖iteratedDeriv j (fun t : ℝ => ∏ w : InfinitePlace F,
      ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
        (z.1 w * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) u‖ ≤
      4 ^ Fintype.card (InfinitePlace F) *
        ∑ a : InfinitePlace F → Fin 3, ∏ w : InfinitePlace F,
          ‖ThetaExpansion.localWeylArchJet R C v w (a w).val
            ((z * R.A.radialSection (Real.exp u) (Real.exp_pos u)).1 w)‖ := by
  have h := norm_uniform_product_jet_le
    (fun w t => ThetaExpansion.normalizedLocalWeylValue R C v (Sum.inl w)
      (z.1 w * (R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w)) hf u j hj
  simpa only [archJet_rebase, Prod.fst_mul, Pi.mul_apply] using h

end DedekindZetaZeroFree.SheetRescaling.WeylTensorTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FourierRootEquivariance
section






noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem core_rational_root {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)
    (x : RestrictedTensorSimple.Core (actualLocal R C.factorization.finiteData)
      C.factorization.references C.factorization.bad) (t : F) (g : Group R) :
    C.factorization.coreMap x
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (algebraMap F (KPAdeles F) t) * g) = C.factorization.coreMap x g := by
  rw [← KPLiteralExceptionalResidue.rationalLift_unipotent]
  exact (C.factorization.core_same_residue x).2.2.1 _ _

theorem fourier_left_root (μ : Measure (KPAdditiveQuotient F)) [μ.IsAddHaarMeasure]
    (θ : Functions R)
    (hθ : ∀ (t : F) (g : Group R), θ
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (algebraMap F (KPAdeles F) t) * g) = θ g)
    (a : KPAdeles F) (g : Group R)
    (_hi : Integrable (fun q => θ
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (Quotient.out q) * g) * star (adelicTraceQuotientCharacter F q : ℂ)) μ) :
    fourier R μ θ (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 a * g) =
      (adelicTraceQuotientCharacter F (QuotientAddGroup.mk a) : ℂ) * fourier R μ θ g := by
  let f : KPAdditiveQuotient F → ℂ := fun q => θ
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)
  have hrep (b : KPAdeles F) : f (QuotientAddGroup.mk b) = θ
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 b * g) := by
    have hout : (QuotientAddGroup.mk (Quotient.out
        (QuotientAddGroup.mk b : KPAdditiveQuotient F)) : KPAdditiveQuotient F) =
        QuotientAddGroup.mk b := Quotient.out_eq _
    obtain ⟨t, ht⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hout
    have hb : Quotient.out (QuotientAddGroup.mk b : KPAdditiveQuotient F) =
        algebraMap F (KPAdeles F) t + b := by rw [ht]; abel
    dsimp [f]
    rw [hb, KPGlobalTorusFunctionData.N_add, mul_assoc, hθ]
  let b : KPAdditiveQuotient F := QuotientAddGroup.mk a
  have hshift (q : KPAdditiveQuotient F) : θ
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) *
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 a * g)) = f (q + b) := by
    have hq : q + b = (QuotientAddGroup.mk (Quotient.out q + a) : KPAdditiveQuotient F) := by
      rw [QuotientAddGroup.mk_add]
      exact congrArg (fun z : KPAdditiveQuotient F => z + b) (Quotient.out_eq q).symm
    rw [hq, hrep, KPGlobalTorusFunctionData.N_add, mul_assoc]
  let χ := adelicTraceQuotientCharacter F
  have hχ (q : KPAdditiveQuotient F) : star (χ q : ℂ) =
      (χ b : ℂ) * star (χ (q + b) : ℂ) := by
    rw [AddChar.map_add_eq_mul, Circle.coe_mul, star_mul]
    have hcancel : (χ b : ℂ) * star (χ b : ℂ) = 1 := by
      change (χ b : ℂ) * (starRingEnd ℂ) (χ b : ℂ) = 1
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    calc
      star (χ q : ℂ) = 1 * star (χ q : ℂ) := (one_mul _).symm
      _ = _ := by rw [← hcancel]; ring
  change (∫ q : KPAdditiveQuotient F, θ
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) *
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 a * g)) *
      star (χ q : ℂ) ∂μ) = (χ b : ℂ) * ∫ q, f q * star (χ q : ℂ) ∂μ
  calc
    _ = ∫ q : KPAdditiveQuotient F, (χ b : ℂ) *
        (f (q + b) * star (χ (q + b) : ℂ)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with q
      rw [hshift q, hχ q]
      ring
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun z : ℂ => (χ b : ℂ) * z)
        (integral_add_right_eq_self (μ := μ)
          (fun q : KPAdditiveQuotient F => f q * star (χ q : ℂ)) b)

theorem finite_root_injection (q : KPFinitePlace F) (t : q.adicCompletion F) :
    KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12
        (Sum.inr q) (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t)) =
      KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t) := by
  exact (congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12
    R.A.primitive_zeta12) (KPRationalAdelicSplitting.N_local F R.A.zeta12
      R.A.primitive_zeta12 (Sum.inr q) t)).symm

theorem selected_ell_root {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)
    (v : R.A.UnitQuotient) (s : RestrictedTensorSimple.Level C.factorization.bad)
    (x : ∀ p : s.val, actualLocal R C.factorization.finiteData p)
    (hx : C.factorization.selected v = RestrictedTensorSimple.stageInclusion _
      C.factorization.references C.factorization.bad s (PiTensorProduct.tprod ℂ x))
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (t : q.adicCompletion F) (b : actualLocal R C.factorization.finiteData (Sum.inr q)) :
    C.factorization.ell (Sum.inr q)
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
        R.A.primitive_zeta12 q (C.factorization.finiteData q).inducing
        (C.factorization.finiteData q).inducing.polarization
        (C.factorization.finiteData q).haar (C.factorization.finiteData q).haar_integer
        (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) b) =
      (adelicTraceQuotientCharacter F (QuotientAddGroup.mk
        (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t)) : ℂ) *
        C.factorization.ell (Sum.inr q) b := by
  let i : s.val := ⟨Sum.inr q, hq⟩
  let y := Function.update x i b
  let core := RestrictedTensorSimple.stageInclusion _ C.factorization.references
    C.factorization.bad s (PiTensorProduct.tprod ℂ y)
  letI := C.sources.quotientHaar
  have hf := fourier_left_root R C.sources.dq (C.factorization.coreMap core)
    (core_rational_root R C core)
    (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t) 1
    (by simpa only [mul_one] using C.factorization.product_integrable s y)
  rw [mul_one, ← finite_root_injection R] at hf
  rw [finite_translate_period R C s y q hq,
    C.factorization.product_exact] at hf
  have hu := dependent_prod_update (fun p : s.val => C.factorization.ell p) y i
    (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
      R.A.primitive_zeta12 q (C.factorization.finiteData q).inducing
      (C.factorization.finiteData q).inducing.polarization
      (C.factorization.finiteData q).haar (C.factorization.finiteData q).haar_integer
      (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) (y i))
  dsimp only [i, KPPGLLocalCover.N] at hu
  rw [hu] at hf
  have hyprod : (∏ p : s.val, C.factorization.ell p (y p)) =
      C.factorization.ell (Sum.inr q) b * ∏ p ∈ Finset.univ.erase i, C.factorization.ell p (y p) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [y, Function.update_self]
    rfl
  rw [hyprod] at hf
  have hrest : (∏ p ∈ Finset.univ.erase i, C.factorization.ell p (y p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    dsimp [y]
    rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]
    exact selected_tensor_nonzero R C v s x hx p
  change _ * (∏ p ∈ Finset.univ.erase i, C.factorization.ell p (y p)) =
    _ * (_ * (∏ p ∈ Finset.univ.erase i, C.factorization.ell p (y p))) at hf
  rw [← mul_assoc] at hf
  have hh := mul_right_cancel₀ hrest hf
  simpa only [y, i, Function.update_self, KPPGLLocalCover.N] using hh

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ComplexWeylIntegralBounds
section






noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling
open MeasureTheory KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPCplxRotatedKernelEstimates KPCplxRotatedRapidDecay ThetaArchInducedMajorant
open ThetaRawSheetEnvelope.WeightedWhittakerSheets
open scoped Classical Topology ENNReal

def standardComplexParameter : ℂˣ :=
  Units.mk0 ((4 * Real.pi : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (by positivity))

@[simp] lemma standardComplexParameter_scale :
    characterScale standardComplexParameter = 4 * Real.pi := by
  simp [standardComplexParameter, characterScale, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (show 0 < 4 * Real.pi by positivity)]

def standardWeylJacquet (κ : ℂˣ) (f : PrincipalSeries positiveParameter)
    (y : ℂˣ) : ℂ :=
  (κ : ℂ) * KPCplxJacquetFunctional.jacquetIntegral standardComplexParameter
    (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (diagonal y * weyl)) f)

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.IndependentSlicesAndUniformBands
section






section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators TensorProduct
namespace DedekindZetaZeroFree.KPLiteralScalarArchIndependentSlices

open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues

def plusTensorEvaluation {ι : Type*} [Fintype ι] :
    PiTensorProduct ℂ (fun _ : ι => KPLiteralTensor.harmonicPlus) →ₗ[ℂ]
      ((ι → KPCplxCharacterHaar.ComplexGL2) → ℂ) :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℂ ι ((ι → KPCplxCharacterHaar.ComplexGL2) → ℂ)).compLinearMap
      (fun i =>
        ({ toFun := fun f a => f.val (a i)
           map_add' := fun _ _ => rfl
           map_smul' := by
             intro c f
             funext a
             simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply] } :
          KPLiteralTensor.harmonicPlus →ₗ[ℂ] ((ι → KPCplxCharacterHaar.ComplexGL2) → ℂ))))

@[simp] theorem plusTensorEvaluation_pure {ι : Type*} [Fintype ι]
    (f : ι → KPLiteralTensor.harmonicPlus)
    (a : ι → KPCplxCharacterHaar.ComplexGL2) :
    plusTensorEvaluation (PiTensorProduct.tprod ℂ f) a = ∏ i, (f i).val (a i) := by
  simp [plusTensorEvaluation]

end DedekindZetaZeroFree.KPLiteralScalarArchIndependentSlices

end

end

section

noncomputable section
set_option maxHeartbeats 800000
open scoped Topology Classical
namespace DedekindZetaZeroFree.KPLiteralScalarArchUniformBands
open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open KPLiteralScalarArchIndependentSlices

def multiPrincipalSeries (s : ℝ) (ι : Type*) [DecidableEq ι] :
    Submodule ℂ ((ι → KPCplxCharacterHaar.ComplexGL2) → ℂ) where
  carrier := {h | ∀ i a, (fun x => h (Function.update a i x)) ∈ principalSeriesSubmodule s}
  zero_mem' := by intro i a; exact (principalSeriesSubmodule s).zero_mem
  add_mem' := by intro f g hf hg i a; exact (principalSeriesSubmodule s).add_mem (hf i a) (hg i a)
  smul_mem' := by intro c f hf i a; exact (principalSeriesSubmodule s).smul_mem c (hf i a)

def evaluateSlice (s : ℝ) {ι : Type*} [DecidableEq ι] (i : ι)
    (a : ι → KPCplxCharacterHaar.ComplexGL2) :
    multiPrincipalSeries s ι →ₗ[ℂ] PrincipalSeries s where
  toFun h := ⟨fun x => h.val (Function.update a i x), h.property i a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def multiTranslate (s : ℝ) {ι : Type*} [DecidableEq ι]
    (k : ι → KPCplxCharacterHaar.ComplexSU2) :
    multiPrincipalSeries s ι →ₗ[ℂ] multiPrincipalSeries s ι where
  toFun h := ⟨fun a => h.val (fun j => a j * KPCplxCharacterHaar.complexSU2Embedding (k j)), by
    intro i a
    let b := fun j => a j * KPCplxCharacterHaar.complexSU2Embedding (k j)
    have heq : (fun x => h.val (fun j => (Function.update a i x) j *
        KPCplxCharacterHaar.complexSU2Embedding (k j))) =
        (KPCplxPrincipalSeriesCharts.rightTranslate s (KPCplxCharacterHaar.complexSU2Embedding (k i))
          (evaluateSlice s i b h)).val := by
      funext x
      change h.val (fun j => (Function.update a i x) j *
        KPCplxCharacterHaar.complexSU2Embedding (k j)) =
        h.val (Function.update b i (x * KPCplxCharacterHaar.complexSU2Embedding (k i)))
      apply congrArg h.val
      funext j
      by_cases hj : j = i
      · subst j; simp [b]
      · simp [Function.update_of_ne hj, b]
    rw [heq]
    exact (KPCplxPrincipalSeriesCharts.rightTranslate s _ _).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

 theorem multiTranslate_mul (s : ℝ) {ι : Type*} [DecidableEq ι]
    (k l : ι → KPCplxCharacterHaar.ComplexSU2) (h : multiPrincipalSeries s ι) :
    multiTranslate s k (multiTranslate s l h) = multiTranslate s (k * l) h := by
  apply Subtype.ext
  funext a
  change h.val (fun j => (a j * KPCplxCharacterHaar.complexSU2Embedding (k j)) *
    KPCplxCharacterHaar.complexSU2Embedding (l j)) =
    h.val (fun j => a j * KPCplxCharacterHaar.complexSU2Embedding ((k * l) j))
  apply congrArg h.val
  funext j
  simp [mul_assoc]

theorem slice_slot_translate (s : ℝ) {ι : Type*} [DecidableEq ι]
    (i : ι) (a : ι → KPCplxCharacterHaar.ComplexGL2)
    (k : KPCplxCharacterHaar.ComplexSU2) (h : multiPrincipalSeries s ι) :
    evaluateSlice s i a (multiTranslate s (Function.update (fun _ => 1) i k) h) =
      KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k))
        (evaluateSlice s i a h) := by
  apply Subtype.ext
  funext x
  change h.val (fun j => (Function.update a i x) j *
    KPCplxCharacterHaar.complexSU2Embedding ((Function.update (fun _ => (1 : KPCplxCharacterHaar.ComplexSU2)) i k) j)) =
    h.val (Function.update a i (x * KPCplxCharacterHaar.complexSU2Embedding k))
  apply congrArg h.val
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Function.update_of_ne hj]

 theorem harmonicBand_mono (s : ℝ) {N M : ℕ} (hNM : N ≤ M) :
    harmonicBand s N ≤ harmonicBand s M := by
  apply Finset.sup_le
  intro ℓ hℓ
  exact Finset.le_sup ((Finset.range_mono (Nat.add_le_add_right hNM 1)) hℓ)

end DedekindZetaZeroFree.KPLiteralScalarArchUniformBands

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.FiniteEvaluationSeparation
section








noncomputable section
open scoped Classical Topology
namespace DedekindZetaZeroFree.SheetRescaling
open MeasureTheory KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPCplxJacquetFunctional KPCplxActualImage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open _root_.DedekindZetaZeroFree.KPLiteralScalarArchIndependentSlices renaming finite_interpolation → finite_interpolation

def jacquetRightAction (g : ComplexPGL2) :
    PrincipalSeries positiveParameter →L[ℂ] PrincipalSeries positiveParameter where
  toFun := KPCplxPrincipalSeriesCharts.pi positiveParameter g
  map_add' x y := by
    induction g using Quotient.inductionOn with | _ g =>
    apply Subtype.ext
    rfl
  map_smul' c x := by
    induction g using Quotient.inductionOn with | _ g =>
    apply Subtype.ext
    rfl
  cont := (pi_continuous positiveParameter).comp
    (continuous_const.prodMk continuous_id)

theorem jacquet_evaluations_separate (f : PrincipalSeries positiveParameter)
    (hf : ∀ g : ComplexGL2, jacquetIntegral standardComplexParameter
      (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk g) f) = 0) : f = 0 := by
  let J := jacquetFunctional standardComplexParameter
  let U : Submodule ℂ (PrincipalSeries positiveParameter) :=
    ⨅ g : ComplexPGL2, (J.comp (jacquetRightAction g)).ker
  have hmem (x : PrincipalSeries positiveParameter) :
      x ∈ U ↔ ∀ g : ComplexPGL2, J (KPCplxPrincipalSeriesCharts.pi positiveParameter g x) = 0 := by
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_comp', Function.comp_apply]
    rfl
  have hc : IsClosed (U : Set (PrincipalSeries positiveParameter)) := by
    letI := principalSeries_t2 positiveParameter
    have he : (U : Set (PrincipalSeries positiveParameter)) =
        ⋂ g : ComplexPGL2, ((J.comp (jacquetRightAction g)).ker :
          Set (PrincipalSeries positiveParameter)) := by
      ext x
      change (x ∈ U) ↔ _
      rw [hmem]
      simp only [Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker,
        ContinuousLinearMap.coe_comp', Function.comp_apply]
      rfl
    rw [he]
    exact isClosed_iInter (fun g => (J.comp (jacquetRightAction g)).isClosed_ker)
  have hi : IsGInvariant positiveParameter U := by
    intro g x hx
    apply (hmem _).mpr
    intro h
    rw [← pi_mul]
    exact (hmem _).mp hx (h * g)
  have hn : U ≠ ⊤ := by
    intro ht
    apply jacquetFunctional_ne_zero standardComplexParameter
    ext x
    have hx : x ∈ U := by rw [ht]; trivial
    simpa only [pi_one, ContinuousLinearMap.zero_apply] using (hmem _).mp hx 1
  have hu : U = ⊥ := (exceptional_principalSeries_irreducible.1.2 U hc hi).resolve_right hn
  have hx : f ∈ U := by
    apply (hmem _).mpr
    intro g
    induction g using Quotient.inductionOn with | _ g => exact hf g
  simpa only [hu, Submodule.mem_bot] using hx

def jacquetEvaluation : PrincipalSeries positiveParameter →ₗ[ℂ] (ComplexGL2 → ℂ) where
  toFun f g := jacquetIntegral standardComplexParameter
    (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk g) f)
  map_add' f h := by
    funext g
    exact (jacquetFunctional standardComplexParameter |>.comp
      (jacquetRightAction (Matrix.ProjGenLinGroup.mk g))).map_add f h
  map_smul' c f := by
    funext g
    exact (jacquetFunctional standardComplexParameter |>.comp
      (jacquetRightAction (Matrix.ProjGenLinGroup.mk g))).map_smul c f

theorem jacquetEvaluation_injective : Function.Injective jacquetEvaluation := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro f hf
  change f = 0
  apply jacquet_evaluations_separate
  intro g
  exact congrFun hf g

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Harmonics.DerivedActionBandwidth
section







section

noncomputable section
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialCompactRestriction

open KPCplxIntertwinerEigenvalues

theorem polynomialCompactRestriction_lift (s : ℝ) (p : MvPolynomial (Fin 3) ℂ) :
    ∃ f : KPCplxPrincipalSeriesCharts.PrincipalSeries s,
      compactRestriction s f = polynomialCompactRestriction p := by
  obtain ⟨f, hf⟩ := ComplexFractionalInverse.sphereProfile_surjective s
    (ComplexFractionalInverse.polynomialSphere p)
    (ComplexFractionalInverse.polynomialSphere_smooth p)
  refine ⟨f, ?_⟩
  funext k
  change compactRestriction s f k = MvPolynomial.eval (compactSphereCoordinate k) p
  rw [(ComplexFractionalInverse.sphereProfile_spec s f).2 k, hf]
  unfold ComplexFractionalInverse.polynomialSphere ComplexFractionalInverse.hopf
    ComplexFractionalInverse.hopfVector
  congr 2
  funext i
  fin_cases i <;> simp [compactSphereCoordinate, ← Complex.ofReal_pow]

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialCompactRestriction

end

end

section

open scoped BigOperators
open MvPolynomial

namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDegreeBounds

private lemma pderiv_totalDegree_le_sub_one {σ R : Type*} [Fintype σ] [CommRing R]
    (p : MvPolynomial σ R) (i : σ) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  rw [totalDegree]
  apply Finset.sup_le
  intro m hm
  have hm' : (pderiv i p).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
  rw [coeff_pderiv] at hm'
  have hcoeff : p.coeff (m + Finsupp.single i 1) ≠ 0 := fun h => hm' (by rw [h, zero_mul])
  have hmem : m + Finsupp.single i 1 ∈ p.support := Finsupp.mem_support_iff.mpr hcoeff
  have hle := le_totalDegree hmem
  have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index']
    · simp
    · intro a; simp
    · intro a b₁ b₂; simp [add_assoc]
  omega

private lemma mul_pderiv_totalDegree_le {σ R : Type*} [Fintype σ] [CommRing R]
    (A p : MvPolynomial σ R) (i : σ) (hA : A.totalDegree ≤ 2) :
    (A * pderiv i p).totalDegree ≤ p.totalDegree + 1 := by
  classical
  rcases eq_or_ne p.totalDegree 0 with h0 | h0
  · rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0, pderiv_C, mul_zero, totalDegree_zero]
    exact Nat.zero_le _
  · have h1 : 1 ≤ p.totalDegree := Nat.pos_of_ne_zero h0
    calc (A * pderiv i p).totalDegree
        ≤ A.totalDegree + (pderiv i p).totalDegree := totalDegree_mul _ _
      _ ≤ 2 + (p.totalDegree - 1) := add_le_add hA (pderiv_totalDegree_le_sub_one p i)
      _ = p.totalDegree + 1 := by omega

theorem polynomial_first_order_totalDegree_le
    {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (A : σ → MvPolynomial σ R) (B p : MvPolynomial σ R) (n : ℕ)
    (hA : ∀ i, (A i).totalDegree ≤ 2) (hB : B.totalDegree ≤ 1)
    (hp : p.totalDegree ≤ n) :
    (B * p + ∑ i : σ, A i * MvPolynomial.pderiv i p).totalDegree ≤ n + 1 := by
  classical
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · calc (B * p).totalDegree ≤ B.totalDegree + p.totalDegree := totalDegree_mul _ _
      _ ≤ 1 + n := add_le_add hB hp
      _ = n + 1 := by omega
  · refine totalDegree_finsetSum_le (s := Finset.univ) ?_
    intro i _
    calc (A i * pderiv i p).totalDegree ≤ p.totalDegree + 1 := mul_pderiv_totalDegree_le _ _ _ (hA i)
      _ ≤ n + 1 := by omega

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDegreeBounds

end

section
noncomputable section
open scoped BigOperators Classical
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.HarmonicBandDerivatives
open InfinitesimalAction KPCplxIntertwinerEigenvalues
open ComplexFractionalInverse.FiniteFischerRaw
private theorem compact_radius (k : KPCplxCharacterHaar.ComplexSU2) :
    MvPolynomial.eval (compactSphereCoordinate k) radiusQuadratic = 1 := by
  let m : Matrix (Fin 2) (Fin 2) ℂ := k
  have hu : m * star m = 1 := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup k.property)
  have hr := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 1 1).re) hu
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.one_apply_eq] at hr
  simp only [Complex.star_def, Complex.mul_conj', Complex.add_re,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hr
  have hprod : (m 1 0 * star (m 1 1)).re ^ 2 +
      (m 1 0 * star (m 1 1)).im ^ 2 = ‖m 1 0‖ ^ 2 * ‖m 1 1‖ ^ 2 := by
    calc
      _ = Complex.normSq (m 1 0 * star (m 1 1)) := by
        simp only [Complex.normSq_apply, sq]
      _ = _ := by rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, norm_star]
  simp only [radiusQuadratic, Fin.sum_univ_three, map_add, map_pow, MvPolynomial.eval_X,
    compactSphereCoordinate, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  change ((2 * (m 1 0 * star (m 1 1)).re : ℝ) : ℂ)^2 +
    ((2 * (m 1 0 * star (m 1 1)).im : ℝ) : ℂ)^2 +
    ((‖m 1 0‖^2 - ‖m 1 1‖^2 : ℝ) : ℂ)^2 = 1
  norm_cast
  nlinarith [hprod, sq_nonneg (‖m 1 0‖^2 + ‖m 1 1‖^2 - 1)]

theorem polynomialCompactRestriction_homogeneous_band (p : MvPolynomial (Fin 3) ℂ)
    (d n : ℕ) (hp : p.IsHomogeneous d) (hd : d ≤ n) :
    polynomialCompactRestriction p ∈ (Finset.range (n + 1)).sup
      (fun j => (harmonicPolynomials j).map polynomialCompactRestriction) := by
  obtain ⟨h, hh, he⟩ := homogeneous_fischer hp
  have hr : polynomialCompactRestriction p =
      ∑ k ∈ Finset.range (d / 2 + 1), polynomialCompactRestriction (h k) := by
    ext x
    change MvPolynomial.eval (compactSphereCoordinate x) p = _
    rw [he]
    simp [compact_radius, polynomialCompactRestriction]
  rw [hr]
  apply Submodule.sum_mem
  intro k hk
  have hk' : k ≤ d / 2 := by have := Finset.mem_range.mp hk; omega
  apply (Finset.le_sup (f := fun j => (harmonicPolynomials j).map
    polynomialCompactRestriction) (Finset.mem_range.mpr (show d - 2*k < n+1 by omega)))
  exact Submodule.mem_map.mpr ⟨h k, hh k hk', rfl⟩

theorem polynomialCompactRestriction_degree_band (p : MvPolynomial (Fin 3) ℂ)
    (n : ℕ) (hp : p.totalDegree ≤ n) :
    polynomialCompactRestriction p ∈ (Finset.range (n + 1)).sup
      (fun j => (harmonicPolynomials j).map polynomialCompactRestriction) := by
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  apply Submodule.sum_mem
  intro d hd
  exact polynomialCompactRestriction_homogeneous_band _ d n
    (MvPolynomial.homogeneousComponent_mem d p)
    (by have := Finset.mem_range.mp hd; omega)

theorem harmonic_band_of_compact_image (s : ℝ) (I : Finset ℕ)
    (hInjective : Function.Injective (compactRestriction s))
    (hLift : ∀ j ∈ I, (harmonicPolynomials j).map polynomialCompactRestriction ≤
      (harmonicKType s j).map (compactRestriction s))
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (hf : compactRestriction s f ∈ I.sup
      (fun j => (harmonicPolynomials j).map polynomialCompactRestriction)) :
    f ∈ I.sup (harmonicKType s) := by
  have hm : (I.sup (harmonicKType s)).map (compactRestriction s) =
      I.sup (fun j => (harmonicKType s j).map (compactRestriction s)) := by
    clear hLift hf
    induction I using Finset.induction_on with
    | empty => simp
    | @insert j I hj ih => simp [Finset.sup_insert, ih]
  have he : I.sup (fun j => (harmonicPolynomials j).map polynomialCompactRestriction) ≤
      I.sup (fun j => (harmonicKType s j).map (compactRestriction s)) := by
    apply Finset.sup_le
    intro j hj
    exact (hLift j hj).trans (Finset.le_sup (f := fun j =>
      (harmonicKType s j).map (compactRestriction s)) hj)
  have hmem : compactRestriction s f ∈
      (I.sup (harmonicKType s)).map (compactRestriction s) := by
    rw [hm]
    exact he hf
  obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.mp hmem
  exact hInjective hgf ▸ hg

open CompactDerivativeTransport MvPolynomial
private theorem partials_commute (p : MvPolynomial (Fin 3) ℂ) (i j : Fin 3) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; rw [hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply]
    split_ifs <;> simp_all <;> ring
private theorem lap_rotation (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (polynomialRotation i p) =
      polynomialRotation i (polynomialLaplacian p) := by
  simp only [polynomialLaplacian, polynomialRotation, Fin.sum_univ_three,
    LinearMap.add_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    map_add, map_sub, pderiv_mul, pderiv_X, Pi.single_apply]
  fin_cases i <;> norm_num <;>
    simp only [partials_commute] <;> ring

private theorem rotation_homogeneous (i : Fin 3) (ℓ : ℕ)
    (p : MvPolynomial (Fin 3) ℂ) (hp : p.IsHomogeneous ℓ) :
    (polynomialRotation i p).IsHomogeneous ℓ := by
  cases ℓ with
  | zero =>
    have he : p = C (p.coeff 0) :=
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp
        ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hp)
    unfold polynomialRotation
    rw [he]
    simp only [pderiv_C, mul_zero, sub_zero]
    exact isHomogeneous_zero (Fin 3) ℂ 0
  | succ n =>
    have ha := (isHomogeneous_X ℂ (i + 1)).mul (hp.pderiv (i := i + 2))
    have hb := (isHomogeneous_X ℂ (i + 2)).mul (hp.pderiv (i := i + 1))
    simpa only [polynomialRotation, Nat.add_sub_cancel, Nat.add_comm] using ha.sub hb

private theorem rotation_harmonic (i : Fin 3) (ℓ : ℕ)
    (p : MvPolynomial (Fin 3) ℂ) (hp : p ∈ harmonicPolynomials ℓ) :
    polynomialRotation i p ∈ harmonicPolynomials ℓ := by
  refine ⟨rotation_homogeneous i ℓ p hp.1, ?_⟩
  change polynomialLaplacian (polynomialRotation i p) = 0
  rw [lap_rotation, show polynomialLaplacian p = 0 from hp.2]
  simp [polynomialRotation]

theorem compact_derivative_harmonic (s : ℝ) (j : Fin 3) (ℓ : ℕ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (hf : f ∈ harmonicKType s ℓ) :
    localDerivative s (true, j) f ∈ harmonicKType s ℓ := by
  obtain ⟨p, hp, he⟩ := hf
  have hD : compactRestriction s (localDerivative s (true, j) f) =
      polynomialCompactRestriction (compactPolynomialDerivative j p) := by
    apply compact_derivative_transport_of_curves s _ j p f he.symm
    intro j k
    obtain ⟨c, hc, hd⟩ := compact_trig_curve_exists j k
    exact ⟨c, hc, hd, hopf_derivative_of_matrix_tangent j k c hc hd⟩
  refine ⟨compactPolynomialDerivative j p, ?_, hD.symm⟩
  exact (harmonicPolynomials ℓ).smul_mem _ (rotation_harmonic _ ℓ p hp)

theorem compact_derivative_harmonic_band (s : ℝ) (j : Fin 3) (ℓ : ℕ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (hf : f ∈ harmonicKType s ℓ) :
    localDerivative s (true, j) f ∈
      (Finset.range (ℓ + 2)).sup (harmonicKType s) := by
  exact (Finset.le_sup (f := harmonicKType s) (Finset.mem_range.mpr (by omega : ℓ < ℓ + 2)))
    (compact_derivative_harmonic s j ℓ f hf)

theorem derivative_harmonic_band (s : ℝ) (b : LocalBasis) (ℓ : ℕ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (hf : f ∈ KPCplxIntertwinerEigenvalues.harmonicKType s ℓ) :
    localDerivative s b f ∈
      (Finset.range (ℓ + 2)).sup (KPCplxIntertwinerEigenvalues.harmonicKType s) := by
  obtain ⟨b, j⟩ := b
  cases b with
  | true => exact compact_derivative_harmonic_band s j ℓ f hf
  | false =>
    obtain ⟨p, hp, hpf⟩ := Submodule.mem_map.mp hf
    obtain ⟨A, B, hA, hB, hD⟩ :=
      NoncompactAction.PolynomialDerivatives.noncompact_derivative_polynomial_coefficients s j
    have hq : (B * p + ∑ i : Fin 3, A i * MvPolynomial.pderiv i p).totalDegree ≤
        ℓ + 1 :=
      NoncompactAction.PolynomialDegreeBounds.polynomial_first_order_totalDegree_le A B p ℓ hA hB
        (show p.IsHomogeneous ℓ from hp.1).totalDegree_le
    apply harmonic_band_of_compact_image s _
      (harmonicKType_compact_identification s s 0).1
    · intro d _ u hu
      obtain ⟨r, hr, hru⟩ := Submodule.mem_map.mp hu
      obtain ⟨g, hg⟩ := NoncompactAction.PolynomialCompactRestriction.polynomialCompactRestriction_lift s r
      apply Submodule.mem_map.mpr
      refine ⟨g, ?_, hg.trans hru⟩
      change compactRestriction s g ∈
        (harmonicPolynomials d).map polynomialCompactRestriction
      rw [hg]
      exact Submodule.mem_map.mpr ⟨r, hr, rfl⟩
    · rw [hD p f hpf.symm]
      convert polynomialCompactRestriction_degree_band _ (ℓ + 1) hq using 1

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.HarmonicBandDerivatives

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Casimir.FiniteDegreeEnergyEstimates
section







noncomputable section

open MeasureTheory NumberField
open scoped Matrix BigOperators Classical InnerProductSpace

namespace DedekindZetaZeroFree.KPSmoothCoreCasimirEnergy

def noncompactMatrix (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) •
    (![!![1, 0; 0, -1], !![0, 1; 1, 0],
      !![0, Complex.I; -Complex.I, 0]] j)

def compactMatrix (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • noncompactMatrix j

abbrev LocalBasis := Bool × Fin 3

def cartanMatrix (b : LocalBasis) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b.1 then compactMatrix b.2 else noncompactMatrix b.2

theorem cartan_basis_normalization :
    (∀ j, star (noncompactMatrix j) = noncompactMatrix j ∧
      Matrix.trace (noncompactMatrix j) = 0) ∧
    (∀ j, star (compactMatrix j) = -compactMatrix j ∧
      Matrix.trace (compactMatrix j) = 0) ∧
    (∀ i j, (Matrix.trace (noncompactMatrix i * noncompactMatrix j)).re =
      if i = j then 1 else 0) ∧
    (∀ i j, -(Matrix.trace (compactMatrix i * compactMatrix j)).re =
      if i = j then 1 else 0) ∧
    (∀ i j, (Matrix.trace (noncompactMatrix i * compactMatrix j)).re = 0) ∧
    ∀ M : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace M = 0 →
      ∃ x : LocalBasis → ℝ, M = ∑ b, (x b : ℂ) • cartanMatrix b := by
  have h1 : (∀ j, star (noncompactMatrix j) = noncompactMatrix j ∧
    Matrix.trace (noncompactMatrix j) = 0) ∧
    (∀ j, star (compactMatrix j) = -compactMatrix j ∧
    Matrix.trace (compactMatrix j) = 0) := by
    constructor
    · intro j
      fin_cases j <;> constructor
      all_goals first
      | (ext i k; fin_cases i <;> fin_cases k <;>
          simp [noncompactMatrix, Matrix.star_apply, Matrix.conjTranspose_apply])
      | simp [noncompactMatrix, Matrix.trace, Fin.sum_univ_two]
    · intro j
      fin_cases j <;> constructor
      all_goals try (simp [compactMatrix, noncompactMatrix, Matrix.trace, Fin.sum_univ_two])
      all_goals ext i k; fin_cases i <;> fin_cases k
      all_goals simp [Matrix.star_apply, Matrix.conjTranspose_apply]
  have h2 : (∀ i j, (Matrix.trace (noncompactMatrix i * noncompactMatrix j)).re =
      if i = j then 1 else 0) ∧
    (∀ i j, -(Matrix.trace (compactMatrix i * compactMatrix j)).re =
      if i = j then 1 else 0) ∧
    (∀ i j, (Matrix.trace (noncompactMatrix i * compactMatrix j)).re = 0) := by
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    all_goals intro i j; fin_cases i <;> fin_cases j
    all_goals norm_num [noncompactMatrix, compactMatrix, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.inv_re,
      Complex.inv_im, Complex.normSq, hs]
    all_goals field_simp
    all_goals nlinarith [hs2]
  refine ⟨h1.1, h1.2, h2.1, h2.2.1, h2.2.2, ?_⟩
  intro M hM
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have htr : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hM
  refine ⟨fun b => if b.1 then
    ![Real.sqrt 2 * (M 0 0).im,
      Real.sqrt 2 / 2 * ((M 0 1).im + (M 1 0).im),
      Real.sqrt 2 / 2 * ((M 1 0).re - (M 0 1).re)] b.2
    else ![Real.sqrt 2 * (M 0 0).re,
      Real.sqrt 2 / 2 * ((M 0 1).re + (M 1 0).re),
      Real.sqrt 2 / 2 * ((M 0 1).im - (M 1 0).im)] b.2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  all_goals apply Complex.ext
  all_goals simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
    cartanMatrix, compactMatrix, noncompactMatrix, Complex.mul_re, Complex.mul_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq, hs]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  all_goals have hr := congrArg Complex.re htr
  all_goals have hi := congrArg Complex.im htr
  all_goals simp only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at hr hi
  all_goals nlinarith [hs2]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
 theorem matrix_path_hasDeriv_components (g : KPCplxCharacterHaar.ComplexGL2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i j, HasDerivAt (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) i j) (((g : Matrix (Fin 2) (Fin 2) ℂ) * M) i j) 0 := by
  letI : @CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ)
      (inferInstance : NormedRing (Matrix (Fin 2) (Fin 2) ℂ)).toUniformSpace := by
    change CompleteSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) M 0
  simp only [Complex.ofReal_zero, RCLike.ofReal_zero, zero_smul,
    NormedSpace.exp_zero, one_mul, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  have hmat := h.const_mul (g : Matrix (Fin 2) (Fin 2) ℂ)
  intro i j
  have hi := (ContinuousLinearMap.proj i : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt 0 hmat
  have hj := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hi
  exact hj

open scoped Matrix.Norms.Operator in
private theorem matrix_path_diff (g : KPCplxCharacterHaar.ComplexGL2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i j, DifferentiableAt ℝ (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) i j) 0 := by

  intro i j
  exact (matrix_path_hasDeriv_components g M i j).differentiableAt

open scoped Matrix.Norms.Elementwise in
private theorem local_path_differentiable (s : ℝ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) (g : KPCplxCharacterHaar.ComplexGL2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    DifferentiableAt ℝ (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) 0 := by
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s f.val).mp f.property).2
  have hmat : DifferentiableAt ℝ (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) 0 :=
    differentiableAt_pi.mpr (fun i => differentiableAt_pi.mpr (matrix_path_diff g M i))
  have hdet : ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp (((0 : ℝ) : ℂ) • M)).det ≠ 0 := by
    simpa using Matrix.GeneralLinearGroup.det_ne_zero g
  have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
  have hh := (hf.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage hcont).mem_nhds hdet)
  have hc := hh.comp 0 hmat
  convert hc using 1
  funext t
  have hu := Matrix.GeneralLinearGroup.det_ne_zero (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))
  have he : ((g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M)) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M) := by
    congr 1
  dsimp only [Function.comp_def]
  rw [← he]
  unfold KPCplxPrincipalSeriesCharts.matrixFunction
  rw [dif_pos (show ((g : Matrix (Fin 2) (Fin 2) ℂ) *
    (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M) : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 from by
      simpa only [Units.val_mul] using hu)]
  apply congrArg f.val
  apply Units.ext
  rfl

open scoped Matrix.Norms.Elementwise in
private theorem raw_derivative_eq (s : ℝ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) 0 =
      fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val) (g : Matrix (Fin 2) (Fin 2) ℂ)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * M) := by
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s f.val).mp f.property).2
  have hmat : HasDerivAt (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M))
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * M) 0 :=
    hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (matrix_path_hasDeriv_components g M i))
  have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
  have hh := (hf.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage hcont).mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))
  have hc := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hmat (by simp)
  have heq : (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) =
      KPCplxPrincipalSeriesCharts.matrixFunction f.val ∘ (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) := by
    funext t
    have hu := Matrix.GeneralLinearGroup.det_ne_zero (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))
    have he : ((g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M)) : Matrix (Fin 2) (Fin 2) ℂ) =
        (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M) := by congr 1
    dsimp only [Function.comp_def]
    rw [← he]
    unfold KPCplxPrincipalSeriesCharts.matrixFunction
    rw [dif_pos (show ((g : Matrix (Fin 2) (Fin 2) ℂ) *
      (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M) : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 from by
        simpa only [Units.val_mul] using hu)]
    apply congrArg f.val
    apply Units.ext
    rfl
  rw [heq]
  exact hc.deriv

open scoped Matrix.Norms.Elementwise in
 theorem local_derivative_mem (s : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    (fun g => deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) 0) ∈ KPCplxPrincipalSeriesCharts.principalSeriesSubmodule s := by
  apply (KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s _).mpr
  constructor
  · intro a d b g
    have he : (fun t : ℝ => f (KPCplxPrincipalSeriesCharts.upperTriangular a d b * g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) =
        (fun t : ℝ => (KPCplxPrincipalSeriesCharts.inductionWeight s a d : ℂ) • f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) := by
      funext t
      rw [mul_assoc]
      exact f.property.1 a d b _
    dsimp only
    rw [he]
    exact deriv_const_smul (KPCplxPrincipalSeriesCharts.inductionWeight s a d : ℂ)
      (f := fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) (local_path_differentiable s f g M)
  · have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s f.val).mp f.property).2
    have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
    have hs : IsOpen {m : Matrix (Fin 2) (Fin 2) ℂ | m.det ≠ 0} := isOpen_ne.preimage hcont
    have hd := hf.fderiv_of_isOpen hs (m := (⊤ : ℕ∞)) (by simp)
    have hm : ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => m * M) := by
      change ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => fun i j => ∑ k, m i k * M k j)
      fun_prop
    apply (hd.clm_apply hm.contDiffOn).congr
    intro m hm
    unfold KPCplxPrincipalSeriesCharts.matrixFunction
    rw [dif_pos (show m.det ≠ 0 from hm)]
    exact raw_derivative_eq s f (Matrix.GeneralLinearGroup.mkOfDetNeZero m hm) M

def localDerivative (s : ℝ) (b : LocalBasis)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    KPCplxPrincipalSeriesCharts.PrincipalSeries s :=
  ⟨fun g => deriv (fun t : ℝ =>
    f (g * KPSmoothActualFlowData.matrixExponential
      ((t : ℂ) • cartanMatrix b))) 0, local_derivative_mem s (cartanMatrix b) f⟩

private theorem localDerivative_raw (s : ℝ) (b : LocalBasis)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    localDerivative s b f = RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction.localDerivative s b f := by
  rfl

 theorem localDerivative_add (s : ℝ) (b : LocalBasis)
    (f h : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    localDerivative s b (f + h) = localDerivative s b f + localDerivative s b h := by
  apply Subtype.ext
  funext g
  exact deriv_add (local_path_differentiable s f g (cartanMatrix b))
    (local_path_differentiable s h g (cartanMatrix b))

 theorem localDerivative_smul (s : ℝ) (b : LocalBasis) (a : ℂ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    localDerivative s b (a • f) = a • localDerivative s b f := by
  apply Subtype.ext
  funext g
  exact deriv_const_smul a (local_path_differentiable s f g (cartanMatrix b))

def localDerivativeLinearMap (s : ℝ) (b : LocalBasis) :
    KPCplxPrincipalSeriesCharts.PrincipalSeries s →ₗ[ℂ]
      KPCplxPrincipalSeriesCharts.PrincipalSeries s where
  toFun := localDerivative s b
  map_add' := localDerivative_add s b
  map_smul' := localDerivative_smul s b

def localHC (s : ℝ) : Submodule ℂ (KPCplxPrincipalSeriesCharts.PrincipalSeries s) :=
  ⨆ ℓ : ℕ, KPCplxIntertwinerEigenvalues.harmonicKType s ℓ

theorem local_derivative_harmonic_band (s : ℝ) (b : LocalBasis) (ℓ : ℕ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (hf : f ∈ KPCplxIntertwinerEigenvalues.harmonicKType s ℓ) :
    localDerivative s b f ∈
      (Finset.range (ℓ + 2)).sup (KPCplxIntertwinerEigenvalues.harmonicKType s) := by
  simpa only [localDerivative_raw] using
    RepresentationTheory.KPSmoothCoreCasimirEnergy.HarmonicBandDerivatives.derivative_harmonic_band s b ℓ f hf

theorem local_derivative_preserves_HC (s : ℝ) (b : LocalBasis)
    (f : localHC s) : localDerivative s b f.val ∈ localHC s := by
  change localDerivative s b f.val ∈ ⨆ ℓ : ℕ, KPCplxIntertwinerEigenvalues.harmonicKType s ℓ
  apply Submodule.iSup_induction (KPCplxIntertwinerEigenvalues.harmonicKType s)
    (motive := fun x => localDerivative s b x ∈ localHC s) f.property
  · intro ℓ x hx
    exact (Finset.sup_le (fun j _ => le_iSup (KPCplxIntertwinerEigenvalues.harmonicKType s) j))
      (local_derivative_harmonic_band s b ℓ x hx)
  · have hz : localDerivative s b 0 = 0 := by
      apply Subtype.ext
      funext g
      exact deriv_const _ _
    rw [hz]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [localDerivative_add]
    exact Submodule.add_mem _ hx hy

def localHCGenerator (s : ℝ) (b : LocalBasis) (f : localHC s) : localHC s :=
  ⟨localDerivative s b f.val, local_derivative_preserves_HC s b f⟩

section ActualQuotient

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (μ : KPSmoothActualFlowData.QuotientMeasureData F ζ hζ)

abbrev B := InfinitePlace F × LocalBasis

def cartanFlow (b : B F) (t : ℝ) : KPSmoothActualFlowData.GInfinity F :=
  fun v => if v = b.1 then Matrix.ProjGenLinGroup.mk
    (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • cartanMatrix b.2)) else 1

def generator (b : B F) (c : KPSmoothActualFlowData.H F ζ hζ μ.measure) :
    KPSmoothActualFlowData.H F ζ hζ μ.measure :=
  deriv (fun t : ℝ => (KPSmoothActualFlowData.pi F ζ hζ μ).operator
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (cartanFlow F b t)) c) 0

def CoreFlowDomains (C : Submodule ℂ (KPSmoothActualFlowData.H F ζ hζ μ.measure)) : Prop :=
  ∀ b c, c ∈ C →
    HasDerivAt (fun t : ℝ => (KPSmoothActualFlowData.pi F ζ hζ μ).operator
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (cartanFlow F b t)) c)
      (generator F ζ hζ μ b c) 0 ∧ generator F ζ hζ μ b c ∈ C

structure ActualResiduePresentation
    (C : Submodule ℂ (KPSmoothActualFlowData.H F ζ hζ μ.measure)) where
  flowDomains : CoreFlowDomains F ζ hζ μ C
  parameter : InfinitePlace F → ℝ
  exceptional : ∀ v, parameter v = KPCplxPrincipalSeriesCharts.positiveParameter ∨
    parameter v = KPCplxPrincipalSeriesCharts.negativeParameter
  index : InfinitePlace F → Type
  realize : ∀ v, index v → localHC (parameter v) →ₗ[ℂ] C
  span : ∀ v, (⨆ i, (realize v i).range) = ⊤
  intertwines : ∀ v i b f,
    ((realize v i (localHCGenerator (parameter v) b f) : C) :
      KPSmoothActualFlowData.H F ζ hζ μ.measure) =
      generator F ζ hζ μ (v, b) (realize v i f)

 def coreGenerator (C : Submodule ℂ (KPSmoothActualFlowData.H F ζ hζ μ.measure))
    (P : ActualResiduePresentation F ζ hζ μ C) (b : B F) : C →ₗ[ℂ] C where
  toFun c := ⟨generator F ζ hζ μ b c, (P.flowDomains b c c.property).2⟩
  map_add' c d := by
    apply Subtype.ext
    have hd := (P.flowDomains b c c.property).1.add (P.flowDomains b d d.property).1
    have hd' := (P.flowDomains b (c + d) (c + d).property).1
    change HasDerivAt (fun t : ℝ =>
      ((KPSmoothActualFlowData.pi F ζ hζ μ).operator
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (cartanFlow F b t)) c) +
      ((KPSmoothActualFlowData.pi F ζ hζ μ).operator
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (cartanFlow F b t)) d))
      (generator F ζ hζ μ b c + generator F ζ hζ μ b d) 0 at hd
    simp only [← map_add] at hd
    exact hd'.unique hd
  map_smul' a c := by
    apply Subtype.ext
    have hd := (P.flowDomains b c c.property).1.const_smul a
    have hd' := (P.flowDomains b (a • c) (a • c).property).1
    change HasDerivAt (fun t : ℝ => a •
      ((KPSmoothActualFlowData.pi F ζ hζ μ).operator
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (cartanFlow F b t)) c))
      (a • generator F ζ hζ μ b c) 0 at hd
    simp only [← map_smul] at hd
    exact hd'.unique hd

end ActualQuotient

end DedekindZetaZeroFree.KPSmoothCoreCasimirEnergy

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.HarishChandra.DerivativeOperators
section








noncomputable section
open scoped Classical Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCOperators
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPContHolomorphicKGeneration
 abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private theorem inv_open : IsOpen {m : Mat | m.det ≠ 0} :=
  isOpen_ne.preimage (by fun_prop : Continuous (fun m : Mat => m.det))
 theorem mf_gl (f : ComplexGL2 → ℂ) (g : ComplexGL2) : matrixFunction f (g : Mat) = f g := by
  simp only [matrixFunction]
  rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  exact Units.ext rfl
 theorem mf_add (f h : ComplexGL2 → ℂ) : matrixFunction (f+h) = matrixFunction f + matrixFunction h := by
  funext m
  simp only [matrixFunction, Pi.add_apply]
  split <;> simp
 theorem mf_smul (c : ℂ) (f : ComplexGL2 → ℂ) : matrixFunction (c • f) = c • matrixFunction f := by
  funext m
  simp only [matrixFunction, Pi.smul_apply]
  split <;> simp
 theorem mf_diff (s : ℝ) (f : PrincipalSeries s) (g : ComplexGL2) :
    DifferentiableAt ℝ (matrixFunction (f : ComplexGL2 → ℂ)) (g : Mat) :=
  ((((principalSeries_mem_iff s _).mp f.property).2).contDiffAt
    (inv_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))).differentiableAt (by simp)

def derivative (s : ℝ) (X : Mat) : Module.End ℂ (PrincipalSeries s) where
  toFun := rightLieDerivative s X
  map_add' f h := by
    apply Subtype.ext
    funext g
    change rightLieFunction X (f+h) g = rightLieFunction X f g + rightLieFunction X h g
    rw [rightLieFunction, mf_add, fderiv_add (mf_diff s f g) (mf_diff s h g)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext g
    change rightLieFunction X (c • f) g = c • rightLieFunction X f g
    rw [rightLieFunction, mf_smul, fderiv_const_smul (mf_diff s f g) c]
    rfl

@[simp] theorem derivative_apply (s : ℝ) (X : Mat) (f : PrincipalSeries s) (g : ComplexGL2) :
    derivative s X f g = rightLieFunction X f g := rfl

open scoped Matrix.Norms.Operator in

theorem hasDerivAt_flow (s : ℝ) (X : Mat) (f : PrincipalSeries s) (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X)))
      (derivative s X f g) 0 := by
  have hm : HasDerivAt (fun t : ℝ => (g : Mat) * NormedSpace.exp ((t : ℂ) • X))
      ((g : Mat) * X) 0 := by
    have h := (((hasDerivAt_exp_smul_const (𝕂 := ℂ) X ((0 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (f := fun t : ℝ => (t : ℂ)) 0 Complex.ofRealCLM.hasDerivAt)
    have ht := h.const_mul (g : Mat)
    change HasDerivAt (fun t : ℝ => (g : Mat) * NormedSpace.exp ((t : ℂ) • X))
      ((g : Mat) * ((1 : ℂ) • (NormedSpace.exp ((0 : ℂ) • X) * X))) 0 at ht
    simpa only [one_smul, zero_smul, NormedSpace.exp_zero, one_mul] using ht
  have hc := (mf_diff s f g).hasFDerivAt.comp_hasDerivAt_of_eq 0 hm (by simp)
  have heq : (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) =
      matrixFunction f ∘ (fun t : ℝ => (g : Mat) * NormedSpace.exp ((t : ℂ) • X)) := by
    funext t
    exact (mf_gl f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))).symm
  rw [heq]
  exact hc

def direction (s : ℝ) (f : PrincipalSeries s) : Mat →ₗ[ℝ] PrincipalSeries s where
  toFun X := derivative s X f
  map_add' X Y := by
    apply Subtype.ext
    funext g
    simp only [derivative_apply, rightLieFunction, Matrix.mul_add, map_add]
    rfl
  map_smul' c X := by
    apply Subtype.ext
    funext g
    simp only [derivative_apply, rightLieFunction, Matrix.mul_smul, map_smul]
    rfl

private theorem cartan_derivative (s : ℝ) (b : KPSmoothCoreCasimirEnergy.LocalBasis)
    (f : PrincipalSeries s) :
    derivative s (KPSmoothCoreCasimirEnergy.cartanMatrix b) f =
      KPSmoothCoreCasimirEnergy.localDerivative s b f := by
  apply Subtype.ext
  funext g
  exact (hasDerivAt_flow s _ f g).deriv.symm

theorem derivative_preserves_harmonic_core (s : ℝ) (X : Mat) (hX : Matrix.trace X = 0)
    (f : PrincipalSeries s) (hf : f ∈ KPSmoothCoreCasimirEnergy.localHC s) :
    derivative s X f ∈ KPSmoothCoreCasimirEnergy.localHC s := by
  obtain ⟨c, hc⟩ := KPSmoothCoreCasimirEnergy.cartan_basis_normalization.2.2.2.2.2 X hX
  have hreal : X = ∑ b, c b • KPSmoothCoreCasimirEnergy.cartanMatrix b := by
    exact hc
  change direction s f X ∈ KPSmoothCoreCasimirEnergy.localHC s
  rw [hreal, map_sum]
  apply Submodule.sum_mem
  intro b hb
  rw [map_smul]
  rw [← algebraMap_smul ℂ (c b)]
  apply (KPSmoothCoreCasimirEnergy.localHC s).smul_mem
  rw [show direction s f (KPSmoothCoreCasimirEnergy.cartanMatrix b) =
    KPSmoothCoreCasimirEnergy.localDerivative s b f from cartan_derivative s b f]
  exact KPSmoothCoreCasimirEnergy.local_derivative_preserves_HC s b ⟨f, hf⟩

theorem basisMatrix_trace_zero (i : Fin 6) : Matrix.trace (KPSmoothActualFlowData.basisMatrix i) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, KPSmoothActualFlowData.basisMatrix,
    KPSmoothActualFlowData.sl2Matrix]

theorem derivative_preserves_complexCore (i : Fin 6) (f : complexCore) :
    derivative negativeParameter (KPSmoothActualFlowData.basisMatrix i) f.val ∈ complexCore := by
  have heq : complexCore = KPSmoothCoreCasimirEnergy.localHC negativeParameter := by
    simp only [complexCore, KPCplxActualImage.imageSubmodule_eq_top, top_inf_eq,
      KPSmoothCoreCasimirEnergy.localHC]
  have hf : f.val ∈ KPSmoothCoreCasimirEnergy.localHC negativeParameter := by
    simpa only [heq] using f.property
  simpa only [← heq] using
    derivative_preserves_harmonic_core _ _ (basisMatrix_trace_zero i) f.val hf

def operators (i : Fin 6) : Module.End ℂ complexCore :=
  (derivative negativeParameter (KPSmoothActualFlowData.basisMatrix i)).restrict
    (fun f hf => derivative_preserves_complexCore i ⟨f, hf⟩)

theorem operators_hasDerivAt (i : Fin 6) (f : complexCore) (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => f.val.val
      (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • KPSmoothActualFlowData.basisMatrix i)))
      ((operators i f).val.val g) 0 := hasDerivAt_flow _ _ _ _

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCOperators

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.PrincipalSeries.AdjacentHarmonicPropagation
section







open _root_.DedekindZetaZeroFree.KPCplxLoweringCoordinateBoost.Geometry renaming raw_derivative → raw_derivative
open _root_.DedekindZetaZeroFree.KPCplxLoweringCoordinateBoost.Geometry renaming cartanMatrix → cartanMatrix
open _root_.DedekindZetaZeroFree.KPCplxLoweringCoordinateBoost.Geometry renaming rawNoncompactPath → rawNoncompactPath
open _root_.DedekindZetaZeroFree.KPCplxLoweringCoordinateBoost.Geometry renaming noncompactCoefficient → noncompactCoefficient
open _root_.DedekindZetaZeroFree.KPCplxLoweringCoordinateBoost.Geometry renaming noncompactAxis → noncompactAxis

open _root_.DedekindZetaZeroFree.KPCplxHarmonicPropagation renaming compact_polynomial_ne_zero_lowering → compact_polynomial_ne_zero_lowering

noncomputable section
open scoped Classical Topology Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCPropagation
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open NativeComplexHCOperators KPCplxHarmonicPropagation

theorem conformal_gradient_derivative (s : ℝ) (j : Fin 3) (m : ℕ)
    (p : MvPolynomial (Fin 3) ℂ) (f : PrincipalSeries s)
    (hp : p.IsHomogeneous m) (hf : compactRestriction s f = polynomialCompactRestriction p) :
    compactRestriction s (derivative s (KPSmoothCoreCasimirEnergy.cartanMatrix (false,j)) f) =
      noncompactCoefficient j • polynomialCompactRestriction
        (MvPolynomial.pderiv (noncompactAxis j) p - ((m : ℂ) + 1 + 2*(s : ℂ)) •
          (MvPolynomial.X (noncompactAxis j) * p)) := by
  ext k
  exact (hasDerivAt_flow s (KPSmoothCoreCasimirEnergy.cartanMatrix (false,j)) f
    (complexSU2Embedding k)).unique (raw_derivative j s m p f hp hf k)

theorem adjacent_lowering (s : ℝ) (n : ℕ)
    (hcoeff : (((n+1 : ℕ) : ℂ) - 2*(s : ℂ)) / (2*((n+1 : ℕ) : ℂ)+1) ≠ 0)
    (U : Submodule ℂ (PrincipalSeries s)) (hU : IsKInvariant s U)
    (hLie : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ), Matrix.trace X = 0 →
      ∀ f ∈ U, derivative s X f ∈ U)
    (hn : harmonicKType s (n+1) ≤ U) : harmonicKType s n ≤ U := by
  obtain ⟨v, hvU, hvtype, hv0⟩ := nonzero_adjacent_lowering_of_component s n hcoeff U hn (by
    intro f p hf hp he i
    let j : Fin 3 := ![1,2,0] i
    have hji : noncompactAxis j = i := by fin_cases i <;> rfl
    let c : ℂ := noncompactCoefficient j
    have hc : c ≠ 0 := by
      have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      fin_cases i <;> simp [c,j,noncompactCoefficient, hsqrt]
    let D := c⁻¹ • derivative s (KPSmoothCoreCasimirEnergy.cartanMatrix (false,j)) f
    have hDU : D ∈ U := U.smul_mem _ (hLie _ (by
      exact (KPSmoothCoreCasimirEnergy.cartan_basis_normalization.1 j).2) f hf)
    have hprofile : compactRestriction s D = polynomialCompactRestriction
        (MvPolynomial.pderiv i p - (((n+1 : ℕ) : ℂ)+1+2*(s : ℂ)) • (MvPolynomial.X i * p)) := by
      rw [map_smul, conformal_gradient_derivative s j (n+1) p f hp.1 he,
        smul_smul, inv_mul_cancel₀ hc, one_smul, hji]
    obtain ⟨a,b,ha,hb,hD,hbprofile⟩ :=
      KPCplxLoweringHarmonicDecomposition.conformal_gradient_harmonic_decomposition s n p hp i D hprofile
    exact ⟨b, lowering_two_harmonic_components_mem s (n+2) n (by omega) U hU a b ha hb
      (by rwa [← hD]), hbprofile⟩)
  exact harmonic_le_of_nonzero_vector s U hU n v hvU hvtype hv0

theorem adjacent_raising (s : ℝ) (n : ℕ) (hcoeff : (n : ℂ)+1+2*(s : ℂ) ≠ 0)
    (U : Submodule ℂ (PrincipalSeries s)) (hU : IsKInvariant s U)
    (hLie : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ), Matrix.trace X = 0 →
      ∀ f ∈ U, derivative s X f ∈ U)
    (hn : harmonicKType s n ≤ U) : harmonicKType s (n+1) ≤ U := by
  let u := KPCplxHarmonicPropagation.RaisingCalculation.harmonicSection s n
  let p := KPCplxHarmonicPropagation.RaisingCalculation.transverse ^ n
  let D := derivative s (KPSmoothCoreCasimirEnergy.cartanMatrix (false,0)) u
  let c : ℂ := -(Real.sqrt 2 : ℂ) * ((n : ℂ)+1+2*(s : ℂ))
  have hp : p ∈ harmonicPolynomials n :=
    KPCplxHarmonicPropagation.RaisingCalculation.transverse_harmonic n
  have hu : u ∈ harmonicKType s n :=
    KPCplxHarmonicPropagation.RaisingCalculation.harmonicSection_harmonic s n
  have hDU : D ∈ U := hLie _
    (KPSmoothCoreCasimirEnergy.cartan_basis_normalization.1 0).2 u (hn hu)
  have hprof : compactRestriction s D = c • polynomialCompactRestriction (MvPolynomial.X 2 * p) := by
    rw [conformal_gradient_derivative s 0 n p u hp.1
      (KPCplxHarmonicPropagation.RaisingCalculation.harmonicSection_compact s n)]
    have hpartial : MvPolynomial.pderiv 2 p = 0 := by
      simp [p, KPCplxHarmonicPropagation.RaisingCalculation.transverse,
        MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C_mul, Pi.single_apply]
    simp only [noncompactAxis, Matrix.cons_val_zero, hpartial, zero_sub,
      map_neg, map_smul, smul_neg, smul_smul]
    simp only [noncompactCoefficient, Matrix.cons_val_zero, c, neg_mul, neg_smul]
  have hDt : D ∈ harmonicKType s (n+1) := by
    change compactRestriction s D ∈ (harmonicPolynomials (n+1)).map polynomialCompactRestriction
    rw [hprof]
    apply Submodule.smul_mem
    exact ⟨MvPolynomial.X 2 * p,
      KPCplxHarmonicPropagation.RaisingCalculation.height_transverse_harmonic n, rfl⟩
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))) hcoeff
  have hD0 : D ≠ 0 := by
    intro hD
    rw [hD, map_zero] at hprof
    have hpoly : polynomialCompactRestriction (MvPolynomial.X 2 * p) ≠ 0 := by
      have hhom : (MvPolynomial.X 2 * p).IsHomogeneous (n+1) :=
        (KPCplxHarmonicPropagation.RaisingCalculation.height_transverse_harmonic n).1
      have hp0 : MvPolynomial.X 2 * p ≠ 0 := by
        intro hz
        have hval := congrArg (MvPolynomial.eval (![1,0,1] : Fin 3 → ℂ)) hz
        simpa [p, KPCplxHarmonicPropagation.RaisingCalculation.transverse] using hval
      exact compact_polynomial_ne_zero_lowering (n+1) _ hhom hp0
    exact hpoly ((smul_eq_zero.mp hprof.symm).resolve_left hc)
  exact harmonic_le_of_nonzero_vector s U hU (n+1) D hDU hDt hD0

theorem all_harmonics_of_nonzero (s : ℝ)
    (hup : ∀ n : ℕ, (n : ℂ)+1+2*(s : ℂ) ≠ 0)
    (hdown : ∀ n : ℕ, (((n+1 : ℕ) : ℂ)-2*(s : ℂ)) /
      (2*((n+1 : ℕ) : ℂ)+1) ≠ 0)
    (U : Submodule ℂ (PrincipalSeries s)) (hU : IsKInvariant s U)
    (hLie : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ), Matrix.trace X = 0 →
      ∀ f ∈ U, derivative s X f ∈ U)
    (f : PrincipalSeries s) (hfU : f ∈ U)
    (hf : f ∈ ⨆ n : ℕ, harmonicKType s n) (hf0 : f ≠ 0) :
    (⨆ n : ℕ, harmonicKType s n) ≤ U := by
  obtain ⟨m, hm⟩ := NativeComplexHCExtraction.harmonic_type_of_nonzero s U hU f hfU hf hf0
  have hzero : harmonicKType s 0 ≤ U := by
    have hdesc : ∀ k, harmonicKType s k ≤ U → harmonicKType s 0 ≤ U := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih =>
        intro hk
        exact ih (adjacent_lowering s k (hdown k) U hU hLie hk)
    exact hdesc m hm
  apply iSup_le
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih => exact adjacent_raising s n (hup n) U hU hLie ih

theorem negative_coefficients_nonzero :
    (∀ n : ℕ, (n : ℂ)+1+2*(negativeParameter : ℂ) ≠ 0) ∧
    (∀ n : ℕ, (((n+1 : ℕ) : ℂ)-2*(negativeParameter : ℂ)) /
      (2*((n+1 : ℕ) : ℂ)+1) ≠ 0) := by
  constructor
  · intro n h
    have hn := Nat.cast_nonneg (α := ℝ) n
    have he := congrArg Complex.re h
    norm_num [negativeParameter] at he
    linarith
  · intro n
    apply div_ne_zero
    · intro h
      have hn := Nat.cast_nonneg (α := ℝ) n
      have he := congrArg Complex.re h
      norm_num [negativeParameter] at he
      linarith
    · intro h
      have hn := Nat.cast_nonneg (α := ℝ) n
      have he := congrArg Complex.re h
      norm_num at he
      linarith

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCPropagation

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.HarishChandra.SimplicityAndScalarEndomorphisms
section






section

noncomputable section
open scoped NumberField Classical TensorProduct
open DedekindZetaZeroFree DedekindZetaZeroFree.KPGlobalResidualConstruction
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCSource

def algebra (B : Fin 6 → Module.End ℂ complexCore) :
    Subalgebra ℂ (Module.End ℂ complexCore) :=
  Algebra.adjoin ℂ {T | (∃ k, T = complexCoreCompactLinearMap k) ∨
    (∃ i, T = B i)}
instance (B : Fin 6 → Module.End ℂ complexCore) : Module (algebra B) complexCore :=
  Module.compHom _ (algebra B).val.toRingHom

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCSource

end

end

section

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCAlgebraic
open NativeComplexHCSource

variable (B : Fin 6 → Module.End ℂ complexCore)

 theorem compact_mem_algebra (k : KPCplxCharacterHaar.ComplexSU2) :
    complexCoreCompactLinearMap k ∈ algebra B :=
  Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)

 theorem derivative_mem_algebra (i : Fin 6) : B i ∈ algebra B :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

def underlying (N : Submodule (algebra B) complexCore) : Submodule ℂ complexCore where
  carrier := N
  zero_mem' := N.zero_mem
  add_mem' := N.add_mem
  smul_mem' := by
    intro c f hf
    have h := N.smul_mem (algebraMap ℂ (algebra B) c) hf
    exact h

 theorem underlying_compact_invariant (N : Submodule (algebra B) complexCore) :
    ∀ k f, f ∈ underlying B N → complexCoreCompactLinearMap k f ∈ underlying B N := by
  intro k f hf
  exact N.smul_mem ⟨_, compact_mem_algebra B k⟩ hf

 theorem underlying_derivative_invariant (N : Submodule (algebra B) complexCore) :
    ∀ i f, f ∈ underlying B N → B i f ∈ underlying B N := by
  intro i f hf
  exact N.smul_mem ⟨_, derivative_mem_algebra B i⟩ hf

 theorem algebra_nonzero_harmonic (N : Submodule (algebra B) complexCore)
    (f : complexCore) (hf : f ∈ N) (hne : f ≠ 0) :
    ∃ ℓ v, v ∈ N ∧ v ∈ coreHarmonic ℓ ∧ v ≠ 0 :=
  nonzero_core_harmonic_in_invariant (underlying B N) (underlying_compact_invariant B N)
    f hf hne

 theorem coreHarmonic_le_of_nonzero_vector (N : Submodule (algebra B) complexCore)
    (ℓ : ℕ) (v : complexCore) (hv : v ∈ N) (htype : v ∈ coreHarmonic ℓ)
    (hne : v ≠ 0) : coreHarmonic ℓ ≤ underlying B N := by
  let W := (underlying B N).map complexCore.subtype
  have hW : KPCplxIntertwinerEigenvalues.IsKInvariant KPCplxPrincipalSeriesCharts.negativeParameter W := by
    intro k f hf
    obtain ⟨l, hl⟩ := k.property
    obtain ⟨x, hx, rfl⟩ := hf
    refine ⟨complexCoreCompactLinearMap l x, underlying_compact_invariant B N l x hx, ?_⟩
    change KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.negativeParameter
      (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding l)) x.val = _
    change Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding l) =
      (k : KPCplxCharacterHaar.ComplexPGL2) at hl
    rw [hl]
    rfl
  have hle := KPCplxHarmonicPropagation.harmonic_le_of_nonzero_vector
    KPCplxPrincipalSeriesCharts.negativeParameter W hW ℓ v.val ⟨v, hv, rfl⟩ htype
      (by intro h; exact hne (Subtype.ext h))
  intro f hf
  obtain ⟨x, hx, hxf⟩ := hle hf
  have heq : x = f := Subtype.ext hxf
  rwa [heq] at hx

 theorem algebra_nonzero_full_harmonic (N : Submodule (algebra B) complexCore)
    (hne : N ≠ ⊥) : ∃ ℓ, coreHarmonic ℓ ≤ underlying B N := by
  obtain ⟨v, hv, hvne⟩ := N.ne_bot_iff.mp hne
  obtain ⟨ℓ, w, hw, hwtype, hwne⟩ := algebra_nonzero_harmonic B N v hv hvne
  exact ⟨ℓ, coreHarmonic_le_of_nonzero_vector B N ℓ w hw hwtype hwne⟩

def endomorphismComplex (T : Module.End (algebra B) complexCore) :
    Module.End ℂ complexCore where
  toFun := T
  map_add' := T.map_add
  map_smul' := by
    intro c f
    exact T.map_smul (algebraMap ℂ (algebra B) c) f

 theorem endomorphism_compact_commutes (T : Module.End (algebra B) complexCore)
    (k : KPCplxCharacterHaar.ComplexSU2) (f : complexCore) :
    endomorphismComplex B T (complexCoreCompactLinearMap k f) =
      complexCoreCompactLinearMap k (endomorphismComplex B T f) :=
  T.map_smul ⟨_, compact_mem_algebra B k⟩ f

 theorem endomorphism_preserves_lowest (T : Module.End (algebra B) complexCore)
    (f : complexCore) (hf : f ∈ coreHarmonic 0) : T f ∈ coreHarmonic 0 :=
  commutant_preserves_lowest (endomorphismComplex B T)
    (endomorphism_compact_commutes B T) f hf

 theorem endomorphism_scalar_on_lowest (T : Module.End (algebra B) complexCore) :
    ∃ c : ℂ, ∀ f ∈ coreHarmonic 0, T f = c • f :=
  commutant_scalar_on_lowest (endomorphismComplex B T)
    (endomorphism_compact_commutes B T)

 theorem underlying_eq_top_of_harmonics (N : Submodule (algebra B) complexCore)
    (hN : ∀ ℓ, coreHarmonic ℓ ≤ underlying B N) : N = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro f
  let W := (underlying B N).map complexCore.subtype
  have hle : (⨆ ℓ : ℕ, KPCplxIntertwinerEigenvalues.harmonicKType
      KPCplxPrincipalSeriesCharts.negativeParameter ℓ) ≤ W := by
    apply iSup_le
    intro ℓ v hv
    exact ⟨⟨v, harmonic_le_core ℓ hv⟩, hN ℓ hv, rfl⟩
  obtain ⟨x, hx, heq⟩ := hle f.property.2
  have hx' : x = f := Subtype.ext heq
  rwa [hx'] at hx

 theorem simple_of_adjacent_propagation
    (hraise : ∀ (N : Submodule (algebra B) complexCore) n,
      coreHarmonic n ≤ underlying B N → coreHarmonic (n + 1) ≤ underlying B N)
    (hlower : ∀ (N : Submodule (algebra B) complexCore) n,
      coreHarmonic (n + 1) ≤ underlying B N → coreHarmonic n ≤ underlying B N) :
    IsSimpleOrder (Submodule (algebra B) complexCore) := by
  haveI : Nontrivial complexCore := by
    have hdim : 0 < Module.finrank ℂ (coreHarmonic 0) := by rw [coreHarmonic_finrank]; norm_num
    haveI : Nontrivial (coreHarmonic 0) := Module.nontrivial_of_finrank_pos hdim
    exact (coreHarmonic 0).subtype_injective.nontrivial
  apply (isSimpleOrder_iff _).mpr
  refine ⟨(Submodule.nontrivial_iff _).mpr inferInstance, fun N => ?_⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  obtain ⟨ℓ, hℓ⟩ := algebra_nonzero_full_harmonic B N hN
  have hzero : coreHarmonic 0 ≤ underlying B N := by
    induction ℓ with
    | zero => exact hℓ
    | succ n ih => exact ih (hlower N n hℓ)
  apply underlying_eq_top_of_harmonics B N
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih => exact hraise N n ih

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCAlgebraic

end

end

section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCAlgebraic
open NativeComplexHCSource

 theorem endomorphism_scalar_of_simple (B : Fin 6 → Module.End ℂ complexCore)
    (hsimple : IsSimpleOrder (Submodule (algebra B) complexCore))
    (T : Module.End (algebra B) complexCore) : ∃ c : ℂ, ∀ f, T f = c • f := by
  letI := hsimple
  obtain ⟨c, hc⟩ := endomorphism_scalar_on_lowest B T
  have hdim : 0 < Module.finrank ℂ (coreHarmonic 0) := by rw [coreHarmonic_finrank]; norm_num
  haveI : Nontrivial (coreHarmonic 0) := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨v, hv⟩ := exists_ne (0 : coreHarmonic 0)
  let N : Submodule (algebra B) complexCore :=
    { carrier := {f | T f = c • f}
      zero_mem' := by simp
      add_mem' := by
        intro f g hf hg
        change T (f + g) = c • (f + g)
        rw [map_add, hf, hg, smul_add]
      smul_mem' := by
        intro a f hf
        change T (a.val f) = c • a.val f
        change T (a • f) = c • a.val f
        rw [T.map_smul a f]
        change a.val (T f) = c • a.val f
        rw [hf, a.val.map_smul] }
  have hvN : v.val ∈ N := hc v.val v.property
  have hN : N ≠ ⊥ := by
    intro hN
    have hz : v.val = 0 := by simpa only [hN, Submodule.mem_bot] using hvN
    exact hv (Subtype.ext hz)
  have htop : N = ⊤ := (eq_bot_or_eq_top N).resolve_left hN
  exact ⟨c, fun f => show f ∈ N from htop ▸ Submodule.mem_top⟩

open scoped Classical BigOperators Matrix
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPCplxIntertwinerEigenvalues
open NativeComplexHCOperators

private theorem basis_expansion (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : Matrix.trace X = 0) :
    X = ∑ i : Fin 6, (KPSmoothActualFlowData.matrixCoordinates X i : ℝ) •
      KPSmoothActualFlowData.basisMatrix i := by
  have h := PGLComplex.sl2Matrix_matrixCoordinates X hX
  calc
    X = KPSmoothActualFlowData.sl2Matrix (KPSmoothActualFlowData.matrixCoordinates X) := h.symm
    _ = _ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [KPSmoothActualFlowData.sl2Matrix, KPSmoothActualFlowData.matrixCoordinates,
          KPSmoothActualFlowData.basisMatrix, Fin.sum_univ_six, Complex.real_smul]
      all_goals apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

 theorem ambient_submodule_lie_stable
    (N : Submodule (algebra NativeComplexHCOperators.operators) complexCore)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : Matrix.trace X = 0)
    (f : PrincipalSeries negativeParameter)
    (hf : f ∈ (underlying NativeComplexHCOperators.operators N).map complexCore.subtype) :
    derivative negativeParameter X f ∈
      (underlying NativeComplexHCOperators.operators N).map complexCore.subtype := by
  obtain ⟨v, hv, rfl⟩ := hf
  change direction negativeParameter v.val X ∈ _
  rw [basis_expansion X hX, map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul, ← algebraMap_smul ℂ (KPSmoothActualFlowData.matrixCoordinates X i)]
  apply Submodule.smul_mem
  refine ⟨NativeComplexHCOperators.operators i v,
    underlying_derivative_invariant NativeComplexHCOperators.operators N i v hv, ?_⟩
  rfl

 theorem ambient_submodule_compact_stable
    (N : Submodule (algebra NativeComplexHCOperators.operators) complexCore) :
    IsKInvariant negativeParameter
      ((underlying NativeComplexHCOperators.operators N).map complexCore.subtype) := by
  intro k f hf
  obtain ⟨l, hl⟩ := k.property
  obtain ⟨v, hv, rfl⟩ := hf
  refine ⟨complexCoreCompactLinearMap l v,
    underlying_compact_invariant NativeComplexHCOperators.operators N l v hv, ?_⟩
  change KPCplxPrincipalSeriesCharts.pi negativeParameter
    (Matrix.ProjGenLinGroup.mk (complexSU2Embedding l)) v.val = _
  change Matrix.ProjGenLinGroup.mk (complexSU2Embedding l) = (k : ComplexPGL2) at hl
  rw [hl]
  rfl

 theorem native_operators_simple :
    IsSimpleOrder (Submodule (algebra NativeComplexHCOperators.operators) complexCore) := by
  haveI : Nontrivial complexCore := by
    have hdim : 0 < Module.finrank ℂ (coreHarmonic 0) := by rw [coreHarmonic_finrank]; norm_num
    haveI : Nontrivial (coreHarmonic 0) := Module.nontrivial_of_finrank_pos hdim
    exact (coreHarmonic 0).subtype_injective.nontrivial
  apply (isSimpleOrder_iff _).mpr
  refine ⟨(Submodule.nontrivial_iff _).mpr inferInstance, fun N => ?_⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  obtain ⟨v, hv, hvne⟩ := N.ne_bot_iff.mp hN
  let U := (underlying NativeComplexHCOperators.operators N).map complexCore.subtype
  have hall := NativeComplexHCPropagation.all_harmonics_of_nonzero negativeParameter
    NativeComplexHCPropagation.negative_coefficients_nonzero.1
    NativeComplexHCPropagation.negative_coefficients_nonzero.2 U
    (ambient_submodule_compact_stable N) (ambient_submodule_lie_stable N)
    v.val ⟨v, hv, rfl⟩ v.property.2 (by intro h; exact hvne (Subtype.ext h))
  apply Submodule.eq_top_iff'.mpr
  intro f
  obtain ⟨x, hx, hxf⟩ := hall f.property.2
  have hxf' : x = f := Subtype.ext hxf
  rwa [hxf'] at hx

 theorem native_operators_scalar
    (T : Module.End (algebra NativeComplexHCOperators.operators) complexCore) :
    ∃ c : ℂ, ∀ f, T f = c • f :=
  endomorphism_scalar_of_simple NativeComplexHCOperators.operators native_operators_simple T

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCAlgebraic

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.ComplexHarishChandraCyclicity
section






noncomputable section
open scoped Classical
namespace DedekindZetaZeroFree.RootDerivatives
open KPGlobalResidualConstruction
open KPGlobalResidualConstruction.NativeComplexHCSource

theorem complexHC_algebra_cyclic
    (B : Fin 6 → Module.End ℂ complexCore)
    (hs : IsSimpleOrder (Submodule (algebra B) complexCore))
    (v : complexCore) (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range (fun a : algebra B => a.val v)) = ⊤ := by
  let N : Submodule (algebra B) complexCore :=
    { carrier := Submodule.span ℂ (Set.range (fun a : algebra B => a.val v))
      zero_mem' := Submodule.zero_mem _
      add_mem' := Submodule.add_mem _
      smul_mem' := by
        intro a x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨b, rfl⟩ := hx
          exact Submodule.subset_span ⟨a * b, rfl⟩
        | zero =>
          change a.val 0 ∈ _
          rw [map_zero]
          exact Submodule.zero_mem _
        | add x y hx hy ihx ihy =>
          change a.val (x + y) ∈ _
          rw [map_add]
          exact Submodule.add_mem _ ihx ihy
        | smul c x hx ih =>
          change a.val (c • x) ∈ _
          rw [map_smul]
          exact Submodule.smul_mem _ c ih }
  letI := hs
  have hN : N ≠ ⊥ := by
    intro hN
    have hm : v ∈ N := by
      exact Submodule.subset_span ⟨1, rfl⟩
    exact hv (by simpa only [hN, Submodule.mem_bot] using hm)
  have ht : N = ⊤ := (eq_bot_or_eq_top N).resolve_left hN
  apply Submodule.eq_top_iff'.mpr
  intro x
  exact (show x ∈ N from ht ▸ Submodule.mem_top)

theorem complexHC_recovery {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Fin 6 → Module.End ℂ complexCore)
    (hcyc : ∀ v : complexCore, v ≠ 0 →
      Submodule.span ℂ (Set.range (fun a : algebra B => a.val v)) = ⊤)
    (L : complexCore →ₗ[ℂ] V) (U : Submodule ℂ V)
    (hcompact : ∀ k x, L x ∈ U → L (complexCoreCompactLinearMap k x) ∈ U)
    (hderiv : ∀ i x, L x ∈ U → L (B i x) ∈ U)
    (v : complexCore) (hv : v ≠ 0) (hm : L v ∈ U) :
    ∀ z : complexCore, L z ∈ U := by
  let A : Subalgebra ℂ (Module.End ℂ complexCore) :=
    { carrier := {a | ∀ x, L x ∈ U → L (a x) ∈ U}
      zero_mem' := by intros; simpa using U.zero_mem
      one_mem' := by intros x hx; exact hx
      add_mem' := by
        intro a b ha hb x hx
        simpa only [LinearMap.add_apply, map_add] using U.add_mem (ha x hx) (hb x hx)
      mul_mem' := by
        intro a b ha hb x hx
        exact ha _ (hb x hx)
      algebraMap_mem' := by
        intro c x hx
        change L (c • x) ∈ U
        simpa only [map_smul] using U.smul_mem c hx }
  have hA : algebra B ≤ A := by
    apply Algebra.adjoin_le
    rintro a (⟨k,rfl⟩ | ⟨i,rfl⟩)
    · exact hcompact k
    · exact hderiv i
  intro z
  have hz : z ∈ Submodule.span ℂ (Set.range (fun a : algebra B => a.val v)) := by
    rw [hcyc v hv]
    trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact hA a.property v hm
  | zero => simpa using U.zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add] using U.add_mem ihx ihy
  | smul c x hx ih => simpa only [map_smul] using U.smul_mem c ih

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.QuotientDescentAndHolomorphicJets
section







noncomputable section
open scoped NumberField Topology

namespace DedekindZetaZeroFree.KPMsSameContinuationGreen.SmoothDescent
open KPMsClearedTruncationL2

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem rightTranslate_quotientMap (g k : G F ζ hζ) :
    KPSmoothActualFlowData.rightTranslate F ζ hζ k
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (g * k) := rfl

theorem smooth_pullback (f : X F ζ hζ → ℂ)
    (hf : KPSmoothActualFlowData.SmoothAutomorphic F ζ hζ f) :
    KPMsGreenFlux.Smooth F ζ hζ
      (fun g => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) := by
  refine ⟨hf.1.comp continuous_quot_mk, ?_⟩
  intro g
  exact hf.2 (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)

theorem pullback_rational_left (f : X F ζ hζ → ℂ)
    (γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) (g : G F ζ hζ) :
    f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (γ.val * g)) =
      f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  congr 1
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simpa using γ.property

theorem centreMap_mul (g : G F ζ hζ) (ε : rootsOfUnity 3 F) :
    KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g =
      g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε := by
  have hc := KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
    (show KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε ∈
      (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ).range from ⟨ε, rfl⟩)
  exact (Subgroup.mem_center_iff.mp hc g).symm

end DedekindZetaZeroFree.KPMsSameContinuationGreen.SmoothDescent

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.AutomorphicWordRegularity
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalWordRegularity
open KPMsClearedTruncationL2
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalFiniteLevelSmooth renaming upstairs_smooth_finiteLevel_rawSmooth → upstairs_smooth_finiteLevel_rawSmooth

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : Level F ζ hζ}

private theorem finitePart_eq : KPGlobalTorusFunctionData.finitePart F ζ hζ =
    ActualQuotient.finiteSubgroup F ζ hζ := by
  unfold KPGlobalTorusFunctionData.finitePart ActualQuotient.finiteSubgroup
  congr 1
  ext x
  simp [ActualQuotient.finiteTuples, Subgroup.mem_iInf, MonoidHom.mem_ker]

private theorem word_smoothAutomorphic (v : smoothSpace F ζ hζ U)
    (w : List (KPSmoothActualFlowData.B F)) :
    KPSmoothActualFlowData.SmoothAutomorphic F ζ hζ
      (KPSmoothActualFlowData.wordDerivative F ζ hζ w v.val) := by
  exact ⟨ActualWordSpatial.word_continuous F ζ hζ U v.val v.property.1
    v.property.2.1 w,
    ActualWordLinearity.word_orbit_contDiff F ζ hζ v.val v.property.1 w⟩

private theorem word_centre_covariant
    (v : smoothSpace F ζ hζ U) (w : List (KPSmoothActualFlowData.B F))
    (g : G F ζ hζ) (ε : rootsOfUnity 3 F) :
    KPSmoothActualFlowData.wordDerivative F ζ hζ w v.val
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε)) =
      (KPSmoothLocalQuotientCharts.ordinaryGenuine F ζ hζ ε : ℂ) *
        KPSmoothActualFlowData.wordDerivative F ζ hζ w v.val
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  induction w generalizing g with
  | nil => exact v.property.2.2 g ε
  | cons b w ih =>
    change deriv _ 0 = _ * deriv _ 0
    have he : (fun t : ℝ => KPSmoothActualFlowData.wordDerivative F ζ hζ w v.val
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
          ((g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) *
            KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
              (KPSmoothActualFlowData.flow F b t)))) =
        (fun t : ℝ => (KPSmoothLocalQuotientCharts.ordinaryGenuine F ζ hζ ε : ℂ) *
          KPSmoothActualFlowData.wordDerivative F ζ hζ w v.val
            (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
              (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
                (KPSmoothActualFlowData.flow F b t)))) := by
      funext t
      rw [mul_assoc, SmoothDescent.centreMap_mul, ← mul_assoc]
      exact ih _
    simp only [SmoothDescent.rightTranslate_quotientMap]
    rw [he, deriv_const_mul_field]

 theorem word_mem_smoothSpace (v : smoothSpace F ζ hζ U)
    (w : List (KPSmoothActualFlowData.B F)) :
    KPSmoothActualFlowData.wordDerivative F ζ hζ w v.val ∈ smoothSpace F ζ hζ U := by
  refine ⟨word_smoothAutomorphic v w, ?_, word_centre_covariant v w⟩
  intro g u
  exact ActualWordSpatial.word_right_invariant F ζ hζ v.val u.val
    (fun a => RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ a
      ⟨u.val, by
        obtain ⟨a, ha, he⟩ := u.property
        rw [← he]
        rw [← finitePart_eq]
        exact a.property⟩)
    (fun g => v.property.2.1 g u) w g

end DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalWordRegularity

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.DerivativeWordAction
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.KPMsClearedTruncationL2.ActualSmoothWordAction
open KPSmoothActualFlowData
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.ActualWordSpatial renaming finitePart_eq → finitePart_eq

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem word_append (v w : List (B F)) (f : X F ζ hζ → ℂ) :
    wordDerivative F ζ hζ (v ++ w) f =
      wordDerivative F ζ hζ v (wordDerivative F ζ hζ w f) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    simp only [List.cons_append, wordDerivative] at *
    rw [ih]

 theorem word_right_covariant (f : X F ζ hζ → ℂ)
    (hf : SmoothAutomorphic F ζ hζ f) (u : G F ζ hζ) (c : ℂ)
    (hu : ∀ a : GInfinity F, Commute (archimedeanInsertion F ζ hζ a) u)
    (hcov : ∀ g : G F ζ hζ, f (Quotient.mk _ (g * u)) = c * f (Quotient.mk _ g))
    (w : List (B F)) :
    ∀ g : G F ζ hζ, wordDerivative F ζ hζ w f (Quotient.mk _ (g * u)) =
      c * wordDerivative F ζ hζ w f (Quotient.mk _ g) := by
  induction w with
  | nil => exact hcov
  | cons b w ih =>
    intro g
    change deriv (fun t : ℝ => wordDerivative F ζ hζ w f
      (Quotient.mk _ ((g * u) * archimedeanInsertion F ζ hζ (flow F b t)))) 0 = _
    have he : (fun t : ℝ => wordDerivative F ζ hζ w f
        (Quotient.mk _ ((g * u) * archimedeanInsertion F ζ hζ (flow F b t)))) =
        (fun t : ℝ => c * wordDerivative F ζ hζ w f
        (Quotient.mk _ (g * archimedeanInsertion F ζ hζ (flow F b t)))) := by
      funext t
      rw [mul_assoc, (hu (flow F b t)).eq.symm, ← mul_assoc]
      exact ih _
    rw [he]
    exact ((ActualWordLinearity.word_hasDerivAt_flow F ζ hζ f hf w b
      (Quotient.mk _ g)).const_smul c).deriv

theorem word_mem (U : Level F ζ hζ) (w : List (B F)) (f : smoothSpace F ζ hζ U) :
    wordDerivative F ζ hζ w f.val ∈ smoothSpace F ζ hζ U := by
  refine ⟨⟨ActualWordSpatial.word_continuous F ζ hζ U f.val f.property.1
    f.property.2.1 w, fun x => ActualWordLinearity.word_orbit_contDiff
      F ζ hζ f.val f.property.1 w x⟩, ?_, ?_⟩
  · intro g u
    apply ActualWordSpatial.word_right_invariant F ζ hζ f.val u.val _ _ w g
    · intro a
      obtain ⟨v, hv, he⟩ := u.property
      have hfin : v.val ∈ KPSmoothLocalQuotientCharts.finiteSubgroup F ζ hζ := by
        rw [← finitePart_eq F ζ hζ]
        exact v.property
      rw [← he]
      exact RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ a ⟨v.val, hfin⟩
    · exact fun g => f.property.2.1 g u
  · intro g ε
    apply word_right_covariant F ζ hζ f.val f.property.1 _ _ _
      (fun g => f.property.2.2 g ε) w g
    intro a
    exact Subgroup.mem_center_iff.mp
      ((KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ)
        (MonoidHom.mem_range.mpr ⟨ε, rfl⟩)) _

def wordAction (U : Level F ζ hζ) (w : List (B F)) :
    smoothSpace F ζ hζ U →ₗ[ℂ] smoothSpace F ζ hζ U :=
  (ActualWordLinearity.wordLinearMap F ζ hζ (smoothSpace F ζ hζ U)
    (fun f => f.property.1) w).codRestrict (smoothSpace F ζ hζ U) (word_mem F ζ hζ U w)

@[simp] theorem wordAction_value (U : Level F ζ hζ) (w : List (B F))
    (f : smoothSpace F ζ hζ U) (x : X F ζ hζ) :
    (wordAction F ζ hζ U w f).val x = wordDerivative F ζ hζ w f.val x := rfl

end DedekindZetaZeroFree.KPMsClearedTruncationL2.ActualSmoothWordAction

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.MatrixFlowDerivativeIdentification
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeWordBridge

variable (F : Type) [Field F] [NumberField F]

def basisEquiv : KPContActualSphericalRightFieldIdentification.LieIndex F ≃
    KPSmoothActualFlowData.B F :=
  Equiv.prodCongr (Equiv.refl _) finProdFinEquiv

def wordIndexEquiv : Fin (KPContActualSphericalRightFieldIdentification.groupDimension F) ≃
    KPSmoothActualFlowData.B F :=
  (KPContActualSphericalRightFieldIdentification.lieEnumeration F).trans (basisEquiv F)

omit [NumberField F] in
private theorem matrix_basis (b : KPContActualSphericalRightFieldIdentification.LieIndex F)
    (t : ℝ) (v : NumberField.InfinitePlace F) :
    KPSmoothLocalQuotientCharts.lieMatrix F (t • Pi.single b 1) v =
      KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = basisEquiv F b then t else 0) := by
  rcases b with ⟨w, i, j⟩
  by_cases hv : v = w
  · subst v
    fin_cases i <;> fin_cases j <;>
      ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [KPSmoothLocalQuotientCharts.lieMatrix, KPSmoothActualFlowData.sl2Matrix,
        basisEquiv, finProdFinEquiv, Complex.mk_eq_add_mul_I, mul_comm]
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [KPSmoothLocalQuotientCharts.lieMatrix, KPSmoothActualFlowData.sl2Matrix,
        basisEquiv, finProdFinEquiv, hv, Complex.mk_eq_add_mul_I]

omit [NumberField F] in

theorem matrixExp_eq_flow
    (b : KPContActualSphericalRightFieldIdentification.LieIndex F) (t : ℝ) :
    KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single b 1) =
      KPSmoothActualFlowData.flow F (basisEquiv F b) t := by
  funext v
  simp only [KPSmoothLocalQuotientCharts.matrixExp, KPSmoothActualFlowData.flow,
    KPSmoothActualFlowData.exponential, KPSmoothActualFlowData.matrixExponential,
    matrix_basis]

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem actualRightWord_eq_wordDerivative
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
    (f : KPSmoothActualFlowData.X F ζ hζ → ℂ) (g : KPSmoothActualFlowData.G F ζ hζ) :
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w
      (fun g => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) g =
    KPSmoothActualFlowData.wordDerivative F ζ hζ (w.map (wordIndexEquiv F)) f
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  induction w generalizing g with
  | nil => rfl
  | cons b w ih =>
    change deriv _ 0 = deriv _ 0
    apply congrArg (fun q : ℝ → ℂ => deriv q 0)
    funext t
    rw [matrixExp_eq_flow]
    exact ih _

end DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeWordBridge

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.AffineConjugationDerivatives
section







noncomputable section
open scoped NumberField Classical Topology NNReal
namespace DedekindZetaZeroFree.KPActualReflectionData.AffineCompactConjugation
open KPGlobalResidualConstruction KPLiteralChamber
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem archChart_domain_injective (x y : ArchCoordinates F)
    (hx : x ∈ archDomain F) (hy : y ∈ archDomain F)
    (he : archChart F ζ hζ x = archChart F ζ hζ y) : x = y := by
  rw [right_insertion, right_insertion] at he
  have hinj := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.1
  have hp := hinj he
  funext w
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (congrFun hp w)
  have hmat := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℂ => M.val) hc
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    rightMatrix_val _ (hx w), rightMatrix_val _ (hy w)] at hmat
  have hc1 : (c : ℂ) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar] using congrArg (fun M => M 1 1) hmat
  have he0 : x w 0 = y w 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, hc1] using congrArg (fun M => M 0 1) hmat
  have he2 : x w 2 = y w 2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, hc1] using congrArg (fun M => M 1 0) hmat
  have he1 : x w 1 = y w 1 := by
    have hh := congrArg (fun M => M 0 0) hmat
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, hc1, he0, he2] at hh
    exact hh
  funext i
  fin_cases i
  · exact he0
  · exact he1
  · exact he2

private theorem base_domain : archBase F ∈ archDomain F := by
  intro w
  simp [archBase]

theorem rightChart_conjugation_local (k : G F ζ hζ) :
    ∃ (O : Set (ArchCoordinates F)) (c : ArchCoordinates F → ArchCoordinates F),
      IsOpen O ∧ archBase F ∈ O ∧ ContDiffOn ℝ (⊤ : ℕ∞) c O ∧
      Set.MapsTo c O (archDomain F) ∧ c (archBase F) = archBase F ∧
      ∀ x ∈ O, archChart F ζ hζ (c x) = k * archChart F ζ hζ x * k⁻¹ := by
  obtain ⟨O₁,q,hO₁,hb₁,hq,hqD,he₁⟩ :=
    literal_right_to_left_chart_local_transition F ζ hζ k (archBase F) (base_domain F)
  have hqbase : KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ (q (archBase F)) = 1 := by
    have he := he₁ (archBase F) hb₁
    rw [KPInterface.ResidueConstruction.Raw.archChart_base, mul_one] at he
    apply mul_right_cancel (b := k)
    simpa only [one_mul] using he.symm
  obtain ⟨O₂,r,hO₂,hb₂,hr,hrD,he₂⟩ :=
    literal_group_chart_local_transition F ζ hζ (1 : G F ζ hζ) (q (archBase F)) (hqD hb₁)
  have hb : r (q (archBase F)) = archBase F := by
    apply archChart_domain_injective F ζ hζ _ _ (hrD hb₂) (base_domain F)
    have he := he₂ (q (archBase F)) hb₂
    simpa only [hqbase, one_mul, mul_one, KPInterface.ResidueConstruction.Raw.archChart_base] using he.symm
  let O := O₁ ∩ q ⁻¹' O₂
  refine ⟨O,r ∘ q,hq.continuousOn.isOpen_inter_preimage hO₁ hO₂,⟨hb₁,hb₂⟩,
    hr.comp (hq.mono Set.inter_subset_left) (fun x hx => hx.2),
    (fun x hx => hrD hx.2),hb,?_⟩
  intro x hx
  have ha := he₁ x hx.1
  rw [KPInterface.ResidueConstruction.Raw.archChart_base, mul_one] at ha
  have hh := he₂ (q x) hx.2
  simp only [hqbase, one_mul, mul_one] at hh
  change archChart F ζ hζ (r (q x)) = _
  rw [← hh, ha]
  group

theorem right_derivative_conjugation
    (k : G F ζ hζ) :
    ∃ L : ArchCoordinates F →L[ℝ] ArchCoordinates F,
      ∀ (f : G F ζ hζ → ℂ)
        (hf : ∀ g, DifferentiableAt ℝ (fun x => f (g*archChart F ζ hζ x)) (archBase F))
        (X : ArchCoordinates F) (g : G F ζ hζ),
      fderiv ℝ (fun x => f ((g*k)*archChart F ζ hζ x)) (archBase F) X =
        fderiv ℝ (fun x => f ((g*archChart F ζ hζ x)*k)) (archBase F) (L X) := by
  obtain ⟨O,c,hO,hb,hc,hcD,hcb,he⟩ := rightChart_conjugation_local F ζ hζ k
  have hcd : DifferentiableAt ℝ c (archBase F) :=
    (hc.contDiffAt (hO.mem_nhds hb)).differentiableAt (by simp)
  refine ⟨fderiv ℝ c (archBase F),?_⟩
  intro f hf X g
  have hh : DifferentiableAt ℝ (fun x => f ((g*archChart F ζ hζ x)*k)) (archBase F) := by
    obtain ⟨O',d,hO',hb',hd,hdD,hdb,hed⟩ := rightChart_conjugation_local F ζ hζ k⁻¹
    have hdd : DifferentiableAt ℝ d (archBase F) :=
      (hd.contDiffAt (hO'.mem_nhds hb')).differentiableAt (by simp)
    have houter := (hf (g*k)).hasFDerivAt
    rw [← hdb] at houter
    have hcomp := houter.comp (archBase F) hdd.hasFDerivAt
    have heq : (fun x => f ((g*k)*archChart F ζ hζ (d x))) =ᶠ[nhds (archBase F)]
        (fun x => f ((g*archChart F ζ hζ x)*k)) := by
      filter_upwards [hO'.mem_nhds hb'] with x hx
      rw [hed x hx]
      congr 1
      group
    exact (hcomp.congr_of_eventuallyEq heq.symm).differentiableAt
  have houter := hh.hasFDerivAt
  rw [← hcb] at houter
  have hcomp := houter.comp (archBase F) hcd.hasFDerivAt
  rw [hcb] at hcomp
  have heq : (fun x => f ((g*archChart F ζ hζ (c x))*k)) =ᶠ[nhds (archBase F)]
      (fun x => f ((g*k)*archChart F ζ hζ x)) := by
    filter_upwards [hO.mem_nhds hb] with x hx
    rw [he x hx]
    congr 1
    group
  exact congrArg (fun D => D X) (hcomp.congr_of_eventuallyEq heq.symm).fderiv

end DedekindZetaZeroFree.KPActualReflectionData.AffineCompactConjugation

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.RationalNormOneCofactors
section







noncomputable section
open scoped NumberField Classical NNReal BigOperators
open MeasureTheory ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.NormOneCofactor
open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPRankOneShellRepair
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingGeometry renaming arch_center → arch_center
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem central_norm_one_correction
    (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    ∃ c : KPGlobalCenterRationalCharacter.Z F ζ hζ,
      KPGlobalTorusFunctionData.delta F ζ hζ (c.val * t) = 1 := by
  let w₀ : NumberField.InfinitePlace F := Classical.choice inferInstance
  let d : ℝ := ((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)
  have hd : 0 < d := by
    exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ t)))
  let z : KPGlobalTorusFunctionData.TorusArch F := fun w =>
    if w = w₀ then (Real.exp (-Real.log d / 2) : ℂ) else 1
  have hz : z ∈ KPGlobalTorusFunctionData.torusArchDomain F := by
    intro w
    dsimp [z]
    split_ifs
    · exact_mod_cast Real.exp_ne_zero _
    · exact one_ne_zero
  have hzdelta : ((KPGlobalTorusFunctionData.delta F ζ hζ
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z) : ℝ≥0) : ℝ) = d⁻¹ := by
    rw [KPGlobalTorusBorelNormTwistTransport.AnalyticInputs.delta_chart_formula F ζ hζ z hz]
    rw [Finset.prod_eq_single w₀]
    · simp only [z, ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * (-Real.log d / 2) = -Real.log d by ring,
        Real.exp_neg, Real.exp_log hd]
    · intro w _ hw
      simp [z,hw]
    · simp
  obtain ⟨c,hc,hχ⟩ := arch_center F ζ hζ z
  refine ⟨c,?_⟩
  apply Units.ext
  apply NNReal.eq
  change ((KPGlobalTorusFunctionData.delta F ζ hζ (c.val * t) : ℝ≥0) : ℝ) = 1
  rw [map_mul, Units.val_mul, NNReal.coe_mul,hc,hzdelta]
  exact inv_mul_cancel₀ hd.ne'

private theorem central_scalar_covariance
    (f : smoothRationalFiber F ζ hζ) (c : KPGlobalCenterRationalCharacter.Z F ζ hζ)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    f.val.val (c.val * t) = (KPGlobalCenterRationalCharacter.omegaA F ζ hζ c : ℂ) * f.val.val t := by
  let r : KPGlobalCenterRationalCharacter.R F ζ hζ :=
    ⟨c.val,Subgroup.mem_sup_right c.property⟩
  have he := f.val.property r t
  have hc := KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ r 1 c (by simp [r])
  change f.val.val (c.val*t) = (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) * f.val.val t at he
  rw [hc] at he
  simpa only [map_one, one_mul] using he

private theorem rationalStageEval_central
    (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
    (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hE : C.exceptional ⊆ E)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (c : KPGlobalCenterRationalCharacter.Z F ζ hζ)
    (y : ∀ q : E, KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C q.val) :
    ActualCofactor.rationalStageEval F ζ hζ P C E hE (c.val*t) y =
      (KPGlobalCenterRationalCharacter.omegaA F ζ hζ c : ℂ) *
        ActualCofactor.rationalStageEval F ζ hζ P C E hE t y := by
  exact central_scalar_covariance F ζ hζ
    (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P
      (KPGlobalTorusFiniteStages.finiteTensorRealization F ζ hζ P C E hE
        (PiTensorProduct.tprod ℂ y))) c t

theorem exists_norm_one_rational_cofactor
    (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
    (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hE : C.exceptional ⊆ E) :
    let μ : ∀ q : E, Measure (LocalField F q.val) := fun q =>
      Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val)
    ∃ (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
        (C.canonical q.val).iwasawa .plus)
      (t : KPGlobalTorusFunctionData.E F ζ hζ) (b : ℂ → ℂ),
      KPGlobalTorusFunctionData.delta F ζ hζ t = 1 ∧
      MeromorphicOn b Set.univ ∧ AnalyticAt ℂ b 0 ∧ b 0 ≠ 0 ∧
      ∀ s : ℂ, b s = ActualCofactor.rationalStageEval F ζ hζ P C E hE t
        (fun q => (localHalfDifferentFactor F q.val : ℂ) •
          (actualCanonicalContinued F q.val ζ hζ (C.canonical q.val) (C.polarization q.val)
            (μ q) (ActualCofactor.unit_mass F q.val) .plus s (φ q)).val 1) *
        ∏ _w : NumberField.InfinitePlace F, 2 * (Real.pi : ℂ) / ((1/3 : ℂ) + 2*s) := by
  obtain ⟨φ,t,b,hm,ha,hn,hb⟩ := ActualCofactor.actual_rational_nonzero_cofactor F ζ hζ P C E hE
  obtain ⟨c,hc⟩ := central_norm_one_correction F ζ hζ t
  let z : ℂ := KPGlobalCenterRationalCharacter.omegaA F ζ hζ c
  refine ⟨φ,c.val*t,fun s => z*b s,hc,?_,?_,?_,?_⟩
  · exact fun s hs => analyticAt_const.meromorphicAt.mul (hm s hs)
  · exact analyticAt_const.mul ha
  · exact mul_ne_zero (Units.ne_zero _) hn
  · intro s
    dsimp only
    rw [hb s,rationalStageEval_central,mul_assoc]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.NormOneCofactor

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.FiniteHaarIntegralCofactors
section








noncomputable section
open scoped NumberField Classical BigOperators ENNReal
open MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TransportedRationalCofactor
open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPRankOneShellRepair
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor renaming actual_rational_family_regular → actual_rational_family_regular
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)
variable (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hE : C.exceptional ⊆ E)
variable (J : ∀ q : E, IwasawaData (C.canonical q.val).borel)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem transported_family_regular
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    let μ : ∀ q : E, Measure (LocalField F q.val) := fun q =>
      Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val)
    let c : ℂ → ℂ := fun s => ActualCofactor.rationalStageEval F ζ hζ P C E hE t
      (fun q => (localHalfDifferentFactor F q.val : ℂ) •
        (actualCanonicalContinued F q.val ζ hζ (C.canonical q.val) (C.polarization q.val)
          (μ q) (ActualCofactor.unit_mass F q.val) .plus s
          (FiniteSourceTransport.parameterSource (C.canonical q.val).borel
            (C.canonical q.val).iwasawa (J q) (C.polarization q.val) .plus (φ q) s)).val 1)
    MeromorphicOn c Set.univ ∧ AnalyticAt ℂ c 0 := by
  dsimp only
  let μ : ∀ q : E, Measure (LocalField F q.val) := fun q =>
    Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val)
  let N (q : E) := FiniteSourceTransport.normValues (C.canonical q.val).borel
    (C.canonical q.val).iwasawa (J q)
  let v (q : E) (r : ℝ) := FiniteSourceTransport.normPiece (C.canonical q.val).borel
    (C.canonical q.val).iwasawa (J q) (C.polarization q.val) .plus (φ q) r
  let L := ActualCofactor.rationalStageEval F ζ hζ P C E hE t
  let f (s : ℂ) (q : E) := actualCanonicalContinued F q.val ζ hζ
    (C.canonical q.val) (C.polarization q.val) (μ q) (ActualCofactor.unit_mass F q.val) .plus s
  have he (s : ℂ) : L (fun q => (localHalfDifferentFactor F q.val : ℂ) •
      (f s q (FiniteSourceTransport.parameterSource (C.canonical q.val).borel
        (C.canonical q.val).iwasawa (J q) (C.polarization q.val) .plus (φ q) s)).val 1) =
      ∑ r ∈ Fintype.piFinset N, (∏ q : E, Complex.exp (s * (r q : ℂ))) *
        L (fun q => (localHalfDifferentFactor F q.val : ℂ) • (f s q (v q (r q))).val 1) := by
    have hh (q : E) : (localHalfDifferentFactor F q.val : ℂ) •
        (f s q (FiniteSourceTransport.parameterSource (C.canonical q.val).borel
          (C.canonical q.val).iwasawa (J q) (C.polarization q.val) .plus (φ q) s)).val 1 =
        ∑ r ∈ N q, Complex.exp (s * (r : ℂ)) •
          ((localHalfDifferentFactor F q.val : ℂ) • (f s q (v q r)).val 1) := by
      rw [FiniteSourceTransport.parameterSource_finite_expansion]
      simp only [map_sum, map_smul, Submodule.coe_sum, Finset.sum_apply,
        Submodule.coe_smul, Pi.smul_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro r _
      exact smul_comm _ _ _
    simp_rw [hh]
    rw [L.map_sum_finset]
    apply Finset.sum_congr rfl
    intro r _
    exact L.map_smul_univ _ _
  have hr (r : ∀ q : E, ℝ) := actual_rational_family_regular F ζ hζ P C E hE μ
    (fun q => ActualCofactor.unit_mass F q.val) (fun q => v q (r q)) (fun _ => 1) t
  have ha (r : ∀ q : E, ℝ) (s : ℂ) : AnalyticAt ℂ
      (fun z => ∏ q : E, Complex.exp (z * (r q : ℂ))) s := by
    apply Finset.analyticAt_fun_prod
    intro q _
    fun_prop
  have hmer : MeromorphicOn (fun s => L (fun q => (localHalfDifferentFactor F q.val : ℂ) •
      (f s q (FiniteSourceTransport.parameterSource (C.canonical q.val).borel
        (C.canonical q.val).iwasawa (J q) (C.polarization q.val) .plus (φ q) s)).val 1)) Set.univ ∧
      AnalyticAt ℂ (fun s => L (fun q => (localHalfDifferentFactor F q.val : ℂ) •
        (f s q (FiniteSourceTransport.parameterSource (C.canonical q.val).borel
          (C.canonical q.val).iwasawa (J q) (C.polarization q.val) .plus (φ q) s)).val 1)) 0 := by
    simp_rw [he]
    constructor
    · intro s _
      exact MeromorphicAt.fun_sum (fun r _ => (ha r s).meromorphicAt.mul ((hr r).1 s (Set.mem_univ s)))
    · exact Finset.analyticAt_fun_sum _ (fun r _ => (ha r 0).mul (hr r).2)
  exact hmer

theorem exists_transported_norm_one_cofactor :
    let μ : ∀ q : E, Measure (LocalField F q.val) := fun q =>
      Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val)
    ∃ (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
        (C.canonical q.val).iwasawa .plus)
      (t : KPGlobalTorusFunctionData.E F ζ hζ) (b : ℂ → ℂ),
      KPGlobalTorusFunctionData.delta F ζ hζ t = 1 ∧
      MeromorphicOn b Set.univ ∧ AnalyticAt ℂ b 0 ∧ b 0 ≠ 0 ∧
      (∀ s : ℂ, b s = ActualCofactor.rationalStageEval F ζ hζ P C E hE t
        (fun q => (localHalfDifferentFactor F q.val : ℂ) •
          (actualCanonicalContinued F q.val ζ hζ (C.canonical q.val) (C.polarization q.val)
            (μ q) (ActualCofactor.unit_mass F q.val) .plus s
            (FiniteSourceTransport.parameterSource (C.canonical q.val).borel
              (C.canonical q.val).iwasawa (J q) (C.polarization q.val) .plus (φ q) s)).val 1) *
        ∏ _w : NumberField.InfinitePlace F, 2 * (Real.pi : ℂ) / ((1/3 : ℂ) + 2*s)) := by
  dsimp only
  let μ : ∀ q : E, Measure (LocalField F q.val) := fun q =>
    Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val)
  obtain ⟨φ,t,b₀,ht,hm₀,ha₀,hn₀,hb₀⟩ := NormOneCofactor.exists_norm_one_rational_cofactor F ζ hζ P C E hE
  let c (s : ℂ) := ActualCofactor.rationalStageEval F ζ hζ P C E hE t
    (fun q => (localHalfDifferentFactor F q.val : ℂ) •
      (actualCanonicalContinued F q.val ζ hζ (C.canonical q.val) (C.polarization q.val)
        (μ q) (ActualCofactor.unit_mass F q.val) .plus s
        (FiniteSourceTransport.parameterSource (C.canonical q.val).borel
          (C.canonical q.val).iwasawa (J q) (C.polarization q.val) .plus (φ q) s)).val 1)
  let a (s : ℂ) := ∏ _w : NumberField.InfinitePlace F, 2 * (Real.pi : ℂ) / ((1/3 : ℂ) + 2*s)
  let b (s : ℂ) := c s * a s
  have hc : MeromorphicOn c Set.univ ∧ AnalyticAt ℂ c 0 :=
    transported_family_regular F ζ hζ P C E hE J φ t
  have ha : MeromorphicOn a Set.univ := by
    intro s _
    have hprod : MeromorphicAt (∏ _w : NumberField.InfinitePlace F,
        (fun s : ℂ => 2 * (Real.pi : ℂ) / ((1/3 : ℂ) + 2*s))) s :=
      MeromorphicAt.prod (fun _ _ => analyticAt_const.meromorphicAt.div (by fun_prop))
    convert hprod using 1
    funext s
    simp only [a,Finset.prod_apply]
  have ha0 : AnalyticAt ℂ a 0 := by
    apply Finset.analyticAt_fun_prod
    intro w _
    exact analyticAt_const.div (by fun_prop) (by norm_num)
  refine ⟨φ,t,b,ht,fun s hs => (hc.1 s hs).mul (ha s hs),hc.2.mul ha0,?_,fun _ => rfl⟩
  have he : b 0 = b₀ 0 := by
    dsimp [b,c,a]
    simp_rw [FiniteSourceTransport.parameterSource_zero]
    exact (hb₀ 0).symm
  exact he.symm ▸ hn₀

open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor renaming actual_arch_trace_spherical_parameter_integral → actual_arch_trace_spherical_parameter_integral

theorem exists_transported_integral_cofactor :
    ∃ (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
        (C.canonical q.val).iwasawa .plus)
      (t : KPGlobalTorusFunctionData.E F ζ hζ) (b : ℂ → ℂ),
      KPGlobalTorusFunctionData.delta F ζ hζ t = 1 ∧
      MeromorphicOn b Set.univ ∧ AnalyticAt ℂ b 0 ∧ b 0 ≠ 0 ∧
      (∀ s : ℂ, -(1/6 : ℝ) < s.re →
        Integrable (fun x : ∀ q : E, LocalField F q.val =>
          ActualCofactor.rationalStageEval F ζ hζ P C E hE t
            (fun q => Complex.exp (s * (FiniteSourceTransport.localLogNorm
                (C.canonical q.val).borel (J q)
                ((C.canonical q.val).borel.liftedW⁻¹ * (C.canonical q.val).borel.upperRoot
                  (Multiplicative.ofAdd (x q)) * 1) : ℂ)) •
              (compactTrivialization (C.canonical q.val).borel (C.polarization q.val)
                (C.canonical q.val).iwasawa .plus 0 (φ q)).val
                ((C.canonical q.val).borel.liftedW⁻¹ * (C.canonical q.val).borel.upperRoot
                  (Multiplicative.ofAdd (x q)) * 1)))
          (Measure.pi (fun q : E => localNormalizedHaar F q.val)) ∧
        b s =
          (∫ x : ∀ q : E, LocalField F q.val,
            ActualCofactor.rationalStageEval F ζ hζ P C E hE t
              (fun q => Complex.exp (s * (FiniteSourceTransport.localLogNorm
                  (C.canonical q.val).borel (J q)
                  ((C.canonical q.val).borel.liftedW⁻¹ * (C.canonical q.val).borel.upperRoot
                    (Multiplicative.ofAdd (x q)) * 1) : ℂ)) •
                (compactTrivialization (C.canonical q.val).borel (C.polarization q.val)
                  (C.canonical q.val).iwasawa .plus 0 (φ q)).val
                  ((C.canonical q.val).borel.liftedW⁻¹ * (C.canonical q.val).borel.upperRoot
                    (Multiplicative.ofAdd (x q)) * 1))
            ∂(Measure.pi (fun q : E => localNormalizedHaar F q.val))) *
          ∏ _w : NumberField.InfinitePlace F, ∫ x : ℂ,
            KPComplexIntertwinerParameterMajorant.forwardSection s
              KPComplexStandardIntertwinerGerm.compactSpherical
              (KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent x * 1)
              ∂((2 : ℝ≥0∞) • KPCplxCharacterHaar.euclideanArea)) := by
  obtain ⟨φ,t,b,ht,hm,ha,hn,hb⟩ := exists_transported_norm_one_cofactor F ζ hζ P C E hE J
  refine ⟨φ,t,b,ht,hm,ha,hn,?_⟩
  intro s hs
  let ψ (q : E) := FiniteSourceTransport.parameterSource (C.canonical q.val).borel
    (C.canonical q.val).iwasawa (J q) (C.polarization q.val) .plus (φ q) s
  have hf := ActualCofactor.rational_finite_chamber_integral F ζ hζ P C E hE ψ t s hs
  have he (x : ∀ q : E, LocalField F q.val) := fun q : E =>
    FiniteSourceTransport.parameterSource_extension (C.canonical q.val).borel
      (C.canonical q.val).iwasawa (J q) (C.polarization q.val) .plus (φ q) s
      ((C.canonical q.val).borel.liftedW⁻¹ * (C.canonical q.val).borel.upperRoot
        (Multiplicative.ofAdd (x q)) * 1)
  have hfun : (fun x : ∀ q : E, LocalField F q.val => ActualCofactor.rationalStageEval F ζ hζ P C E hE t
      (fun q => (compactTrivialization (C.canonical q.val).borel (C.polarization q.val)
        (C.canonical q.val).iwasawa .plus s (ψ q)).val
        ((C.canonical q.val).borel.liftedW⁻¹ * (C.canonical q.val).borel.upperRoot
          (Multiplicative.ofAdd (x q)) * 1))) =
      (fun x : ∀ q : E, LocalField F q.val => ActualCofactor.rationalStageEval F ζ hζ P C E hE t
        (fun q => Complex.exp (s * (FiniteSourceTransport.localLogNorm
            (C.canonical q.val).borel (J q)
            ((C.canonical q.val).borel.liftedW⁻¹ * (C.canonical q.val).borel.upperRoot
              (Multiplicative.ofAdd (x q)) * 1) : ℂ)) •
          (compactTrivialization (C.canonical q.val).borel (C.polarization q.val)
            (C.canonical q.val).iwasawa .plus 0 (φ q)).val
            ((C.canonical q.val).borel.liftedW⁻¹ * (C.canonical q.val).borel.upperRoot
              (Multiplicative.ofAdd (x q)) * 1))) := by
    funext x
    congr 1
    funext q
    exact he x q
  rw [hfun] at hf
  refine ⟨hf.1,?_⟩
  rw [hb, hf.2]
  congr 1
  apply Finset.prod_congr rfl
  intro w _
  exact (actual_arch_trace_spherical_parameter_integral s hs).symm

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TransportedRationalCofactor

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.FullIntegralCompactIwasawa
section







noncomputable section
open scoped NumberField Classical Matrix
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualFullCompactTransport
open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPLocalStoneVonNeumann
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F)) (S : CanonicalFiniteInducingData F ζ hζ q)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem projection_eq (g : ActualCover F ζ hζ q) :
    S.borel.projection g = KPLocalSmoothRepresentation.projection F ζ hζ q g := by
  induction g using QuotientGroup.induction_on with
  | _ g => exact (S.openCell S.polarization).projection_eq g

theorem canonical_borel_ratio (b : S.borel.B)
    (hb : (b : ActualCover F ζ hζ q) ∈ KPLocalSmoothRepresentation.Borel F ζ hζ q) :
    S.borel.coordinate (S.borel.retract b) = KPRankOneInduction.borelRatio F q
      ⟨KPLocalSmoothRepresentation.projection F ζ hζ q b,hb⟩ := by
  let r := (KPRankOneInduction.borelRatio F q).comp
    ((KPRankOneInduction.borelProjection F q (KPLocalSmoothRepresentation.projection F ζ hζ q)).comp
      { toFun := fun b : S.borel.B => (⟨b.val, by change b.val ∈ actualBorel F ζ hζ q; rw [← S.borel_eq]; exact b.property⟩ : KPLocalSmoothRepresentation.Borel F ζ hζ q)
        map_one' := rfl
        map_mul' := fun _ _ => rfl })
  have ht (t : actualTorus F ζ hζ q) : r (S.borel.torus t) = S.borel.coordinate t := by
    apply Units.ext
    have hp := S.borel.torus_projection t
    rw [projection_eq] at hp
    dsimp only [r,MonoidHom.comp_apply]
    rw [KPRankOneInduction.borelRatio_eq F q _ (KubotaRankTwo.d (LocalField F q) (S.borel.coordinate t) 1) hp.symm]
    · simp [KubotaRankTwo.d, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    · simp [KubotaRankTwo.d, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hn (x : Multiplicative (LocalField F q)) : r (S.borel.upperRoot x) = 1 := by
    apply Units.ext
    have hp := S.borel.upperRoot_projection x
    rw [projection_eq] at hp
    dsimp only [r,MonoidHom.comp_apply]
    rw [KPRankOneInduction.borelRatio_eq F q _ (KubotaRankTwo.n (LocalField F q) x.toAdd) hp.symm]
    · simp [KubotaRankTwo.n, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    · simp [KubotaRankTwo.n, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  change _ = r b
  obtain ⟨x,hx⟩ := S.borel.borel_decomposition b
  conv_rhs => rw [hx,map_mul,ht,hn,mul_one]

theorem exists_full_compact_iwasawa :
    ∃ J : IwasawaData S.borel,
      (J.compact.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) =
        KPRankOneCartanGeometry.coveredK0 F ζ hζ q := by
  obtain ⟨J,hJ⟩ := ActualFiniteBorel.actual_compact_iwasawa F ζ hζ q
    (ActualFiniteBorel.chartDepth F ζ hζ q) (ActualFiniteBorel.chartDepth_admissible F ζ hζ q)
    S.heisenberg S.borel S.borel_eq (canonical_borel_ratio F ζ hζ q S)
  exact ⟨J,by rw [hJ]; rfl⟩

def fullCompactIwasawa : IwasawaData S.borel :=
  (exists_full_compact_iwasawa F ζ hζ q S).choose

theorem fullCompactIwasawa_compact :
    ((fullCompactIwasawa F ζ hζ q S).compact.toOpenSubgroup :
      Subgroup (ActualCover F ζ hζ q)) = KPRankOneCartanGeometry.coveredK0 F ζ hζ q :=
  (exists_full_compact_iwasawa F ζ hζ q S).choose_spec

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualFullCompactTransport

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.NativeSource
open NumberField
def arithmeticData (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) : SArithmeticData F where
  zeta12 := ζ
  primitive_zeta12 := hζ
  Sf := (Ideal.finite_factors (show Ideal.span ({(6 : 𝓞 F)} : Set (𝓞 F)) ≠ ⊥ from
    Ideal.span_singleton_eq_bot.not.mpr (by norm_num))).toFinset
  S₀ := ∅
  bad_subset := Finset.empty_subset _
  modulus := ⊤
  modulus_ne_zero := top_ne_bot
  above_six := by
    intro q hq
    simpa [Ideal.dvd_span_singleton] using hq
  modulus_support := by
    intro q hq
    exact False.elim (q.isMaximal.ne_top (top_le_iff.mp hq))

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.NativeSource

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualFullCompactTransport
open NumberField KPLocalPrincipalSeries KPLocalExceptionalConstruction
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)
variable (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
def fullCompactProfiles
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus) (s : ℂ) (q : E) :=
  FiniteSourceTransport.parameterSource (C.canonical q.val).borel
    (C.canonical q.val).iwasawa (fullCompactIwasawa F ζ hζ q.val (C.canonical q.val))
    (C.polarization q.val) .plus (φ q) s

open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor renaming actual_arch_trace_spherical_parameter_integral → actual_arch_trace_spherical_parameter_integral

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualFullCompactTransport

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FullCompactForwardFactor
section







noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.CurrentFullCompactBinding
open KPActualReflectionData KPLocalPrincipalSeries KPLocalExceptionalConstruction
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
 theorem forwardAbs_eq (q : KPFinitePlace F)
    (g : ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) :
    LocalCompactChange.forwardAbs F R.A.zeta12 R.A.primitive_zeta12 q (C.canonical q)
      (FaithfulSource.RepairedInducing.fullCompact R P C q) g =
    LocalCompactChange.forwardAbs F R.A.zeta12 R.A.primitive_zeta12 q (C.canonical q)
      (ActualFullCompactTransport.fullCompactIwasawa F R.A.zeta12 R.A.primitive_zeta12 q
        (C.canonical q)) g := by
  let J := FaithfulSource.RepairedInducing.fullCompact R P C q
  let J' := ActualFullCompactTransport.fullCompactIwasawa F R.A.zeta12 R.A.primitive_zeta12 q
    (C.canonical q)
  have hJ : J.compact.toOpenSubgroup.toSubgroup = J'.compact.toOpenSubgroup.toSubgroup :=
    (FaithfulSource.RepairedInducing.fullCompact_eq R P C q).trans
      (ActualFullCompactTransport.fullCompactIwasawa_compact F R.A.zeta12
        R.A.primitive_zeta12 q (C.canonical q)).symm
  have hk : (J.compactPart g).val ∈ J'.compact.toOpenSubgroup := by
    change (J.compactPart g).val ∈ J'.compact.toOpenSubgroup.toSubgroup
    rw [← hJ]
    exact (J.compactPart g).property
  have hg : g = (J.borelPart g).val * (J.compactPart g).val := J.decomposition g
  change LocalCompactChange.forwardAbs _ _ _ _ _ J g =
    LocalCompactChange.forwardAbs _ _ _ _ _ J' g
  rw [hg, LocalCompactChange.forwardAbs_factorization F R.A.zeta12 R.A.primitive_zeta12 q
    (C.canonical q) J, LocalCompactChange.forwardAbs_factorization F R.A.zeta12
    R.A.primitive_zeta12 q (C.canonical q) J' (J.borelPart g) ⟨_, hk⟩]
end DedekindZetaZeroFree.FourierContinuation.CurrentFullCompactBinding

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Spherical.CubicUnitShells
section







section

open scoped Valued
open MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector.NegativeShell
open KPLocalPrincipalSeries
noncomputable section
set_option autoImplicit false

theorem integral_cubic_shell_of_sphere_values
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation K).integer : Set K) = 1)
    (H : K → ℂ) (A : ℂ)
    (hCubic : ∀ a v : Kˣ,
      ((v⁻¹ : Kˣ) : K) ∈ (valuation K).integer →
      valuation K (v : K) = valuation K (a ^ 3 : Kˣ) →
      H (v : K) = normPower K ((a ^ 3)⁻¹ ^ 2) (2 / 3) * A)
    (n : ℕ) (hn : 3 ∣ n + 1) :
    (∫ x in negativeValuationShell K n, H x ∂μ) =
      (1 - (residueCardinality K : ℂ)⁻¹) *
        ((residueCardinality K : ℂ)⁻¹) ^ ((n + 1) / 3) * A := by
  classical
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  let q : ℝ := residueCardinality K
  have hq : 1 < q := by
    dsimp [q, residueCardinality]
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[K]))
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let B (j : ℤ) : Set K := {x | valuation K x ≤ e.symm (WithZero.exp j)}
  have hB (j : ℤ) : B j = {x | KPCubicHaar.abs K x ≤ q ^ j} := by
    ext x
    change valuation K x ≤ e.symm (WithZero.exp j) ↔ _
    rw [← e.toOrderIso.le_iff_le]
    change e (valuation K x) ≤ e (e.symm (WithZero.exp j)) ↔ _
    rw [e.apply_symm_apply]
    by_cases hx : x = 0
    · subst x
      simp [KPCubicHaar.abs, le_of_lt (zpow_pos hq0 j)]
    have he0 : e (valuation K x) ≠ 0 := by simpa [e] using hx
    simp only [Set.mem_setOf_eq, KPCubicHaar.abs, if_neg hx]
    change e (valuation K x) ≤ WithZero.exp j ↔ q ^ WithZero.log (e (valuation K x)) ≤ q ^ j
    rw [zpow_le_zpow_iff_right₀ hq, ← WithZero.exp_log he0, WithZero.exp_le_exp]
    simp
  have hBm (j : ℤ) : MeasurableSet (B j) := by
    apply IsClosed.measurableSet
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hxl : e.symm (WithZero.exp j) < valuation K x := by
      simpa only [B, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] using hx
    have hx0 : valuation K x ≠ 0 := ne_of_gt (lt_of_le_of_lt bot_le hxl)
    filter_upwards [(valuation K).locally_const hx0] with y hy
    change ¬ valuation K y ≤ e.symm (WithZero.exp j)
    rw [hy, not_le]
    exact hxl
  have hmass (j : ℤ) : μ (B j) = ENNReal.ofReal (q ^ j) := by
    rw [hB]
    simpa only [q, residueCardinality, hμ, mul_one] using
      NonarchimedeanHaarScaling.closedBall_measure K μ j
  have hs : negativeValuationShell K n = B (n + 1) \ B n := by
    ext x
    change e (valuation K x) = WithZero.exp ((n + 1 : ℕ) : ℤ) ↔
      valuation K x ≤ e.symm (WithZero.exp ((n : ℤ) + 1)) ∧
        ¬ valuation K x ≤ e.symm (WithZero.exp (n : ℤ))
    rw [← e.toOrderIso.le_iff_le, ← e.toOrderIso.le_iff_le]
    change e (valuation K x) = WithZero.exp ((n + 1 : ℕ) : ℤ) ↔
      e (valuation K x) ≤ e (e.symm (WithZero.exp ((n : ℤ) + 1))) ∧
        ¬ e (valuation K x) ≤ e (e.symm (WithZero.exp (n : ℤ)))
    rw [e.apply_symm_apply, e.apply_symm_apply, not_le]
    constructor
    · intro hx
      rw [hx]
      simp only [Nat.cast_add, Nat.cast_one, le_refl, WithZero.exp_lt_exp, and_true,
        true_and]
      omega
    · rintro ⟨hx1, hx2⟩
      have he0 : e (valuation K x) ≠ 0 := ne_of_gt (lt_trans (WithZero.exp_pos) hx2)
      rw [← WithZero.exp_log he0, WithZero.exp_le_exp] at hx1
      rw [← WithZero.exp_log he0, WithZero.exp_lt_exp] at hx2
      have hl : WithZero.log (e (valuation K x)) = ((n + 1 : ℕ) : ℤ) := by omega
      rw [← WithZero.exp_log he0, hl]
  have hsm : MeasurableSet (negativeValuationShell K n) := by
    rw [hs]
    exact (hBm _).diff (hBm _)
  have hsub : B (n : ℤ) ⊆ B ((n : ℤ) + 1) := by
    intro x hx
    change valuation K x ≤ e.symm (WithZero.exp (n : ℤ)) at hx
    exact hx.trans (e.symm.toOrderIso.monotone (by rw [WithZero.exp_le_exp]; omega))
  have hreal : μ.real (negativeValuationShell K n) = q ^ ((n : ℤ) + 1) - q ^ (n : ℤ) := by
    rw [hs, measureReal_diff hsub (hBm _) (by rw [hmass]; exact ENNReal.ofReal_ne_top)]
    simp only [measureReal_def, hmass, ENNReal.toReal_ofReal (le_of_lt (zpow_pos hq0 _))]
  let k : ℕ := (n + 1) / 3
  have hk : n + 1 = 3 * k := by
    dsimp [k]
    exact (Nat.mul_div_cancel' hn).symm
  obtain ⟨a₀, ha₀⟩ := valuation_surjective (e.symm (WithZero.exp (k : ℤ)))
  have ha0 : a₀ ≠ 0 := by
    intro h
    subst a₀
    have hh := congrArg e ha₀
    exact (WithZero.exp_ne_zero (a := (k : ℤ))) (by simpa using hh.symm)
  let a : Kˣ := Units.mk0 a₀ ha0
  have hea : e (valuation K (a : K)) = WithZero.exp (k : ℤ) := by
    change e (valuation K a₀) = _
    rw [ha₀, e.apply_symm_apply]
  have hea3 : e (valuation K (a ^ 3 : Kˣ)) = WithZero.exp ((n + 1 : ℕ) : ℤ) := by
    simp only [Units.val_pow_eq_pow_val, map_pow, hea, ← WithZero.exp_nsmul]
    congr 1
    rw [hk]
    push_cast
    simp [nsmul_eq_mul, mul_comm]
  have hp : normPower K ((a ^ 3)⁻¹ ^ 2) (2 / 3) = (q : ℂ) ^ (-4 * (k : ℤ)) := by
    have hev : e (valuation K (((a ^ 3)⁻¹ ^ 2 : Kˣ) : K)) = WithZero.exp (-6 * (k : ℤ)) := by
      simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_pow, map_inv₀,
        hea, ← WithZero.exp_nsmul, ← WithZero.exp_neg]
      congr 1
      simp only [nsmul_eq_mul]
      ring
    rw [normPower, localAbs, hev, WithZero.log_exp, Real.log_rpow hq0]
    change Complex.exp ((2 / 3) * (((-6 * (k : ℤ) : ℤ) : ℝ) * Real.log q : ℝ)) = _
    have heq : (2 / 3 : ℂ) * (((-6 * (k : ℤ) : ℤ) : ℝ) * Real.log q : ℝ) =
        ((-4 * (k : ℤ) : ℤ) : ℂ) * (Real.log q : ℂ) := by push_cast; ring
    rw [heq, Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hq0]
  have hval : Set.EqOn H (fun _ => (q : ℂ) ^ (-4 * (k : ℤ)) * A)
      (negativeValuationShell K n) := by
    intro x hx
    have hex : e (valuation K x) = WithZero.exp ((n + 1 : ℕ) : ℤ) := hx
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      simpa using hex
    let v : Kˣ := Units.mk0 x hx0
    have hvin : ((v⁻¹ : Kˣ) : K) ∈ (valuation K).integer := by
      change valuation K (x⁻¹) ≤ 1
      rw [← e.toOrderIso.le_iff_le]
      change e (valuation K (x⁻¹)) ≤ e 1
      rw [map_one, map_inv₀, map_inv₀, hex,
        ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    have hv : valuation K (v : K) = valuation K (a ^ 3 : Kˣ) := by
      apply e.injective
      exact hex.trans hea3.symm
    simpa only [hp, v, Units.val_mk0] using hCubic a v hvin hv
  rw [setIntegral_congr_fun hsm hval, setIntegral_const, hreal]
  change ((q ^ ((n : ℤ) + 1) - q ^ (n : ℤ) : ℝ) : ℂ) *
    ((q : ℂ) ^ (-4 * (k : ℤ)) * A) = _
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  push_cast
  rw [show (n : ℤ) + 1 = 3 * (k : ℤ) by exact_mod_cast hk]
  have hnz : (n : ℤ) = 3 * (k : ℤ) - 1 := by
    have hh : (n : ℤ) + 1 = 3 * (k : ℤ) := by exact_mod_cast hk
    omega
  rw [hnz]
  rw [zpow_sub₀ hqc, zpow_one]
  have hpowers : (q : ℂ) ^ (3 * (k : ℤ)) * (q : ℂ) ^ (-4 * (k : ℤ)) =
      (q : ℂ) ^ (-(k : ℤ)) := by
    rw [← zpow_add₀ hqc]
    congr 1
    ring
  change ((q : ℂ) ^ (3 * (k : ℤ)) - (q : ℂ) ^ (3 * (k : ℤ)) / (q : ℂ)) *
    ((q : ℂ) ^ (-4 * (k : ℤ)) * A) =
      (1 - (q : ℂ)⁻¹) * ((q : ℂ)⁻¹) ^ k * A
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  calc
    _ = (1 - (q : ℂ)⁻¹) *
        ((q : ℂ) ^ (3 * (k : ℤ)) * (q : ℂ) ^ (-4 * (k : ℤ))) * A := by ring
    _ = _ := by rw [hpowers]

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector.NegativeShell

end

section

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector.NegativeShell
open KPLocalPrincipalSeries KPLocalStoneVonNeumann
noncomputable section
set_option autoImplicit false

open LocalFieldTheory.IsNonarchimedeanLocalField

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (q : HeightOneSpectrum (𝓞 F)) (S : RawFiniteInducingData F ζ hζ q)
private theorem central (P : Polarization S.heisenberg)
    (e : rootsOfUnity 3 F) (V : InducedModule P) :
    tau P ((S.openCell P).centralTorus e) V = (ordinaryIota F ζ hζ e : ℂ) • V := by
  have hg := (S.openCell P).genuine .plus e V
  simpa [inducingAction, inducingScalar, deltaHalf, borelAction,
    S.borel.retract_torus, (S.openCell P).central_coordinate, normPower,
    localAbs_one, S.openCell_ordinary] using hg
private theorem rootmul (P : Polarization S.heisenberg)
    (a b : (LocalField F q)ˣ) :
    (S.openCell P).rootTorus a * (S.openCell P).rootTorus b =
      (S.openCell P).centralTorus
        (KPHilbert.B3 F ζ hζ (Sum.inr q) (a ^ 2) (b ^ 2) ^ 2) *
          (S.openCell P).rootTorus (a * b) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul]
  rw [← S.torus_full, (S.openCell P).torus_eq,
    ← S.torus_full, (S.openCell P).torus_eq,
    ← S.torus_full, (S.openCell P).central_eq,
    ← S.torus_full, (S.openCell P).torus_eq]
  simp only [KPRankOneOpenCellKernel.hLift]
  rw [KPPGLLocalCover.A_mul, mul_pow]
private theorem tame (hgood : valuation (LocalField F q) (6 : LocalField F q) = 1) :
    ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3 := by
  have hunit : IsUnit (6 : KPTameCompact.O F q) :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation (LocalField F q)))).mpr (by rw [map_ofNat]; exact hgood)
  letI : Nontrivial (KPTameCompact.O F q ⧸ KPTameCompact.p F q) := by
    change Nontrivial (IsLocalRing.ResidueField (valuation (LocalField F q)).integer)
    infer_instance
  intro hc
  have hz : (6 : KPTameCompact.O F q ⧸ KPTameCompact.p F q) = 0 := by
    apply (ringChar.spec _ 6).mpr
    rw [hc]
    norm_num
  have hu := hunit.map (Ideal.Quotient.mk (KPTameCompact.p F q))
  rw [map_ofNat, hz] at hu
  exact not_isUnit_zero hu
private theorem invmask (P : Polarization S.heisenberg) (V : InducedModule P)
    (hu : ∀ u : (KPTameCompact.O F q)ˣ,
      tau P ((S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u)) V = V)
    (u : (KPTameCompact.O F q)ˣ) (v : (LocalField F q)ˣ) :
    tau P (((S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u * v))⁻¹) V =
      (ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q)
        (KPTameCompact.unitInclusion F q u ^ 2) (v ^ 2) ^ 2) : ℂ) •
        tau P (((S.openCell P).rootTorus v)⁻¹) V := by
  let a := (S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u)
  let b := (S.openCell P).rootTorus v
  let r := (S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u * v)
  let z := (S.openCell P).centralTorus (KPHilbert.B3 F ζ hζ (Sum.inr q)
    (KPTameCompact.unitInclusion F q u ^ 2) (v ^ 2) ^ 2)
  have he : a * b = z * r := rootmul F ζ hζ q S P _ _
  have hr : r⁻¹ = b⁻¹ * a⁻¹ * z := by
    apply inv_eq_of_mul_eq_one_left
    rw [mul_assoc, ← he]
    simp [mul_assoc]
  have ha : tau P a⁻¹ V = V := by
    have hh := congrArg (tau P a⁻¹) (hu u)
    rw [← Module.End.mul_apply, ← map_mul] at hh
    simpa [a] using hh.symm
  change tau P r⁻¹ V = _
  rw [hr, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    central F ζ hζ q S, map_smul, ha, map_smul]
private theorem phase (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ) (hπ : valuationMap (LocalField F q) (Additive.ofMul π) = -1)
    (u : (KPTameCompact.O F q)ˣ) (v : (LocalField F q)ˣ) :
    KPHilbert.B3 F ζ hζ (Sum.inr q)
      (KPTameCompact.unitInclusion F q u ^ 2) (v ^ 2) ^ 2 =
        KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q u) ^
          (8 * valuationMap (LocalField F q) (Additive.ofMul v)) := by
  have hp : valuationMap (LocalField F q) (Additive.ofMul π⁻¹) = 1 := by
    rw [valuationMap_ofMul_inv, hπ]; norm_num
  obtain ⟨w, hw⟩ := exists_integerUnit_mul_uniformizer_zpow (LocalField F q) π⁻¹ hp v
  have hwB := KPTameCompact.B3_units F q ζ hζ ht u w
  have ha := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.1 π
    (KPTameCompact.unitInclusion F q u)
  simp only [KPHilbert.B3_canonical] at hwB ha ⊢
  simp only [map_pow, MonoidHom.pow_apply]
  conv_lhs => rw [← hw]
  simp only [map_mul, MonoidHom.mul_apply, map_zpow, MonoidHom.zpow_apply,
    map_inv, MonoidHom.inv_apply]
  change KPHilbert.finiteThreePairing F ζ hζ q
    (ClassFieldTheory.powerClass (LocalField F q) 3 (KPTameCompact.unitInclusion F q u))
    (ClassFieldTheory.powerClass (LocalField F q) 3 ((integerUnitsToFieldUnits (LocalField F q)) w)) = 1 at hwB
  rw [hwB, one_mul, ← ha]
  simp only [inv_zpow, inv_inv, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

private theorem valunit (u : (KPTameCompact.O F q)ˣ) :
    valuation (LocalField F q) (KPTameCompact.unitInclusion F q u : LocalField F q) = 1 := by
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation (LocalField F q)))).mp u.isUnit

private theorem detecting
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (KPTameCompact.K F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (KPTameCompact.K F q)
      (valuation (KPTameCompact.K F q) (π : KPTameCompact.K F q)) =
        WithZero.exp (-1 : ℤ))
    (e : ℤ) (he : (e : ZMod 3) ≠ 0) :
    ∃ u : (KPTameCompact.O F q)ˣ,
      (((KPLocalCover.coefficientEmbedding F ζ hζ
        (KPLocalCover.threeToSix F
          (KPHilbert.B3 F ζ hζ (Sum.inr q) π
            (KPTameCompact.unitInclusion F q u)))) : ℂ) ^ e) ≠ 1 := by
  let K := KPTameCompact.K F q
  let p := ClassFieldTheory.powerClass K (3 : ℕ+)
  let B := KPHilbert.finiteThreePairing F ζ hζ q
  have hvπ : valuationMap K (Additive.ofMul π) = -1 := by
    change Multiplicative.toAdd (WithZero.unzero _) = -1
    rw [WithZero.toAdd_unzero_eq_log]
    change WithZero.log ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (KPTameCompact.K F q))
      (valuation (KPTameCompact.K F q) (π : KPTameCompact.K F q))) = -1
    rw [hπ, WithZero.log_exp]
  have hvπinv : valuationMap K (Additive.ofMul π⁻¹) = 1 := by
    rw [valuationMap_ofMul_inv, hvπ]
    norm_num
  by_contra hn
  push Not at hn
  have hu : ∀ u : (KPTameCompact.O F q)ˣ,
      B (p (π ^ e)) (p (KPTameCompact.unitInclusion F q u)) = 1 := by
    intro u
    have hc : KPLocalCover.coefficientEmbedding F ζ hζ
        (KPLocalCover.threeToSix F
          (KPHilbert.B3 F ζ hζ (Sum.inr q) π
            (KPTameCompact.unitInclusion F q u)) ^ e) = 1 := by
      apply Units.ext
      simpa only [map_zpow, Units.val_zpow_eq_zpow_val, Units.val_one] using hn u
    have h6 := KPLocalCover.coefficientEmbedding_injective F ζ hζ
      (hc.trans (map_one _).symm)
    have h3 : (KPHilbert.B3 F ζ hζ (Sum.inr q) π
        (KPTameCompact.unitInclusion F q u)) ^ e = 1 := by
      apply Subtype.ext
      exact congrArg (fun z : rootsOfUnity 6 F => (z : Fˣ))
        (by simpa only [← map_zpow, map_one] using h6)
    rw [KPHilbert.B3_canonical] at h3
    simpa only [p, B, map_zpow, MonoidHom.zpow_apply] using h3
  have hs : B (p π) (p π) = 1 := by
    simpa only [KPHilbert.B3_canonical] using
      ((KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 π).1
  have hall : ∀ x : Kˣ, B (p (π ^ e)) (p x) = 1 := by
    intro x
    obtain ⟨u, hx⟩ := exists_integerUnit_mul_uniformizer_zpow K π⁻¹ hvπinv x
    rw [← hx]
    simp only [map_mul, map_zpow, map_inv, MonoidHom.zpow_apply, MonoidHom.inv_apply]
    have huu := hu u
    simp only [map_zpow, MonoidHom.zpow_apply] at huu
    change B (p π) (p ((integerUnitsToFieldUnits K) u)) ^ e = 1 at huu
    rw [huu]
    simp [hs]
  have hclass : p (π ^ e) = 1 := by
    apply NormalizedSymbolTransport.inverseTransport_left_nondegenerate
      (KPHilbert.finiteRootsThree F ζ hζ q)
      (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 3 (KPHilbert.rootsThree F ζ hζ) q)
      (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_isLocallyHilbert F 3
        (KPHilbert.rootsThree F ζ hζ) q).2.2.1.1
    intro b
    induction b using QuotientGroup.induction_on with
    | H x => exact hall x
  obtain ⟨t, ht⟩ := (ClassFieldTheory.powerClass_eq_one_iff K 3 (π ^ e)).mp hclass
  have hv := congrArg (fun x : Kˣ => valuationMap K (Additive.ofMul x)) ht
  change valuationMap K (Additive.ofMul (t ^ (3 : ℕ))) =
    valuationMap K (Additive.ofMul (π ^ e)) at hv
  rw [valuationMap_ofMul_pow, valuationMap_ofMul_zpow, hvπ] at hv
  apply he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd e 3).mpr
  refine ⟨-valuationMap K (Additive.ofMul t), ?_⟩
  linarith

theorem actual_noncubic_shell_unit_eigenvalue
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : HeightOneSpectrum (𝓞 F))
    (S : RawFiniteInducingData F ζ hζ q)
    (hgood : valuation (LocalField F q) (6 : LocalField F q) = 1)
    (P : Polarization S.heisenberg)
    (V : InducedModule P) (H : LocalField F q → ℂ)
    (t : actualTorus F ζ hζ q)
    (hBruhat : ∀ v : (LocalField F q)ˣ,
      ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q →
      H (v : LocalField F q) =
        normPower (LocalField F q) (v⁻¹ ^ 2) (1 / 2) *
          ((tau P) (((S.openCell P).rootTorus v)⁻¹) V).val t)
    (hUnit : ∀ u : (KPTameCompact.O F q)ˣ,
      tau P ((S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u)) V = V)
    (n : ℕ) (hn : ¬ 3 ∣ n + 1) :
    ∃ (u : (LocalField F q)ˣ) (c : ℂ),
      valuation (LocalField F q) (u : LocalField F q) = 1 ∧ c ≠ 1 ∧
      ∀ x ∈ negativeValuationShell (LocalField F q) n,
        H ((u : LocalField F q) * x) = c * H x := by
  have ht := tame F q hgood
  obtain ⟨πa, hπa⟩ := valuationMap_surjective (LocalField F q) (-1)
  let π := Additive.toMul πa
  have hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ) := by
    have hv : WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q))) = -1 := by
      change Multiplicative.toAdd (WithZero.unzero _) = -1 at hπa
      rw [WithZero.toAdd_unzero_eq_log] at hπa
      exact hπa
    rw [← hv, WithZero.exp_log]
    simp
  have he : ((8 * ((n + 1 : ℕ) : ℤ) : ℤ) : ZMod 3) ≠ 0 := by
    intro he
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp he
    have hn' : (3 : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by omega
    exact hn (by exact_mod_cast hn')
  obtain ⟨u, hu⟩ := detecting
    F ζ hζ q ht π hπ (8 * ((n + 1 : ℕ) : ℤ)) he
  let c : ℂ := (ordinaryIota F ζ hζ
    (KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q u)) : ℂ) ^
      (8 * ((n + 1 : ℕ) : ℤ))
  refine ⟨KPTameCompact.unitInclusion F q u, c, valunit F q u, hu, ?_⟩
  intro x hx
  have hx0 : x ≠ 0 := by
    intro hh
    simp [negativeValuationShell, hh] at hx
  let v : (LocalField F q)ˣ := Units.mk0 x hx0
  have hv : valuationMap (LocalField F q) (Additive.ofMul v) = ((n + 1 : ℕ) : ℤ) := by
    change Multiplicative.toAdd (WithZero.unzero _) = _
    rw [WithZero.toAdd_unzero_eq_log]
    change WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) x)) = _
    rw [hx, WithZero.log_exp]
  have hvint : ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q := by
    change valuation (LocalField F q) (↑v⁻¹) ≤ 1
    apply (map_le_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q))).mp
    simp only [map_one, Units.val_inv_eq_inv_val, map_inv₀]
    change (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) x))⁻¹ ≤ 1
    rw [hx]
    rw [← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  have huvint : (((KPTameCompact.unitInclusion F q u * v)⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q := by
    change valuation (LocalField F q) (↑(KPTameCompact.unitInclusion F q u * v)⁻¹) ≤ 1
    simp only [Units.val_inv_eq_inv_val, Units.val_mul, map_inv₀, map_mul, valunit F q u, one_mul]
    simpa only [Valuation.mem_integer_iff, Units.val_inv_eq_inv_val, map_inv₀] using hvint
  have hnrm : normPower (LocalField F q) ((KPTameCompact.unitInclusion F q u * v)⁻¹ ^ 2) (1 / 2) =
      normPower (LocalField F q) (v⁻¹ ^ 2) (1 / 2) := by
    unfold normPower localAbs
    congr 4
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mul,
      map_pow, map_inv₀, map_mul, valunit F q u, one_mul]
  change H (↑(KPTameCompact.unitInclusion F q u * v)) = c * H (↑v)
  rw [hBruhat _ huvint, hBruhat _ hvint, hnrm, invmask F ζ hζ q S P V hUnit,
    phase F ζ hζ q ht π hπa u v, hv, map_zpow, Units.val_zpow_eq_zpow_val]
  change _ * (c • tau P (((S.openCell P).rootTorus v)⁻¹) V).val t = _
  change _ * (c * _) = _
  ring

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector.NegativeShell

end

section

open scoped Valued
open MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector.NegativeShell
noncomputable section
set_option autoImplicit false

theorem integral_shell_eq_zero_of_unit_eigenfunction
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (H : K → ℂ) (n : ℕ) (u : Kˣ)
    (hu : valuation K (u : K) = 1)
    (c : ℂ) (hc : c ≠ 1)
    (hEigen : ∀ x ∈ negativeValuationShell K n,
      H ((u : K) * x) = c * H x) :
    (∫ x in negativeValuationShell K n, H x ∂μ) = 0 := by
  classical
  set s := negativeValuationShell K n with hs_def
  have hu0 : (u : K) ≠ 0 := u.ne_zero

  have habs : KPCubicHaar.abs K (u : K) = 1 := by
    rw [KPCubicHaar.abs, if_neg hu0, hu]
    simp
  have hmap : Measure.map (fun x : K => (u : K) * x) μ = μ := by
    rw [NonarchimedeanHaarScaling.map_mul K μ (u : K) hu0, habs]
    simp
  have hval (x : K) : valuation K ((u : K) * x) = valuation K x := by
    rw [map_mul, hu, one_mul]

  let φ : K ≃ᵐ K :=
    { toEquiv :=
        { toFun := fun x => (u : K) * x
          invFun := fun x => ((u⁻¹ : Kˣ) : K) * x
          left_inv := by intro x; simp [mul_assoc]
          right_inv := by intro x; simp [mul_assoc] }
      measurable_toFun := (continuous_const.mul continuous_id).measurable
      measurable_invFun := (continuous_const.mul continuous_id).measurable }
  have hmapφ : Measure.map φ μ = μ := hmap
  have hpre : φ ⁻¹' s = s := by
    show (fun x : K => (u : K) * x) ⁻¹' s = s
    rw [hs_def]
    ext x
    simp only [Set.mem_preimage, negativeValuationShell, Set.mem_setOf_eq, hval]
  have hs : MeasurableSet s := by
    rw [hs_def]
    apply IsOpen.measurableSet
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hx0 : valuation K x ≠ 0 := by
      intro h
      have hh := hx
      change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x) =
        WithZero.exp ((n + 1 : ℕ) : ℤ) at hh
      simp [h] at hh
    filter_upwards [(valuation K).locally_const hx0] with y hy
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K y) =
      WithZero.exp ((n + 1 : ℕ) : ℤ)
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x) =
      WithZero.exp ((n + 1 : ℕ) : ℤ) at hx
    simpa only [hy] using hx

  have h1 : (∫ x in s, H x ∂μ) = ∫ x in s, H (φ x) ∂μ := by
    conv_lhs => rw [← hmapφ]
    rw [MeasureTheory.setIntegral_map_equiv φ H s, hpre]

  have h2 : (∫ x in s, H (φ x) ∂μ) = c * ∫ x in s, H x ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_congr_ae hs
    filter_upwards with x hx
    exact hEigen x hx
  have hfix : (∫ x in s, H x ∂μ) = c * ∫ x in s, H x ∂μ := h1.trans h2
  have hc1 : (1 - c) * (∫ x in s, H x ∂μ) = 0 := by
    rw [sub_mul, one_mul]
    exact sub_eq_zero.mpr hfix
  have hzero : (∫ x in s, H x ∂μ) = 0 := by
    rcases mul_eq_zero.mp hc1 with h | h
    · exact absurd (sub_eq_zero.mp h) (Ne.symm hc)
    · exact h
  simpa only [hs_def] using hzero

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector.NegativeShell

end

section

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector
open KPLocalPrincipalSeries KPLocalStoneVonNeumann
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (q : HeightOneSpectrum (𝓞 F)) (S : RawFiniteInducingData F ζ hζ q)

namespace BruhatPhase
open KPRankOneOpenCellKernel
private lemma winv (K : Type*) [Field K] : (KubotaRankTwo.w K)⁻¹ = KubotaRankTwo.d K (-1) (-1) * KubotaRankTwo.w K := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
private lemma Xwinv (K : Type*) [Field K] : KubotaRankTwo.X K (KubotaRankTwo.w K)⁻¹ = -1 := by
  rw [winv]
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply]
private lemma Xwnw (K : Type*) [Field K] (v : Kˣ) :
    KubotaRankTwo.X K ((KubotaRankTwo.w K)⁻¹ * KubotaRankTwo.n K (-((v⁻¹ : Kˣ) : K)) * (KubotaRankTwo.w K)⁻¹) = -v⁻¹ := by
  rw [winv]
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply, Units.ne_zero]

private lemma BoneL (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) 1 a = 1 :=
  KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 a
private lemma BoneR (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) a 1 = 1 :=
  KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 a
private lemma BnegR (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) a (-1) = 1 :=
  (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 a |>.2.1
private lemma sigmanR (g : KubotaRankTwo.GL2 (LocalField F q)) (s : LocalField F q) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q) g (KubotaRankTwo.n (LocalField F q) s) = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, BoneL, BoneR]
private lemma sigww : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
    (KubotaRankTwo.w (LocalField F q)) (KubotaRankTwo.w (LocalField F q))⁻¹ = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, Xwinv, BoneL, BoneR]
private lemma sigwnw (v : (LocalField F q)ˣ) : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
    ((KubotaRankTwo.w (LocalField F q))⁻¹ * KubotaRankTwo.n (LocalField F q) (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)))
    (KubotaRankTwo.w (LocalField F q))⁻¹ = 1 := by
  simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, Xwnw, KubotaRankTwo.X_mul_n,
    Xwinv, map_mul, map_inv, KubotaRankTwo.det_n, KubotaRankTwo.det_w, inv_one, one_mul,
    mul_one, one_pow]
  have hr : (-v⁻¹) / (-1) = v⁻¹ := by simp
  rw [hr, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 v⁻¹ |>.1, BoneL]
  simp
private lemma Xdnw (K : Type*) [Field K] (v : Kˣ) (s : K) :
    KubotaRankTwo.X K (KubotaRankTwo.d K (v ^ 2) 1 * KubotaRankTwo.n K s * (KubotaRankTwo.w K)⁻¹) = -1 := by
  rw [winv]
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply]
private lemma Bselfpow (a : (LocalField F q)ˣ) (m n : ℤ) :
    KPHilbert.B3 F ζ hζ (Sum.inr q) (a ^ m) (a ^ n) = 1 := by
  let BL (b : (LocalField F q)ˣ) : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := fun x => KPHilbert.B3 F ζ hζ (Sum.inr q) x b
      map_one' := BoneL F ζ hζ q b
      map_mul' := fun x y => (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 x y b }
  let BR : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := KPHilbert.B3 F ζ hζ (Sum.inr q) a
      map_one' := BoneR F ζ hζ q a
      map_mul' := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 a }
  change BL (a ^ n) (a ^ m) = 1
  rw [map_zpow]
  change (BR (a ^ n)) ^ m = 1
  rw [map_zpow]
  change (KPHilbert.B3 F ζ hζ (Sum.inr q) a a ^ n) ^ m = 1
  rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 a |>.1]
  simp
private lemma BnegL (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) (-1) a = 1 := by
  rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.1, BnegR]
  simp

private lemma sigdnw (v : (LocalField F q)ˣ) (s : LocalField F q) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
      (KubotaRankTwo.d (LocalField F q) (v ^ 2) 1 * KubotaRankTwo.n (LocalField F q) s)
      (KubotaRankTwo.w (LocalField F q))⁻¹ = 1 := by
  simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, Xdnw, KubotaRankTwo.X_mul_n,
    KubotaRankTwo.X_d, Xwinv, map_mul, map_inv, KubotaRankTwo.det_n, KubotaRankTwo.det_w,
    KubotaRankTwo.det_d, inv_one, mul_one, div_one, one_mul, one_pow]
  rw [BnegL, BoneR]
  simp
private lemma Xscalar (K : Type*) [Field K] (v : Kˣ) :
    KubotaRankTwo.X K (Matrix.GeneralLinearGroup.scalar (Fin 2) v) = v := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.scalar]
private lemma Xscalar_mul (K : Type*) [Field K] (v : Kˣ) (g : KubotaRankTwo.GL2 K) :
    KubotaRankTwo.X K (Matrix.GeneralLinearGroup.scalar (Fin 2) v * g) = v * KubotaRankTwo.X K g := by
  classical
  apply Units.ext
  simp only [KubotaRankTwo.X, Units.val_mk0, Units.val_mul]
  unfold KubotaRankTwo.x
  have he (i j : Fin 2) : (Matrix.GeneralLinearGroup.scalar (Fin 2) v * g) i j = (v : K) * g i j := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.scalar]
  rw [he 1 0, he 1 1]
  simp only [mul_eq_zero, v.ne_zero, false_or]
  split_ifs <;> rfl
private lemma sigscalar (v : (LocalField F q)ˣ) (s : LocalField F q) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) v⁻¹)
      (KubotaRankTwo.d (LocalField F q) (v ^ 2) 1 * KubotaRankTwo.n (LocalField F q) ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
        (KubotaRankTwo.w (LocalField F q))⁻¹ * KubotaRankTwo.n (LocalField F q) s) = 1 := by
  change KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
    ((Matrix.GeneralLinearGroup.scalar (Fin 2)) v⁻¹) _ = 1
  unfold KPLocalCover.sigmaTwo KubotaElementaryLastArgument.tau
  simp only [Xscalar_mul, Xscalar,
    KubotaRankTwo.X_mul_n, Xdnw,
    KubotaRankTwo.det,
    Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, inv_one, mul_one]
  have h1 : v⁻¹ * (-1) / v⁻¹ = -1 := by simp
  rw [h1, BnegL]
  have hB : KPHilbert.B3 F ζ hζ (Sum.inr q) (v⁻¹ ^ 2) (v ^ 2) = 1 := by
    convert Bselfpow F ζ hζ q v (-2) 2 using 1 <;> simp
  simp only [map_mul, map_inv, KubotaRankTwo.det_n, KubotaRankTwo.det_w,
    KubotaRankTwo.det_d, inv_one, mul_one, ← inv_pow, hB, one_pow]

theorem actual_bruhat_kappa_eq_one (v : (LocalField F q)ˣ) (s : LocalField F q) : KPRankOneOpenCellKernel.kappa F ζ hζ q v s = 1 := by
  rw [KPRankOneOpenCellKernel.kappa, bruhatLeft, bruhatRight, signedWeyl_eq_prescribed_signed]
  have he : ∀ x : (LocalField F q)ˣ,
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) x).epsilon = 1 := fun _ => rfl
  have hg : ∀ x : (LocalField F q)ˣ,
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) x).g = Matrix.GeneralLinearGroup.scalar (Fin 2) x := fun _ => rfl
  simp only [KPLocalCover.mul_epsilon, KPLocalCover.inv_epsilon, KPLocalCover.mul_g,
    KPLocalCover.inv_g, KPStandardLocalRootLifts.signedW, KPStandardLocalRootLifts.N,
    KPStandardLocalRootLifts.A, he, hg,
    KPLocalCover.sectionMap_epsilon, KPLocalCover.sectionMap_g]
  simp only [sigww F ζ hζ q, sigmanR F ζ hζ q, sigwnw F ζ hζ q,
    sigdnw F ζ hζ q, sigscalar F ζ hζ q, one_mul, mul_one,
    inv_one, div_one]
end BruhatPhase

private theorem shell_weyl_mem
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :
    S.borel.liftedW ∈
      (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
        (KPGoodCompactSplitting.kStar F ζ hζ q ht))).range := by
  refine ⟨KPStandardLocalRootLifts.integralA F q (-1) *
    KPStandardLocalRootLifts.integralW F q, ?_⟩
  rw [map_mul, (S.openCell S.polarization).weyl_eq]
  change _ = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
    (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) *
      KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q))
  rw [map_mul, KPStandardLocalRootLifts.W_eq_compact F ζ hζ q ht]
  have hA := KPStandardLocalRootLifts.A_eq_compact F ζ hζ q ht (-1)
  have hu : KPTameCompact.unitInclusion F q (-1) = -1 := by
    apply Units.ext
    rfl
  rw [hu] at hA
  rw [hA]
  rfl

theorem actual_compact_spherical_bruhat_value
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (P : Polarization S.heisenberg)
    (f : sectionSpace S.borel P .plus 0)
    (hfixed : ∀ k : KPTameCompact.K0 F q,
      IPlus S.borel P
        (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
          (KPGoodCompactSplitting.kStar F ζ hζ q ht)) k) f = f)
    (v : (LocalField F q)ˣ)
    (hv : ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q) :
    f.val (S.borel.liftedW⁻¹ *
      (S.borel.upperRoot (Multiplicative.ofAdd (v : LocalField F q)) : ActualCover F ζ hζ q)) =
    inducingAction S.borel P .plus 0
      (S.borel.upperRoot (Multiplicative.ofAdd
          (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q))) *
        (S.borel.torus ((S.openCell P).rootTorus v))⁻¹ *
        (S.borel.torus ((S.openCell P).centralTorus
          (KPRankOneOpenCellKernel.kappa F ζ hζ q v 0)))⁻¹)
      (f.val 1) := by
  let B := S.openCell P
  let k := (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
    (KPGoodCompactSplitting.kStar F ζ hζ q ht)
  have hw : S.borel.liftedW⁻¹ ∈ k.range :=
    k.range.inv_mem (shell_weyl_mem F ζ hζ q S ht)
  have hn : (S.borel.upperRoot (Multiplicative.ofAdd
      (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q))) : ActualCover F ζ hζ q) ∈ k.range := by
    refine ⟨KPStandardLocalRootLifts.integralN F q
      ⟨-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q), ?_⟩, ?_⟩
    · exact (KPTameCompact.O F q).neg_mem hv
    · rw [B.upper_eq]
      change _ = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) _)
      rw [KPStandardLocalRootLifts.N_eq_compact F ζ hζ q ht
        ⟨-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q),
          (KPTameCompact.O F q).neg_mem hv⟩]
      rfl
  obtain ⟨a, ha⟩ := k.range.mul_mem (k.range.mul_mem hw hn) hw
  have hval : f.val (S.borel.liftedW⁻¹ *
      (S.borel.upperRoot (Multiplicative.ofAdd
        (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q))) : ActualCover F ζ hζ q) *
      S.borel.liftedW⁻¹) = f.val 1 := by
    have hh := congrArg (fun z : sectionSpace S.borel P .plus 0 => z.val 1) (hfixed a)
    change f.val (1 * k a) = f.val 1 at hh
    simpa only [one_mul, ha] using hh
  have hb := KPRankOneOpenCellKernel.lifted_bruhat_identity F ζ hζ q v 0
  have hn0 : KPRankOneOpenCellKernel.nLift F ζ hζ q 0 = 1 := by
    simp only [KPRankOneOpenCellKernel.nLift, KPPGLLocalCover.N,
      KPStandardLocalRootLifts.N_zero, map_one]
  simp only [hn0, zero_add, mul_one] at hb
  rw [← B.weyl_eq, ← B.upper_eq, ← B.upper_eq,
    ← B.upper_eq, ← B.torus_eq, ← B.central_eq] at hb
  have he : S.borel.liftedW⁻¹ *
      (S.borel.upperRoot (Multiplicative.ofAdd (v : LocalField F q)) : ActualCover F ζ hζ q) =
      ((S.borel.upperRoot (Multiplicative.ofAdd
          (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q))) *
        (S.borel.torus (B.rootTorus v))⁻¹ *
        (S.borel.torus (B.centralTorus (KPRankOneOpenCellKernel.kappa F ζ hζ q v 0)))⁻¹ :
          S.borel.B) : ActualCover F ζ hζ q) *
      (S.borel.liftedW⁻¹ *
        (S.borel.upperRoot (Multiplicative.ofAdd
          (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q))) : ActualCover F ζ hζ q) *
        S.borel.liftedW⁻¹) := by
    rw [hb]
    have hi : (S.borel.upperRoot (Multiplicative.ofAdd
        (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q))) : ActualCover F ζ hζ q) =
        (S.borel.upperRoot (Multiplicative.ofAdd
          ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)) : ActualCover F ζ hζ q)⁻¹ := by
      rw [← Subgroup.coe_inv, ← map_inv]
      rfl
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hi]
    group
  rw [he, f.property.1, hval]

theorem actual_compact_spherical_bruhat_coordinate
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (P : Polarization S.heisenberg)
    (f : sectionSpace S.borel P .plus 0)
    (hfixed : ∀ k : KPTameCompact.K0 F q,
      IPlus S.borel P
        (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
          (KPGoodCompactSplitting.kStar F ζ hζ q ht)) k) f = f)
    (v : (LocalField F q)ˣ)
    (hv : ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q)
    (t : actualTorus F ζ hζ q) :
    (f.val (S.borel.liftedW⁻¹ *
      (S.borel.upperRoot (Multiplicative.ofAdd (v : LocalField F q)) : ActualCover F ζ hζ q))).val t =
    (ordinaryIota F ζ hζ (KPRankOneOpenCellKernel.kappa F ζ hζ q v 0) : ℂ)⁻¹ *
      normPower (LocalField F q) (v⁻¹ ^ 2) (1 / 2) *
      ((tau P) (((S.openCell P).rootTorus v)⁻¹) (f.val 1)).val t := by
  rw [actual_compact_spherical_bruhat_value F ζ hζ q S ht P f hfixed v hv]
  let B := S.openCell P
  have hc (e : rootsOfUnity 3 F) (V : InducedModule P) :
      inducingAction S.borel P .plus 0 (S.borel.torus (B.centralTorus e)) V =
        (ordinaryIota F ζ hζ e : ℂ) • V := by
    change inducingScalar S.borel 0 _ • borelAction S.borel P .plus _ V = _
    rw [B.genuine, S.openCell_ordinary]
    simp [inducingScalar, deltaHalf, S.borel.retract_torus,
      B.central_coordinate, normPower, localAbs_one]
  have hci (e : rootsOfUnity 3 F) (V : InducedModule P) :
      inducingAction S.borel P .plus 0 (S.borel.torus (B.centralTorus e))⁻¹ V =
        (ordinaryIota F ζ hζ e : ℂ)⁻¹ • V := by
    have hh := hc e (inducingAction S.borel P .plus 0
      (S.borel.torus (B.centralTorus e))⁻¹ V)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply] at hh
    conv_rhs => rw [hh, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  have hr (V : InducedModule P) :
      inducingAction S.borel P .plus 0 (S.borel.torus (B.rootTorus v))⁻¹ V =
        normPower (LocalField F q) (v⁻¹ ^ 2) (1 / 2) •
          (tau P) ((B.rootTorus v)⁻¹) V := by
    simp [inducingAction, inducingScalar, deltaHalf, borelAction,
      ← map_inv, S.borel.retract_torus, B.coordinate_eq,
      normPower, inv_pow]
    rw [map_inv, B.coordinate_eq]
  simp only [map_mul, Module.End.mul_apply]
  rw [upperRoot_trivial, hci, map_smul, hr]
  change _ = _
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem actual_compact_spherical_bruhat_coordinate_phase_free
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (P : Polarization S.heisenberg)
    (f : sectionSpace S.borel P .plus 0)
    (hfixed : ∀ k : KPTameCompact.K0 F q,
      IPlus S.borel P
        (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
          (KPGoodCompactSplitting.kStar F ζ hζ q ht)) k) f = f)
    (v : (LocalField F q)ˣ)
    (hv : ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q)
    (t : actualTorus F ζ hζ q) :
    (f.val (S.borel.liftedW⁻¹ *
      (S.borel.upperRoot (Multiplicative.ofAdd (v : LocalField F q)) :
        ActualCover F ζ hζ q))).val t =
      normPower (LocalField F q) (v⁻¹ ^ 2) (1 / 2) *
        ((tau P) (((S.openCell P).rootTorus v)⁻¹) (f.val 1)).val t := by
  rw [actual_compact_spherical_bruhat_coordinate F ζ hζ q S ht P f hfixed v hv t,
    BruhatPhase.actual_bruhat_kappa_eq_one, map_one, Units.val_one, inv_one, one_mul]

theorem actual_compact_spherical_identity_unit_fixed
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (P : Polarization S.heisenberg)
    (f : sectionSpace S.borel P .plus 0)
    (hfixed : ∀ k : KPTameCompact.K0 F q,
      IPlus S.borel P
        (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
          (KPGoodCompactSplitting.kStar F ζ hζ q ht)) k) f = f)
    (u : (KPTameCompact.O F q)ˣ)
    (a : actualTorus F ζ hζ q)
    (ha : (a : ActualCover F ζ hζ q) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u)) :
    tau P a (f.val 1) = f.val 1 := by
  have hc : S.borel.coordinate a = KPTameCompact.unitInclusion F q u :=
    S.coordinate_lift a _ ha
  have hv : valuation (LocalField F q)
      ((KPTameCompact.unitInclusion F q u : (LocalField F q)ˣ) : LocalField F q) = 1 := by
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation (LocalField F q)))).mp u.isUnit
  have hs : inducingScalar S.borel 0 (S.borel.torus a) = 1 := by
    simp [inducingScalar, deltaHalf, S.borel.retract_torus, hc, normPower,
      localAbs, hv]
  have hk : ((S.borel.torus a : S.borel.B) : ActualCover F ζ hζ q) =
      (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
        (KPGoodCompactSplitting.kStar F ζ hζ q ht))
          (KPStandardLocalRootLifts.integralA F q u)) := by
    rw [S.torus_full, ha]
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) _) = _
    rw [KPStandardLocalRootLifts.A_eq_compact F ζ hζ q ht]
    rfl
  have he := congrArg (fun g : sectionSpace S.borel P .plus 0 => g.val 1)
    (hfixed (KPStandardLocalRootLifts.integralA F q u))
  change f.val (1 * _) = f.val 1 at he
  rw [one_mul, ← hk] at he
  have hb := f.property.1 (S.borel.torus a) 1
  rw [mul_one] at hb
  rw [hb] at he
  simpa [inducingAction, hs, borelAction, S.borel.retract_torus] using he

theorem actual_rootTorus_cube_mul (P : Polarization S.heisenberg)
    (a u : (LocalField F q)ˣ) :
    (S.openCell P).rootTorus (a ^ 3 * u) =
      (S.borel.cubeLift (a ^ 2) : actualTorus F ζ hζ q) *
        (S.openCell P).rootTorus u := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul]
  rw [S.cube_actual, ← S.torus_full, (S.openCell P).torus_eq,
    KPRankOneOpenCellKernel.hLift, ← S.torus_full, (S.openCell P).torus_eq,
    KPRankOneOpenCellKernel.hLift, KPPGLLocalCover.A_mul]
  have hb : KPHilbert.B3 F ζ hζ (Sum.inr q) ((a ^ 2) ^ 3) (u ^ 2) = 1 :=
    ((KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.1 (a ^ 2) (u ^ 2)).1
  rw [hb, one_pow, map_one, one_mul]
  congr 1
  simp only [mul_pow, ← pow_mul]

theorem actual_compact_spherical_cube_unit_bruhat_coordinate
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (P : Polarization S.heisenberg)
    (f : sectionSpace S.borel P .plus 0)
    (hfixed : ∀ k : KPTameCompact.K0 F q,
      IPlus S.borel P
        (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
          (KPGoodCompactSplitting.kStar F ζ hζ q ht)) k) f = f)
    (a : (LocalField F q)ˣ) (u : (KPTameCompact.O F q)ˣ)
    (ha : (((a ^ 3 * KPTameCompact.unitInclusion F q u)⁻¹ :
      (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q)
    (t : actualTorus F ζ hζ q) :
    (f.val (S.borel.liftedW⁻¹ *
      (S.borel.upperRoot (Multiplicative.ofAdd
        (a ^ 3 * KPTameCompact.unitInclusion F q u : (LocalField F q)ˣ)) :
          ActualCover F ζ hζ q))).val t =
      normPower (LocalField F q) ((a ^ 3)⁻¹ ^ 2) (2 / 3) * (f.val 1).val t := by
  have hu : localAbs (LocalField F q) (KPTameCompact.unitInclusion F q u) = 1 := by
    have hv : valuation (LocalField F q)
        ((KPTameCompact.unitInclusion F q u : (LocalField F q)ˣ) : LocalField F q) = 1 :=
      (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers (valuation (LocalField F q)))).mp u.isUnit
    simp [localAbs, hv]
  have hui : localAbs (LocalField F q) ((KPTameCompact.unitInclusion F q u)⁻¹ ^ 2) = 1 := by
    have hv : valuation (LocalField F q)
        ((KPTameCompact.unitInclusion F q (u⁻¹ ^ 2) : (LocalField F q)ˣ) : LocalField F q) = 1 :=
      (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers (valuation (LocalField F q)))).mp (u⁻¹ ^ 2).isUnit
    simp only [map_pow, map_inv] at hv
    unfold localAbs
    rw [hv]
    simp
  have hm : normPower (LocalField F q)
      ((a ^ 3 * KPTameCompact.unitInclusion F q u)⁻¹ ^ 2) (1 / 2) =
      normPower (LocalField F q) ((a ^ 3)⁻¹ ^ 2) (1 / 2) := by
    simp only [normPower, mul_inv, mul_pow, localAbs_mul, hui, mul_one]
  rw [actual_compact_spherical_bruhat_coordinate F ζ hζ q S ht P f hfixed _ ha t,
    BruhatPhase.actual_bruhat_kappa_eq_one, map_one, Units.val_one, inv_one,
    one_mul, hm, actual_rootTorus_cube_mul, mul_inv_rev, map_mul,
    Module.End.mul_apply, ← Subgroup.coe_inv, tau_hasCentralCharacter]
  have hc : (S.heisenberg.ω.toMonoidHom ((S.borel.cubeLift (a ^ 2))⁻¹) : ℂ) =
      normPower (LocalField F q) ((a ^ 2)⁻¹ ^ 3) (1 / 6) := by
    change (S.heisenberg.ω ((S.borel.cubeLift (a ^ 2))⁻¹) : ℂ) = _
    rw [← S.borel.cubeLift.map_inv, S.borel.exceptional_cube]
  rw [hc, map_smul]
  have hf : tau P (((S.openCell P).rootTorus
      (KPTameCompact.unitInclusion F q u))⁻¹) (f.val 1) = f.val 1 := by
    have htau := actual_compact_spherical_identity_unit_fixed F ζ hζ q S ht P f
      hfixed (u ^ 2) ((S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u))
      (by rw [← S.torus_full, (S.openCell P).torus_eq,
        KPRankOneOpenCellKernel.hLift, map_pow])
    have h := congrArg (tau P (((S.openCell P).rootTorus
      (KPTameCompact.unitInclusion F q u))⁻¹)) htau
    simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply] using h.symm
  rw [hf]
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  have he : (a ^ 2)⁻¹ ^ 3 = (a ^ 3)⁻¹ ^ 2 := by group
  rw [he, ← mul_assoc]
  congr 1
  unfold normPower
  rw [← Complex.exp_add]
  congr 1
  ring

theorem actual_centralTorus_action (P : Polarization S.heisenberg)
    (e : rootsOfUnity 3 F) (V : InducedModule P) :
    tau P ((S.openCell P).centralTorus e) V =
      (ordinaryIota F ζ hζ e : ℂ) • V := by
  have hg := (S.openCell P).genuine .plus e V
  simpa [inducingAction, inducingScalar, deltaHalf, borelAction,
    S.borel.retract_torus, (S.openCell P).central_coordinate, normPower,
    localAbs_one, S.openCell_ordinary] using hg

theorem actual_rootTorus_mul (P : Polarization S.heisenberg)
    (a b : (LocalField F q)ˣ) :
    (S.openCell P).rootTorus a * (S.openCell P).rootTorus b =
      (S.openCell P).centralTorus
        (KPHilbert.B3 F ζ hζ (Sum.inr q) (a ^ 2) (b ^ 2) ^ 2) *
          (S.openCell P).rootTorus (a * b) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul]
  rw [← S.torus_full, (S.openCell P).torus_eq,
    ← S.torus_full, (S.openCell P).torus_eq,
    ← S.torus_full, (S.openCell P).central_eq,
    ← S.torus_full, (S.openCell P).torus_eq]
  simp only [KPRankOneOpenCellKernel.hLift]
  rw [KPPGLLocalCover.A_mul, mul_pow]

theorem actual_cubic_sphere_unit_decomposition
    (a v : (LocalField F q)ˣ)
    (hv : valuation (LocalField F q) (v : LocalField F q) =
      valuation (LocalField F q) (a ^ 3 : (LocalField F q)ˣ)) :
    ∃ u : (KPTameCompact.O F q)ˣ,
      v = a ^ 3 * KPTameCompact.unitInclusion F q u := by
  let w : (LocalField F q)ˣ := v / a ^ 3
  have hw : valuation (LocalField F q) (w : LocalField F q) = 1 := by
    change valuation (LocalField F q) (v / a ^ 3 : (LocalField F q)ˣ) = 1
    rw [Units.val_div_eq_div_val, map_div₀, hv, div_self]
    exact (map_ne_zero (valuation (LocalField F q))).mpr (Units.ne_zero _)
  let z : KPTameCompact.O F q := ⟨(w : LocalField F q), by
    change valuation (LocalField F q) (w : LocalField F q) ≤ 1
    rw [hw]⟩
  have hz : IsUnit z :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation (LocalField F q)))).mpr hw
  obtain ⟨u, hu⟩ := hz
  refine ⟨u, ?_⟩
  have hwu : KPTameCompact.unitInclusion F q u = w := by
    apply Units.ext
    exact congrArg (fun c : KPTameCompact.O F q => (c : LocalField F q)) hu
  rw [hwu]
  simp [w, div_eq_mul_inv, mul_comm]

theorem actual_compact_spherical_cubic_sphere_coordinate
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (P : Polarization S.heisenberg)
    (f : sectionSpace S.borel P .plus 0)
    (hfixed : ∀ k : KPTameCompact.K0 F q,
      IPlus S.borel P
        (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
          (KPGoodCompactSplitting.kStar F ζ hζ q ht)) k) f = f)
    (a v : (LocalField F q)ˣ)
    (ha : ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q)
    (hv : valuation (LocalField F q) (v : LocalField F q) =
      valuation (LocalField F q) (a ^ 3 : (LocalField F q)ˣ))
    (t : actualTorus F ζ hζ q) :
    (f.val (S.borel.liftedW⁻¹ *
      (S.borel.upperRoot (Multiplicative.ofAdd (v : LocalField F q)) :
        ActualCover F ζ hζ q))).val t =
      normPower (LocalField F q) ((a ^ 3)⁻¹ ^ 2) (2 / 3) * (f.val 1).val t := by
  obtain ⟨u, hu⟩ := actual_cubic_sphere_unit_decomposition F q a v hv
  subst v
  exact actual_compact_spherical_cube_unit_bruhat_coordinate F ζ hζ q S ht P f
    hfixed a u ha t

theorem actual_compact_spherical_negative_shell_coordinate
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : HeightOneSpectrum (𝓞 F))
    (S : RawFiniteInducingData F ζ hζ q)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hgood : valuation (LocalField F q) (6 : LocalField F q) = 1)
    (P : Polarization S.heisenberg)
    (f : sectionSpace S.borel P .plus 0)
    (hfixed : ∀ k : KPTameCompact.K0 F q,
      IPlus S.borel P
        (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
          (KPGoodCompactSplitting.kStar F ζ hζ q ht)) k) f = f)
    (n : ℕ) (t : actualTorus F ζ hζ q) :
    (∫ x : LocalField F q in negativeValuationShell (LocalField F q) n,
      (f.val (S.borel.liftedW⁻¹ *
        (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q))).val t ∂μ) =
      if 3 ∣ n + 1 then
        (1 - (residueCardinality (LocalField F q) : ℂ)⁻¹) *
          ((residueCardinality (LocalField F q) : ℂ)⁻¹) ^ ((n + 1) / 3) *
          (f.val 1).val t
      else 0 := by
  classical
  let H : LocalField F q → ℂ := fun x =>
    (f.val (S.borel.liftedW⁻¹ *
      (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q))).val t
  by_cases hn : 3 ∣ n + 1
  · rw [if_pos hn]
    exact NegativeShell.integral_cubic_shell_of_sphere_values
      (LocalField F q) μ hμ H ((f.val 1).val t)
      (fun a v ha hv => actual_compact_spherical_cubic_sphere_coordinate
        F ζ hζ q S ht P f hfixed a v ha hv t) n hn
  · rw [if_neg hn]
    have hBruhat := fun (v : (LocalField F q)ˣ)
        (hv : ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q) =>
      actual_compact_spherical_bruhat_coordinate_phase_free
        F ζ hζ q S ht P f hfixed v hv t
    have hUnit : ∀ u : (KPTameCompact.O F q)ˣ,
        tau P ((S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u))
          (f.val 1) = f.val 1 := by
      intro u
      exact actual_compact_spherical_identity_unit_fixed F ζ hζ q S ht P f
        hfixed (u ^ 2) ((S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u))
        (by rw [← S.torus_full, (S.openCell P).torus_eq,
          KPRankOneOpenCellKernel.hLift, map_pow])
    obtain ⟨u, c, hu, hc, hEigen⟩ :=
      NegativeShell.actual_noncubic_shell_unit_eigenvalue
        F ζ hζ q S hgood P (f.val 1) H t hBruhat hUnit n hn
    exact NegativeShell.integral_shell_eq_zero_of_unit_eigenfunction
      (LocalField F q) μ H n u hu c hc hEigen

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Spherical.TameCubicShells
section








section

set_option autoImplicit false
noncomputable section
namespace DedekindZetaZeroFree.KPLocalTameIntertwiningBlock
open scoped NumberField Classical Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPRankOneTameSphericalFactor
open LocalFieldTheory.IsNonarchimedeanLocalField
open KPExceptionalRaw.FiniteSource.GoodSphericalVector

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (q : HeightOneSpectrum (𝓞 F)) (S : KPExceptionalRaw.RawFiniteInducingData F ζ hζ q)

private theorem tame_invmask (P : Polarization S.heisenberg) (V : InducedModule P)
    (hu : ∀ u : (KPTameCompact.O F q)ˣ,
      tau P ((S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u)) V = V)
    (u : (KPTameCompact.O F q)ˣ) (v : (LocalField F q)ˣ) :
    tau P (((S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u * v))⁻¹) V =
      (ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q)
        (KPTameCompact.unitInclusion F q u ^ 2) (v ^ 2) ^ 2) : ℂ) •
        tau P (((S.openCell P).rootTorus v)⁻¹) V := by
  let a := (S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u)
  let b := (S.openCell P).rootTorus v
  let r := (S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u * v)
  let z := (S.openCell P).centralTorus (KPHilbert.B3 F ζ hζ (Sum.inr q)
    (KPTameCompact.unitInclusion F q u ^ 2) (v ^ 2) ^ 2)
  have he : a * b = z * r := actual_rootTorus_mul F ζ hζ q S P _ _
  have hr : r⁻¹ = b⁻¹ * a⁻¹ * z := by
    apply inv_eq_of_mul_eq_one_left
    rw [mul_assoc, ← he]
    simp [mul_assoc]
  have ha : tau P a⁻¹ V = V := by
    have hh := congrArg (tau P a⁻¹) (hu u)
    rw [← Module.End.mul_apply, ← map_mul] at hh
    simpa [a] using hh.symm
  change tau P r⁻¹ V = _
  rw [hr, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    actual_centralTorus_action F ζ hζ q S, map_smul, ha, map_smul]
  rfl
private theorem tame_phase (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ) (hπ : valuationMap (LocalField F q) (Additive.ofMul π) = -1)
    (u : (KPTameCompact.O F q)ˣ) (v : (LocalField F q)ˣ) :
    KPHilbert.B3 F ζ hζ (Sum.inr q)
      (KPTameCompact.unitInclusion F q u ^ 2) (v ^ 2) ^ 2 =
        KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q u) ^
          (8 * valuationMap (LocalField F q) (Additive.ofMul v)) := by
  have hp : valuationMap (LocalField F q) (Additive.ofMul π⁻¹) = 1 := by
    rw [valuationMap_ofMul_inv, hπ]; norm_num
  obtain ⟨w, hw⟩ := exists_integerUnit_mul_uniformizer_zpow (LocalField F q) π⁻¹ hp v
  have hwB := KPTameCompact.B3_units F q ζ hζ ht u w
  have ha := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.1 π
    (KPTameCompact.unitInclusion F q u)
  simp only [KPHilbert.B3_canonical] at hwB ha ⊢
  simp only [map_pow, MonoidHom.pow_apply]
  conv_lhs => rw [← hw]
  simp only [map_mul, MonoidHom.mul_apply, map_zpow, MonoidHom.zpow_apply,
    map_inv, MonoidHom.inv_apply]
  change KPHilbert.finiteThreePairing F ζ hζ q
    (ClassFieldTheory.powerClass (LocalField F q) 3 (KPTameCompact.unitInclusion F q u))
    (ClassFieldTheory.powerClass (LocalField F q) 3 ((integerUnitsToFieldUnits (LocalField F q)) w)) = 1 at hwB
  rw [hwB, one_mul, ← ha]
  simp only [inv_zpow, inv_inv, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

private theorem tame_valunit (u : (KPTameCompact.O F q)ˣ) :
    valuation (LocalField F q) (KPTameCompact.unitInclusion F q u : LocalField F q) = 1 := by
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation (LocalField F q)))).mp u.isUnit

theorem tame_noncubic_shell_unit_eigenvalue
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : HeightOneSpectrum (𝓞 F))
    (S : KPExceptionalRaw.RawFiniteInducingData F ζ hζ q)
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (P : Polarization S.heisenberg)
    (V : InducedModule P) (H : LocalField F q → ℂ)
    (t : actualTorus F ζ hζ q)
    (hBruhat : ∀ v : (LocalField F q)ˣ,
      ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q →
      H (v : LocalField F q) =
        normPower (LocalField F q) (v⁻¹ ^ 2) (1 / 2) *
          ((tau P) (((S.openCell P).rootTorus v)⁻¹) V).val t)
    (hUnit : ∀ u : (KPTameCompact.O F q)ˣ,
      tau P ((S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u)) V = V)
    (n : ℕ) (hn : ¬ 3 ∣ n + 1) :
    ∃ (u : (LocalField F q)ˣ) (c : ℂ),
      valuation (LocalField F q) (u : LocalField F q) = 1 ∧ c ≠ 1 ∧
      ∀ x ∈ negativeValuationShell (LocalField F q) n,
        H ((u : LocalField F q) * x) = c * H x := by
  obtain ⟨πa, hπa⟩ := valuationMap_surjective (LocalField F q) (-1)
  let π := Additive.toMul πa
  have hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ) := by
    have hv : WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q))) = -1 := by
      change Multiplicative.toAdd (WithZero.unzero _) = -1 at hπa
      rw [WithZero.toAdd_unzero_eq_log] at hπa
      exact hπa
    rw [← hv, WithZero.exp_log]
    simp
  have he : ((8 * ((n + 1 : ℕ) : ℤ) : ℤ) : ZMod 3) ≠ 0 := by
    intro he
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp he
    have hn' : (3 : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by omega
    exact hn (by exact_mod_cast hn')
  obtain ⟨u, hu⟩ := KPTameTransposeLowShellSupport.exists_tame_cubic_unit_detecting_exponent
    F ζ hζ q ht π hπ (8 * ((n + 1 : ℕ) : ℤ)) he
  let c : ℂ := (ordinaryIota F ζ hζ
    (KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q u)) : ℂ) ^
      (8 * ((n + 1 : ℕ) : ℤ))
  refine ⟨KPTameCompact.unitInclusion F q u, c, tame_valunit F q u, hu, ?_⟩
  intro x hx
  have hx0 : x ≠ 0 := by
    intro hh
    simp [negativeValuationShell, hh] at hx
  let v : (LocalField F q)ˣ := Units.mk0 x hx0
  have hv : valuationMap (LocalField F q) (Additive.ofMul v) = ((n + 1 : ℕ) : ℤ) := by
    change Multiplicative.toAdd (WithZero.unzero _) = _
    rw [WithZero.toAdd_unzero_eq_log]
    change WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) x)) = _
    rw [hx, WithZero.log_exp]
  have hvint : ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q := by
    change valuation (LocalField F q) (↑v⁻¹) ≤ 1
    apply (map_le_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q))).mp
    simp only [map_one, Units.val_inv_eq_inv_val, map_inv₀]
    change (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) x))⁻¹ ≤ 1
    rw [hx]
    rw [← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  have huvint : (((KPTameCompact.unitInclusion F q u * v)⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q := by
    change valuation (LocalField F q) (↑(KPTameCompact.unitInclusion F q u * v)⁻¹) ≤ 1
    simp only [Units.val_inv_eq_inv_val, Units.val_mul, map_inv₀, map_mul, tame_valunit F q u, one_mul]
    simpa only [Valuation.mem_integer_iff, Units.val_inv_eq_inv_val, map_inv₀] using hvint
  have hnrm : normPower (LocalField F q) ((KPTameCompact.unitInclusion F q u * v)⁻¹ ^ 2) (1 / 2) =
      normPower (LocalField F q) (v⁻¹ ^ 2) (1 / 2) := by
    unfold normPower localAbs
    congr 4
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mul,
      map_pow, map_inv₀, map_mul, tame_valunit F q u, one_mul]
  change H (↑(KPTameCompact.unitInclusion F q u * v)) = c * H (↑v)
  rw [hBruhat _ huvint, hBruhat _ hvint, hnrm, tame_invmask F ζ hζ q S P V hUnit,
    tame_phase F ζ hζ q ht π hπa u v, hv, map_zpow, Units.val_zpow_eq_zpow_val]
  change _ * (c • tau P (((S.openCell P).rootTorus v)⁻¹) V).val t = _
  change _ * (c * _) = _
  ring

theorem tame_actual_compact_spherical_negative_shell_coordinate
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : HeightOneSpectrum (𝓞 F))
    (S : KPExceptionalRaw.RawFiniteInducingData F ζ hζ q)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (P : Polarization S.heisenberg)
    (f : sectionSpace S.borel P .plus 0)
    (hfixed : ∀ k : KPTameCompact.K0 F q,
      IPlus S.borel P
        (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
          (KPGoodCompactSplitting.kStar F ζ hζ q ht)) k) f = f)
    (n : ℕ) (t : actualTorus F ζ hζ q) :
    (∫ x : LocalField F q in negativeValuationShell (LocalField F q) n,
      (f.val (S.borel.liftedW⁻¹ *
        (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q))).val t ∂μ) =
      if 3 ∣ n + 1 then
        (1 - (residueCardinality (LocalField F q) : ℂ)⁻¹) *
          ((residueCardinality (LocalField F q) : ℂ)⁻¹) ^ ((n + 1) / 3) *
          (f.val 1).val t
      else 0 := by
  classical
  let H : LocalField F q → ℂ := fun x =>
    (f.val (S.borel.liftedW⁻¹ *
      (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q))).val t
  by_cases hn : 3 ∣ n + 1
  · rw [if_pos hn]
    exact NegativeShell.integral_cubic_shell_of_sphere_values
      (LocalField F q) μ hμ H ((f.val 1).val t)
      (fun a v ha hv => actual_compact_spherical_cubic_sphere_coordinate
        F ζ hζ q S ht P f hfixed a v ha hv t) n hn
  · rw [if_neg hn]
    have hBruhat := fun (v : (LocalField F q)ˣ)
        (hv : ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ KPTameCompact.O F q) =>
      actual_compact_spherical_bruhat_coordinate_phase_free
        F ζ hζ q S ht P f hfixed v hv t
    have hUnit : ∀ u : (KPTameCompact.O F q)ˣ,
        tau P ((S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u))
          (f.val 1) = f.val 1 := by
      intro u
      exact actual_compact_spherical_identity_unit_fixed F ζ hζ q S ht P f
        hfixed (u ^ 2) ((S.openCell P).rootTorus (KPTameCompact.unitInclusion F q u))
        (by rw [← S.torus_full, (S.openCell P).torus_eq,
          KPRankOneOpenCellKernel.hLift, map_pow])
    obtain ⟨u, c, hu, hc, hEigen⟩ :=
      tame_noncubic_shell_unit_eigenvalue
        F ζ hζ q S ht P (f.val 1) H t hBruhat hUnit n hn
    exact NegativeShell.integral_shell_eq_zero_of_unit_eigenfunction
      (LocalField F q) μ H n u hu c hc hEigen

end DedekindZetaZeroFree.KPLocalTameIntertwiningBlock

end

end

section

set_option autoImplicit false
noncomputable section
namespace DedekindZetaZeroFree.KPLocalTameIntertwiningBlock
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneTameSphericalFactor

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

include hμ in

theorem tame_spherical_zero_shells_of_actual_compact
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hcompact : (S.iwasawa.compact.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) =
      (actualGoodCompactSplit F ζ hζ q ht).range)
    (φ : compactPicture S.borel P S.iwasawa .plus)
    (hφ : IsSphericalVector (LocalField F q) S.borel P S.iwasawa .plus φ) :
    ∀ n : ℕ, (∫ x in
      KPExceptionalRaw.FiniteSource.GoodSphericalVector.negativeValuationShell
        (LocalField F q) n,
      ((compactTrivialization S.borel P S.iwasawa .plus 0 φ).val
        (S.borel.liftedW⁻¹ *
          (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q))).val 1 ∂μ) =
      if 3 ∣ n + 1 then
        (haarMass (LocalField F q) μ : ℂ) *
        (1 - (residueCardinality (LocalField F q) : ℂ)⁻¹) *
        ((residueCardinality (LocalField F q) : ℂ)⁻¹) ^ ((n + 1) / 3) else 0 := by
  intro n
  have hf : ∀ k : KPTameCompact.K0 F q,
      IPlus S.borel P (actualGoodCompactSplit F ζ hζ q ht k)
        (compactTrivialization S.borel P S.iwasawa .plus 0 φ) =
          compactTrivialization S.borel P S.iwasawa .plus 0 φ := by
    intro k
    have hk : actualGoodCompactSplit F ζ hζ q ht k ∈ S.iwasawa.compact.toOpenSubgroup := by
      change _ ∈ (S.iwasawa.compact.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q))
      rw [hcompact]
      exact ⟨k, rfl⟩
    exact hφ.2 0 ⟨_, hk⟩
  have hs := tame_actual_compact_spherical_negative_shell_coordinate
    F ζ hζ q (rawInducingAlias F ζ hζ q S) μ hμ ht P
    (compactTrivialization S.borel P S.iwasawa .plus 0 φ) hf n 1
  have hmass : haarMass (LocalField F q) μ = 1 := by
    simp [haarMass, hμ]
  simp only [rawInducingAlias, hφ.1 0, mul_one] at hs
  simp only [hmass, Complex.ofReal_one, one_mul]
  convert hs using 1

end DedekindZetaZeroFree.KPLocalTameIntertwiningBlock

end

end

end
