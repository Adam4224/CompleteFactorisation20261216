-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0644
public import DZ436.P0660
public import DZ436.P0607
public import DZ436.P0503
public import DZ436.P0460
public import DZ436.P0655
public import DZ436.P0645
public import DZ436.P0434
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0379
public import DZ436.P0572
public import DZ436.P0600
public import DZ436.P0664
public import DZ436.P0658
public import DZ436.P0649
public import DedekindZetaZeroFree.LFunctions.Dedekind.EulerProductRegrouping
public import DZ436.P0336
public import DZ436.P0372
public import DZ436.P0535

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.GaussianKernelMoments
section







namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem mellin_gaussian (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (prior : Nonempty (JointResidualConstantTermSources R N)) : Nonempty (JointMellinGaussianSources R N) := by
  obtain ⟨C⟩ := prior
  exact ⟨{ toJointResidualConstantTermSources := C, mellin := GaussianSmoothing.mellinGaussian C.transport C.packet }⟩

end DedekindZetaZeroFree.ThetaExpansion

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.WeightedDescentAndZeroDigits
section










set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources ThetaProfileHaarSheets ThetaSheetExactUnfolding
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

namespace QuotientDescent
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

theorem mask_frequency (m : ThetaReflectionData.Row R.A) (a : Fˣ)
    (ha : ∀ p ∈ ThetaDigitAverage.rowPrimes R.A m.val m.property,
      p.valuation F (a : F) ≤ 1) :
    (∑ d : Digits R m, digitWeight R m d * (adelicTraceCharacter F
      (algebraMap F (KPAdeles F) (a : F) * digitParameter R m d) : ℂ)) =
    ∏ p : ThetaDigitAverage.rowPrimes R.A m.val m.property,
      let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
      sexticUnitPower (ThetaBranch.residueCharacter R.A R.σ ⟨p.val, hp⟩)
        (ThetaDigitAverage.rowExponent R.A m.val p.val) (ThetaBranch.unitResidue p.val a) := by
  let P := ThetaDigitAverage.rowPrimes R.A m.val m.property
  let f (p : P) (d : ThetaDigitAverage.Residue p.val) : ℂ :=
    let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
    sexticFourierMask (ThetaBranch.residueCharacter R.A R.σ ⟨p.val, hp⟩)
      (Characters.psi R ⟨p.val, hp⟩) (ThetaDigitAverage.rowExponent R.A m.val p.val) d *
      Characters.psi R ⟨p.val, hp⟩ (ThetaBranch.unitResidue p.val a * d)
  have hterm (d : Digits R m) : digitWeight R m d * (adelicTraceCharacter F
      (algebraMap F (KPAdeles F) (a : F) * digitParameter R m d) : ℂ) = ∏ p : P, f p (d p) := by
    rw [selected_digit_phase R m a ha]
    unfold digitWeight
    dsimp only [f]
    rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  calc
    _ = ∏ p : P, ∑ d : ThetaDigitAverage.Residue p.val, f p d := (Fintype.prod_sum f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
      exact sextic_fourier_mask_inversion R ⟨p.val, hp⟩ (ThetaDigitAverage.rowExponent R.A m.val p.val)
        (ThetaBranch.unitResidue p.val a)

theorem theta_descent (C : JointMellinGaussianSources R N) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (γ : R.A.Gamma) (y : R.A.G) :
    signedDigits R C.sources C.realization v m b (γ.val * y) =
      signedDigits R C.sources C.realization v m b y := by
  obtain ⟨q, ⟨u, hu, rfl⟩, hq⟩ := γ.property
  let u' : R.A.U := ⟨u, hu⟩
  have hγ : γ.val = R.A.diagonal (u'.val ^ 6) := hq.symm
  rw [hγ]
  unfold signedDigits
  rw [← (digitReindex R m u').sum_comp]
  apply Finset.sum_congr rfl
  intro d _
  rw [digitWeight_reindex, selected_theta_digit_reindex R C]

theorem upper_descent (C : JointMellinGaussianSources R N) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (γ : R.A.Gamma) (y : R.A.G) :
    upperDigits R C.sources C.realization v m b (γ.val * y) =
      upperDigits R C.sources C.realization v m b y := by
  obtain ⟨q, ⟨u, hu, rfl⟩, hq⟩ := γ.property
  let u' : R.A.U := ⟨u, hu⟩
  have hγ : γ.val = R.A.diagonal (u'.val ^ 6) := hq.symm
  rw [hγ]
  unfold upperDigits
  rw [← (digitReindex R m u').sum_comp]
  apply Finset.sum_congr rfl
  intro d _
  rw [digitWeight_reindex, (selected_upper_digit_reindex R C v m u' b y d).2]

theorem gamma_class (γ : R.A.Gamma) : QuotientGroup.mk' R.A.sixthPowers γ.val = 1 := by
  obtain ⟨q, ⟨u, hu, rfl⟩, hq⟩ := γ.property
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨R.A.diagonal u, by simpa only [powMonoidHom_apply, map_pow] using hq⟩

theorem branch_gamma (C : JointMellinGaussianSources R N) (v : R.A.UnitQuotient) (γ : R.A.Gamma) :
    C.packet.branch v γ.val = 1 := by
  rw [C.packet.branch_global]
  obtain ⟨q, ⟨u, hu, rfl⟩, hq⟩ := γ.property
  have ht : R.A.correctionLS R.probe.correction.Λ R.probe.correction.G R.probe.correction.η_id
      (R.A.diagonal (u ^ 6)) = 1 :=
    R.probe.correction.theta_unit ⟨u ^ 6, R.A.U.pow_mem hu 6⟩
  have hp : R.A.H_S (R.A.diagonal (R.probe.unitReps.representative v).val) γ.val = 1 := by
    rw [← R.A.H_S6_on_representatives, gamma_class, map_one]
  have ht' : R.A.correctionLS R.probe.correction.Λ R.probe.correction.G R.probe.correction.η_id γ.val = 1 := by
    have he : R.A.diagonal (u ^ 6) = γ.val := hq
    rw [he] at ht
    exact ht
  have hc : (R.A.correctionLS R.probe.correction.Λ R.probe.correction.G R.probe.correction.η_id γ.val : ℂ) = 1 :=
    congrArg (fun z : Circle => (z : ℂ)) ht'
  rw [hc, hp]
  rw [one_mul]
  change R.σ (1 : F) = 1
  exact map_one R.σ

theorem weighted_theta_descent (C : JointMellinGaussianSources R N) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (γ : R.A.Gamma) (y : R.A.G) :
    weightedDigits R C.sources C.realization C.packet v m b (γ.val * y) =
      weightedDigits R C.sources C.realization C.packet v m b y := by
  unfold weightedDigits
  simp only [map_mul, gamma_class, branch_gamma, one_mul, theta_descent]
  rw [one_mul (QuotientGroup.mk' R.A.sixthPowers y)]

theorem weighted_upper_descent (C : JointMellinGaussianSources R N) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (γ : R.A.Gamma) (y : R.A.G) :
    weightedUpper R C.sources C.realization C.packet v m b (γ.val * y) =
      weightedUpper R C.sources C.realization C.packet v m b y := by
  unfold weightedUpper
  simp only [map_mul, gamma_class, branch_gamma, one_mul, upper_descent]
  rw [one_mul (QuotientGroup.mk' R.A.sixthPowers y)]

open _root_.DedekindZetaZeroFree.KPLiteralPeriod renaming raw_rationalLift_mk → raw_rationalLift_mk

theorem theta_weyl (C : JointMellinGaussianSources R N) (v : R.A.UnitQuotient) (g : Group R) :
    C.realization.theta v (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 * g) =
      C.realization.theta v g := by
  have h := (C.realization.automorphic v).2.1
    (Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap F)) g
  rw [raw_rationalLift_mk] at h
  change C.realization.theta v (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (KPAdelicCoverRestrictedProduct.rationalSection F R.A.zeta12 R.A.primitive_zeta12
      (KPStandardLocalRootLifts.weylSwap F)) * g) = C.realization.theta v g at h
  simpa only [KPRationalAdelicSplitting.pglW, KPRationalAdelicSplitting.W_rational] using h

theorem weyl (C : JointMellinGaussianSources R N) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (y : R.A.G) :
    signedDigits R C.sources C.realization v m true y =
      signedDigits R C.sources C.realization v m false y := by
  simp only [signedDigits, signedArgument, Bool.false_eq_true, if_false, if_true, one_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_assoc, theta_weyl]

theorem quotientUpper_projection (C : JointMellinGaussianSources R N) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (l : PositiveAxis) (y : Sheet R.A l) :
    quotientUpper R C.sources C.realization C.packet v m b l (sheetProjection R.A l y) =
      weightedUpper R C.sources C.realization C.packet v m b y.val := by
  unfold quotientUpper
  have h := Quotient.exact (Quotient.out_eq (sheetProjection R.A l y))
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  have hv := congrArg Subtype.val hγ
  change γ.val.val * y.val = (Quotient.out (sheetProjection R.A l y)).val at hv
  rw [← hv]
  exact weighted_upper_descent C v m b ⟨γ.val.val, γ.property⟩ _

theorem upperAverage_zero_for_smoothing (C : JointMellinGaussianSources R N) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (l : PositiveAxis)
    (hi : letI := C.transport.groupHaar_isHaar;
      Integrable (quotientUpper R C.sources C.realization C.packet v m b l)
        (sheetQuotientHaar R.A C.packet.v₀ C.transport.groupHaar l)) :
    upperAverage R C.transport C.sources C.realization C.packet v m b l = 0 := by
  letI := C.transport.groupHaar_isHaar
  let t : R.A.G1 := ⟨DedekindZetaZeroFree.IdeleInsertion.infiniteInsertion R.A C.packet.v₀ (-1),
    DedekindZetaZeroFree.IdeleInsertion.norm_insertion_one R C.packet.v₀ (-1) (by simp)⟩
  apply DedekindZetaZeroFree.IdeleInsertion.quotient_integral_zero_of_odd R.A C.packet.v₀
    C.transport.groupHaar l t (quotientUpper R C.sources C.realization C.packet v m b l) hi
  intro y y' hy'
  rw [quotientUpper_projection, quotientUpper_projection, hy']
  exact DedekindZetaZeroFree.IdeleInsertion.weightedUpper_neg_one R C.packet C.constantTerm v m b C.packet.v₀ y.val

def descent_of_jointMellinGaussianSources (C : JointMellinGaussianSources R N) :
    DigitsDescent R C.transport C.sources C.realization C.packet where
  mask_frequency := mask_frequency
  theta_descent := theta_descent C
  upper_descent := upper_descent C
  weighted_theta_descent := weighted_theta_descent C
  weighted_upper_descent := weighted_upper_descent C
  weyl := weyl C
  theta_integrable := selected_theta_quotient_integrable R C (weighted_theta_descent C)
  upper_integrable := selected_upper_quotient_integrable R C (weighted_upper_descent C)
  smoothing_integrable := by
    intro v m b Z hZ
    have hi := selected_upper_quotient_integrable R C (weighted_upper_descent C)
    have hz : (fun t : PositiveAxis => C.packet.kernel t.val *
        upperAverage R C.transport C.sources C.realization C.packet v m b
          ⟨t.val / Z, div_pos t.property hZ⟩) = 0 := by
      funext t
      rw [upperAverage_zero_for_smoothing C v m b _ (hi v m b _), mul_zero]
      rfl
    rw [hz]
    exact integrable_zero _ _ _
end QuotientDescent

theorem weighted_digits_descent (R : PrincipalMellin.ActualRecipe S η)
    (hR : RootAligned R) (N : TraceHaarTransport R)
    (prior : Nonempty (JointMellinGaussianSources R N)) : Nonempty (JointDigitDescentSources R N) := by
  obtain ⟨C⟩ := prior
  exact ⟨{ toJointMellinGaussianSources := C, descent := QuotientDescent.descent_of_jointMellinGaussianSources C }⟩

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.LogarithmicRegularityAndSmoothing
section








set_option synthInstance.maxHeartbeats 160000

noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def sheetLogProfile (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)
    (v : R.A.UnitQuotient) (κ : R.A.V) (u : ℝ) : ℂ :=
  C.realization.sheet C.packet v κ ⟨Real.exp u, Real.exp_pos u⟩

theorem sheet_log_differentiation (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (C : JointDigitDescentSources R N) :
    (∀ v κ, ContDiff ℝ 2 (sheetLogProfile R C v κ)) ∧
    (∀ v κ (j : ℕ), j ≤ 2 → ∀ u : ℝ,
      letI : MeasurableSpace R.A.G1 := borel _;
      Integrable (fun y : R.A.G1 => iteratedDeriv j
        (fun t => radialSheetIntegrand R C v κ t y) u) R.probe.domain.measure ∧
      iteratedDeriv j (sheetLogProfile R C v κ) u =
        ∫ y : R.A.G1, iteratedDeriv j
          (fun t => radialSheetIntegrand R C v κ t y) u ∂ R.probe.domain.measure) := by
  letI : MeasurableSpace R.A.G1 := borel _
  obtain ⟨hreg, hmeas⟩ := radial_sheet_integrand_regular R C
  obtain ⟨M, D, hM, hD, hb⟩ := radial_sheet_jet_product_majorant R C 1 zero_lt_one
  have hp := (sheet_product_power_majorant_integrals R N C 0 (by norm_num) 1
    (by norm_num) M hM).2
  have hdata (v : R.A.UnitQuotient) (κ : R.A.V) :
      SourceSheet.Differentiation.TwoDerivativeData R.probe.domain.measure
        (fun j u y => iteratedDeriv j (fun t => radialSheetIntegrand R C v κ t y) u) := by
    refine ⟨hmeas v κ, ?_, ?_, ?_⟩
    · intro j hj y u
      simpa only [iteratedDeriv_succ] using
        ((hreg v κ y).differentiable_iteratedDeriv j (by exact_mod_cast hj) u).hasDerivAt
    · intro y
      exact (hreg v κ y).continuous_iteratedDeriv 2 le_rfl
    · intro u
      obtain ⟨s, hs, E, hE, he⟩ := hp u
      refine ⟨s, hs, fun y => D * E y, hE.const_mul D, ?_⟩
      filter_upwards [he] with y hy
      intro t ht j hj
      exact (hb v κ j hj t y).trans (mul_le_mul_of_nonneg_left (hy t ht) hD)
  have heq (v : R.A.UnitQuotient) (κ : R.A.V) :
      sheetLogProfile R C v κ = fun u => ∫ y : R.A.G1,
        iteratedDeriv 0 (fun t => radialSheetIntegrand R C v κ t y) u
          ∂ R.probe.domain.measure := by
    rfl
  refine ⟨fun v κ => ?_, fun v κ j hj u => ?_⟩
  · rw [heq]
    exact (hdata v κ).integral_calculus.1
  · refine ⟨(hdata v κ).integrable j hj u, ?_⟩
    rw [heq]
    exact (hdata v κ).integral_calculus.2 j hj u

theorem absolute_sheet_jet_power_bounds (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (C : JointDigitDescentSources R N) :
    ∀ σ : ℝ, -(1 / 4 : ℝ) < σ → ∃ K : ℝ, 0 ≤ K ∧
      ∀ v κ (j : ℕ), j ≤ 2 → ∀ u : ℝ,
        letI : MeasurableSpace R.A.G1 := borel _;
        (∫ y : R.A.G1, ‖iteratedDeriv j
          (fun t => radialSheetIntegrand R C v κ t y) u‖ ∂ R.probe.domain.measure) ≤
          K * Real.exp (-σ * u) := by
  letI : MeasurableSpace R.A.G1 := borel _
  intro σ hσ
  let A := max σ 0 + 1
  have hA : max σ 0 < A := by dsimp [A]; linarith
  obtain ⟨M, D, hM, hD, hb⟩ := radial_sheet_jet_product_majorant R C A
    (lt_of_le_of_lt (le_max_right _ _) hA)
  obtain ⟨K, hK, hk⟩ := (sheet_product_power_majorant_integrals R N C σ hσ A hA M hM).1
  refine ⟨D * K, mul_nonneg hD hK, ?_⟩
  intro v κ j hj u
  have hi := (sheet_log_differentiation R N C).2 v κ j hj u
  calc
    _ ≤ ∫ y : R.A.G1, D * sheetProductPowerMajorant R M A
        (y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u)) ∂ R.probe.domain.measure :=
      integral_mono hi.1.norm ((hk u).1.const_mul D) (hb v κ j hj u)
    _ = D * (∫ y : R.A.G1, sheetProductPowerMajorant R M A
        (y.val * R.A.radialSection (Real.exp u) (Real.exp_pos u)) ∂ R.probe.domain.measure) :=
      integral_const_mul _ _
    _ ≤ D * (K * Real.exp (-σ * u)) := mul_le_mul_of_nonneg_left (hk u).2 hD
    _ = _ := by ring

theorem sheet_log_jet_power_bounds (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (C : JointDigitDescentSources R N) :
    ∃ K : ℝ → ℕ → ℝ,
      (∀ σ : ℝ, -(1 / 4 : ℝ) < σ → ∀ j : ℕ, j ≤ 2 → 0 ≤ K σ j) ∧
      (∀ σ : ℝ, -(1 / 4 : ℝ) < σ → ∀ j : ℕ, j ≤ 2 → ∀ v κ u,
        ‖iteratedDeriv j (sheetLogProfile R C v κ) u‖ ≤ K σ j * Real.exp (-σ * u)) := by
  let hp := absolute_sheet_jet_power_bounds R N C
  let K : ℝ → ℕ → ℝ := fun σ _ => if hσ : -(1 / 4 : ℝ) < σ then (hp σ hσ).choose else 0
  refine ⟨K, ?_, ?_⟩
  · intro σ hσ j hj
    simpa only [K, dif_pos hσ] using (hp σ hσ).choose_spec.1
  · intro σ hσ j hj v κ u
    letI : MeasurableSpace R.A.G1 := borel _
    rw [(sheet_log_differentiation R N C).2 v κ j hj u |>.2]
    exact (norm_integral_le_integral_norm _).trans (by
      simpa only [K, dif_pos hσ] using (hp σ hσ).choose_spec.2 v κ j hj u)

def sheetPositiveExtension (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N)
    (v : R.A.UnitQuotient) (κ : R.A.V) (x : ℝ) : ℂ :=
  if hx : 0 < x then C.realization.sheet C.packet v κ ⟨x, hx⟩ else 0

private theorem sheet_positive_extension_log_profile (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) (v : R.A.UnitQuotient) (κ : R.A.V) :
    logProfile (sheetPositiveExtension R C v κ) = sheetLogProfile R C v κ := by
  funext u
  simp [logProfile, sheetPositiveExtension, sheetLogProfile, Real.exp_pos]

private theorem log_convolution_measure_integrable_iff_positive_haar {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) : Integrable f logConvolutionMeasure ↔
      Integrable (fun T : ThetaProfileHaarSheets.PositiveAxis => f T.val)
        ThetaProfileHaarSheets.positiveHaar := by
  rw [logConvolutionMeasure, ← ThetaProfileHaarSheets.positiveHaar_map_val]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integrable_map_iff

private theorem log_convolution_measure_integral_eq_positive_haar (f : ℝ → ℂ) :
    (∫ T, f T ∂logConvolutionMeasure) =
      ∫ T : ThetaProfileHaarSheets.PositiveAxis, f T.val
        ∂ThetaProfileHaarSheets.positiveHaar := by
  rw [logConvolutionMeasure, ← ThetaProfileHaarSheets.positiveHaar_map_val]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integral_map f

theorem gaussian_kernel_measurable_and_absolute_moments (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) :
    (Measurable (fun t : Set.Ioi (0 : ℝ) => C.packet.kernel t.val)) ∧
    (∀ σ : ℝ, Integrable (fun t : ℝ => ‖C.packet.kernel t‖ * t ^ σ)
      logConvolutionMeasure) := by
  have hr : 1 ≤ Fintype.card (InfinitePlace F) := Fintype.card_pos
  have hc := thetaProfileGaussianKernel_continuousOn C.packet.C₀ C.packet.A₀
    (Fintype.card (InfinitePlace F)) C.mellin.C₀_pos C.packet.A₀_pos hr
  refine ⟨hc.restrict.measurable, ?_⟩
  intro σ
  have hi := thetaProfileGaussianKernel_absolute_moment C.packet.C₀ C.packet.A₀
    (Fintype.card (InfinitePlace F)) C.mellin.C₀_pos C.packet.A₀_pos hr σ
  rw [logConvolutionMeasure, restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  simp [Packet.kernel, ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le),
    smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm]

private theorem smoothed_sheet_log_eq_log_convolution (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointDigitDescentSources R N) (v : R.A.UnitQuotient) (κ : R.A.V) :
    logProfile (C.realization.H C.packet v κ) =
      logProfile (logConvolution C.packet.kernel (sheetPositiveExtension R C v κ)) := by
  funext u
  simp only [logProfile, Realization.H, dif_pos (Real.exp_pos u), logConvolution]
  rw [log_convolution_measure_integral_eq_positive_haar]
  apply integral_congr_ae
  filter_upwards with t
  simp only [sheetPositiveExtension, dif_pos (div_pos (Real.exp_pos u) t.property)]

theorem smoothed_sheet_log_calculus (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (C : JointDigitDescentSources R N) :
    (∀ v κ, ContDiff ℝ 2 (logProfile (C.realization.H C.packet v κ))) ∧
    (∃ K : ℝ → ℕ → ℝ,
      (∀ σ : ℝ, -(1 / 4 : ℝ) < σ → ∀ j : ℕ, j ≤ 2 → 0 ≤ K σ j) ∧
      (∀ σ : ℝ, -(1 / 4 : ℝ) < σ → ∀ j : ℕ, j ≤ 2 → ∀ v κ u,
        ‖iteratedDeriv j (logProfile (C.realization.H C.packet v κ)) u‖ ≤
          K σ j * Real.exp (-σ * u))) ∧
    (∀ v κ (j : ℕ), j ≤ 2 → ∀ x : ℝ, 0 < x →
      Integrable (fun t : ThetaProfileHaarSheets.PositiveAxis => C.packet.kernel t.val *
        iteratedDeriv j (fun z : ℝ => C.realization.sheet C.packet v κ
          ⟨Real.exp z / t.val, div_pos (Real.exp_pos z) t.property⟩) (Real.log x))
        ThetaProfileHaarSheets.positiveHaar) := by
  letI : Finite R.A.UnitQuotient := C.sources.finite_companions
  letI : Finite R.A.V := SArithmeticData.V_finite R.A
  letI : Fintype (R.A.UnitQuotient × R.A.V) := Fintype.ofFinite _
  obtain ⟨K, hK, hk⟩ := sheet_log_jet_power_bounds R N C
  obtain ⟨hkm, hm⟩ := gaussian_kernel_measurable_and_absolute_moments R C
  have hout := logConvolution_c2
    (fun i : R.A.UnitQuotient × R.A.V => sheetPositiveExtension R C i.1 i.2)
    C.packet.kernel K
    (fun i => by rw [sheet_positive_extension_log_profile]; exact (sheet_log_differentiation R N C).1 i.1 i.2)
    hK
    (fun σ hσ j hj i u => by rw [sheet_positive_extension_log_profile]; exact hk σ hσ j hj i.1 i.2 u)
    hkm hm
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro v κ
    rw [smoothed_sheet_log_eq_log_convolution]
    exact hout.2.1 (v, κ)
  · refine ⟨fun σ j => K σ j * logConvolutionMoment C.packet.kernel σ, ?_, ?_⟩
    · intro σ hσ j hj
      apply mul_nonneg (hK σ hσ j hj)
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht.le _)
    · intro σ hσ j hj v κ u
      rw [smoothed_sheet_log_eq_log_convolution]
      exact hout.2.2.2 σ hσ (v, κ) j hj u
  · intro v κ j hj x hx
    have hi := (log_convolution_measure_integrable_iff_positive_haar _).mp (hout.2.2.1 (v, κ) j hj (Real.log x)).1
    have heq (t : ThetaProfileHaarSheets.PositiveAxis) :
        (fun z : ℝ => C.realization.sheet C.packet v κ
          ⟨Real.exp z / t.val, div_pos (Real.exp_pos z) t.property⟩) =
        fun z => logProfile (sheetPositiveExtension R C v κ) (z - Real.log t.val) := by
      funext z
      simp [logProfile, sheetPositiveExtension, Real.exp_sub, Real.exp_log t.property,
        div_pos (Real.exp_pos z) t.property]
    apply hi.congr
    filter_upwards with t
    rw [heq, iteratedDeriv_comp_sub_const]

private theorem min_rpow_bound_of_exp_power_bounds
    {I : Type*} (E : I → ℝ → ℝ)
    (hp : ∀ σ : ℝ, -(1 / 4 : ℝ) < σ → ∃ K : ℝ, 0 ≤ K ∧
      ∀ i u, E i u ≤ K * Real.exp (-σ * u)) :
    ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 ≤ K ∧ ∀ i x, 0 < x →
      E i (Real.log x) ≤ K * min (Real.rpow x (1 / 8)) (Real.rpow x (-B)) := by
  intro B hB
  obtain ⟨K₀, hK₀, hk₀⟩ := hp (-(1 / 8)) (by norm_num)
  obtain ⟨K₁, hK₁, hk₁⟩ := hp B (by linarith)
  let K := max K₀ K₁
  refine ⟨K, le_trans hK₀ (le_max_left _ _), ?_⟩
  intro i x hx
  have h₀ : E i (Real.log x) ≤ K * Real.rpow x (1 / 8) := by
    calc
      _ ≤ K₀ * Real.exp (-(-(1 / 8)) * Real.log x) := hk₀ i _
      _ = K₀ * Real.rpow x (1 / 8) := by
        change _ = K₀ * x ^ (1 / 8 : ℝ)
        rw [Real.rpow_def_of_pos hx]; congr 2 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le _)
  have h₁ : E i (Real.log x) ≤ K * Real.rpow x (-B) := by
    calc
      _ ≤ K₁ * Real.exp (-B * Real.log x) := hk₁ i _
      _ = K₁ * Real.rpow x (-B) := by
        change _ = K₁ * x ^ (-B)
        rw [Real.rpow_def_of_pos hx]; congr 2 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _)
  rcases le_total (Real.rpow x (1 / 8)) (Real.rpow x (-B)) with h | h
  · simpa only [min_eq_left h] using h₀
  · simpa only [min_eq_right h] using h₁

theorem same_residue_profiles_of_digits_descent (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (C : JointDigitDescentSources R N) :
    SameResidueProfiles R C.sources C.realization C.packet := by
  obtain ⟨hsmooth, ⟨K, hK, hk⟩, hsmoothing⟩ := smoothed_sheet_log_calculus R N C
  have hsheet := sheet_log_differentiation R N C
  have habs := absolute_sheet_jet_power_bounds R N C
  refine ⟨hsmooth, ?_, SArithmeticData.V_finite R.A, ?_, ?_, hsmoothing⟩
  · intro B hB j hj
    have hp : ∀ σ : ℝ, -(1 / 4 : ℝ) < σ → ∃ k : ℝ, 0 ≤ k ∧
        ∀ (i : R.A.UnitQuotient × R.A.V) u,
          ‖iteratedDeriv j (logProfile (C.realization.H C.packet i.1 i.2)) u‖ ≤
            k * Real.exp (-σ * u) := fun σ hσ =>
      ⟨K σ j, hK σ hσ j hj, fun i u => hk σ hσ j hj i.1 i.2 u⟩
    obtain ⟨k, hk0, hbound⟩ := min_rpow_bound_of_exp_power_bounds _ hp B hB
    exact ⟨k, hk0, fun v κ x hx => hbound (v, κ) x hx⟩
  · intro v κ j hj x hx
    exact (hsheet.2 v κ j hj (Real.log x)).1
  · intro B hB j hj
    letI : MeasurableSpace R.A.G1 := borel _
    have hp : ∀ σ : ℝ, -(1 / 4 : ℝ) < σ → ∃ k : ℝ, 0 ≤ k ∧
        ∀ (i : R.A.UnitQuotient × R.A.V) u,
          (∫ y : R.A.G1, ‖iteratedDeriv j
            (fun t => radialSheetIntegrand R C i.1 i.2 t y) u‖ ∂ R.probe.domain.measure) ≤
            k * Real.exp (-σ * u) := by
      intro σ hσ
      obtain ⟨k, hk0, hb⟩ := habs σ hσ
      exact ⟨k, hk0, fun i u => hb i.1 i.2 j hj u⟩
    obtain ⟨k, hk0, hbound⟩ := min_rpow_bound_of_exp_power_bounds _ hp B hB
    exact ⟨k, hk0, fun v κ x hx => hbound (v, κ) x hx⟩

theorem same_residue_profiles (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (prior : Nonempty (JointDigitDescentSources R N)) : Nonempty (JointSameResidueProfileSources R N) := by
  obtain ⟨C⟩ := prior
  exact ⟨{ toJointDigitDescentSources := C, profiles := same_residue_profiles_of_digits_descent R N C }⟩

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ReverseAbsoluteConvergence
section







namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem reverse_joint_absolute (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (prior : Nonempty (JointSameResidueProfileSources R N)) : Nonempty (JointReverseAbsoluteSources R N) := by
  obtain ⟨C⟩ := prior
  exact ⟨DedekindZetaZeroFree.OrbitFrequencies.jointReverseAbsoluteSources R C⟩

end DedekindZetaZeroFree.ThetaExpansion

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.PrincipalErrorStripBounds
section










namespace DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs
noncomputable section
open MeasureTheory Filter
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private lemma principal_E_reflection (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (η : RayClassCharacter F m) (D : PrincipalRayHeckeData F m η) :
    ∀ s, D.E s = D.E (1-s) := by
  have he : ∀ s : ℂ, 0 < s.re → s ≠ 1 → D.E s = s*(s-1)*D.Λ s := by
    intro s hs hs1
    rw [D.E_eq s hs, D.regularized s hs hs1, D.completed s hs hs1]
    ring
  have hf : Differentiable ℂ (fun s : ℂ => D.E (1-s)) :=
    D.E_entire.comp ((differentiable_const (1 : ℂ)).sub differentiable_id)
  have eqn := (D.E_entire.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hf.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ (1/2 : ℂ))
  have hn : {s : ℂ | 0 < s.re ∧ s.re < 1} ∈ nhds (1/2 : ℂ) := by
    apply IsOpen.mem_nhds
    · exact (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    · norm_num
  have hh : D.E =ᶠ[nhds (1/2 : ℂ)] (fun s => D.E (1-s)) := by
    filter_upwards [hn] with s hs
    have hs0 : s ≠ 0 := by intro h; subst s; simp at hs
    have hs1 : s ≠ 1 := by intro h; subst s; simp at hs
    have ht : 0 < (1-s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith [hs.2]
    have ht1 : 1-s ≠ 1 := by
      intro h
      apply hs0
      linear_combination -h
    rw [he s hs.1 hs1, he (1-s) ht ht1, D.reflection s hs0 hs1]
    ring
  intro s
  exact eqn hh (Set.mem_univ s)

private lemma principal_prefactor (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F)) (s : ℂ) :
    s * ((heckeConductorScale F m : ℂ) ^ (-s / 2) *
      (((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s + 1))⁻¹ *
      ((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1)) =
    heckeReciprocalCompletionFactor F m s := by
  have hr := one_le_nrComplexPlaces_of_totallyComplex F hF
  have hg : (Complex.Gammaℂ s)⁻¹ =
      s * (((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s+1))⁻¹ := by
    simp only [Complex.Gammaℂ_def, mul_inv_rev]
    rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s]
    have hp : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hc : (2 * (Real.pi : ℂ)) ^ (-(s+1)) =
        (2 * (Real.pi : ℂ)) ^ (-s) * (2 * (Real.pi : ℂ))⁻¹ := by
      rw [show -(s+1) = -s + (-1 : ℂ) by ring, Complex.cpow_add _ _ hp]
      simp only [Complex.cpow_neg_one, mul_inv_rev]
    rw [hc]
    push_cast
    field_simp
  unfold heckeReciprocalCompletionFactor
  conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ]
  rw [hg]
  ring

private lemma completion_ratio_norm (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (δ : ℝ) (s : ℂ) (hs : s.re = -δ) :
    ‖heckeReciprocalCompletionFactor F m s * heckeCompletionFactor F m (1-s)‖ =
      heckeConductorScale F m ^ ((1:ℝ)/2+δ) *
      ‖Complex.Gammaℂ (1-s) * (Complex.Gammaℂ s)⁻¹‖ ^
        NumberField.InfinitePlace.nrComplexPlaces F := by
  have hQ : 0 < heckeConductorScale F m := lt_of_lt_of_le zero_lt_one (one_le_heckeConductorScale F m hm)
  have hc : (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) =
      (heckeConductorScale F m : ℂ) := by unfold heckeConductorScale; rw [Complex.ofReal_mul]; norm_cast
  unfold heckeReciprocalCompletionFactor heckeCompletionFactor
  rw [hc]
  simp only [norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hQ]
  rw [show (-s/2).re = δ/2 by simp [hs],
    show ((1-s)/2).re = (1+δ)/2 by simp [hs]]
  rw [show (1:ℝ)/2+δ = δ/2 + (1+δ)/2 by ring, Real.rpow_add hQ, mul_pow]
  ring

private lemma principal_left_formula (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F))
    (η : RayClassCharacter F m) (D : PrincipalRayHeckeData F m η)
    (δ : ℝ) (hδ : 0 < δ) (s : ℂ) (hs : s.re = -δ) :
    principalHeckeEntireRegularization F m η D s =
      (s-1) * (heckeReciprocalCompletionFactor F m s * heckeCompletionFactor F m (1-s)) * D.L (1-s) := by
  have ht : 0 < (1-s).re := by simp [hs]; linarith
  have ht1 : 1-s ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp [hs] at hr
    linarith
  rw [principalHeckeEntireRegularization, principal_E_reflection F m η D s,
    D.E_eq (1-s) ht, D.regularized (1-s) ht ht1]
  have hp := principal_prefactor F hF m s
  linear_combination (s-1) * heckeCompletionFactor F m (1-s) * D.L (1-s) * hp

private lemma left_ratio_bound (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (δ K : ℝ) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hb : ∀ s : ℂ, s.re = -δ → ‖Complex.Gammaℂ (1-s) * (Complex.Gammaℂ s)⁻¹‖ ≤ K*(2+|s.im|)^2)
    (s : ℂ) (hs : s.re = -δ) :
    ‖heckeReciprocalCompletionFactor F m s * heckeCompletionFactor F m (1-s)‖ ≤
      ((|NumberField.discr F| : ℤ) : ℝ) ^ ((1:ℝ)/2+δ) * K ^ NumberField.InfinitePlace.nrComplexPlaces F *
      (Ideal.absNorm m : ℝ) ^ ((1:ℝ)/2+δ) * (2+|s.im|) ^ (2*NumberField.InfinitePlace.nrComplexPlaces F) := by
  rw [completion_ratio_norm F m hm δ s hs]
  have hA : 0 ≤ ((|NumberField.discr F| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg (NumberField.discr F)
  rw [heckeConductorScale, Real.mul_rpow hA (Nat.cast_nonneg _)]
  have hx := pow_le_pow_left₀ (norm_nonneg _) (hb s hs) (NumberField.InfinitePlace.nrComplexPlaces F)
  calc
    _ ≤ (((|NumberField.discr F| : ℤ) : ℝ) ^ ((1:ℝ)/2+δ) * (Ideal.absNorm m : ℝ) ^ ((1:ℝ)/2+δ)) *
          (K*(2+|s.im|)^2)^NumberField.InfinitePlace.nrComplexPlaces F :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

private lemma principal_strip_bound (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (η : RayClassCharacter F m)
    (D : PrincipalRayHeckeData F m η) (δ : ℝ) (hδ : 0 < δ)
    (s : ℂ) (hs : 1+δ ≤ s.re) (hs4 : s.re ≤ 4) :
    ‖principalHeckeEntireRegularization F m η D s‖ ≤ 4*idealAbsoluteSum F (1+δ)*(2+|s.im|) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro h; subst s; simp at hs; linarith
  rw [principalHeckeEntireRegularization_eq F hF m hm η D s hs0 hs1, norm_mul]
  have hb := heckeDirichlet_hasSum_norm_le F (1+δ) (by linarith) m hm η s hs (D.L s)
    (D.series s (by linarith))
  have hn : ‖s-1‖ ≤ 4*(2+|s.im|) := by
    calc
      _ ≤ |(s-1).re|+|(s-1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        rw [abs_of_nonneg (by linarith : 0 ≤ s.re-1)]
        nlinarith [abs_nonneg s.im]
  calc
    _ ≤ (4*(2+|s.im|))*idealAbsoluteSum F (1+δ) :=
      mul_le_mul hn hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma principal_left_bound (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (η : RayClassCharacter F m) (D : PrincipalRayHeckeData F m η)
    (δ K : ℝ) (hδ : 0 < δ) (hδu : δ ≤ 1/10) (hK : 0 ≤ K)
    (hb : ∀ s : ℂ, s.re = -δ → ‖Complex.Gammaℂ (1-s) * (Complex.Gammaℂ s)⁻¹‖ ≤ K*(2+|s.im|)^2)
    (s : ℂ) (hs : s.re = -δ) :
    ‖principalHeckeEntireRegularization F m η D s‖ ≤
      (((|NumberField.discr F| : ℤ) : ℝ) ^ ((1:ℝ)/2+δ) * K ^ NumberField.InfinitePlace.nrComplexPlaces F *
      (Ideal.absNorm m : ℝ) ^ ((1:ℝ)/2+δ) * idealAbsoluteSum F (1+δ)) * (2+|s.im|) ^ (2*NumberField.InfinitePlace.nrComplexPlaces F+1) := by
  rw [principal_left_formula F hF m η D δ hδ s hs, norm_mul, norm_mul]
  have hx := left_ratio_bound F m hm δ K hδ hK hb s hs
  have hd := heckeDirichlet_hasSum_norm_le F (1+δ) (by linarith) m hm η (1-s)
    (by simp [hs]) (D.L (1-s)) (D.series (1-s) (by simp [hs]; linarith))
  have hn : ‖s-1‖ ≤ 2+|s.im| := by
    calc
      _ ≤ |(s-1).re|+|(s-1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, hs]
        rw [abs_of_nonpos (by linarith : -δ-1 ≤ 0)]
        linarith
  calc
    _ ≤ ((2+|s.im|)*(_))*idealAbsoluteSum F (1+δ) :=
      mul_le_mul (mul_le_mul hn hx (norm_nonneg _) (by positivity)) hd (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

private lemma regularization_bound (R : PrincipalMellin.ActualRecipe S η) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (3 : ℝ)/1000 ≤ s.re → s.re ≤ 4 →
      ‖principalHeckeEntireRegularization F R.A.modulus R.target R.continuation s‖ ≤
        C * (2 + |s.im|) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces F + 1) := by
  let m := R.A.modulus
  let D := R.continuation
  have hm : m ≠ ⊥ := R.A.modulus_ne_zero
  have hF := primitive12_totallyComplex F R.A.zeta12 R.A.primitive_zeta12
  let k := 2 * NumberField.InfinitePlace.nrComplexPlaces F + 1
  have hk : 1 ≤ k := by dsimp [k]; omega
  obtain ⟨K, hK, hb⟩ := gammaC_reflected_ratio_left_bound (1/10) (by norm_num) (by norm_num)
  let H := (((|NumberField.discr F| : ℤ) : ℝ) ^ ((1:ℝ)/2+1/10) *
    K ^ NumberField.InfinitePlace.nrComplexPlaces F * (Ideal.absNorm m : ℝ) ^ ((1:ℝ)/2+1/10) *
    idealAbsoluteSum F (1+1/10))
  let C0 := max H (4 * idealAbsoluteSum F (1+1/10)) + 1
  have hsum : 0 ≤ idealAbsoluteSum F (1+1/10) := by
    unfold idealAbsoluteSum
    exact tsum_nonneg (fun I => by unfold idealAbsoluteWeight; split_ifs <;> positivity)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hC0 : 0 < C0 := by dsimp [C0]; linarith [le_max_left H (4 * idealAbsoluteSum F (1+1/10))]
  let Cp := max (6 ^ k * C0) (4 * idealAbsoluteSum F (1+1/10)) + 1
  have hCp : 0 < Cp := by
    dsimp [Cp]
    have : 0 < 6 ^ k * C0 := by positivity
    linarith [le_max_left (6 ^ k * C0) (4 * idealAbsoluteSum F (1+1/10))]
  have hdiff := principalHeckeEntireRegularization_differentiable F hF m hm R.target D
  obtain ⟨M, B, hM, hB, hgr⟩ :=
    principalHeckeEntireRegularization_quadratic_strip_growth F hF m hm R.target D
      (-(1/10)) (1+1/10) (by norm_num)
  have hPL : ∀ t : ℂ, -(1/10) ≤ t.re ∧ t.re ≤ 1+1/10 →
      ‖principalHeckeEntireRegularization F m R.target D t‖ ≤ 6 ^ k * C0 * (2+|t.im|)^k := by
    apply norm_le_on_closed_strip_of_polynomial_boundary (1/10) (by norm_num) (by norm_num)
      k C0 hC0.le _ hdiff.diffContOnCl
    · exact ⟨M, B, hM, hB, fun t ht => hgr t ht.1.le ht.2.le⟩
    · intro t ht
      rcases ht with ht | ht
      · have hl := principal_left_bound F hF m hm R.target D (1/10) K
          (by norm_num) (by norm_num) hK.le hb t ht
        change ‖principalHeckeEntireRegularization F m R.target D t‖ ≤ H * (2+|t.im|)^k at hl
        exact hl.trans (mul_le_mul_of_nonneg_right
          (by dsimp [C0]; linarith [le_max_left H (4 * idealAbsoluteSum F (1+1/10))])
          (by positivity))
      · have hr := principal_strip_bound F hF m hm R.target D (1/10) (by norm_num) t
          (by rw [ht]) (by rw [ht]; norm_num)
        have hp : 2+|t.im| ≤ (2+|t.im|)^k := by
          simpa using pow_le_pow_right₀ (by linarith [abs_nonneg t.im] : 1 ≤ 2+|t.im|) hk
        exact hr.trans (mul_le_mul
          (by dsimp [C0]; linarith [le_max_right H (4 * idealAbsoluteSum F (1+1/10))])
          hp (by positivity) hC0.le)
  refine ⟨Cp, hCp, ?_⟩
  intro t hlo hhi
  by_cases ht : t.re ≤ 1+1/10
  · exact (hPL t ⟨by linarith, ht⟩).trans (mul_le_mul_of_nonneg_right
      (by dsimp [Cp]; linarith [le_max_left (6 ^ k * C0) (4 * idealAbsoluteSum F (1+1/10))])
      (by positivity))
  · have hr := principal_strip_bound F hF m hm R.target D (1/10) (by norm_num) t
      (by linarith) hhi
    have hp : 2+|t.im| ≤ (2+|t.im|)^k := by
      simpa using pow_le_pow_right₀ (by linarith [abs_nonneg t.im] : 1 ≤ 2+|t.im|) hk
    exact hr.trans (mul_le_mul
      (by dsimp [Cp]; linarith [le_max_right (6 ^ k * C0) (4 * idealAbsoluteSum F (1+1/10))])
      hp (by positivity) hCp.le)

private lemma weight_measurable (R : PrincipalMellin.ActualRecipe S η) : Measurable R.W.M := by
  let A := R.A
  letI : MeasurableSpace (SLocalProduct F A.Sf) := borel _
  letI : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩
  letI : MeasurableSpace (SLocalProduct F A.Sf)ˣ :=
    @Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)
  letI : BorelSpace (SLocalProduct F A.Sf)ˣ := by
    constructor
    change (borel (SLocalProduct F A.Sf)).comap Units.val = borel _
    rw [← borel_comap, ← (ProbeSheet.units_val_isEmbedding A).isInducing.eq_induced]
  letI := ProbeSheet.locallyCompact_G A
  letI := ProbeSheet.secondCountable_G A
  letI : LocallyCompactSpace (SLocalProduct F A.Sf)ˣ :=
    (ProbeSheet.localUnitsContinuous A).symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  letI : SecondCountableTopology (SLocalProduct F A.Sf)ˣ :=
    (ProbeSheet.localUnitsContinuous A).symm.toHomeomorph.secondCountableTopology
  letI := R.probe.multiplicativeHaar
  have hc := ProbeSheetFourierMellinBounds.raw_fourier_continuous A R.probe.finiteTrace
    R.probe.continuousTrace R.probe.additiveMeasure R.probe.additiveHaar
    R.probe.W0 R.probe.annular R.probe.compactSupport
  have hmod : Continuous (ProbeWeight.modulus F A.Sf) := by
    change Continuous (A.norm ∘ (ProbeSheet.localUnitsContinuous A).symm)
    exact (ProbeSheet.continuous_norm A).comp (ProbeSheet.localUnitsContinuous A).symm.continuous
  have hpos : ∀ y : (SLocalProduct F A.Sf)ˣ, 0 < ProbeWeight.modulus F A.Sf y := by
    intro y
    exact ProbeSheet.norm_pos A ((ProbeSheet.localUnitsContinuous A).symm y)
  have hi : Continuous (fun p : ℂ × (SLocalProduct F A.Sf)ˣ =>
      ProbeWeight.fourier F A.Sf R.probe.finiteTrace R.probe.additiveMeasure R.probe.W0 p.2.val *
      (ProbeWeight.modulus F A.Sf p.2 : ℂ) ^ p.1) := by
    apply ((hc.comp Units.continuous_val).comp continuous_snd).mul
    exact (Complex.continuous_ofReal.comp (hmod.comp continuous_snd)).cpow continuous_fst
      (fun p => Complex.ofReal_mem_slitPlane.mpr (hpos p.2))
  exact hi.measurable.stronglyMeasurable.integral_prod_right'.measurable

private lemma weight_decay (R : PrincipalMellin.ActualRecipe S η) :
    comparisonRapidStripDecay R.W.M PrincipalZShift.zLine comparisonZeta₁ := by
  have hne : ∀ v, R.probe.finiteTrace v ≠ 1 := by
    intro v he
    obtain ⟨x, hx⟩ := R.probe.finiteTrace_ne_one R.A R.σ R.target R.traceBad v
    exact hx (by rw [he]; rfl)
  let w : NumberField.InfinitePlace F := Classical.choice inferInstance
  obtain ⟨dt, hdt, hdis, hsheet⟩ := probe_sheet_mellin_estimates F R.A
    R.probe.finiteTrace R.probe.continuousTrace R.probe.traceCompatible hne
    R.probe.additiveMeasure R.probe.multiplicativeMeasure
    R.probe.additiveHaar R.probe.multiplicativeHaar w
    R.probe.W0 R.probe.W1 R.probe.annular R.probe.compactSupport R.probe.supportUnits
  rcases hsheet with ⟨_, _, _, hM, hMd, hW, hWd, _⟩
  intro B hB
  obtain ⟨C, hC, hb⟩ := hMd PrincipalZShift.zLine comparisonZeta₁ B
    (by norm_num [PrincipalZShift.zLine])
    (by norm_num [PrincipalZShift.zLine, comparisonZeta₁, comparisonDelta]) hB
  refine ⟨C + 1, by linarith, ?_⟩
  intro z hz
  have hh := hb z.re hz z.im
  rw [Complex.re_add_im] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (by positivity) _))

theorem error_mellin_measurable (R : PrincipalMellin.ActualRecipe S η) :
    Measurable R.W.M := weight_measurable R

theorem error_mellin_decay (R : PrincipalMellin.ActualRecipe S η) :
    comparisonRapidStripDecay R.W.M PrincipalZShift.zLine comparisonZeta₁ :=
  weight_decay R

theorem error_factor_inputs
    (R : PrincipalMellin.ActualRecipe S η) :
    Measurable R.W.M ∧
      comparisonRapidStripDecay R.W.M PrincipalZShift.zLine comparisonZeta₁ ∧
      (∃ B d : ℝ, 0 < B ∧ 0 ≤ d ∧ ∀ s : ℂ,
        s.re ∈ ({(19 / 20 : ℝ), 6 * comparisonZeta₁,
          6 * PrincipalZShift.zLine} : Set ℝ) →
        ‖R.L s‖ ≤ B * (2 + |s.im|) ^ d) := by
  refine ⟨weight_measurable R, weight_decay R, ?_⟩
  obtain ⟨C, hC, hbound⟩ := regularization_bound R
  let k := 2 * NumberField.InfinitePlace.nrComplexPlaces F + 1
  refine ⟨2000000 * C * 2 ^ R.A.Sf.card, (k : ℝ), by positivity, by positivity, ?_⟩
  intro s hs
  have hlines : s.re = 19 / 20 ∨ s.re = 6 * comparisonZeta₁ ∨
      s.re = 6 * PrincipalZShift.zLine := by simpa only [Set.mem_insert_iff,
        Set.mem_singleton_iff] using hs
  have hlo : (3 : ℝ) / 1000 ≤ s.re := by
    rcases hlines with h | h | h <;>
      norm_num [h, comparisonZeta₁, comparisonDelta, PrincipalZShift.zLine]
  have hhi : s.re ≤ 4 := by
    rcases hlines with h | h | h <;>
      norm_num [h, comparisonZeta₁, comparisonDelta, PrincipalZShift.zLine]
  have hdist : (1 : ℝ) / 2000000 ≤ ‖s - 1‖ := by
    have hr := Complex.abs_re_le_norm (s - 1)
    simp only [Complex.sub_re, Complex.one_re] at hr
    rcases hlines with h | h | h <;>
      norm_num [h, comparisonZeta₁, comparisonDelta, PrincipalZShift.zLine] at hr ⊢ <;>
      linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hdist
    norm_num at hdist
  have hF := primitive12_totallyComplex F R.A.zeta12 R.A.primitive_zeta12
  have hb := hbound s hlo hhi
  rw [principalHeckeEntireRegularization_eq F hF R.A.modulus R.A.modulus_ne_zero
    R.target R.continuation s (by linarith) hs1, norm_mul] at hb
  have hfull : ‖R.continuation.L s‖ ≤ 2000000 * C * (2 + |s.im|) ^ k := by
    change ‖s - 1‖ * ‖R.continuation.L s‖ ≤ C * (2 + |s.im|) ^ k at hb
    nlinarith [norm_nonneg (R.continuation.L s)]
  have hlocal : ∀ v ∈ R.A.Sf,
      ‖1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)‖ ≤ 2 := by
    intro v hv
    have hq : 1 < idealNorm v.asIdeal := by
      dsimp [idealNorm]
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hp : ‖comparisonRealPower (idealNorm v.asIdeal) (-s)‖ ≤ 1 := by
      rw [comparisonRealPower, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      apply Real.exp_le_one_iff.mpr
      have hlog := (Real.log_pos hq).le
      have hre : 0 ≤ s.re := by linarith
      nlinarith
    have hc := RayUnitary.ray_character_norm_le_one F R.A.modulus
      R.A.modulus_ne_zero R.target v.asIdeal
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖R.target v.asIdeal *
          comparisonRealPower (idealNorm v.asIdeal) (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_one, norm_mul]
        have hm := mul_le_mul hc hp (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        linarith
      _ = 2 := by norm_num
  have hmask : ‖∏ v ∈ R.A.Sf,
      (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))‖ ≤
      (2 : ℝ) ^ R.A.Sf.card := by
    rw [norm_prod]
    simpa using Finset.prod_le_prod₀ (fun v hv => norm_nonneg _) hlocal
  change ‖R.continuation.L s * ∏ v ∈ R.A.Sf,
    (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))‖ ≤ _
  rw [norm_mul, Real.rpow_natCast]
  calc
    _ ≤ (2000000 * C * (2 + |s.im|) ^ k) * 2 ^ R.A.Sf.card :=
      mul_le_mul hfull hmask (norm_nonneg _) (by positivity)
    _ = _ := by ring

end
end DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.ShiftedKernelFlatness
section






open Filter Asymptotics
open scoped Topology

namespace DedekindZetaZeroFree

open MeasureTheory
open scoped FourierTransform

private lemma reflected_norm (G : ℂ → ℂ) (c t : ℝ) :
    G (-(((-c : ℝ) : ℂ) + t * Complex.I)) = G ((c : ℂ) + (-t) * Complex.I) := by
  congr 1
  push_cast
  ring

private lemma line_integrable (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G {s : ℂ | 1 < s.re})
    (hdecay : ∀ a b : ℝ, 1 < a → a ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc a b, ∀ t : ℝ,
        ‖G ((r : ℂ) + t * Complex.I)‖ ≤ C / (1 + t ^ 2))
    (c : ℝ) (hc : 1 < c) :
    Integrable (fun t : ℝ => G (-(((-c : ℝ) : ℂ) + t * Complex.I))) := by
  obtain ⟨C, hC, hbound⟩ := hdecay c c hc le_rfl
  have hcont : Continuous (fun t : ℝ => G ((c : ℂ) + (-t) * Complex.I)) := by
    apply hG.continuousOn.comp_continuous
    · fun_prop
    · intro t
      simpa using hc
  simp_rw [reflected_norm]
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [] with t
  simpa [div_eq_mul_inv] using hbound c ⟨le_rfl, le_rfl⟩ (-t)

private lemma inverse_bound (G : ℂ → ℂ) (c C : ℝ)
    (hbound : ∀ t : ℝ, ‖G ((c : ℂ) + t * Complex.I)‖ ≤ C / (1 + t ^ 2))
    (x : ℝ) (hx : 0 < x) :
    ‖mellinInv (-c) (fun z : ℂ => G (-z)) x‖ ≤
      (‖(1 / (2 * Real.pi) : ℝ)‖ * (C * ∫ t : ℝ, (1 + t ^ 2)⁻¹)) * x ^ c := by
  have hnorm (t : ℝ) : ‖(x : ℂ) ^ (-(((-c : ℝ) : ℂ) + t * Complex.I))‖ = x ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  have hb : ‖∫ t : ℝ, (x : ℂ) ^ (-(((-c : ℝ) : ℂ) + t * Complex.I)) •
      G (-(((-c : ℝ) : ℂ) + t * Complex.I))‖ ≤
      ∫ t : ℝ, (x ^ c * C) * (1 + t ^ 2)⁻¹ := by
    apply norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul (x ^ c * C))
    filter_upwards [] with t
    rw [norm_smul, hnorm, reflected_norm G c t]
    have := mul_le_mul_of_nonneg_left (hbound (-t)) (Real.rpow_nonneg hx.le c)
    simpa [div_eq_mul_inv, mul_assoc] using this
  rw [mellinInv, norm_smul]
  calc
    _ ≤ ‖(1 / (2 * Real.pi) : ℝ)‖ * (∫ t : ℝ, (x ^ c * C) * (1 + t ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by rw [integral_const_mul]; ring

set_option maxHeartbeats 1000000 in

theorem mellin_right_shift_flat
    (G : ℂ → ℂ) (g : ℝ → ℂ)
    (hG : DifferentiableOn ℂ G {s : ℂ | 1 < s.re})
    (hdecay : ∀ a b : ℝ, 1 < a → a ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc a b, ∀ t : ℝ,
        ‖G ((r : ℂ) + t * Complex.I)‖ ≤ C / (1 + t ^ 2))
    (hinv : ∀ x : ℝ, 0 < x →
      g x = mellinInv (-2) (fun z : ℂ => G (-z)) x) :
    ContinuousOn g (Set.Ioi (0 : ℝ)) ∧
    MeasureTheory.LocallyIntegrableOn g (Set.Ioi (0 : ℝ)) ∧
    (∀ b : ℝ, g =O[nhdsWithin 0 (Set.Ioi (0 : ℝ))]
      (fun x : ℝ => Real.rpow x b)) ∧
    (∀ c : ℝ, 2 < c → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 → ‖g x‖ ≤ C * Real.rpow x c) := by
  have hcont : ContinuousOn g (Set.Ioi (0 : ℝ)) := by
    let H : ℝ → ℂ := fun y => G (-(((-2 : ℝ) : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I))
    have hH : Integrable H :=
      (line_integrable G hG hdecay 2 (by norm_num)).comp_mul_left'
        (R := 2 * Real.pi) (by positivity)
    have hfourier : Continuous (𝓕 H) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hH
    intro x hx
    have hp : ContinuousAt (fun x : ℝ => (x : ℂ) ^ ((2 : ℝ) : ℂ)) x :=
      Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (ne_of_gt hx))
    have hl : ContinuousAt (fun x : ℝ => Real.log x) x :=
      Real.continuousAt_log (ne_of_gt hx)
    have hh := hp.smul (hfourier.continuousAt.comp hl)
    apply hh.continuousWithinAt.congr
    · intro y hy
      rw [hinv y hy, mellinInv_eq_fourierInv _ _ hy, Real.fourierInv_eq_fourier_neg]
      simp only [neg_neg]
      simp [H, Function.comp_def, Complex.ofReal_mul]
    · rw [hinv x hx, mellinInv_eq_fourierInv _ _ hx, Real.fourierInv_eq_fourier_neg]
      simp only [neg_neg]
      simp [H, Function.comp_def, Complex.ofReal_mul]
  have hquant : ∀ c : ℝ, 2 < c → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 → ‖g x‖ ≤ C * x ^ c := by
    intro c hc
    obtain ⟨C, hC, hb⟩ := hdecay c c (by linarith) le_rfl
    refine ⟨‖(1 / (2 * Real.pi) : ℝ)‖ * (C * ∫ t : ℝ, (1 + t ^ 2)⁻¹), ?_, ?_⟩
    · exact mul_nonneg (norm_nonneg _) (mul_nonneg hC (integral_nonneg (fun t => by positivity)))
    · intro x hx _
      rw [(mellin_gaussian_contour_shift G g hG hdecay hinv c (by linarith) x hx).1]
      exact inverse_bound G c C (hb c ⟨le_rfl, le_rfl⟩) x hx
  refine ⟨hcont, hcont.locallyIntegrableOn measurableSet_Ioi, ?_, hquant⟩
  intro b
  obtain ⟨C, hC, hb⟩ := hquant (max 2 b + 1) (by have := le_max_left 2 b; linarith)
  apply isBigO_iff.mpr
  refine ⟨C, ?_⟩
  have hsmall : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), x ≤ 1 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hsmall] with x hx hx1
  change ‖g x‖ ≤ C * ‖(x ^ b : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hx) b)]
  exact (hb x hx hx1).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by have := le_max_right 2 b; linarith)) hC)

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.WeakFunctionalEquationUncompletion
section






namespace DedekindZetaZeroFree.AbelianQuotient

theorem weakFE_uncompletion (P : WeakFEPair ℂ) (hk : P.k = 1)
    (q u : ℂ → ℂ) (hq : Differentiable ℂ q) (hu : Differentiable ℂ u)
    (hqu : ∀ s : ℂ, q s = s * u s) :
    let f : ℂ → ℂ := fun s =>
      q s * P.Λ₀ s - u s * P.f₀ - q s * (P.ε / (1 - s)) * P.g₀
    DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      ∀ s : ℂ, s ≠ 0 → s ≠ 1 → f s = q s * P.Λ s := by
  have hd : DifferentiableOn ℂ (fun s : ℂ => P.ε / (1 - s)) ({1}ᶜ : Set ℂ) := by
    refine DifferentiableOn.div ?_ ?_ ?_
    · exact differentiableOn_const P.ε
    · exact (differentiableOn_const 1).sub differentiableOn_id
    · intro x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
      exact fun h => hx (sub_eq_zero.mp h).symm
  have h1 : DifferentiableOn ℂ (fun s => q s * P.Λ₀ s) ({1}ᶜ : Set ℂ) :=
    (hq.differentiableOn.mono (Set.subset_univ _)).mul
      (P.differentiable_Λ₀.differentiableOn.mono (Set.subset_univ _))
  have h2 : DifferentiableOn ℂ (fun s => u s * P.f₀) ({1}ᶜ : Set ℂ) :=
    (hu.differentiableOn.mono (Set.subset_univ _)).mul_const _
  have h3 : DifferentiableOn ℂ (fun s => q s * (P.ε / (1 - s)) * P.g₀) ({1}ᶜ : Set ℂ) :=
    ((hq.differentiableOn.mono (Set.subset_univ _)).mul hd).mul_const _
  constructor
  · exact (h1.sub h2).sub h3
  · intro s hs0 hs1
    dsimp only
    rw [WeakFEPair.Λ, hk]
    simp only [smul_eq_mul]
    push_cast
    have hqs : q s * (1 / s) = u s := by rw [hqu s]; field_simp
    rw [mul_sub, mul_sub]
    have e2 : q s * (1 / s * P.f₀) = u s * P.f₀ := by rw [← mul_assoc, hqs]
    have e3 : q s * (P.ε / (1 - s) * P.g₀) = q s * (P.ε / (1 - s)) * P.g₀ := by
      rw [mul_assoc]
    rw [e2, e3]

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.HolomorphicContinuation
section









namespace DedekindZetaZeroFree.AbelianQuotient

theorem zetaContinuation (K : Type) [Field K] [NumberField K] :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s := by

  obtain ⟨P, hk, hP⟩ := zeta_mixedThetaModel K

  obtain ⟨u, hu, hqu⟩ := entire_division_at_zero (zetaGammaReciprocal K)
    (zetaGammaReciprocal_differentiable K) (zetaGammaReciprocal_zero K)
  have hq : Differentiable ℂ (zetaGammaReciprocal K) := zetaGammaReciprocal_differentiable K

  refine ⟨fun s => zetaGammaReciprocal K s * P.Λ₀ s - u s * P.f₀
      - zetaGammaReciprocal K s * (P.ε / (1 - s)) * P.g₀, ?_, ?_⟩
  · exact (weakFE_uncompletion P hk (zetaGammaReciprocal K) u hq hu hqu).1
  · intro s hs
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    rw [(weakFE_uncompletion P hk (zetaGammaReciprocal K) u hq hu hqu).2 s hs0 hs1]

    have hPm : P.Λ s = zetaGammaFactor K s * NumberField.dedekindZeta K s := by
      have h1 := (P.hasMellin (s := s) (by rw [hk]; exact hs)).2
      have h2 := (hP s hs).2
      exact h1.symm.trans h2
    rw [hPm, ← mul_assoc, zetaGammaReciprocal_mul_factor K s hs, one_mul]

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.EulerCorrectionAndQuotientContinuation
section







section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.Corridor
noncomputable section
open scoped Classical NumberField Topology
open IsDedekindDomain Filter
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem finite_prime_delete_hasSum
    (F : Type) [Field F] [NumberField F]
    (W : Ideal (𝓞 F) → ℂ) (W0 : W ⊥ = 0)
    (Wmul : ∀ a b, W (a * b) = W a * W b)
    (L : ℂ) (hW : HasSum W L) (V : Finset (HeightOneSpectrum (𝓞 F))) :
    HasSum (fun I => if ∃ v ∈ V, I ≤ v.asIdeal then 0 else W I)
      (L * ∏ v ∈ V, (1 - W v.asIdeal)) := by
  induction V using Finset.induction_on with
  | empty => simpa using hW
  | @insert p V hp ih =>
    let G : Ideal (𝓞 F) → ℂ := fun I => if ∃ v ∈ V, I ≤ v.asIdeal then 0 else W I
    have G0 : G ⊥ = 0 := by simp [G, W0]
    have Gmul (I : Ideal (𝓞 F)) : G (I * p.asIdeal) = G I * W p.asIdeal := by
      have he : (∃ v ∈ V, I * p.asIdeal ≤ v.asIdeal) ↔ ∃ v ∈ V, I ≤ v.asIdeal := by
        constructor
        · rintro ⟨v, hv, h⟩
          have hprime := Ideal.prime_of_isPrime v.ne_bot v.isPrime
          have hd : v.asIdeal ∣ I * p.asIdeal := Ideal.dvd_iff_le.mpr h
          rcases hprime.dvd_or_dvd hd with hd | hd
          · exact ⟨v, hv, Ideal.dvd_iff_le.mp hd⟩
          · have heq : v = p := HeightOneSpectrum.ext ((Ideal.IsMaximal.eq_of_le p.isMaximal (Ideal.IsMaximal.ne_top v.isMaximal) (Ideal.dvd_iff_le.mp hd)).symm)
            exact (hp (heq ▸ hv)).elim
        · rintro ⟨v, hv, h⟩
          exact ⟨v, hv, (Ideal.mul_le_left).trans h⟩
      simp only [G, he]
      split_ifs <;> simp [Wmul]
    let H : Ideal (𝓞 F) → ℂ := fun I => if I ≤ p.asIdeal then G I else 0
    have hH : HasSum H ((L * ∏ v ∈ V, (1 - W v.asIdeal)) * W p.asIdeal) := by
      have hi : Function.Injective (fun I : Ideal (𝓞 F) => I * p.asIdeal) := mul_left_injective₀ p.ne_bot
      apply (hi.hasSum_iff ?_).mp
      · have heq : H ∘ (fun I : Ideal (𝓞 F) => I * p.asIdeal) = fun I => G I * W p.asIdeal := by
          funext I
          simp [H, Function.comp_def, Ideal.mul_le_right, Gmul]
        rw [heq]
        exact ih.mul_right _
      · intro I hI
        have hn : ¬ I ≤ p.asIdeal := by
          intro h
          obtain ⟨a, ha⟩ := Ideal.dvd_iff_le.mpr h
          exact hI ⟨a, by simpa [mul_comm] using ha.symm⟩
        simp [H, hn]
    have hh := ih.sub hH
    have heq : (fun I => (if ∃ v ∈ V, I ≤ v.asIdeal then 0 else W I) - H I) =
        (fun I => if ∃ v ∈ insert p V, I ≤ v.asIdeal then 0 else W I) := by
      funext I
      by_cases hI : I ≤ p.asIdeal <;> by_cases hV : ∃ v ∈ V, I ≤ v.asIdeal <;>
        simp [H, G, hI, hV, Finset.exists_mem_insert]
    rw [heq] at hh
    convert hh using 1
    rw [Finset.prod_insert hp]
    ring

private theorem norm_power (q : ℝ) (hq : 0 < q) (s : ℂ) :
    (q : ℂ) ^ s = comparisonRealPower q s := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne')]
  rw [← Complex.ofReal_log hq.le]
  unfold comparisonRealPower
  congr 1
  ring

private theorem L_eq_zeta (R : PrincipalMellin.ActualRecipe S η)
    (s : ℂ) (hs : 1 < s.re) : R.L s = InitialSeparatedEuler.zetaS R.A s := by
  let W : Ideal (𝓞 F) → ℂ := fun I => R.target I * (Ideal.absNorm I : ℂ) ^ (-s)
  have hW0 : W ⊥ = 0 := by simp [W, (R.target.eq_zero_iff' ⊥).mpr (Or.inl rfl)]
  have hWmul (a b : Ideal (𝓞 F)) : W (a*b) = W a * W b := by
    dsimp [W]
    rw [R.target.map_mul', map_mul Ideal.absNorm, Nat.cast_mul]
    have hp : ((Ideal.absNorm a : ℂ) * (Ideal.absNorm b : ℂ)) ^ (-s) =
        (Ideal.absNorm a : ℂ) ^ (-s) * (Ideal.absNorm b : ℂ) ^ (-s) := by
      exact_mod_cast Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg (Ideal.absNorm a) : (0 : ℝ) ≤ Ideal.absNorm a)
        (Nat.cast_nonneg (Ideal.absNorm b) : (0 : ℝ) ≤ Ideal.absNorm b) (-s)
    rw [hp]; ring
  have hdel := finite_prime_delete_hasSum F W hW0 hWmul _
    (R.continuation.series s hs) R.A.Sf
  let g : Ideal (𝓞 F) → ℂ := fun I => if ∃ v ∈ R.A.Sf, I ≤ v.asIdeal then 0 else W I
  have hg : Function.support g ⊆ {I | I ≠ ⊥ ∧ I ⊔ R.A.cS = ⊤} := by
    intro I hI
    have hi : I ≠ ⊥ := by intro h; subst I; simpa [g, W, hW0] using hI
    refine ⟨hi, ?_⟩
    apply (R.A.exterior_iff ⟨I, hi⟩).mpr
    intro v hv
    have hn : ¬ I ≤ v.asIdeal := by
      intro h
      exact hI (by simp [g, show ∃ v ∈ R.A.Sf, I ≤ v.asIdeal from ⟨v,hv,h⟩])
    by_contra ht
    have he := v.isMaximal.eq_of_le ht le_sup_right
    exact hn (by rw [he]; exact le_sup_left)
  have hext := (hasSum_subtype_iff_of_support_subset hg).mpr hdel
  have heq (I : R.A.Exterior) : g I.val = (Ideal.absNorm I.val : ℂ)^(-s) := by
    have hn : ¬ ∃ v ∈ R.A.Sf, I.val ≤ v.asIdeal := by
      rintro ⟨v,hv,h⟩
      have ht := (R.A.exterior_iff ⟨I.val,I.property.1⟩).mp I.property.2 v hv
      have : I.val ⊔ v.asIdeal ≤ v.asIdeal := sup_le h le_rfl
      rw [ht] at this
      exact v.isMaximal.ne_top (top_unique this)
    rw [show g I.val = W I.val by simp [g,hn]]
    dsimp [W]
    rw [R.probe.principal I.val I.property.1 ?_, one_mul]
    by_contra h
    obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal (I.val ⊔ R.A.modulus) h
    have hmod : R.A.modulus ≤ p := le_sup_right.trans hle
    have hp0 : p ≠ ⊥ := ne_bot_of_le_ne_bot R.A.modulus_ne_zero hmod
    let v : HeightOneSpectrum (𝓞 F) := ⟨p,hp.isPrime,hp0⟩
    have ht := (R.A.exterior_iff ⟨I.val,I.property.1⟩).mp I.property.2 v
      (R.A.modulus_support v hmod)
    have : I.val ⊔ p ≤ p := sup_le (le_sup_left.trans hle) le_rfl
    rw [ht] at this
    exact hp.ne_top (top_unique this)
  have hres := hext.tsum_eq.symm
  simp only [Function.comp_def] at hres
  change _ = ∑' I : R.A.Exterior, g I.val at hres
  simp_rw [heq] at hres
  convert hres using 1
  · unfold PrincipalMellin.ActualRecipe.L comparisonPrincipalIncompleteL
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    dsimp [W, idealNorm]
    rw [← norm_power (Ideal.absNorm v.asIdeal : ℝ) (by
      exact_mod_cast (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)))]
    simp only [Complex.ofReal_natCast]
  · rfl

private theorem principal_coefficient_field_trace
    (R : PrincipalMellin.ActualRecipe S η) (x : F) :
    R.probe.coefficients.additiveCharacter x = (R.A.fieldTraceCharacter x : ℂ) := by
  rw [R.probe.sameTrace, PrincipalProbeConstruction.Inputs.fieldTrace_phase]
  congr 1
  funext v
  exact R.normalization.sameFiniteTrace v

private theorem principal_arithmetic_binding (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (hC : R.probe.correction = C.correction) :
    PrincipalProbeConstruction.ArithmeticBinding R.A R.σ R.target R.traceBad
      C R.probe.allowed R.probe.coefficients := by
  refine ⟨R.probe.sameComplement.trans (congrArg (fun D => D.B) hC),
    R.probe.sameGenerator, R.probe.exteriorCharacters, ?_, R.probe.gammaTwo_recipe,
    R.probe.sixthUnitCharacters, principal_coefficient_field_trace R, ?_⟩
  · intro m
    rw [R.probe.theta_principal, hC]
  · intro x
    rw [principal_coefficient_field_trace R,
      PrincipalProbeConstruction.Inputs.fieldTrace_phase]

private theorem principal_arithmetic_compatibility (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (hC : R.probe.correction = C.correction) :
    WeightedFiniteCoefficient.ArithmeticCompatibility R.A R.probe.coefficients
      R.σ R.target R.traceBad C.correction := by
  exact PrincipalCorrection.probe_arithmetic_compatibility C R.probe hC
    (principal_arithmetic_binding R C hC)

theorem initial_continuation_agreement
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (plus minus : Frequency R → ℂ → ℂ)
    (hC : R.probe.correction = C.correction)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (hplusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      plus u s = AllRowEuler.InitialSeparation.plusL R.σ (U u) s)
    (hminusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s)
    (u : Frequency R) (ξ w z : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) (hz : z.re = 2) :
    separatedSeries R u ξ w z =
      (R.L (6 * z) * plus u w *
        AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z) / minus u ξ := by
  have hD := principal_arithmetic_compatibility R C hC
  have h := AllRowEuler.InitialSeparation.initial_euler_quotient C R.probe.coefficients hD
    (U u) ξ w z hξ hw hz
  rw [hU u] at h
  rw [← L_eq_zeta R (6 * z) (by norm_num [Complex.mul_re, hz])] at h
  rw [← hplusSeries u w (by rw [hw]; norm_num)] at h
  rw [← hminusSeries u ξ (by rw [hξ]; norm_num)] at h
  simpa only [separatedSeries, NormalizedProbe.principalSeparatedMellinSeries,
    NormalizedProbe.separatedMellinSeries] using h

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.Corridor

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.Corridor
noncomputable section
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem raw_frequency_unit_part_isUnit_of_zero_prime_exponent
    (C : A.GeneralArithmeticContext σ η hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (p : ExteriorPrime A)
    (hp : (U.j p).val = 0) :
    IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) := by
  have hs := AllRowEuler.InitialSeparation.RawFrequency.unitPart_spec C U p
  rw [hs.1, hp, pow_zero, one_mul]
  exact hs.2

theorem raw_local_correction_differentiableOn
    (C : A.GeneralArithmeticContext σ η hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (p : ExteriorPrime A) :
    DifferentiableOn ℂ
      (fun x : CorrectionFactors.Coordinates =>
        AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2)
      CorrectionFactors.Omega := by
  by_cases hj : (U.j p).val = 0
  · have hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) :=
      raw_frequency_unit_part_isUnit_of_zero_prime_exponent C U p hj
    simpa only [AllRowEuler.InitialSeparation.localCorrection, if_pos hj] using
      CorrectionFactors.good_correction_holomorphic C p U.u hu
  · simpa only [AllRowEuler.InitialSeparation.localCorrection, if_neg hj] using
      CorrectionFactors.bad_factor_holomorphic C p (U.j p) hj
        (AllRowEuler.InitialSeparation.RawFrequency.theta C U p)

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.Corridor

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.Corridor
noncomputable section
open scoped Classical NumberField
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem raw_good_cofinite (U : AllRowEuler.InitialSeparation.RawFrequency A) :
    ∀ᶠ p : ExteriorPrime A in Filter.cofinite, (U.j p).val = 0 := by
  apply Filter.eventually_cofinite.mpr
  have hinj : Function.Injective (fun p : ExteriorPrime A => p.val.asIdeal) :=
    IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective
  simpa [AllRowEuler.InitialSeparation.RawFrequency.j, idealPrimeExponent,
    Multiset.count_eq_zero] using
    (UniqueFactorizationMonoid.normalizedFactors U.ideal.val).finite_toSet.preimage
      hinj.injOn

private theorem raw_frequency_unit_residue_isUnit_of_zero_prime_exponent (C : A.GeneralArithmeticContext σ η hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (p : ExteriorPrime A)
    (hp : (U.j p).val = 0) :
    IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) := by
  have hs := AllRowEuler.InitialSeparation.RawFrequency.unitPart_spec C U p
  rw [hs.1, hp, pow_zero, one_mul]
  exact hs.2

private theorem raw_good_majorant_summable (M : ℝ) :
    Summable (fun p : ExteriorPrime A =>
      M * (Q p) ^ (-(1 + 1 / 4000 : ℝ))) := by
  let i : ExteriorPrime A → {p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // p ∉ A.Sf} :=
    fun p => ⟨p.val, by
      intro hp
      have he := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hp
      simp only [sup_idem] at he
      exact p.val.isPrime.ne_top he⟩
  have hi : Function.Injective i := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun r : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // p ∉ A.Sf} => r.val) h
  have hs := (summable_exterior_prime_norm_rpow F A.Sf (1 + 1 / 4000) (by norm_num)).comp_injective hi
  simpa [Function.comp_def, i, Q, SArithmeticData.exteriorNorm, idealNorm, primeIdeal]
    using hs.mul_left M

theorem raw_correction_compact_majorant
    (C : A.GeneralArithmeticContext σ η hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (K : Set CorrectionFactors.Coordinates) (hKO : K ⊆ CorrectionFactors.Omega)
    (hK : IsCompact K) :
    ∃ M : ExteriorPrime A → ℝ, Summable M ∧
      ∀ p x, x ∈ K →
        ‖AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2 - 1‖ ≤ M p := by
  classical
  obtain ⟨M₀, hM₀, hgood⟩ := CorrectionFactors.good_correction_uniform_bound
  obtain ⟨B, hB, hbad⟩ := CorrectionFactors.bad_factor_uniform_estimate C
  refine ⟨fun p => M₀ * (Q p) ^ (-(1 + 1 / 4000 : ℝ)) +
      (if (U.j p).val = 0 then 0 else B * (Q p) ^ (-(1 / 4000 : ℝ))), ?_, ?_⟩
  · have hg : Summable (fun p : ExteriorPrime A =>
        M₀ * (Q p) ^ (-(1 + 1 / 4000 : ℝ))) :=
      raw_good_majorant_summable (A := A) M₀
    have hb : Summable (fun p : ExteriorPrime A =>
        if (U.j p).val = 0 then (0 : ℝ) else B * (Q p) ^ (-(1 / 4000 : ℝ))) := by
      apply summable_of_hasFiniteSupport
      refine Set.Finite.subset (Filter.eventually_cofinite.mp (raw_good_cofinite U)) ?_
      intro p hp
      simp only [Set.mem_setOf_eq, Function.mem_support] at hp ⊢
      intro h0
      rw [if_pos h0] at hp
      exact hp rfl
    exact hg.add hb
  · intro p x hx
    have hxO : x ∈ CorrectionFactors.Omega := hKO hx
    have hQ : (0 : ℝ) ≤ Q p := (A.exteriorNorm_pos (primeIdeal p)).le
    by_cases hp : (U.j p).val = 0
    · have hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) :=
        raw_frequency_unit_residue_isUnit_of_zero_prime_exponent C U p hp
      have hb := hgood F A σ η hS C p U.u hu x hxO
      simp only [AllRowEuler.InitialSeparation.localCorrection, hp, if_true] at hb ⊢
      have h2 : (0 : ℝ) ≤
          (if (U.j p).val = 0 then (0 : ℝ) else B * (Q p) ^ (-(1 / 4000 : ℝ))) := by
        rw [if_pos hp]
      linarith
    · have hb := hbad p (U.j p) hp
          (AllRowEuler.InitialSeparation.RawFrequency.theta C U p) x hxO
      simp only [AllRowEuler.InitialSeparation.localCorrection, hp, if_false] at hb ⊢
      have h2 : (0 : ℝ) ≤ M₀ * (Q p) ^ (-(1 + 1 / 4000 : ℝ)) :=
        mul_nonneg hM₀.le (Real.rpow_nonneg hQ _)
      exact hb.trans (le_add_of_nonneg_left h2)

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.Corridor

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.Corridor
noncomputable section
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem scalar_numerator_differentiableOn
    (R : PrincipalMellin.ActualRecipe S η)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ
      (fun x : CorrectionFactors.Coordinates => R.L (6 * x.2.2) * g x.2.1)
      CorrectionFactors.omegaFirst := by

  have hRL : DifferentiableOn ℂ R.L {s : ℂ | 1 < s.re} := by
    have hP : DifferentiableOn ℂ R.continuation.L {s : ℂ | 1 < s.re} :=
      R.continuation.L_holo.mono (fun s hs => by
        simp only [Set.mem_setOf_eq] at hs ⊢
        exact ⟨by linarith, fun h => by rw [h] at hs; norm_num at hs⟩)
    have hmask : DifferentiableOn ℂ
        (fun s : ℂ => ∏ v ∈ R.A.Sf,
          (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)))
        {s : ℂ | 1 < s.re} := by
      apply DifferentiableOn.fun_finsetProd
      intro v _
      have hcp : DifferentiableOn ℂ
          (fun s : ℂ => comparisonRealPower (idealNorm v.asIdeal) (-s)) {s : ℂ | 1 < s.re} := by
        show DifferentiableOn ℂ
          (fun s : ℂ => Complex.exp ((-s) * (Real.log (idealNorm v.asIdeal) : ℂ)))
          {s : ℂ | 1 < s.re}
        fun_prop
      exact (differentiableOn_const (1 : ℂ)).sub (hcp.const_mul (R.target v.asIdeal))
    exact hP.mul hmask

  have hL : DifferentiableOn ℂ
      (fun x : CorrectionFactors.Coordinates => R.L (6 * x.2.2))
      CorrectionFactors.omegaFirst := by
    refine hRL.fun_comp ?_ ?_
    · fun_prop
    · intro x hx
      simp only [Set.mem_setOf_eq]
      have hx2 : (2 / 5 : ℝ) - 1 / 100000 < x.2.2.re := hx.2.2
      have hre : (6 * x.2.2).re = 6 * x.2.2.re := by
        rw [Complex.mul_re]; norm_num
      rw [hre]; linarith

  have hgx : DifferentiableOn ℂ (fun x : CorrectionFactors.Coordinates => g x.2.1)
      CorrectionFactors.omegaFirst := by
    refine hg.fun_comp ?_ ?_
    · fun_prop
    · intro x hx
      simp only [Set.mem_setOf_eq]
      have hx2 : (3 / 1000 : ℝ) - 1 / 100000 < x.2.1.re := hx.2.1
      linarith
  exact hL.mul hgx

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.Corridor

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
noncomputable section
open scoped Classical
open Filter Set Metric

set_option maxHeartbeats 1500000

private theorem normal_holomorphic {ι : Type*} (g : ι → CorrectionFactors.Coordinates → ℂ)
    (U : Set CorrectionFactors.Coordinates) (hU : IsOpen U) (hg : ∀ i, DifferentiableOn ℂ (g i) U)
    (hM : ∀ K : Set CorrectionFactors.Coordinates, K ⊆ U → IsCompact K →
      ∃ M : ι → ℝ, Summable M ∧ ∀ i x, x ∈ K → ‖g i x‖ ≤ M i) :
    DifferentiableOn ℂ (fun x => ∑' i, g i x) U := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨M, hMs, hMb⟩ := hM (closedBall x r) hsub (isCompact_closedBall x r)
  have hhalf : 0 < r / 2 := by positivity
  have hinside {y : CorrectionFactors.Coordinates} (hy : y ∈ Metric.ball x (r / 2)) : y ∈ closedBall x r := by
    exact ball_subset_closedBall (ball_subset_ball (by linarith) hy)
  have hderiv : ∀ i y, y ∈ Metric.ball x (r / 2) → ‖fderiv ℂ (g i) y‖ ≤ (4 / r) * M i := by
    intro i y hy
    have hball : Metric.ball y (r / 2) ⊆ closedBall x r := by
      intro z hz
      apply mem_closedBall.mpr
      have := dist_triangle z y x
      have hz' := mem_ball.mp hz
      have hy' := mem_ball.mp hy
      linarith
    have hnorm := Complex.norm_fderiv_le_div_of_mapsTo_ball
      ((hg i).mono (fun z hz => hsub (hball hz)))
      (R₂ := 2 * M i) (by
        intro z hz
        apply mem_closedBall.mpr
        calc
          dist (g i z) (g i y) ≤ ‖g i z‖ + ‖g i y‖ := by
            simpa only [dist_eq_norm_sub] using norm_sub_le (g i z) (g i y)
          _ ≤ 2 * M i := by linarith [hMb i z (hball hz), hMb i y (hinside hy)]) hhalf
    convert hnorm using 1 <;> field_simp <;> ring
  have hs := hasFDerivAt_tsum_of_isPreconnected (hMs.mul_left (4 / r)) isOpen_ball
    (convex_ball x (r / 2)).isPreconnected
    (fun i y hy => ((hg i y (hsub (hinside hy))).differentiableAt
      (hU.mem_nhds (hsub (hinside hy)))).hasFDerivAt) hderiv
    (mem_ball_self hhalf)
    (Summable.of_norm_bounded hMs (fun i => hMb i x (mem_closedBall_self hr.le)))
    (mem_ball_self hhalf)
  exact hs.differentiableAt.differentiableWithinAt

private theorem product_differentiableOn {ι : Type*} (f : ι → CorrectionFactors.Coordinates → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) CorrectionFactors.Omega)
    (hM : ∀ K : Set CorrectionFactors.Coordinates, K ⊆ CorrectionFactors.Omega → IsCompact K →
      ∃ u : ι → ℝ, Summable u ∧ ∀ i x, x ∈ K → ‖f i x - 1‖ ≤ u i) :
    DifferentiableOn ℂ (fun x => ∏' i, f i x) CorrectionFactors.Omega := by
  have hd : DifferentiableOn ℂ
      (fun x => ∑' T : Finset ι, ∏ i ∈ T, (f i x - 1)) CorrectionFactors.Omega := by
    apply normal_holomorphic (fun T x => ∏ i ∈ T, (f i x - 1)) CorrectionFactors.Omega CorrectionFactors.isOpen_Omega
    · intro T
      induction T using Finset.induction_on with
      | empty => simpa using (differentiableOn_const (1 : ℂ))
      | insert i T hi ih =>
        have hEq : (fun x : CorrectionFactors.Coordinates => ∏ j ∈ insert i T, (f j x - 1))
            = (fun x => (f i x - 1) * ∏ j ∈ T, (f j x - 1)) := by
          funext x; rw [Finset.prod_insert hi]
        rw [hEq]
        exact ((hf i).sub_const 1).mul ih
    · intro K hKO hK
      obtain ⟨u, hu, hub⟩ := hM K hKO hK
      refine ⟨fun T => ∏ i ∈ T, max (u i) 0, ?_, ?_⟩
      · exact summable_finsetProd_of_summable_nonneg (fun i => le_max_right _ _)
          (hu.abs.of_nonneg_of_le (fun i => le_max_right _ _)
            (fun i => max_le (le_abs_self _) (abs_nonneg _)))
      · intro T x hx
        exact (Finset.norm_prod_le _ _).trans
          (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
            (fun i _ => (hub i x hx).trans (le_max_left _ _)))
  apply hd.congr
  intro x hx
  have hnorm : Summable (fun i => ‖f i x - 1‖) := by
    obtain ⟨u, hu, hub⟩ := hM {x}
      (fun y hy => by simp only [Set.mem_singleton_iff] at hy; rw [hy]; exact hx)
      isCompact_singleton
    exact hu.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => hub i x (mem_singleton x))
  have hh := tprod_one_add (summable_finsetProd_of_summable_norm hnorm)
  simpa using hh

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

variable (R : PrincipalMellin.ActualRecipe S η)
  (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
  (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
  (plus minus : Frequency R → ℂ → ℂ)

def numerator (u : Frequency R) (ξ w z : ℂ) : ℂ :=
  R.L (6 * z) * plus u w *
    AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z

def euler (u : Frequency R) (ξ w z : ℂ) : ℂ :=
  numerator R C U plus u ξ w z / minus u ξ

theorem actual_quotient_corridors
    (hC : R.probe.correction = C.correction)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (hplus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (plus u) {s : ℂ | 0 < s.re})
    (hminus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (minus u) {s : ℂ | 0 < s.re})
    (hplusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      plus u s = AllRowEuler.InitialSeparation.plusL R.σ (U u) s)
    (hminusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s) :
    ∃ Ω Ωleft : Set (ℂ × ℂ × ℂ),
      (∀ (u : Frequency R) (ξ w z : ℂ), u ≠ principalFrequency R →
        ξ.re = 4 → w.re = 4 → z.re = 2 →
        separatedSeries R u ξ w z = euler R C U plus minus u ξ w z) ∧
      IsOpen Ω ∧
      (∀ ξ w z : ℂ, ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
        w ∈ comparisonClosedStrip (3 / 1000) 4 →
        z ∈ comparisonClosedStrip (2 / 5) 2 → (ξ, w, z) ∈ Ω) ∧
      (∀ u : Frequency R, u ≠ principalFrequency R →
        DifferentiableOn ℂ
          (fun p : ℂ × ℂ × ℂ => euler R C U plus minus u p.1 p.2.1 p.2.2) Ω) ∧
      IsOpen Ωleft ∧
      (∀ ξ w z : ℂ, ξ ∈ comparisonClosedStrip (499 / 500) comparisonSigma₁ →
        w.re = 3 / 1000 → z.re = 2 / 5 → (ξ, w, z) ∈ Ωleft) ∧
      (∀ u : Frequency R, u ≠ principalFrequency R →
        DifferentiableOn ℂ
          (fun p : ℂ × ℂ × ℂ => numerator R C U plus u p.1 p.2.1 p.2.2) Ωleft) := by
  have hcorr (u : Frequency R) : DifferentiableOn ℂ
      (fun p : CorrectionFactors.Coordinates =>
        AllRowEuler.InitialSeparation.correctionProduct C (U u) p.1 p.2.1 p.2.2)
      CorrectionFactors.Omega := by
    exact product_differentiableOn _
      (Corridor.raw_local_correction_differentiableOn C (U u))
      (Corridor.raw_correction_compact_majorant C (U u))
  have hnum (u : Frequency R) (hu : u ≠ principalFrequency R) :
      DifferentiableOn ℂ
        (fun p : CorrectionFactors.Coordinates => numerator R C U plus u p.1 p.2.1 p.2.2)
        CorrectionFactors.omegaFirst := by
    exact (Corridor.scalar_numerator_differentiableOn R (plus u) (hplus u hu)).mul
      ((hcorr u).mono Set.subset_union_left)
  let Ω : Set CorrectionFactors.Coordinates :=
    CorrectionFactors.omegaFirst ∩ {p | 1 < p.1.re}
  have hrightOpen : IsOpen {p : CorrectionFactors.Coordinates | 1 < p.1.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have hfirstOpen : IsOpen CorrectionFactors.omegaFirst := by
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      ((isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_fst.comp continuous_snd))).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_snd.comp continuous_snd))))
  refine ⟨Ω, CorrectionFactors.omegaFirst, ?_,
    hfirstOpen.inter hrightOpen, ?_, ?_, hfirstOpen, ?_, ?_⟩
  · intro u ξ w z _ hξ hw hz
    exact Corridor.initial_continuation_agreement R C U plus minus
      hC hU hplusSeries hminusSeries u ξ w z hξ hw hz
  · intro ξ w z hξ hw hz
    change _ ∧ _
    have hξlo := hξ.1
    have hwlo := hw.1
    have hzlo := hz.1
    change comparisonSigma₁ ≤ ξ.re at hξlo
    change (3 / 1000 : ℝ) ≤ w.re at hwlo
    change (2 / 5 : ℝ) ≤ z.re at hzlo
    norm_num [comparisonSigma₁, comparisonDelta] at hξlo
    constructor
    · change _ ∧ _ ∧ _
      constructor
      · norm_num
        linarith
      constructor <;> norm_num <;> linarith
    · change 1 < ξ.re
      linarith
  · intro u hu
    change DifferentiableOn ℂ
      (fun p : CorrectionFactors.Coordinates => euler R C U plus minus u p.1 p.2.1 p.2.2) Ω
    have hden : DifferentiableOn ℂ
        (fun p : CorrectionFactors.Coordinates => minus u p.1) Ω := by
      apply (hminus u hu).comp differentiable_id.fst.differentiableOn
      intro p hp
      change 0 < p.1.re
      have hp1 : 1 < p.1.re := hp.2
      linarith
    have hnz : ∀ p ∈ Ω, minus u p.1 ≠ 0 := by
      intro p hp
      rw [hminusSeries u p.1 hp.2]
      exact AllRowEuler.InitialSeparation.raw_minusL_ne_zero (U u) p.1 hp.2
    change DifferentiableOn ℂ
      (fun p : CorrectionFactors.Coordinates =>
        numerator R C U plus u p.1 p.2.1 p.2.2 * (minus u p.1)⁻¹) Ω
    exact ((hnum u hu).mono (show Ω ⊆ CorrectionFactors.omegaFirst from Set.inter_subset_left)).mul
      (hden.inv hnz)
  · intro ξ w z hξ hw hz
    change _ ∧ _ ∧ _
    have hξlo : (499 / 500 : ℝ) ≤ ξ.re := hξ.1
    constructor
    · norm_num
      linarith
    constructor <;> norm_num <;> linarith
  · exact hnum

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.LeftNumeratorAndUniformStripBounds
section








section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.LeftNumeratorBound
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem plus_continuation_uniform_strip_bound
    (R : PrincipalMellin.ActualRecipe S η)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (plus : Frequency R → ℂ → ℂ)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (hplus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (plus u) {s : ℂ | 0 < s.re})
    (hplusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      plus u s = AllRowEuler.InitialSeparation.plusL R.σ (U u) s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∀ (u : Frequency R) (s : ℂ), u ≠ principalFrequency R →
        1 ≤ frequencyNorm R u → 3 / 1000 ≤ s.re → s.re ≤ 4 →
        ‖plus u s‖ ≤ B * (frequencyNorm R u) ^ (1 / 2 + ε) *
          (2 + |s.im|) ^ A := by
  obtain ⟨A, hA, hbound⟩ := RightBound.continued_plus_strip_bound
    R U plus hU hplus hplusSeries (3 / 1000) 4 (by norm_num) (by norm_num)
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨B, hB, hBε⟩ := hbound ε hε
  exact ⟨B, hB, fun u s hu hq hs₁ hs₂ =>
    hBε u hu hq s (by
      simp only [comparisonClosedStrip, Set.mem_setOf_eq]; exact ⟨hs₁, hs₂⟩)⟩

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.LeftNumeratorBound

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.LeftNumeratorBound
noncomputable section
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem raw_correction_uniform_subpower_bound
    (C : A.GeneralArithmeticContext σ η hS) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (U : AllRowEuler.InitialSeparation.RawFrequency A) (ξ w z : ℂ),
        (ξ, w, z) ∈ CorrectionFactors.Omega →
        ‖AllRowEuler.InitialSeparation.correctionProduct C U ξ w z‖ ≤
          B * (A.exteriorNorm U.ideal) ^ ε := by
  classical
  open LocalFiniteSums in
  obtain ⟨M, hM, hg⟩ := CorrectionFactors.good_correction_uniform_bound
  obtain ⟨B, hB, hb⟩ := CorrectionFactors.bad_factor_uniform_estimate C
  obtain ⟨K, hK, hsmall⟩ := fixed_small_prime_subpower F A.cS B (1 / 4000) ε
    hB.le (by norm_num) hε
  let g : LocalFiniteSums.ExteriorPrime A → ℝ := fun p =>
    M * LocalFiniteSums.Q p ^ (-(1 + 1 / 4000 : ℝ))
  have hg0 : ∀ p, 0 ≤ g p := by
    intro p
    exact mul_nonneg hM.le (Real.rpow_nonneg (by
      simp [LocalFiniteSums.Q, SArithmeticData.exteriorNorm, idealNorm]) _)
  have hgs : Summable g := by
    let e : LocalFiniteSums.ExteriorPrime A → NonzeroIdeal F :=
      fun p => ⟨p.val.asIdeal, p.val.ne_bot⟩
    have he : Function.Injective e := by
      intro p q hpq
      apply Subtype.ext
      apply IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
      exact congrArg Subtype.val hpq
    have hh := ((ideal_norm_rpow_summable F (1 + 1 / 4000) (by norm_num)).comp_injective he).mul_left M
    convert hh using 1
    rfl
  refine ⟨Real.exp (∑' p, g p) * K, mul_pos (Real.exp_pos _) hK, ?_⟩
  intro U ξ w z hx
  have hloc : ∀ p : LocalFiniteSums.ExteriorPrime A,
      ‖AllRowEuler.InitialSeparation.localCorrection C U p ξ w z‖ ≤
        Real.exp (g p) * (if (U.j p).val = 0 then 1 else
          1 + B * LocalFiniteSums.Q p ^ (-(1 / 4000 : ℝ))) := by
    intro p
    have hn (a : ℂ) : ‖a‖ ≤ ‖a - 1‖ + 1 := by
      simpa [norm_sub_rev, add_comm] using norm_le_insert 1 a
    by_cases hj : (U.j p).val = 0
    · have hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (LocalFiniteSums.primeIdeal p)) U.u) := by
        have hs := U.unitPart_spec C p
        have he : U.u = U.unitPart C p := by simpa [hj] using hs.1
        rw [he]
        exact hs.2
      simp only [AllRowEuler.InitialSeparation.localCorrection, hj, if_true, mul_one]
      exact (hn _).trans ((add_le_add_left
        (hg F A σ η hS C p U.u hu (ξ, w, z) hx) 1).trans (by
          simpa [g, add_comm] using Real.add_one_le_exp (g p)))
    · simp only [AllRowEuler.InitialSeparation.localCorrection, hj, if_false]
      have hm := (hn _).trans (add_le_add_left (hb p (U.j p) hj (U.theta C p) (ξ, w, z) hx) 1)
      apply (hm.trans_eq (add_comm _ _)).trans
      exact le_mul_of_one_le_left (by
        have hq : 0 ≤ LocalFiniteSums.Q p := by
          simp [LocalFiniteSums.Q, SArithmeticData.exteriorNorm, idealNorm]
        exact add_nonneg zero_le_one (mul_nonneg hB.le (Real.rpow_nonneg hq _)))
        (Real.one_le_exp_iff.mpr (hg0 p))
  have hfinite : ∀ s : Finset (LocalFiniteSums.ExteriorPrime A),
      ‖∏ p ∈ s, AllRowEuler.InitialSeparation.localCorrection C U p ξ w z‖ ≤
        (Real.exp (∑' p, g p) * K) * A.exteriorNorm U.ideal ^ ε := by
    intro s
    let t := s.filter (fun p => (U.j p).val ≠ 0)
    let b : Ideal (𝓞 F) → ℝ := fun p => 1 + B * idealNorm p ^ (-(1 / 4000 : ℝ))
    have hb1 : ∀ p, 1 ≤ b p := by
      intro p
      have hp : 0 ≤ idealNorm p := by unfold idealNorm; positivity
      dsimp [b]
      nlinarith [Real.rpow_nonneg hp (-(1 / 4000 : ℝ))]
    have hinj : Function.Injective (fun p : LocalFiniteSums.ExteriorPrime A => p.val.asIdeal) := by
      intro p q hpq
      exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective hpq)
    have ht : t.image (fun p => p.val.asIdeal) ⊆ idealPrimeSupport U.ideal.val := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hj := (Finset.mem_filter.mp hq).2
      simp only [AllRowEuler.InitialSeparation.RawFrequency.j, idealPrimeExponent] at hj
      simpa only [idealPrimeSupport, Multiset.mem_toFinset] using
        Multiset.count_ne_zero.mp hj
    have hbad : (∏ p ∈ s, if (U.j p).val = 0 then 1 else
        1 + B * LocalFiniteSums.Q p ^ (-(1 / 4000 : ℝ))) ≤
        K * A.exteriorNorm U.ideal ^ ε := by
      calc
        _ = ∏ p ∈ t, b p.val.asIdeal := by
          rw [Finset.prod_ite]
          simp [t, b, LocalFiniteSums.Q, LocalFiniteSums.primeIdeal,
            SArithmeticData.exteriorNorm]
        _ = ∏ p ∈ t.image (fun p => p.val.asIdeal), b p :=
          (Finset.prod_image (fun p _ q _ h => hinj h)).symm
        _ ≤ ∏ p ∈ idealPrimeSupport U.ideal.val, b p := by
          apply Finset.prod_le_prod_of_subset_of_one_le₀ ht
          · intro p _; exact zero_le_one.trans (hb1 p)
          · intro p _ _; exact hb1 p
        _ ≤ K * A.exteriorNorm U.ideal ^ ε := hsmall U.ideal
    calc
      _ ≤ ∏ p ∈ s, ‖AllRowEuler.InitialSeparation.localCorrection C U p ξ w z‖ :=
        Finset.norm_prod_le _ _
      _ ≤ ∏ p ∈ s, Real.exp (g p) * (if (U.j p).val = 0 then 1 else
          1 + B * LocalFiniteSums.Q p ^ (-(1 / 4000 : ℝ))) :=
        Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hloc p)
      _ = Real.exp (∑ p ∈ s, g p) * (∏ p ∈ s, if (U.j p).val = 0 then 1 else
          1 + B * LocalFiniteSums.Q p ^ (-(1 / 4000 : ℝ))) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      _ ≤ Real.exp (∑' p, g p) * (K * A.exteriorNorm U.ideal ^ ε) := by
        apply mul_le_mul
        · exact Real.exp_le_exp.mpr (hgs.sum_le_tsum s (fun p _ => hg0 p))
        · exact hbad
        · exact Finset.prod_nonneg (fun p _ => by
            split_ifs
            · norm_num
            · have hq : 0 ≤ LocalFiniteSums.Q p := by
                simp [LocalFiniteSums.Q, SArithmeticData.exteriorNorm, idealNorm]
              positivity)
        · exact (Real.exp_pos _).le
      _ = _ := by ring
  apply le_of_tendsto'
    (AllRowEuler.InitialSeparation.raw_correction_multipliable C U (ξ, w, z) hx).hasProd.norm
  intro s
  simpa only [norm_prod] using hfinite s

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.LeftNumeratorBound

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.LeftNumeratorBound
noncomputable section
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F}

theorem raw_frequency_norm_eq
    (U : AllRowEuler.InitialSeparation.RawFrequency A) :
    (FiniteTransform.exteriorNorm A.R.toSubring U.u : ℝ) =
      A.exteriorNorm U.ideal := by
  change (Nat.card (A.R ⧸ Ideal.span {U.u}) : ℝ) = _
  rw [U.generates.2, A.exteriorResidue_card]
  rfl

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.LeftNumeratorBound

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

variable (R : PrincipalMellin.ActualRecipe S η)
  (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
  (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
  (plus minus : Frequency R → ℂ → ℂ)

theorem actual_left_numerator_bound
    (hC : R.probe.correction = C.correction)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (hplus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (plus u) {s : ℂ | 0 < s.re})
    (hminus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (minus u) {s : ℂ | 0 < s.re})
    (hplusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      plus u s = AllRowEuler.InitialSeparation.plusL R.σ (U u) s)
    (hminusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s) :
    ∃ A_F : ℝ, 0 ≤ A_F ∧
      ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
        ∀ (u : Frequency R) (ξ w z : ℂ), u ≠ principalFrequency R →
          1 ≤ frequencyNorm R u →
          ξ ∈ comparisonClosedStrip (499 / 500) comparisonSigma₁ →
          w.re = 3 / 1000 → z.re = 2 / 5 →
          ‖numerator R C U plus u ξ w z‖ ≤
            B * (frequencyNorm R u) ^ (1 / 2 + δ) *
            (2 + |ξ.im|) ^ A_F * (2 + |w.im|) ^ A_F * (2 + |z.im|) ^ A_F := by
  obtain ⟨A, hA, hplusBound⟩ :=
    LeftNumeratorBound.plus_continuation_uniform_strip_bound
        R U plus hU hplus hplusSeries
  obtain ⟨Bz, hBz, hL⟩ := PrincipalNumerator.rightHalfPlane_bound R 2 (by norm_num)
  refine ⟨A, hA, ?_⟩
  intro δ hδ
  have hhalf : 0 < δ / 2 := by linarith
  obtain ⟨Bp, hBp, hp⟩ := hplusBound (δ / 2) hhalf
  obtain ⟨Bc, hBc, hc⟩ :=
    LeftNumeratorBound.raw_correction_uniform_subpower_bound C (δ / 2) hhalf
  refine ⟨Bz * Bp * Bc, mul_pos (mul_pos hBz hBp) hBc, ?_⟩
  intro u ξ w z hu hq hξ hw hz
  have hqpos : 0 < frequencyNorm R u := lt_of_lt_of_le zero_lt_one hq
  have hnorm : R.A.exteriorNorm (U u).ideal = frequencyNorm R u := by
    rw [← LeftNumeratorBound.raw_frequency_norm_eq (U u), hU u]
    rfl
  have hΩ : (ξ, w, z) ∈ CorrectionFactors.Omega := by
    apply Set.mem_union_left
    change (499 / 500 : ℝ) - 1 / 100000 < ξ.re ∧
      (3 / 1000 : ℝ) - 1 / 100000 < w.re ∧
      (2 / 5 : ℝ) - 1 / 100000 < z.re
    have hξlo : (499 / 500 : ℝ) ≤ ξ.re := hξ.1
    constructor
    · linarith
    constructor <;> linarith
  have hLz : ‖R.L (6 * z)‖ ≤ Bz := by
    apply hL
    norm_num [Complex.mul_re, hz]
  have hpw := hp u w hu hq (by linarith) (by linarith)
  have hcorr := hc (U u) ξ w z hΩ
  rw [hnorm] at hcorr
  have hx : 1 ≤ (2 + |ξ.im|) ^ A :=
    Real.one_le_rpow (by linarith [abs_nonneg ξ.im]) hA
  have hzh : 1 ≤ (2 + |z.im|) ^ A :=
    Real.one_le_rpow (by linarith [abs_nonneg z.im]) hA
  have hprod : ‖numerator R C U plus u ξ w z‖ ≤
      (Bz * Bp * Bc) * (frequencyNorm R u) ^ (1 / 2 + δ) *
        (2 + |w.im|) ^ A := by
    calc
      _ = ‖R.L (6 * z)‖ * ‖plus u w‖ *
          ‖AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z‖ := by
        simp only [numerator, norm_mul]
      _ ≤ Bz * (Bp * (frequencyNorm R u) ^ (1 / 2 + δ / 2) *
          (2 + |w.im|) ^ A) * (Bc * (frequencyNorm R u) ^ (δ / 2)) := by
        gcongr
      _ = (Bz * Bp * Bc) * (frequencyNorm R u) ^ (1 / 2 + δ) *
          (2 + |w.im|) ^ A := by
        have he : (1 / 2 + δ / 2) + δ / 2 = (1 / 2 + δ : ℝ) := by ring
        have hpow : (frequencyNorm R u) ^ (1 / 2 + δ) =
            (frequencyNorm R u) ^ (1 / 2 + δ / 2) *
              (frequencyNorm R u) ^ (δ / 2) := by
          calc
            _ = (frequencyNorm R u) ^ ((1 / 2 + δ / 2) + δ / 2) := by rw [he]
            _ = _ := Real.rpow_add hqpos _ _
        rw [hpow]
        ring
  calc
    _ ≤ (Bz * Bp * Bc) * (frequencyNorm R u) ^ (1 / 2 + δ) *
        (2 + |w.im|) ^ A := hprod
    _ ≤ ((Bz * Bp * Bc) * (frequencyNorm R u) ^ (1 / 2 + δ) *
        (2 + |w.im|) ^ A) * ((2 + |ξ.im|) ^ A * (2 + |z.im|) ^ A) := by
      apply le_mul_of_one_le_right (by positivity)
      exact one_le_mul_of_one_le_of_one_le hx hzh
    _ = _ := by ring

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.RightCorridorAndCorrectionBounds
section








section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

theorem raw_minus_reciprocal_bound
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (a : ℝ) (ha : 1 < a) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (U : AllRowEuler.InitialSeparation.RawFrequency A) (ξ : ℂ), a ≤ ξ.re →
        ‖(AllRowEuler.InitialSeparation.minusL σ η U ξ)⁻¹‖ ≤ B := by
  refine ⟨Real.exp ((3 / 2 : ℝ) * ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-a)),
    Real.exp_pos _, ?_⟩
  intro U ξ hξ
  have hξ1 : 1 < ξ.re := ha.trans_le hξ
  have hc := AllRowEuler.InitialSeparation.raw_minus_isCoefficient (A := A) (σ := σ) (η := η) U
  have hexp := HeckeLogProof.exp_eulerLog (cS := A.cS)
    (AllRowEuler.InitialSeparation.minusExteriorCoefficient σ η U) hc ξ hξ1
  rw [AllRowEuler.InitialSeparation.minusL, InitialSeparatedEuler.dirichletSeries, ← hexp,
    norm_inv, Complex.norm_exp, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr
    (((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans
      (HeckeLogProof.eulerLog_norm_le _ hc a ha ξ hξ))

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound
noncomputable section
open scoped Classical
open scoped NumberField
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem rawRow_majorant_summable (M : ℝ) :
    Summable (fun p : ExteriorPrime A =>
      M * (Q p) ^ (-(1 + 1 / 4000 : ℝ))) := by
  let i : ExteriorPrime A → {p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // p ∉ A.Sf} :=
    fun p => ⟨p.val, by
      intro hp
      have he := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hp
      simp only [sup_idem] at he
      exact p.val.isPrime.ne_top he⟩
  have hi : Function.Injective i := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun r : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // p ∉ A.Sf} => r.val) h
  have hs := (summable_exterior_prime_norm_rpow F A.Sf (1 + 1 / 4000) (by norm_num)).comp_injective hi
  simpa [Function.comp_def, i, Q, SArithmeticData.exteriorNorm, idealNorm, primeIdeal]
    using hs.mul_left M

theorem raw_correction_subpower_bound
    (C : A.GeneralArithmeticContext σ η hS) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (U : AllRowEuler.InitialSeparation.RawFrequency A)
        (x : CorrectionFactors.Coordinates), x ∈ CorrectionFactors.Omega →
        ‖AllRowEuler.InitialSeparation.correctionProduct C U x.1 x.2.1 x.2.2‖ ≤
          B * (A.exteriorNorm U.ideal) ^ ε := by
  classical
  open LocalFiniteSums in
  obtain ⟨M, hM, hg⟩ := CorrectionFactors.good_correction_uniform_bound
  obtain ⟨B, hB, hb⟩ := CorrectionFactors.bad_factor_uniform_estimate C
  obtain ⟨K, hK, hsmall⟩ := fixed_small_prime_subpower F A.cS B (1 / 4000) ε
    hB.le (by norm_num) hε
  let g : ExteriorPrime A → ℝ := fun p => M * Q p ^ (-(1 + 1 / 4000 : ℝ))
  have hg0 : ∀ p, 0 ≤ g p := by
    intro p
    exact mul_nonneg hM.le (Real.rpow_nonneg (by
      simp [Q, SArithmeticData.exteriorNorm, idealNorm]) _)
  have hgs : Summable g := rawRow_majorant_summable (A := A) M
  refine ⟨Real.exp (∑' p, g p) * K, mul_pos (Real.exp_pos _) hK, ?_⟩
  intro U x hx
  have hloc : ∀ p : ExteriorPrime A,
      ‖AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2‖ ≤
        Real.exp (g p) * (if (U.j p).val = 0 then 1 else
          1 + B * Q p ^ (-(1 / 4000 : ℝ))) := by
    intro p
    have hn (a : ℂ) : ‖a‖ ≤ ‖a - 1‖ + 1 := by
      simpa [norm_sub_rev, add_comm] using norm_le_insert 1 a
    by_cases hj : (U.j p).val = 0
    · have hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) := by
        have hs := U.unitPart_spec C p
        have he : U.u = U.unitPart C p := by simpa [hj] using hs.1
        rw [he]
        exact hs.2
      simp only [AllRowEuler.InitialSeparation.localCorrection, hj, if_true, mul_one]
      exact (hn _).trans ((add_le_add_left
        (hg F A σ η hS C p U.u hu x hx) 1).trans (by
          simpa [g, add_comm] using Real.add_one_le_exp (g p)))
    · simp only [AllRowEuler.InitialSeparation.localCorrection, hj, if_false]
      have hm := (hn _).trans (add_le_add_left (hb p (U.j p) hj (U.theta C p) x hx) 1)
      apply (hm.trans_eq (add_comm _ _)).trans
      exact le_mul_of_one_le_left (by
        have hq : 0 ≤ Q p := by
          simp [Q, SArithmeticData.exteriorNorm, idealNorm]
        exact add_nonneg zero_le_one (mul_nonneg hB.le (Real.rpow_nonneg hq _)))
        (Real.one_le_exp_iff.mpr (hg0 p))
  have hfinite : ∀ s : Finset (ExteriorPrime A),
      ‖∏ p ∈ s, AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2‖ ≤
        (Real.exp (∑' p, g p) * K) * A.exteriorNorm U.ideal ^ ε := by
    intro s
    let t := s.filter (fun p => (U.j p).val ≠ 0)
    let b : Ideal (𝓞 F) → ℝ := fun p => 1 + B * idealNorm p ^ (-(1 / 4000 : ℝ))
    have hb1 : ∀ p, 1 ≤ b p := by
      intro p
      have hp : 0 ≤ idealNorm p := by unfold idealNorm; positivity
      dsimp [b]
      nlinarith [Real.rpow_nonneg hp (-(1 / 4000 : ℝ))]
    have hinj : Function.Injective (fun p : ExteriorPrime A => p.val.asIdeal) := by
      intro p q hpq
      exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective hpq)
    have ht : t.image (fun p => p.val.asIdeal) ⊆ idealPrimeSupport U.ideal.val := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hj := (Finset.mem_filter.mp hq).2
      simp only [AllRowEuler.InitialSeparation.RawFrequency.j, idealPrimeExponent] at hj
      simpa only [idealPrimeSupport, Multiset.mem_toFinset] using
        Multiset.count_ne_zero.mp hj
    have hbad : (∏ p ∈ s, if (U.j p).val = 0 then 1 else
        1 + B * Q p ^ (-(1 / 4000 : ℝ))) ≤
        K * A.exteriorNorm U.ideal ^ ε := by
      calc
        _ = ∏ p ∈ t, b p.val.asIdeal := by
          rw [Finset.prod_ite]
          simp [t, b, Q, primeIdeal, SArithmeticData.exteriorNorm]
        _ = ∏ p ∈ t.image (fun p => p.val.asIdeal), b p :=
          (Finset.prod_image (fun p _ q _ h => hinj h)).symm
        _ ≤ ∏ p ∈ idealPrimeSupport U.ideal.val, b p := by
          apply Finset.prod_le_prod_of_subset_of_one_le₀ ht
          · intro p _; exact zero_le_one.trans (hb1 p)
          · intro p _ _; exact hb1 p
        _ ≤ K * A.exteriorNorm U.ideal ^ ε := hsmall U.ideal
    calc
      _ ≤ ∏ p ∈ s, ‖AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2‖ :=
        Finset.norm_prod_le _ _
      _ ≤ ∏ p ∈ s, Real.exp (g p) * (if (U.j p).val = 0 then 1 else
          1 + B * Q p ^ (-(1 / 4000 : ℝ))) :=
        Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hloc p)
      _ = Real.exp (∑ p ∈ s, g p) * (∏ p ∈ s, if (U.j p).val = 0 then 1 else
          1 + B * Q p ^ (-(1 / 4000 : ℝ))) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      _ ≤ Real.exp (∑' p, g p) * (K * A.exteriorNorm U.ideal ^ ε) := by
        apply mul_le_mul
        · exact Real.exp_le_exp.mpr (hgs.sum_le_tsum s (fun p _ => hg0 p))
        · exact hbad
        · exact Finset.prod_nonneg (fun p _ => by
            split_ifs
            · norm_num
            · have hq : 0 ≤ Q p := by
                simp [Q, SArithmeticData.exteriorNorm, idealNorm]
              positivity)
        · exact (Real.exp_pos _).le
      _ = _ := by ring
  unfold AllRowEuler.InitialSeparation.correctionProduct
  apply le_of_tendsto'
    ((AllRowEuler.InitialSeparation.raw_correction_multipliable C U x hx).hasProd.norm)
  intro s
  simpa only [norm_prod] using hfinite s

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RightBound

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

variable (R : PrincipalMellin.ActualRecipe S η)
  (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
  (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
  (plus minus : Frequency R → ℂ → ℂ)

theorem actual_right_corridor_bound
    (hC : R.probe.correction = C.correction)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (hplus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (plus u) {s : ℂ | 0 < s.re})
    (hminus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (minus u) {s : ℂ | 0 < s.re})
    (hplusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      plus u s = AllRowEuler.InitialSeparation.plusL R.σ (U u) s)
    (hminusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ δ : ℝ, 0 < δ →
      ∃ B : ℝ, 0 < B ∧ ∀ u : Frequency R, u ≠ principalFrequency R →
        1 ≤ frequencyNorm R u → ∀ ξ w z : ℂ,
        ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
        w ∈ comparisonClosedStrip (3 / 1000) 4 →
        z ∈ comparisonClosedStrip (2 / 5) 2 →
        ‖euler R C U plus minus u ξ w z‖ ≤
          B * (frequencyNorm R u) ^ (1 / 2 + δ) * (2 + |w.im|) ^ d := by
  obtain ⟨d, hd, hP⟩ := RightBound.continued_plus_strip_bound
    R U plus hU hplus hplusSeries (3 / 1000) 4 (by norm_num) (by norm_num)
  obtain ⟨L, hL, hLB⟩ := PrincipalNumerator.rightHalfPlane_bound R (12 / 5) (by norm_num)
  have hσ : 1 < comparisonSigma₁ := by
    norm_num [comparisonSigma₁, comparisonDelta]
  obtain ⟨M, hM, hMB⟩ := RightBound.raw_minus_reciprocal_bound
    R.A R.σ R.target comparisonSigma₁ hσ
  refine ⟨d, hd, ?_⟩
  intro δ hδ
  obtain ⟨P, hPpos, hPB⟩ := hP (δ / 2) (by linarith)
  obtain ⟨H, hH, hHB⟩ := RightBound.raw_correction_subpower_bound C
    (δ / 2) (by linarith)
  refine ⟨L * P * H * M, by positivity, ?_⟩
  intro u hu hq ξ w z hξ hw hz
  have hξlo : comparisonSigma₁ ≤ ξ.re := hξ.1
  have hwlo : (3 / 1000 : ℝ) ≤ w.re := hw.1
  have hzlo : (2 / 5 : ℝ) ≤ z.re := hz.1
  have hΩ : (ξ, w, z) ∈ CorrectionFactors.Omega := by
    apply Or.inl
    change (499 / 500 : ℝ) - 1 / 100000 < ξ.re ∧
      (3 / 1000 : ℝ) - 1 / 100000 < w.re ∧
      (2 / 5 : ℝ) - 1 / 100000 < z.re
    have : (499 / 500 : ℝ) - 1 / 100000 < comparisonSigma₁ := by
      norm_num [comparisonSigma₁, comparisonDelta]
    exact ⟨this.trans_le hξlo, by linarith, by linarith⟩
  have hn : R.A.exteriorNorm (U u).ideal = frequencyNorm R u := by
    unfold frequencyNorm FiniteTransform.exteriorNorm
    rw [← hU u]
    change R.A.exteriorNorm (U u).ideal =
      (Nat.card (R.A.R ⧸ Ideal.span {(U u).u}) : ℝ)
    rw [(U u).generates.2, R.A.exteriorResidue_card]
    rfl
  have hLb : ‖R.L (6 * z)‖ ≤ L := hLB _ (by
    norm_num [Complex.mul_re]
    linarith)
  have hPb := hPB u hu hq w hw
  have hHb := hHB (U u) (ξ, w, z) hΩ
  simp only at hHb
  rw [hn] at hHb
  have hMb : ‖(minus u ξ)⁻¹‖ ≤ M := by
    rw [hminusSeries u ξ (hσ.trans_le hξlo)]
    exact hMB (U u) ξ hξlo
  have hqpos : 0 < frequencyNorm R u := lt_of_lt_of_le zero_lt_one hq
  have hpower : (frequencyNorm R u) ^ (1 / 2 + δ / 2) *
      (frequencyNorm R u) ^ (δ / 2) = (frequencyNorm R u) ^ (1 / 2 + δ) := by
    rw [← Real.rpow_add hqpos]
    congr 1
    ring
  calc
    ‖euler R C U plus minus u ξ w z‖ =
        ‖R.L (6 * z)‖ * ‖plus u w‖ *
          ‖AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z‖ *
          ‖(minus u ξ)⁻¹‖ := by
      simp only [euler, numerator, div_eq_mul_inv, norm_mul]
    _ ≤ L * (P * (frequencyNorm R u) ^ (1 / 2 + δ / 2) * (2 + |w.im|) ^ d) *
        (H * (frequencyNorm R u) ^ (δ / 2)) * M := by
      apply mul_le_mul _ hMb (norm_nonneg _) (by positivity)
      apply mul_le_mul _ hHb (norm_nonneg _) (by positivity)
      exact mul_le_mul hLb hPb (norm_nonneg _) hL.le
    _ = (L * P * H * M) * (frequencyNorm R u) ^ (1 / 2 + δ) *
        (2 + |w.im|) ^ d := by
      rw [← hpower]
      ring

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.GaloisCharacterFactorization
section









namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField BigOperators
open IsDedekindDomain

 instance allCharacterFactorizationCommGroup (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] : CommGroup (L ≃ₐ[K] L) :=
  { (inferInstance : Group (L ≃ₐ[K] L)) with
    mul_comm := fun σ τ => mul_comm' σ τ }

theorem allCharacterFactorization
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (m : ComplexDual (L ≃ₐ[K] L) → Ideal (𝓞 K))
    (χ : (ρ : ComplexDual (L ≃ₐ[K] L)) → DedekindZetaZeroFree.RayClassCharacter K (m ρ))
    (hm : ∀ ρ, m ρ ≠ ⊥)
    (hprime : ∀ (ρ : ComplexDual (L ≃ₐ[K] L))
      (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)),
      W.asIdeal.LiesOver p.asIdeal → χ ρ p.asIdeal = primeArtinValue ρ W)
    (s : ℂ) (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∏ ρ : ComplexDual (L ≃ₐ[K] L), ∑' I : Ideal (𝓞 K),
        χ ρ I * (Ideal.absNorm I : ℂ) ^ (-s) := by
  classical

  have hρ : ∀ ρ : ComplexDual (L ≃ₐ[K] L),
      HasProd
        (fun P : HeightOneSpectrum (𝓞 K) =>
          (1 - χ ρ P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
        (∑' I : Ideal (𝓞 K), χ ρ I * (Ideal.absNorm I : ℂ) ^ (-s)) := by
    intro ρ
    refine weightedIdealEulerProduct_hasProd K (fun I => χ ρ I) ?_ ?_ ?_ ?_ s hs
    · exact fun I J => (χ ρ).map_mul' I J
    · exact (χ ρ).map_top'
    · exact ((χ ρ).eq_zero_iff' ⊥).2 (Or.inl rfl)
    · intro I
      obtain ⟨ψ, hψ, -⟩ := rayCharacterDescent K (m ρ) (hm ρ) (χ ρ)
      rw [hψ I]
      cases h : rayIdealClass K (m ρ) (hm ρ) I with
      | none => simp
      | some c =>
        exact le_of_eq <|
          IsOfFinOrder.norm_eq_one (ψ.isOfFinOrder (isOfFinOrder_of_finite c))

  have hA := hasProd_prod
    (f := fun (ρ : ComplexDual (L ≃ₐ[K] L)) (P : HeightOneSpectrum (𝓞 K)) =>
      (1 - χ ρ P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
    (a := fun ρ : ComplexDual (L ≃ₐ[K] L) =>
      ∑' I : Ideal (𝓞 K), χ ρ I * (Ideal.absNorm I : ℂ) ^ (-s))
    (s := Finset.univ) (fun ρ _ => hρ ρ)

  have hpoint : ∀ p : HeightOneSpectrum (𝓞 K),
      (∏ ρ : ComplexDual (L ≃ₐ[K] L),
        (1 - χ ρ p.asIdeal * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) =
      ∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
        (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹ := by
    intro p
    obtain ⟨Q₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 K) (S := 𝓞 L) p.asIdeal
    have hne : Q₀.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver p.ne_bot Q₀.2
    let W : HeightOneSpectrum (𝓞 L) := ⟨Q₀.1, Q₀.2.1, hne⟩
    have hW : W.asIdeal.LiesOver p.asIdeal := Q₀.2.2
    set x : ℂ := (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) with hx

    have hinv : (∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
          (1 - x ^ Q.inertiaDeg (𝓞 K))⁻¹) =
        ∏ ρ : ComplexDual (L ≃ₐ[K] L), (1 - primeArtinValue ρ W * x)⁻¹ := by
      rw [Finset.prod_inv_distrib, localEulerPolynomial K L p W hW x,
        ← Finset.prod_inv_distrib]

    have hfac : ∀ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
        x ^ Q.inertiaDeg (𝓞 K) = (Ideal.absNorm Q : ℂ) ^ (-s) := by
      intro Q hQ
      obtain ⟨hQp, hQL⟩ :=
        (IsDedekindDomain.mem_primesOverFinset_iff (B := 𝓞 L) p.ne_bot).mp hQ
      have hN : ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (Q.inertiaDeg (𝓞 K)) =
          (Ideal.absNorm Q : ℂ) := by
        rw [← Nat.cast_pow, Ideal.absNorm_pow_inertiaDeg (p := p.asIdeal) (q := Q)
          (R := 𝓞 K) (S := 𝓞 L)]
      rw [hx]
      calc ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ Q.inertiaDeg (𝓞 K)
          = (Ideal.absNorm p.asIdeal : ℂ) ^ ((Q.inertiaDeg (𝓞 K)) * (-s)) := by
            rw [Complex.cpow_nat_mul]
        _ = (((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (Q.inertiaDeg (𝓞 K))) ^ (-s) := by
            rw [Complex.natCast_cpow_natCast_mul]
        _ = (Ideal.absNorm Q : ℂ) ^ (-s) := by rw [hN]
    have hprod_fac : (∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
          (1 - x ^ Q.inertiaDeg (𝓞 K))⁻¹) =
        ∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
          (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹ :=
      Finset.prod_congr rfl fun Q hQ => by rw [hfac Q hQ]
    have hpav : (∏ ρ : ComplexDual (L ≃ₐ[K] L), (1 - primeArtinValue ρ W * x)⁻¹) =
        ∏ ρ : ComplexDual (L ≃ₐ[K] L), (1 - χ ρ p.asIdeal * x)⁻¹ :=
      Finset.prod_congr rfl fun ρ _ => by rw [← hprime ρ p W hW]
    rw [hx] at hpav
    calc (∏ ρ : ComplexDual (L ≃ₐ[K] L),
          (1 - χ ρ p.asIdeal * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹)
        = ∏ ρ : ComplexDual (L ≃ₐ[K] L),
            (1 - primeArtinValue ρ W * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ := by
          rw [hpav]
      _ = ∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
            (1 - x ^ Q.inertiaDeg (𝓞 K))⁻¹ := by rw [hx]; exact hinv.symm
      _ = ∏ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L),
            (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹ := hprod_fac

  have hA' : HasProd
      (fun P : HeightOneSpectrum (𝓞 K) =>
        ∏ Q ∈ IsDedekindDomain.primesOverFinset P.asIdeal (𝓞 L),
          (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹)
      (∏ ρ : ComplexDual (L ≃ₐ[K] L),
        ∑' I : Ideal (𝓞 K), χ ρ I * (Ideal.absNorm I : ℂ) ^ (-s)) :=
    hA.congr_fun fun P => (hpoint P).symm
  exact (hA'.unique (primeEulerRegroup K L s hs)).symm

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.AbelianRayCharacterFactorization
section







namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField
open IsDedekindDomain

theorem nontrivialCharacterFactorization
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (m : ComplexDual (L ≃ₐ[K] L) → Ideal (𝓞 K))
    (χ : (ρ : ComplexDual (L ≃ₐ[K] L)) → DedekindZetaZeroFree.RayClassCharacter K (m ρ))
    (hm : ∀ ρ, m ρ ≠ ⊥)
    (hprime : ∀ (ρ : ComplexDual (L ≃ₐ[K] L))
      (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)),
      W.asIdeal.LiesOver p.asIdeal → χ ρ p.asIdeal = primeArtinValue ρ W)
    (hχ1 : ∀ I : Ideal (𝓞 K), χ 1 I = if I = ⊥ then 0 else 1)
    (s : ℂ) (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      (∏ ρ : {ρ : ComplexDual (L ≃ₐ[K] L) // ρ ≠ 1},
        ∑' I : Ideal (𝓞 K), χ ρ.1 I * (Ideal.absNorm I : ℂ) ^ (-s)) *
          NumberField.dedekindZeta K s := by
  classical
  let D := ComplexDual (L ≃ₐ[K] L)
  let E := {ρ : D // ρ ≠ 1}
  let F : D → ℂ := fun ρ =>
    ∑' I : Ideal (𝓞 K), χ ρ I * (Ideal.absNorm I : ℂ) ^ (-s)
  have htrivial : F 1 = NumberField.dedekindZeta K s := by
    have hsub : (∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥},
        χ 1 I.1 * (Ideal.absNorm I.1 : ℂ) ^ (-s)) = F 1 := by
      apply tsum_subtype_eq_of_support_subset
        (f := fun I : Ideal (𝓞 K) => χ 1 I * (Ideal.absNorm I : ℂ) ^ (-s))
        (s := {I : Ideal (𝓞 K) | I ≠ ⊥})
      intro I hI
      change I ≠ ⊥
      intro h
      subst I
      simpa [hχ1] using hI
    rw [← hsub]
    have hterms : (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
        χ 1 I.1 * (Ideal.absNorm I.1 : ℂ) ^ (-s)) =
        (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
          (Ideal.absNorm I.1 : ℂ) ^ (-s)) := by
      funext I
      simp [hχ1, I.2]
    rw [hterms]
    exact (dedekindZeta_hasSum_nonzeroIdeals K s hs).tsum_eq
  have hsplit : (∏ ρ : D, F ρ) = (∏ ρ : E, F ρ.1) * F 1 := by
    rw [← Finset.prod_erase_mul _ F (Finset.mem_univ (1 : D))]
    rw [Finset.prod_subtype (p := fun ρ : D => ρ ≠ 1)
      (Finset.univ.erase 1) (by simp)]
  calc NumberField.dedekindZeta L s
      = ∏ ρ : D, F ρ := allCharacterFactorization K L m χ hm hprime s hs
    _ = (∏ ρ : E, F ρ.1) * NumberField.dedekindZeta K s := by
      rw [hsplit, htrivial]

theorem abelianFactorization
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (hcomm : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) :
    ∃ (n : ℕ) (m : Fin n → Ideal (𝓞 K))
      (χ : (i : Fin n) → DedekindZetaZeroFree.RayClassCharacter K (m i)),
      (∀ i, m i ≠ ⊥ ∧ ¬ (χ i).IsPrincipal) ∧
      ∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta L s =
          (∏ i : Fin n, ∑' I : Ideal (𝓞 K),
            χ i I * (Ideal.absNorm I : ℂ) ^ (-s)) *
              NumberField.dedekindZeta K s := by
  classical
  letI : IsMulCommutative (L ≃ₐ[K] L) := ⟨⟨hcomm⟩⟩
  letI : IsAbelianGalois K L := {}
  letI : CommGroup (L ≃ₐ[K] L) :=
    { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hcomm }
  obtain ⟨m, χ, hm, hm1, hχ1, hnonprincipal, hprime⟩ := conductorRayRealization K L
  let D := ComplexDual (L ≃ₐ[K] L)
  let E := {ρ : D // ρ ≠ 1}
  let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  refine ⟨Fintype.card E, (fun i => m (e i).1), (fun i => χ (e i).1), ?_, ?_⟩
  · intro i
    exact ⟨hm (e i).1, hnonprincipal (e i).1 (e i).2⟩
  · intro s hs
    let F : D → ℂ := fun ρ =>
      ∑' I : Ideal (𝓞 K), χ ρ I * (Ideal.absNorm I : ℂ) ^ (-s)
    have hreindex : (∏ i : Fin (Fintype.card E), F (e i).1) =
        ∏ ρ : E, F ρ.1 := e.prod_comp (fun ρ => F ρ.1)
    calc NumberField.dedekindZeta L s
        = (∏ ρ : E, F ρ.1) * NumberField.dedekindZeta K s :=
          nontrivialCharacterFactorization K L m χ hm hprime hχ1 s hs
      _ = (∏ i : Fin (Fintype.card E), F (e i).1) * NumberField.dedekindZeta K s := by
        rw [hreindex]

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.EntireAbelianQuotient
section








namespace DedekindZetaZeroFree

open scoped NumberField

theorem dedekindAbelianQuotient :
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) →
    ∃ fK fL g : ℂ → ℂ,
      DifferentiableOn ℂ fK ({1}ᶜ : Set ℂ) ∧ DifferentiableOn ℂ fL ({1}ᶜ : Set ℂ) ∧
      Differentiable ℂ g ∧
      (∀ s : ℂ, 1 < s.re → fK s = NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 1 < s.re → fL s = NumberField.dedekindZeta L s) ∧
      ∀ s : ℂ, s ≠ 1 → fL s = g s * fK s := by
  intro K L _ _ _ _ _ _ hcomm
  obtain ⟨fK, hfK, hfKeq⟩ := AbelianQuotient.zetaContinuation K
  obtain ⟨fL, hfL, hfLeq⟩ := AbelianQuotient.zetaContinuation L
  obtain ⟨n, m, χ, hmχ, hfac⟩ := AbelianQuotient.abelianFactorization K L hcomm
  choose F hFdiff hFsum using fun i =>
    AbelianQuotient.rayCharacterEntire K (m i) (hmχ i).1 (χ i) (hmχ i).2
  let g : ℂ → ℂ := fun s => ∏ i, F i s
  have hg : Differentiable ℂ g := by
    simpa only [g] using
      (Differentiable.fun_finsetProd (u := Finset.univ) fun i _ => hFdiff i)
  refine ⟨fK, fL, g, hfK, hfL, hg, hfKeq, hfLeq, ?_⟩
  intro s hs
  have hmain : Set.EqOn fL (fun s => g s * fK s) ({1}ᶜ : Set ℂ) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) ?_ ?_ ?_ (z₀ := 2) ?_ ?_
    · exact hfL.analyticOnNhd isOpen_compl_singleton
    · exact (hg.differentiableOn.mul hfK).analyticOnNhd isOpen_compl_singleton
    · exact (isConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
    · simp
    · refine Filter.eventually_of_mem
        ((Complex.continuous_re.isOpen_preimage (Set.Ioi 1) isOpen_Ioi).mem_nhds
          (by simp : 1 < (2 : ℂ).re)) fun s hs => ?_
      change fL s = g s * fK s
      have hg_eq : g s =
          ∏ i : Fin n, ∑' I : Ideal (𝓞 K), χ i I * (Ideal.absNorm I : ℂ) ^ (-s) := by
        simp only [g]
        exact Finset.prod_congr rfl fun i _ => (hFsum i s hs).tsum_eq.symm
      rw [hfLeq s hs, hfKeq s hs, hfac s hs, hg_eq]
  exact hmain (by simpa using hs)

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.AbelianContinuation
section






namespace DedekindZetaZeroFree

theorem dedekindZeta_continuation
    (K : Type) [Field K] [NumberField K] :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s := by

  obtain ⟨fK, _fL, _g, hfK, _hfL, _hg, hagK, _hagL, _hquot⟩ :=
    DedekindZetaZeroFree.dedekindAbelianQuotient K K (fun σ τ => Subsingleton.elim (σ * τ) (τ * σ))
  exact ⟨fK, hfK, hagK⟩

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Descent.AbelianZeroTransfer
section







namespace DedekindZetaZeroFree

theorem product_nonvanishing_transfer (U V : Set ℂ) (fK fL g fF : ℂ → ℂ)
    (hVU : V ⊆ U) (hident : Set.EqOn fL fF U)
    (hprod : ∀ s ∈ U, fL s = g s * fK s)
    (hnz : ∀ s ∈ V, fF s ≠ 0) : ∀ s ∈ V, fK s ≠ 0 := by
  intro s hs hzero
  have hmem : s ∈ U := hVU hs
  have hfFzero : fF s = 0 := by
    rw [← hident hmem, hprod s hmem, hzero, mul_zero]
  exact hnz s hs hfFzero

theorem dedekindZeta_zeroFree_of_abelian_extension
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (hcomm : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ)
    (α : ℝ) (fF : ℂ → ℂ)
    (hfF : DifferentiableOn ℂ fF ({1}ᶜ : Set ℂ))
    (hagF : ∀ s : ℂ, 1 < s.re → fF s = NumberField.dedekindZeta L s)
    (hnzF : ∀ s : ℂ, α < s.re → s ≠ 1 → fF s ≠ 0) :
    ∃ fK : ℂ → ℂ, DifferentiableOn ℂ fK ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → fK s = NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, α < s.re → s ≠ 1 → fK s ≠ 0 := by
  obtain ⟨fK, fL, g, hfK, hfL, _hg, hagK, hagL, hprod⟩ := DedekindZetaZeroFree.dedekindAbelianQuotient K L hcomm

  have hagree : ∀ s : ℂ, 1 < s.re → fL s = fF s := by
    intro s hs
    rw [hagL s hs, hagF s hs]
  have hident : Set.EqOn fL fF ({1}ᶜ : Set ℂ) :=
    continuation_unique_off_one fL fF hfL hfF hagree
  refine ⟨fK, hfK, hagK, ?_⟩
  intro s hs hsne
  exact product_nonvanishing_transfer ({1}ᶜ : Set ℂ) {s : ℂ | α < s.re ∧ s ≠ 1}
    fK fL g fF (fun t ht => ht.2) hident
    (fun t ht => hprod t ht) (fun t ht => hnzF t ht.1 ht.2) s ⟨hs, hsne⟩

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.UpperVanishingCertificates
section






noncomputable section
namespace DedekindZetaZeroFree.IdeleInsertion
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)

def JointReverseAbsoluteSources.withUpperZero (C : JointReverseAbsoluteSources R N) : JointUpperVanishingSources R N where
  toJointReverseAbsoluteSources := C
  upperZero := bothUpperZero R C.constantTerm C.descent

theorem jointUpperVanishingSources_of_jointReverseAbsoluteSources (prior : Nonempty (JointReverseAbsoluteSources R N)) : Nonempty (JointUpperVanishingSources R N) := by
  rcases prior with ⟨C⟩
  exact ⟨JointReverseAbsoluteSources.withUpperZero R N C⟩
end DedekindZetaZeroFree.IdeleInsertion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.UpperQuotientVanishing
section







namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem both_upper_averages_zero (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (prior : Nonempty (JointReverseAbsoluteSources R N)) : Nonempty (JointUpperVanishingSources R N) := by
  exact IdeleInsertion.jointUpperVanishingSources_of_jointReverseAbsoluteSources R N prior

end DedekindZetaZeroFree.ThetaExpansion

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.DyadicFactorizationAndSignedSeries
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion.SignedExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def signedUnfolding {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N) :
    SignedUnfolding R C.transport C.sources C.realization C.packet := by
  have hx := absolute_extraction R C
  exact DedekindZetaZeroFree.OrbitExpansion.SignedUnfoldingSub7.signedUnfolding_of_analytic_evaluations
    R C hx (forward_orbit_evaluation R C hx)
    (fun m D x => (exterior_digit_coefficient R C m D x).2)
    (fun v m Z hZ => (reverse_orbit_evaluation R C hx v m Z hZ).2)

end DedekindZetaZeroFree.ThetaExpansion.SignedExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.SignedAbsoluteUnfolding
section







namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem signed_unfolding (R : PrincipalMellin.ActualRecipe S η)
    (hR : RootAligned R) (N : TraceHaarTransport R)
    (prior : Nonempty (JointUpperVanishingSources R N)) : Nonempty (JointSignedUnfoldingSources R N) := by
  obtain ⟨C⟩ := prior
  exact ⟨{ toJointUpperVanishingSources := C, unfolding := SignedExpansion.signedUnfolding R C }⟩
end DedekindZetaZeroFree.ThetaExpansion

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.RankOneExpansion
section







namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources

theorem selected_certified_packet_exists
    {F : Type} [Field F] [NumberField F]
    (S : SArithmeticData F) (η : RayClassCharacter F S.modulus)
    (hη : η.IsPrincipal) (P : PrincipalRayHeckeData F S.modulus η) :
    ∃ R : PrincipalMellin.ActualRecipe S η, Nonempty (CertifiedPacket R) := by
  obtain ⟨R, hR⟩ := root_aligned_recipe_exists S η hη P
  obtain ⟨N⟩ := trace_haar_transport_exists R hR
  have p5 := admissible_flat_sources R hR N
  have p6 := common_smooth_laurent_germ_exists R hR N p5
  have p7 := detected_period_factorization R hR N p6
  have p8 := exterior_coefficients R hR N p7
  have p9 := first_root_packet R hR N p8
  have p10 := residual_constant_term R hR N p9
  have p11 := mellin_gaussian R N p10
  have p12 := weighted_digits_descent R hR N p11
  have p13 := same_residue_profiles R N p12
  have p14 := reverse_joint_absolute R N p13
  have p15 := both_upper_averages_zero R N p14
  obtain ⟨C⟩ := signed_unfolding R hR N p15
  exact ⟨R, ⟨C.certified R⟩⟩

theorem selected_rank_one_expansion
    {F : Type} [Field F] [NumberField F]
    (S : SArithmeticData F) (η : RayClassCharacter F S.modulus)
    (hη : η.IsPrincipal) (P : PrincipalRayHeckeData F S.modulus η) :
    ∃ R : PrincipalMellin.ActualRecipe S η,
      RootAligned R ∧ Nonempty (SelectedMomentSource R) := by
  obtain ⟨R, ⟨C⟩⟩ := selected_certified_packet_exists S η hη P
  exact ⟨R, selected_moment_source_of_certified_packet R C⟩
end DedekindZetaZeroFree.ThetaExpansion

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.AbsolutelyConvergentExpansion
section






namespace DedekindZetaZeroFree.MomentSources
noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem source_exists
    (S : SArithmeticData F) (η : RayClassCharacter F S.modulus)
    (hη : η.IsPrincipal) (P : PrincipalRayHeckeData F S.modulus η) :
    ∃ R : PrincipalMellin.ActualRecipe S η,
      RootAligned R ∧ Nonempty (SelectedMomentSource R) :=
  ThetaExpansion.selected_rank_one_expansion S η hη P

end
end DedekindZetaZeroFree.MomentSources

end
