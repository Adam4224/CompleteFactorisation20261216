-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0519
public import DZ436.P0454
public import DZ436.P0434
public import DZ436.P0503
public import DZ436.P0442
public import DZ436.P0327
public import DZ436.P0523
public import DZ436.P0244
public import DZ436.P0460
public import DZ436.P0484
public import DZ436.P0394
public import DZ436.P0354

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Probes.SignedUnfoldingAndAngularCancellation
section






noncomputable section
namespace DedekindZetaZeroFree.MomentSources
open scoped NumberField Classical
open NumberField MeasureTheory
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem finite_profiles_of_same_residue {Q : AdmissibleFlatSources R}
    {T : Realization R Q} {P : Packet R Q} (H : SameResidueProfiles R Q T P) :
    RMSeparatedExpansion.FiniteProfileFamily R.A (T.H P) := by
  letI := Q.finite_companions
  letI := H.finite_classes
  exact PrincipalMellinSource.finiteProfileFamily_of_uniform_log_bounds
    R.A (T.H P) H.smooth H.bounds

theorem mainTerm_eq_zero {N : TraceHaarTransport R} {Q : AdmissibleFlatSources R}
    {T : Realization R Q} {P : Packet R Q} (h : BothUpperZero R N Q T P)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ) :
    mainTerm R N Q T P v m b Z = 0 := by
  unfold mainTerm
  split_ifs with hZ
  · have he : (fun t : ThetaProfileHaarSheets.PositiveAxis => P.kernel t.val *
        upperAverage R N Q T P v m b ⟨t.val / Z, div_pos t.property hZ⟩) = fun _ => (0 : ℂ) := by
      funext t
      rw [h v m b _]
      exact mul_zero _
    rw [he]
    exact integral_zero _ _
  · rfl

theorem smoothedTheta_sign_eq {N : TraceHaarTransport R} {Q : AdmissibleFlatSources R}
    {T : Realization R Q} {P : Packet R Q} (A : DigitsDescent R N Q T P)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (Z : ℝ) :
    smoothedTheta R N Q T P v m true Z = smoothedTheta R N Q T P v m false Z := by
  have he : ∀ y, weightedDigits R Q T P v m true y = weightedDigits R Q T P v m false y := by
    intro y
    unfold weightedDigits
    rw [A.weyl]
  have hq : ∀ l, thetaAverage R N Q T P v m true l = thetaAverage R N Q T P v m false l := by
    intro l
    unfold thetaAverage
    apply integral_congr_ae
    filter_upwards [] with z
    exact he (Quotient.out z).val
  unfold smoothedTheta
  split_ifs
  · apply integral_congr_ae
    filter_upwards [] with t
    rw [hq]
  · rfl

theorem SignedUnfolding.identity {N : TraceHaarTransport R} {Q : AdmissibleFlatSources R}
    {T : Realization R Q} {P : Packet R Q} (U : SignedUnfolding R N Q T P)
    (A : DigitsDescent R N Q T P) (u : R.A.Rˣ) (hu : u ∈ U.Ur)
    (h d : R.A.Exterior) (hh : Powerful h.val) (hd : Squarefree d.val)
    (hc : h.val ⊔ d.val = ⊤) (Z : ℝ) (hZ : 0 < Z) :
    ThetaReflectionData.forwardB R.A R.probe.coefficients
      (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) Z =
    RMSeparatedExpansion.expansion R.A R.probe.allowed R.probe.unitReps R.σ
      (Characters.psi R) (Characters.L R (U.row_class u)) (T.H P (U.row_class u)) h d Z +
      mainTerm R N Q T P (U.row_class u) (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) false Z -
      mainTerm R N Q T P (U.row_class u) (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) true Z := by
  rw [U.forward_unfolding u hu h d hh hd hc Z hZ,
    U.reverse_unfolding u hu h d hh hd hc Z hZ,
    smoothedTheta_sign_eq R A]
  ring

def CertifiedPacket.toMomentSource (C : CertifiedPacket R) : SelectedMomentSource R where
  Ur := C.unfolding.Ur
  units := C.unfolding.units
  psi := Characters.psi R
  primitive := Characters.primitive R
  L := Characters.L R
  norm_one := Characters.norm_one R
  characters_compatible := Characters.compatible R
  H := C.realization.H C.packet
  profiles := finite_profiles_of_same_residue R C.profiles
  reflected_domination := by
    intro u hu h d hh hd hc Z hZ
    refine ⟨C.unfolding.row_class u, ?_⟩
    have he := C.unfolding.identity R C.descent u hu h d hh hd hc Z hZ
    rw [mainTerm_eq_zero R C.upperZero, mainTerm_eq_zero R C.upperZero, add_zero, sub_zero] at he
    rw [he]

theorem momentSource_of_certified_packet (C : CertifiedPacket R) :
    RootAligned R ∧ Nonempty (SelectedMomentSource R) :=
  ⟨C.aligned, ⟨C.toMomentSource R⟩⟩

end DedekindZetaZeroFree.MomentSources

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Comparison.CompatibleThetaMomentData
section






namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources

theorem selected_moment_source_of_certified_packet {F : Type} [Field F] [NumberField F]
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) (C : CertifiedPacket R) :
    RootAligned R ∧ Nonempty (SelectedMomentSource R) :=
  momentSource_of_certified_packet R C
end DedekindZetaZeroFree.ThetaExpansion

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.TraceNormalizedSourceData
section






noncomputable section
namespace DedekindZetaZeroFree.MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
structure JointRootAlignedSources where
  aligned : RootAligned R
  transport : TraceHaarTransport R
  transport_exact : transport = N
  sources : AdmissibleFlatSources R
structure JointRealizedFlatSources extends JointRootAlignedSources R N where
  realization : Realization R sources
structure JointHaarFactorizedSources extends JointRealizedFlatSources R N where
  factorization : SourceFactorization R sources realization

  localHaarTransport : ∀ q, transport.finiteHaar q =
    ENNReal.ofReal (PoissonS.integerVolume F q) • (factorization.finiteData q).haar
structure JointExteriorCoefficientSources extends JointHaarFactorizedSources R N where
  exterior : ExteriorCoefficients R sources realization factorization
structure JointForwardIdentitySources extends JointExteriorCoefficientSources R N where
  packet : Packet R sources
  forward : ForwardIdentity R sources realization packet
structure JointResidualConstantTermSources extends JointForwardIdentitySources R N where
  constantTerm : ResidualConstantTerm R sources realization
structure JointMellinGaussianSources extends JointResidualConstantTermSources R N where
  mellin : MellinGaussian R transport sources packet
structure JointDigitDescentSources extends JointMellinGaussianSources R N where
  descent : DigitsDescent R transport sources realization packet
structure JointSameResidueProfileSources extends JointDigitDescentSources R N where
  profiles : SameResidueProfiles R sources realization packet
structure JointReverseAbsoluteSources extends JointSameResidueProfileSources R N where
  absolute : ReverseAbsolute R transport sources realization packet
structure JointUpperVanishingSources extends JointReverseAbsoluteSources R N where
  upperZero : BothUpperZero R transport sources realization packet
structure JointSignedUnfoldingSources extends JointUpperVanishingSources R N where
  unfolding : SignedUnfolding R transport sources realization packet

def JointSignedUnfoldingSources.certified (C : JointSignedUnfoldingSources R N) : CertifiedPacket R where
  aligned := C.aligned
  transport := C.transport
  sources := C.sources
  realization := C.realization
  factorization := C.factorization
  localHaarTransport := C.localHaarTransport
  exterior := C.exterior
  packet := C.packet
  forward := C.forward
  constantTerm := C.constantTerm
  mellin := C.mellin
  descent := C.descent
  profiles := C.profiles
  absolute := C.absolute
  upperZero := C.upperZero
  unfolding := C.unfolding
end DedekindZetaZeroFree.MomentSources

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.FiniteHaarTransport
section






noncomputable section
open scoped NumberField Classical ENNReal
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}

theorem integer_eq_normBall (q : KPFinitePlace F) :
    ((valuation (q.adicCompletion F)).integer : Set (q.adicCompletion F)) =
      {x | ‖x‖ ≤ 1} := by
  ext x
  change valuation (q.adicCompletion F) x ≤ 1 ↔ ‖x‖ ≤ 1
  rw [← map_one (valuation (q.adicCompletion F)), ← Valuation.Compatible.vle_iff_le]
  change Valued.v x ≤ Valued.v 1 ↔ ‖x‖ ≤ 1
  simpa only [norm_one] using (Valued.toNormedField.norm_le_iff (x := x) (x' := 1)).symm

theorem finiteHaar_transport (N : MomentSources.TraceHaarTransport R)
    (q : KPFinitePlace F) (M : MomentSources.LocalImageData R q) :
    N.finiteHaar q = ENNReal.ofReal (PoissonS.integerVolume F q) • M.haar := by
  letI := N.finiteHaar_add q
  have h := Measure.measure_isAddHaarMeasure_eq_smul_of_isOpen (N.finiteHaar q) M.haar
    (valuation (q.adicCompletion F)).isOpen_integer
  rw [M.haar_integer, integer_eq_normBall q, N.finite_mass q] at h
  have hc : (N.finiteHaar q).addHaarScalarFactor M.haar =
      ENNReal.ofReal (PoissonS.integerVolume F q) := by
    simpa only [ENNReal.smul_def, smul_eq_mul, mul_one] using h.symm
  rw [Measure.isAddLeftInvariant_eq_smul (N.finiteHaar q) M.haar,
    ← Measure.coe_nnreal_smul, hc]

def jointHaarFactorizedSources_of_factorization {N : MomentSources.TraceHaarTransport R} (C : MomentSources.JointRealizedFlatSources R N)
    (D : MomentSources.SourceFactorization R C.sources C.realization) : MomentSources.JointHaarFactorizedSources R N where
  toJointRealizedFlatSources := C
  factorization := D
  localHaarTransport := fun q => finiteHaar_transport C.transport q (D.finiteData q)

end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.RadialSheetPhases
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem uniform_section_add (A : SArithmeticData F) (s t : ℝ) :
    A.radialSection (Real.exp (s + t)) (Real.exp_pos _) =
      A.radialSection (Real.exp s) (Real.exp_pos _) *
        A.radialSection (Real.exp t) (Real.exp_pos _) := by
  simpa only [Real.exp_add] using A.radialSection_mul
    (Real.exp s) (Real.exp t) (Real.exp_pos s) (Real.exp_pos t)

theorem uniform_section_sixth (A : SArithmeticData F) (t : ℝ) :
    A.radialSection (Real.exp (t / 6)) (Real.exp_pos _) ^ 6 =
      A.radialSection (Real.exp t) (Real.exp_pos _) := by
  have h (n : ℕ) : A.radialSection (Real.exp (t / 6)) (Real.exp_pos _) ^ n =
      A.radialSection (Real.exp ((n : ℝ) * (t / 6))) (Real.exp_pos _) := by
    induction n with
    | zero => simpa using A.radialSection_one.symm
    | succ n ih =>
      rw [pow_succ, ih, ← uniform_section_add]
      congr 1
      push_cast
      ring
  convert h 6 using 1 <;> congr 1 <;> norm_num <;> ring

theorem uniform_section_class (A : SArithmeticData F) (t : ℝ) (y : A.G) :
    QuotientGroup.mk' A.sixthPowers
        (y * A.radialSection (Real.exp t) (Real.exp_pos t)) =
      QuotientGroup.mk' A.sixthPowers y := by
  have hmem : A.radialSection (Real.exp t) (Real.exp_pos t) ∈ A.sixthPowers :=
    ⟨A.radialSection (Real.exp (t / 6)) (Real.exp_pos _), uniform_section_sixth A t⟩
  have hk : QuotientGroup.mk' A.sixthPowers (A.radialSection (Real.exp t) (Real.exp_pos t)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hmem
  rw [map_mul, hk]
  exact mul_one (QuotientGroup.mk' A.sixthPowers y)

theorem uniform_section_branch (R : PrincipalMellin.ActualRecipe S η)
    {Q : AdmissibleFlatSources R} (P : Packet R Q) (v : R.A.UnitQuotient) (t : ℝ) :
    P.branch v (R.A.radialSection (Real.exp t) (Real.exp_pos t)) = 1 := by
  rw [P.branch_exact v _ (by intro p; exact (P.cutoff p).one_mem)]
  apply Finset.prod_eq_one
  intro w _
  have hpos := Real.rpow_pos_of_pos (Real.exp_pos t)
    (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ)))
  have he : InfinitePlace.Completion.extensionEmbedding w
      ((R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w : w.Completion) =
      ((Real.exp t ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℝ) : ℂ) := by
    change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w))
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm _) = _
    exact RingEquiv.apply_symm_apply _ _
  rw [he]
  have hang : DHCubic.angular
      (((Real.exp t ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ)))) : ℝ) : ℂ) = 1 := by
    unfold DHCubic.angular
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact div_self (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [hang, one_zpow]

theorem branch_uniform_radial (R : PrincipalMellin.ActualRecipe S η)
    {Q : AdmissibleFlatSources R} (P : Packet R Q) (v : R.A.UnitQuotient)
    (t : ℝ) (y : R.A.G) :
    P.branch v (y * R.A.radialSection (Real.exp t) (Real.exp_pos t)) = P.branch v y := by
  rw [map_mul, uniform_section_branch, mul_one]

def sheetPhase (R : PrincipalMellin.ActualRecipe S η) (κ : R.A.V) (y : R.A.G) : ℂ :=
  (if κ * (QuotientGroup.mk' R.A.sixthPowers y)⁻¹ ∈ R.probe.correction.B then 1 else 0) *
    (R.σ ((R.probe.correction.H κ (QuotientGroup.mk' R.A.sixthPowers y) : Fˣ) : F) ^ 2)⁻¹

theorem sheetPhase_uniform_radial (R : PrincipalMellin.ActualRecipe S η)
    (κ : R.A.V) (t : ℝ) (y : R.A.G) :
    sheetPhase R κ (y * R.A.radialSection (Real.exp t) (Real.exp_pos t)) = sheetPhase R κ y := by
  simp only [sheetPhase, uniform_section_class]

theorem finiteClass_measurable (R : PrincipalMellin.ActualRecipe S η) (f : R.A.V → ℂ) :
    Measurable (fun y : R.A.G => f (QuotientGroup.mk' R.A.sixthPowers y)) := by
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completion := fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (R.A.complex_place w)).toHomeomorph.secondCountableTopology
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completionˣ :=
    fun w => Units.isEmbedding_val₀.secondCountableTopology
  letI : ∀ p : R.A.Sf, SecondCountableTopology (p.val.adicCompletion F)ˣ :=
    fun p => Units.isEmbedding_val₀.secondCountableTopology
  have hpow : MeasurableSet (R.A.sixthPowers : Set R.A.G) := by
    have hc : Continuous (fun y : R.A.G => y ^ 6) := continuous_id.pow 6
    obtain ⟨K, hK, hU⟩ := isSigmaCompact_range hc
    change MeasurableSet (Set.range (fun y : R.A.G => y ^ 6))
    rw [← hU]
    exact MeasurableSet.iUnion (fun i => (hK i).measurableSet)
  letI : MeasurableSingletonClass R.A.V := by
    constructor
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective R.A.sixthPowers q
    apply measurableSet_quotient.mpr
    have he : (Quotient.mk'' ⁻¹' {QuotientGroup.mk' R.A.sixthPowers y} : Set R.A.G) =
        (fun z => z / y) ⁻¹' (R.A.sixthPowers : Set R.A.G) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact QuotientGroup.eq_iff_div_mem
    rw [he]
    exact hpow.preimage (continuous_id.div' continuous_const).measurable
  letI := R.A.V_finite
  have h : Measurable f := measurable_of_finite _
  exact h.comp measurable_quotient_mk''

theorem sheetPhase_measurable (R : PrincipalMellin.ActualRecipe S η) (κ : R.A.V) :
    Measurable (sheetPhase R κ) := by
  unfold sheetPhase
  exact finiteClass_measurable R (fun q =>
    (if κ * q⁻¹ ∈ R.probe.correction.B then (1 : ℂ) else 0) *
      (R.σ ((R.probe.correction.H κ q : Fˣ) : F) ^ 2)⁻¹)

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.FiniteWhittakerIdentityNeighborhoods
section






noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
namespace DedekindZetaZeroFree.RootDerivatives
open NumberField MeasureTheory
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem finite_vector_fixed_near_one (q : KPFinitePlace F)
    (M : LocalImageData R q)
    (v : KPRankOneShellRepair.actualCanonicalImageModule F R.A.zeta12 R.A.primitive_zeta12
      q M.inducing M.inducing.polarization M.haar M.haar_integer) :
    ∃ V : Set (q.adicCompletion F)ˣ, IsOpen V ∧ 1 ∈ V ∧ ∀ u ∈ V,
      KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        q M.inducing M.inducing.polarization M.haar M.haar_integer
        (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) u) v = v := by
  obtain ⟨J, hJ⟩ := KPRankOneShellRepair.actualCanonicalImage_smooth F R.A.zeta12
    R.A.primitive_zeta12 q M.inducing M.inducing.polarization M.haar M.haar_integer v
  have hc : Continuous (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :=
    (KPPGLLocalCover.finite_lifts_continuous F R.A.zeta12 R.A.primitive_zeta12 q _
      (KPAdelicCoverRestrictedProduct.depth_admissible F R.A.zeta12 R.A.primitive_zeta12 q)).2.2
  refine ⟨KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) ⁻¹' J,
    J.isOpen.preimage hc, ?_, fun u hu => hJ _ hu⟩
  change KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) 1 ∈ J
  simp only [KPPGLLocalCover.A, KPStandardLocalRootLifts.A_one, map_one]
  exact J.one_mem

theorem finite_diagonal_constant_near_one (q : KPFinitePlace F)
    (M : LocalImageData R q)
    (ell : KPRankOneShellRepair.actualCanonicalImageModule F R.A.zeta12 R.A.primitive_zeta12
      q M.inducing M.inducing.polarization M.haar M.haar_integer →ₗ[ℂ] ℂ)
    (v : KPRankOneShellRepair.actualCanonicalImageModule F R.A.zeta12 R.A.primitive_zeta12
      q M.inducing M.inducing.polarization M.haar M.haar_integer) :
    ∃ V : Set (q.adicCompletion F)ˣ, IsOpen V ∧ 1 ∈ V ∧ ∀ u ∈ V,
      ell (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        q M.inducing M.inducing.polarization M.haar M.haar_integer
        (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) u) v) = ell v := by
  obtain ⟨V, hVo, hV1, hfix⟩ := finite_vector_fixed_near_one R q M v
  exact ⟨V, hVo, hV1, fun u hu => congrArg ell (hfix u hu)⟩

theorem factorization_bad_functional_ne_zero
    {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (D : SourceFactorization R Q T) (p : KPHilbert.Place F) (hp : p ∈ D.bad) :
    D.ell p ≠ 0 := by
  obtain ⟨s, x, hs, hx⟩ := D.detected_tensor
  have hprod : (∏ j : s.val, D.ell j (x j)) ≠ 0 := by
    rw [← D.product_exact s x]
    exact hx
  have hp' : p ∈ s.val := by rw [hs]; exact hp
  intro hz
  have hval := (Finset.prod_ne_zero_iff.mp hprod) (⟨p, hp'⟩ : s.val) (Finset.mem_univ _)
  apply hval
  rw [hz]
  rfl

theorem factorization_functional_ne_zero
    {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (D : SourceFactorization R Q T) (p : KPHilbert.Place F) : D.ell p ≠ 0 := by
  by_cases hp : p ∈ D.bad
  · exact factorization_bad_functional_ne_zero R D p hp
  · intro hz
    have hv := D.reference_value p hp
    rw [hz] at hv
    exact zero_ne_one hv

theorem factorization_finite_unit_vector
    {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (D : SourceFactorization R Q T) (q : R.A.Sf) :
    ∃ (v : actualLocal R D.finiteData (Sum.inr q.val))
      (V : Set (q.val.adicCompletion F)ˣ),
      D.ell (Sum.inr q.val) v = 1 ∧ IsOpen V ∧ 1 ∈ V ∧ ∀ u ∈ V,
      D.ell (Sum.inr q.val)
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
          q.val (D.finiteData q.val).inducing (D.finiteData q.val).inducing.polarization
          (D.finiteData q.val).haar (D.finiteData q.val).haar_integer
          (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) u) v) = 1 := by
  have hne := factorization_functional_ne_zero R D (Sum.inr q.val)
  have hex : ∃ x, D.ell (Sum.inr q.val) x ≠ 0 := by
    by_contra h
    apply hne
    ext x
    simpa using (not_exists.mp h x)
  obtain ⟨x, hx⟩ := hex
  let v := (D.ell (Sum.inr q.val) x)⁻¹ • x
  have hv : D.ell (Sum.inr q.val) v = 1 := by simp [v, hx]
  obtain ⟨V, hVo, hV1, hconst⟩ := finite_diagonal_constant_near_one R q.val
    (D.finiteData q.val) (D.ell (Sum.inr q.val)) v
  exact ⟨v, V, hv, hVo, hV1, fun u hu => (hconst u hu).trans hv⟩

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.PeriodLinearity
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open NumberField MeasureTheory
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def PeriodIntegrable (dq : Measure (KPAdditiveQuotient F)) (f : Functions R)
    (g : Group R) : Prop :=
  Integrable (fun q => f
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
      star (adelicTraceQuotientCharacter F q : ℂ)) dq

def rightTranslateSum {I : Type*} (s : Finset I) (c : I → ℂ) (a : I → Group R) :
    Functions R →ₗ[ℂ] Functions R :=
  ∑ i ∈ s, c i • KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 (a i)

lemma rightTranslateSum_apply {I : Type*} (s : Finset I) (c : I → ℂ)
    (a : I → Group R) (f : Functions R) (g : Group R) :
    rightTranslateSum R s c a f g = ∑ i ∈ s, c i * f (g * a i) := by
  simp [rightTranslateSum, KPLiteralRaw.rightAction]

lemma fourier_rightAction (dq : Measure (KPAdditiveQuotient F))
    (f : Functions R) (g a : Group R) :
    fourier R dq (KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a f) g =
      fourier R dq f (g * a) := by
  change (∫ q, f
    ((KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) * a) *
      star (adelicTraceQuotientCharacter F q : ℂ) ∂dq) = _
  simp only [MomentSources.fourier, mul_assoc]

theorem fourier_rightTranslateSum (dq : Measure (KPAdditiveQuotient F))
    {I : Type*} (s : Finset I) (c : I → ℂ) (a : I → Group R)
    (f : Functions R) (g : Group R)
    (h : ∀ i ∈ s, PeriodIntegrable R dq f (g * a i)) :
    fourier R dq (rightTranslateSum R s c a f) g =
      ∑ i ∈ s, c i * fourier R dq f (g * a i) := by
  unfold MomentSources.fourier
  simp_rw [rightTranslateSum_apply, Finset.sum_mul, mul_assoc]
  refine (integral_finsetSum s (fun i hi => (h i hi).const_mul (c i))).trans ?_
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_const_mul _ _

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.LocalFunctionalsFromGlobalPeriods
section








noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.ExteriorWhittakerValues.StoredWhittaker
open MomentSources NumberField MeasureTheory
open scoped Classical Topology NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)

theorem finite_translate_period
    (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    fourier R Q.dq
      (D.coreMap (RestrictedTensorSimple.stageInclusion _
        D.references D.bad s (PiTensorProduct.tprod ℂ x)))
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12
          (Sum.inr q) a)) =
    ∏ p : s.val, D.ell p
      (Function.update x ⟨Sum.inr q, hq⟩
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
          R.A.primitive_zeta12 q (D.finiteData q).inducing
          (D.finiteData q).inducing.polarization
          (D.finiteData q).haar (D.finiteData q).haar_integer
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
          (x ⟨Sum.inr q, hq⟩)) p) := by
  rw [← D.product_exact s]
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards [] with t
  rw [D.finite_intertwining q a s hq x]
  simp only [mul_one]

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

theorem core_rational_root
    (x : RestrictedTensorSimple.Core (actualLocal R D.finiteData)
      D.references D.bad) (t : F) (g : Group R) :
    D.coreMap x
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (algebraMap F (KPAdeles F) t) * g) = D.coreMap x g := by
  rw [← KPLiteralExceptionalResidue.rationalLift_unipotent]
  exact (D.core_same_residue x).2.2.1 _ _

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

theorem ell_root_at_level (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (hx : ∀ p : s.val, D.ell p (x p) ≠ 0)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (t : q.adicCompletion F) (b : actualLocal R D.finiteData (Sum.inr q)) :
    D.ell (Sum.inr q)
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
        R.A.primitive_zeta12 q (D.finiteData q).inducing
        (D.finiteData q).inducing.polarization
        (D.finiteData q).haar (D.finiteData q).haar_integer
        (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) b) =
      (adelicTraceQuotientCharacter F (QuotientAddGroup.mk
        (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t)) : ℂ) *
        D.ell (Sum.inr q) b := by
  let i : s.val := ⟨Sum.inr q, hq⟩
  let y := Function.update x i b
  let core := RestrictedTensorSimple.stageInclusion _ D.references
    D.bad s (PiTensorProduct.tprod ℂ y)
  let := Q.quotientHaar
  have hf := fourier_left_root R Q.dq (D.coreMap core)
    (core_rational_root R D core)
    (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t) 1
    (by simpa only [mul_one] using D.product_integrable s y)
  rw [mul_one, ← finite_root_injection R] at hf
  rw [finite_translate_period R D s y q hq,
    D.product_exact] at hf
  have hu := dependent_prod_update (fun p : s.val => D.ell p) y i
    (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
      R.A.primitive_zeta12 q (D.finiteData q).inducing
      (D.finiteData q).inducing.polarization
      (D.finiteData q).haar (D.finiteData q).haar_integer
      (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) (y i))
  dsimp only [i, KPPGLLocalCover.N] at hu
  rw [hu] at hf
  have hyprod : (∏ p : s.val, D.ell p (y p)) =
      D.ell (Sum.inr q) b * ∏ p ∈ Finset.univ.erase i, D.ell p (y p) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [y, Function.update_self]
    rfl
  rw [hyprod] at hf
  have hrest : (∏ p ∈ Finset.univ.erase i, D.ell p (y p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    dsimp [y]
    rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]
    exact hx p
  change _ * (∏ p ∈ Finset.univ.erase i, D.ell p (y p)) =
    _ * (_ * (∏ p ∈ Finset.univ.erase i, D.ell p (y p))) at hf
  rw [← mul_assoc] at hf
  have hh := mul_right_cancel₀ hrest hf
  simpa only [y, i, Function.update_self, KPPGLLocalCover.N] using hh

theorem exists_nonzero_value (p : KPHilbert.Place F) :
    ∃ b : actualLocal R D.finiteData p, D.ell p b ≠ 0 := by
  classical
  by_cases hp : p ∈ D.bad
  · obtain ⟨s, x, hs, hx⟩ := D.detected_tensor
    rw [D.product_exact] at hx
    have hps : p ∈ s.val := hs.symm ▸ hp
    exact ⟨x ⟨p, hps⟩, (Finset.prod_ne_zero_iff.mp hx) ⟨p, hps⟩ (Finset.mem_univ _)⟩
  · exact ⟨D.references p, by rw [D.reference_value p hp]; exact one_ne_zero⟩

theorem ell_finite_root (q : KPFinitePlace F) (t : q.adicCompletion F)
    (b : actualLocal R D.finiteData (Sum.inr q)) :
    D.ell (Sum.inr q)
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
        R.A.primitive_zeta12 q (D.finiteData q).inducing
        (D.finiteData q).inducing.polarization
        (D.finiteData q).haar (D.finiteData q).haar_integer
        (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) b) =
      (ResidueTrace.localTraceCharacter q t : ℂ) * D.ell (Sum.inr q) b := by
  classical
  let s : RestrictedTensorSimple.Level D.bad :=
    ⟨insert (Sum.inr q) D.bad, Finset.subset_insert _ _⟩
  choose x hx using fun p : s.val => exists_nonzero_value R D p
  have hq : Sum.inr q ∈ s.val := Finset.mem_insert_self _ _
  have h := ell_root_at_level R D s x hx q hq t b
  have htrace : adelicTraceQuotientCharacter F (QuotientAddGroup.mk
      (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t)) =
      ResidueTrace.localTraceCharacter q t := by
    rw [CodifferentResidueSieve.localTraceCharacter_eq_localFiniteCharacter]
    exact (adelicTraceQuotientCharacter_mk F _).trans
      (adelicTraceCharacter_finite_single F q t)
  rwa [htrace] at h

end DedekindZetaZeroFree.ExteriorWhittakerValues.StoredWhittaker

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.FirstRootSphericalRadialModel
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def firstRootBranch (R : PrincipalMellin.ActualRecipe S η)
    (v : R.A.UnitQuotient) : R.A.G →* ℂ := by
  let c : R.A.G →* Circle := {
    toFun := R.A.correctionLS R.probe.correction.Λ R.probe.correction.G R.probe.correction.η_id
    map_one' := by simp [SArithmeticData.correctionLS, SArithmeticData.ideleSInverseProduct]
    map_mul' := by
      intro y z
      simp only [SArithmeticData.correctionLS, SArithmeticData.ideleSInverseProduct,
        Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, mul_inv, Finset.prod_mul_distrib]
      ac_rfl }
  exact (Circle.coeHom.comp c) *
    (R.σ.toMonoidHom.comp ((Units.coeHom F).comp ((rootsOfUnity 6 F).subtype.comp
      ((R.A.H_S6 (QuotientGroup.mk' R.A.sixthPowers
        (R.A.diagonal (R.probe.unitReps.representative v).val))).comp
          (QuotientGroup.mk' R.A.sixthPowers)))))

theorem firstRootBranch_apply (R : PrincipalMellin.ActualRecipe S η)
    (v : R.A.UnitQuotient) (y : R.A.G) : firstRootBranch R v y =
    (R.A.correctionLS R.probe.correction.Λ R.probe.correction.G R.probe.correction.η_id y : ℂ) *
      R.σ ((R.A.H_S (R.A.diagonal (R.probe.unitReps.representative v).val) y : Fˣ) : F) := rfl

structure FirstRootCutoffs (R : PrincipalMellin.ActualRecipe S η) where
  exponent : InfinitePlace F → ℤ
  sign : ∀ w, exponent w = 1 ∨ exponent w = -1
  cutoff : ∀ p : R.A.Sf, Subgroup (p.val.adicCompletion F)ˣ
  open_cutoff : ∀ p, IsOpen (cutoff p : Set (p.val.adicCompletion F)ˣ)
  compact_cutoff : ∀ p, IsCompact (cutoff p : Set (p.val.adicCompletion F)ˣ)
  sixth : ∀ p z, z ∈ cutoff p → ∃ t : (p.val.adicCompletion F)ˣ, t ^ 6 = z
  congruence : ∀ p : R.A.Sf, AddSubgroup (p.val.adicCompletion F)
  open_congruence : ∀ p, IsOpen (congruence p : Set (p.val.adicCompletion F))
  compact_congruence : ∀ p, IsCompact (congruence p : Set (p.val.adicCompletion F))
  congruence_exact : ∀ p z, z ∈ cutoff p ↔ (z : p.val.adicCompletion F) - 1 ∈ congruence p
  branch_exact : ∀ v y, (∀ p : R.A.Sf, y.2 p ∈ cutoff p) → firstRootBranch R v y =
    ∏ w : InfinitePlace F,
      DHCubic.angular (InfinitePlace.Completion.extensionEmbedding w (y.1 w : w.Completion)) ^ exponent w

theorem first_root_cutoffs_exist (R : PrincipalMellin.ActualRecipe S η) :
    Nonempty (FirstRootCutoffs R) := by
  let D := R.probe.correction
  choose e he hvalue using D.infinity_angular
  have hn (p : R.A.Sf) := D.finite_locallyConstant p 1
  choose V hVo hV1 hVconst using hn
  have hs (p : R.A.Sf) := ThetaFiniteCutoff.PhaseSublevels.small_sixth_power_congruence
    F p.val (V p) (hVo p) (hV1 p)
  choose H U hHc hHo hUc hUo hUV hU6 hUint hmem using hs
  refine ⟨{
    exponent := e
    sign := he
    cutoff := U
    open_cutoff := hUo
    compact_cutoff := hUc
    sixth := fun p z hz => hU6 p hz
    congruence := H
    open_congruence := hHo
    compact_congruence := hHc
    congruence_exact := hmem
    branch_exact := ?_ }⟩
  intro v y hy
  have hfin (p : R.A.Sf) : R.A.ideleFiniteComponent
      (R.A.correctionTheta D.Λ D.G D.η_id) p.val (y.2 p) = 1 := by
    rw [hVconst p (y.2 p) (hUV p (hy p)), map_one]
  have hHil : R.A.H_S (R.A.diagonal (R.probe.unitReps.representative v).val) y = 1 := by
    unfold SArithmeticData.H_S
    apply Finset.prod_eq_one
    intro p _
    have hp : QuotientGroup.mk' (powMonoidHom (α := (p.val.adicCompletion F)ˣ) 6).range
        (y.2 p) = 1 := (QuotientGroup.eq_one_iff _).mpr (hU6 p (hy p))
    change R.A.actualLocalHilbert p.val 6 _ _
      (QuotientGroup.mk' (powMonoidHom (α := (p.val.adicCompletion F)ˣ) 6).range (y.2 p)) = 1
    rw [hp, map_one]
  rw [firstRootBranch_apply, hHil]
  simp only [OneMemClass.coe_one, Units.val_one, map_one, mul_one]
  change (R.A.ideleSInverseProduct (R.A.correctionTheta D.Λ D.G D.η_id) y : ℂ) = _
  unfold SArithmeticData.ideleSInverseProduct
  simp only [hfin, inv_one, Finset.prod_const_one, mul_one]
  change Circle.coeHom (∏ w : InfinitePlace F,
    (R.A.ideleInfiniteComponent (R.A.correctionTheta D.Λ D.G D.η_id) w (y.1 w))⁻¹) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro w _
  exact (hvalue w (y.1 w)).1

theorem FirstRootCutoffs.kernel {R : PrincipalMellin.ActualRecipe S η}
    (B : FirstRootCutoffs R) (v : R.A.UnitQuotient) (y : R.A.G)
    (hinf : ∀ w, y.1 w = 1) (hfin : ∀ p, y.2 p ∈ B.cutoff p) :
    firstRootBranch R v y = 1 := by
  rw [B.branch_exact v y hfin]
  apply Finset.prod_eq_one
  intro w _
  rw [hinf w]
  simp [DHCubic.angular]

def firstRootSphericalProduct (R : PrincipalMellin.ActualRecipe S η) (y : R.A.G) : ℂ :=
  ∏ w : InfinitePlace F, (‖(y.1 w : w.Completion)‖ : ℂ) *
    (KThird (4 * Real.pi * Real.sqrt (‖(y.1 w : w.Completion)‖ ^ 2)) : ℂ)

def firstRootMultiplier (R : PrincipalMellin.ActualRecipe S η)
    (B : FirstRootCutoffs R) (y : R.A.G) : ℂ :=
  ∏ w : InfinitePlace F, (‖(y.1 w : w.Completion)‖ : ℂ) *
    DHCubic.angular (InfinitePlace.Completion.extensionEmbedding w (y.1 w : w.Completion)) ^ B.exponent w

def firstRootRadialProfile (R : PrincipalMellin.ActualRecipe S η)
    (B : FirstRootCutoffs R) (y : R.A.G) : ℂ :=
  (if ∀ p : R.A.Sf, y.2 p ∈ B.cutoff p then 1 else 0) * firstRootSphericalProduct R y

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.OrbitExtractionDefinitions
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion.SignedExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def rowClass (u : R.A.Rˣ) : R.A.UnitQuotient :=
  QuotientGroup.mk (R.A.unitEquiv.symm u)

abbrev OrbitIndex := ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A

def orbitSheet {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (i : OrbitIndex R) (l : PositiveAxis) (z : Sheet R.A l) : ℂ :=
  (if QuotientGroup.mk' R.A.sixthPowers z.val ∈ R.probe.correction.B then 1 else 0) *
    (C.packet.branch v z.val)⁻¹ *
      ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
        digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
          (signedArgument R m b z.val d)

def orbitIntegral {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (i : OrbitIndex R) (l : PositiveAxis) : ℂ := by
  letI := C.transport.groupHaar_isHaar
  exact ∫ z, orbitSheet R C v m b i l z
    ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l

def orbitTerm {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (i : OrbitIndex R) : ℂ :=
  ∫ t : PositiveAxis, C.packet.kernel t.val *
    orbitIntegral R C v m b i ⟨t.val / Z, div_pos t.property hZ⟩ ∂positiveHaar

def AbsoluteExtraction {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N) : Prop :=
  ∀ (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z),
    (∀ i l, letI := C.transport.groupHaar_isHaar;
      Integrable (orbitSheet R C v m b i l)
        (pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l)) ∧
    (∀ i, Integrable (fun t : PositiveAxis => C.packet.kernel t.val *
      orbitIntegral R C v m b i ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar) ∧
    Summable (fun i : OrbitIndex R => ‖orbitTerm R C v m b Z hZ i‖) ∧
    HasSum (orbitTerm R C v m b Z hZ)
      (smoothedTheta R C.transport C.sources C.realization C.packet v m b Z -
        mainTerm R C.transport C.sources C.realization C.packet v m b Z) ∧
    Integrable (fun t : PositiveAxis => C.packet.kernel t.val *
      thetaAverage R C.transport C.sources C.realization C.packet v m b
        ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar

end DedekindZetaZeroFree.ThetaExpansion.SignedExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.WeightedQuotientIntegrability
section








set_option synthInstance.maxHeartbeats 220000

noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory IsDedekindDomain
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources ThetaProfileHaarSheets ThetaSheetExactUnfolding
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
  KPAdelicCoverRestrictedProduct.pglLocalTopology

 theorem localIdele_continuous (v : KPHilbert.Place F) :
    Continuous (KPRationalAdelicSplitting.localIdele F v) := by
  cases v with
  | inl w =>
    change Continuous (Units.map (NumberField.AdeleRing.ofCompletion (𝓞 F) F w))
    apply Continuous.units_map
    change Continuous (fun z : w.Completion =>
      (NumberField.InfiniteAdeleRing.ofCompletion w z, (1 : FiniteAdeleRing (𝓞 F) F)))
    apply Continuous.prodMk _ continuous_const
    change Continuous (fun z : w.Completion => Pi.mulSingle w z)
    fun_prop
  | inr q =>
    change Continuous (Units.map (NumberField.AdeleRing.ofAdicCompletion (𝓞 F) F q))
    apply Continuous.units_map
    change Continuous (fun z : q.adicCompletion F =>
      ((1 : InfiniteAdeleRing F), FiniteAdeleRing.ofAdicCompletion F q z))
    apply Continuous.prodMk continuous_const
    let a := fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
      (w.adicCompletionIntegers F : Set (w.adicCompletion F))
    let f : q.adicCompletion F → RestrictedProduct
        (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
        a (Filter.principal {q}ᶜ) := fun z => ⟨Pi.mulSingle q z, by
      rw [Filter.eventually_principal]
      intro w hw
      rw [Pi.mulSingle_eq_of_ne (by simpa using hw)]
      exact one_mem _⟩
    have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr (by
      change Continuous (fun z : q.adicCompletion F => Pi.mulSingle q z)
      fun_prop)
    have hi : Filter.cofinite ≤ Filter.principal
        ({q}ᶜ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) := by simp
    exact (RestrictedProduct.continuous_inclusion hi).comp hf

 theorem localIdele_selected_continuous (R : PrincipalMellin.ActualRecipe S η) :
    Continuous (localIdele R) := by
  unfold localIdele
  apply Continuous.mul
  · apply continuous_finsetProd
    intro w _
    exact (localIdele_continuous (Sum.inl w)).comp ((continuous_apply w).comp continuous_fst)
  · apply continuous_finsetProd
    intro p _
    exact (localIdele_continuous (Sum.inr p.val)).comp ((continuous_apply p).comp continuous_snd)

private theorem restricted_coordinates_continuous
    {X : Type*} [TopologicalSpace X]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (f : X → KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (hc : ∀ v, Continuous (fun x => f x v))
    (hu : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ S : Set (KPHilbert.Place F), Filter.cofinite ≤ Filter.principal S ∧
        ∀ y ∈ U, ∀ v ∈ S, f y v ∈ KPAdelicCoverRestrictedProduct.compact F ζ hζ v) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, hU, hx, S, hS, hm⟩ := hu x
  let r : U → RestrictedProduct (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
      (fun v => (KPAdelicCoverRestrictedProduct.compact F ζ hζ v : Set _))
      (Filter.principal S) := fun y => ⟨fun v => f y.val v, hm y.val y.property⟩
  have hr : Continuous r := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi (fun v => (hc v).comp continuous_subtype_val))
  have hi := (RestrictedProduct.continuous_inclusion hS).comp hr
  have he : (fun y : U => f y.val) = fun y =>
      RestrictedProduct.inclusion _ _ hS (r y) := by
    funext y
    apply RestrictedProduct.ext
    intro v
    rfl
  change Continuous (fun y : U => RestrictedProduct.inclusion _ _ hS (r y)) at hi
  rw [← he] at hi
  exact (continuousOn_iff_continuous_domRestrict.mpr hi).continuousAt (hU.mem_nhds hx)

open KPAdelicCoverRestrictedProduct
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming good_A → good_A
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming integral_iff → integral_iff

theorem pglA_continuous (A : SArithmeticData F) :
    Continuous (KPRationalAdelicSplitting.pglA F A.zeta12 A.primitive_zeta12) := by
  have hc (v : KPHilbert.Place F) :
      Continuous (fun y : (KPAdeles F)ˣ => KPRationalAdelicSplitting.ATuple
        F A.zeta12 A.primitive_zeta12 y v) := by
    cases v with
    | inl w =>
      exact (KPStandardLocalRootLifts.complex_A_continuous
        F A.zeta12 A.primitive_zeta12 w).comp
        (((continuous_apply w).comp continuous_fst).units_map _)
    | inr q =>
      exact (KPStandardLocalRootLifts.finite_A_continuous
        F A.zeta12 A.primitive_zeta12 q _
          (depth_admissible F A.zeta12 A.primitive_zeta12 q)).comp
        (((RestrictedProduct.continuous_eval q).comp continuous_snd).units_map _)
  have ht : Continuous (KPRationalAdelicSplitting.ATuple
      F A.zeta12 A.primitive_zeta12) := by
    apply restricted_coordinates_continuous A.zeta12 A.primitive_zeta12 _ hc
    intro x
    let p : KPFinitePlace F → Prop := fun q => ¬ Bad F q ∧
      (x : KPAdeles F).2 q ∈ q.adicCompletionIntegers F ∧
      (↑x⁻¹ : KPAdeles F).2 q ∈ q.adicCompletionIntegers F
    let S : Set (KPHilbert.Place F) := {v | match v with
      | Sum.inl _ => True | Sum.inr q => p q}
    have hp : ∀ᶠ q in Filter.cofinite, p q :=
      (show ∀ᶠ q in Filter.cofinite, ¬ Bad F q from
        Filter.eventually_cofinite.mpr (by simpa using bad_finite F)).and
        ((x : KPAdeles F).2.property.and (↑x⁻¹ : KPAdeles F).2.property)
    have hS : Filter.cofinite ≤ Filter.principal S := by
      rw [Filter.le_principal_iff]
      change ∀ᶠ v in Filter.cofinite, v ∈ S
      rw [Filter.eventually_cofinite, ← Set.finite_preimage_inl_and_inr]
      exact ⟨Set.toFinite _, by simpa [S] using Filter.eventually_cofinite.mp hp⟩
    let O : Set (KPAdeles F) := {y | ∀ q, p q → y.2 q ∈ q.adicCompletionIntegers F}
    have hO : IsOpen O :=
      (RestrictedProduct.isOpen_forall_imp_mem
        (fun q : KPFinitePlace F => Valued.isOpen_valuationSubring
          (q.adicCompletion F))).preimage continuous_snd
    let U : Set ((KPAdeles F)ˣ) := {y | (y : KPAdeles F) ∈ O ∧ (↑y⁻¹ : KPAdeles F) ∈ O}
    have hU : IsOpen U := (hO.preimage Units.continuous_val).inter
      (hO.preimage (Units.continuous_val.comp continuous_inv))
    refine ⟨U, hU, ⟨fun q hq => hq.2.1, fun q hq => hq.2.2⟩, S, hS, ?_⟩
    intro y hy v hv
    cases v with
    | inl w => exact Subgroup.mem_top _
    | inr q =>
      let u : (KPTameCompact.O F q)ˣ := {
        val := ⟨(y : KPAdeles F).2 q, (integral_iff F q _).mpr (hy.1 q hv)⟩
        inv := ⟨(↑y⁻¹ : KPAdeles F).2 q, (integral_iff F q _).mpr (hy.2 q hv)⟩
        val_inv := by apply Subtype.ext; exact congrArg (fun z : KPAdeles F => z.2 q) y.val_inv
        inv_val := by apply Subtype.ext; exact congrArg (fun z : KPAdeles F => z.2 q) y.inv_val }
      have he : Units.map (KPTameCompact.O F q).subtype u =
          Units.map (adeleEval F (Sum.inr q)).toMonoidHom y := by
        apply Units.ext
        rfl
      have hh := good_A F A.zeta12 A.primitive_zeta12 q hv.1 u
      rw [he] at hh
      exact hh
  exact QuotientGroup.continuous_mk.comp (QuotientGroup.continuous_mk.comp ht)

theorem diagonal_selected_continuous (R : PrincipalMellin.ActualRecipe S η) :
    Continuous (diagonal R) :=
  (pglA_continuous R.A).comp (localIdele_selected_continuous R)

theorem signedArgument_continuous (R : PrincipalMellin.ActualRecipe S η)
    (m : ThetaReflectionData.Row R.A) (b : Bool)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    Continuous (fun y => signedArgument R m b y d) := by
  letI : IsTopologicalGroup (Group R) :=
    (adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  exact (continuous_const.mul (diagonal_selected_continuous R)).mul continuous_const

theorem signedDigits_continuous (R : PrincipalMellin.ActualRecipe S η)
    {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool) :
    Continuous (signedDigits R Q T v m b) := by
  apply continuous_finsetSum
  intro d _
  exact continuous_const.mul ((T.automorphic v).1.1.comp (signedArgument_continuous R m b d))

 instance groupSecondCountable (A : SArithmeticData F) : SecondCountableTopology A.G := by
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completion := fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).toHomeomorph.secondCountableTopology
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completionˣ := fun w =>
    Units.isEmbedding_val₀.secondCountableTopology
  infer_instance

private theorem sixthPowers_measurable (A : SArithmeticData F) :
    MeasurableSet (A.sixthPowers : Set A.G) := by
  have h : IsSigmaCompact (Set.range (fun y : A.G => y ^ 6)) :=
    isSigmaCompact_range (continuous_id.pow 6)
  obtain ⟨K, hK, hU⟩ := h
  change MeasurableSet (Set.range (fun y : A.G => y ^ 6))
  rw [← hU]
  exact MeasurableSet.iUnion (fun i => (hK i).measurableSet)

private theorem class_measurableSingleton (A : SArithmeticData F) :
    MeasurableSingletonClass A.V := by
  constructor
  intro q
  obtain ⟨y, rfl⟩ := (QuotientGroup.mk'_surjective A.sixthPowers) q
  apply measurableSet_quotient.mpr
  have he : (Quotient.mk'' ⁻¹' {QuotientGroup.mk' A.sixthPowers y} : Set A.G) =
      (fun z => z / y) ⁻¹' (A.sixthPowers : Set A.G) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact QuotientGroup.eq_iff_div_mem
  rw [he]
  exact (sixthPowers_measurable A).preimage
    ((continuous_id : Continuous (fun z : A.G => z)).div' continuous_const).measurable

theorem finite_class_measurable (A : SArithmeticData F) (f : A.V → ℂ) :
    Measurable (fun y => f (QuotientGroup.mk' A.sixthPowers y)) := by
  letI := class_measurableSingleton A
  letI := A.V_finite
  exact (measurable_of_finite f).comp
    (measurable_quotient_mk'' (s := QuotientGroup.leftRel A.sixthPowers))

private theorem correctionLS_continuous (A : SArithmeticData F)
    {σ : F →+* ℂ} {η : RayClassCharacter F A.modulus}
    {hS : A.ContainsTraceBadPlaces} (D : A.GaussCorrectionOutput σ η hS) :
    Continuous (A.correctionLS D.Λ D.G D.η_id) := by
  unfold SArithmeticData.correctionLS SArithmeticData.ideleSInverseProduct
  have hθ := SArithmeticData.CorrectionAssembly.correctionTheta_continuous A
    D.Λ D.G D.η_id D.Λ_continuous D.G_continuous D.eta_continuous
  apply Continuous.mul
  · apply continuous_finsetProd
    intro w _
    exact (hθ.comp ((SArithmeticData.CorrectionTopology.infinite_embedding_continuous w).comp
      ((continuous_apply w).comp continuous_fst))).inv
  · apply continuous_finsetProd
    intro p _
    exact (hθ.comp ((SArithmeticData.CorrectionTopology.finite_embedding_continuous p.val).comp
      ((continuous_apply p).comp continuous_snd))).inv

theorem branch_measurable (R : PrincipalMellin.ActualRecipe S η)
    {Q : AdmissibleFlatSources R} (P : Packet R Q) (v : R.A.UnitQuotient) :
    Measurable (P.branch v) := by
  have hH := finite_class_measurable R.A (fun q =>
    R.σ ((R.A.H_S6 (QuotientGroup.mk' R.A.sixthPowers
      (R.A.diagonal (R.probe.unitReps.representative v).val)) q : Fˣ) : F))
  have hLS : Measurable (fun y : R.A.G =>
      (R.A.correctionLS R.probe.correction.Λ R.probe.correction.G R.probe.correction.η_id y : ℂ)) :=
    (continuous_subtype_val.comp (correctionLS_continuous R.A R.probe.correction)).measurable
  convert hLS.mul hH using 1
  funext y
  simp only [Pi.mul_apply]
  rw [P.branch_global, R.A.H_S6_on_representatives]

theorem root_norm (R : PrincipalMellin.ActualRecipe S η) (h : rootsOfUnity 6 F) :
    ‖R.σ ((h : Fˣ) : F)‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := 6) _ (by norm_num)
  rw [← map_pow, ← Units.val_pow_eq_pow_val]
  have hh : (h : Fˣ) ^ 6 = 1 := (mem_rootsOfUnity _ _).mp h.property
  rw [hh]
  simp

theorem branch_norm (R : PrincipalMellin.ActualRecipe S η)
    {Q : AdmissibleFlatSources R} (P : Packet R Q) (v : R.A.UnitQuotient) (y : R.A.G) :
    ‖P.branch v y‖ = 1 := by
  rw [P.branch_global, norm_mul, Circle.norm_coe, root_norm, one_mul]

def thetaWeight (R : PrincipalMellin.ActualRecipe S η)
    {Q : AdmissibleFlatSources R} (P : Packet R Q) (v : R.A.UnitQuotient) (y : R.A.G) : ℂ :=
  (if QuotientGroup.mk' R.A.sixthPowers y ∈ R.probe.correction.B then 1 else 0) *
    (P.branch v y)⁻¹

theorem thetaWeight_measurable (R : PrincipalMellin.ActualRecipe S η)
    {Q : AdmissibleFlatSources R} (P : Packet R Q) (v : R.A.UnitQuotient) :
    Measurable (thetaWeight R P v) :=
  (finite_class_measurable R.A (fun q => if q ∈ R.probe.correction.B then 1 else 0)).mul
    (branch_measurable R P v).inv

theorem thetaWeight_norm_le_one (R : PrincipalMellin.ActualRecipe S η)
    {Q : AdmissibleFlatSources R} (P : Packet R Q) (v : R.A.UnitQuotient) (y : R.A.G) :
    ‖thetaWeight R P v y‖ ≤ 1 := by
  unfold thetaWeight
  rw [norm_mul, norm_inv, branch_norm, inv_one, mul_one]
  split_ifs <;> norm_num

 instance sheetFiniteOnCompacts (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (l : PositiveAxis) :
    IsFiniteMeasureOnCompacts (sheetHaar A v₀ μG l) where
  lt_top_of_isCompact := by
    intro J hJ
    unfold sheetHaar
    rw [Measure.map_apply (sheetTranslation A v₀ l).measurable hJ.measurableSet]
    apply IsCompact.measure_lt_top
    convert hJ.image (sheetTranslation A v₀ l).symm.continuous using 1
    exact ((sheetTranslation A v₀ l).toEquiv.image_symm_eq_preimage J).symm

theorem quotient_integrable_of_continuous_bdd_weight
    (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (l : PositiveAxis)
    (f weight : A.G → ℂ) (qf : SheetQuotient A l → ℂ)
    (hf : Continuous f) (hw : Measurable weight)
    (hbound : ∀ y, ‖weight y‖ ≤ 1)
    (hdesc : ∀ y : Sheet A l, qf (sheetProjection A l y) = weight y.val * f y.val) :
    Integrable qf (sheetQuotientHaar A v₀ μG l) := by
  obtain ⟨Ω, _, hΩc, _, hΩ⟩ := exists_sheetFundamentalDomain A v₀ μG l
  have hcomp : qf ∘ sheetProjection A l =
      fun y : Sheet A l => weight y.val * f y.val := funext hdesc
  have hmeas : Measurable qf := by
    apply measurable_from_quotient.mpr
    change Measurable (qf ∘ sheetProjection A l)
    rw [hcomp]
    exact (hw.comp measurable_subtype_coe).mul
      (hf.comp continuous_subtype_val).measurable
  apply ((sheetProjection_measurePreserving A v₀ μG l Ω hΩ).integrable_comp
    hmeas.stronglyMeasurable.aestronglyMeasurable).mp
  rw [hcomp]
  have hi : IntegrableOn (fun y : Sheet A l => f y.val) Ω (sheetHaar A v₀ μG l) :=
    ((hf.comp continuous_subtype_val).continuousOn.integrableOn_compact hΩc).mono_set
      subset_closure
  exact hi.bdd_mul (hw.comp measurable_subtype_coe).stronglyMeasurable.aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall fun y => hbound y.val)

theorem quotientTheta_projection (R : PrincipalMellin.ActualRecipe S η)
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (P : Packet R Q)
    (hdesc : ∀ v m b (γ : R.A.Gamma) y,
      weightedDigits R Q T P v m b (γ.val * y) = weightedDigits R Q T P v m b y)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (l : PositiveAxis) (y : Sheet R.A l) :
    quotientTheta R Q T P v m b l (sheetProjection R.A l y) =
      thetaWeight R P v y.val * signedDigits R Q T v m b y.val := by
  let y' : Sheet R.A l := Quotient.out (sheetProjection R.A l y)
  have hrel : MulAction.orbitRel R.A.Gamma1 (Sheet R.A l) y' y :=
    Quotient.exact (Quotient.out_eq (sheetProjection R.A l y))
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
  have hv : y'.val = γ.val.val * y.val := (congrArg Subtype.val hγ).symm
  change weightedDigits R Q T P v m b y'.val = _
  rw [hv, hdesc v m b ⟨γ.val.val, γ.property⟩ y.val]
  rfl

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.RootPeriod
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open NumberField MeasureTheory
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

private lemma circle_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  have hs : star (z : ℂ) = (↑(z⁻¹) : ℂ) := (Circle.coe_inv_eq_conj z).symm
  rw [hs, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

lemma root_integrand_mk (f : Functions R)
    (hf : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (x : KPAdeles F) (g : Group R) :
    f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (Quotient.out (QuotientAddGroup.mk x : KPAdditiveQuotient F)) * g) =
    f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_out_eq_add
    (AdeleRing.principalSubgroup (𝓞 F) F) x
  obtain ⟨t, ht⟩ := r.property
  rw [hr, ← ht, add_comm, KPGlobalTorusFunctionData.N_add, mul_assoc,
    ← KPLiteralExceptionalResidue.rationalLift_unipotent]
  exact hf _ _

lemma root_integrand_add (f : Functions R)
    (hf : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (q : KPAdditiveQuotient F) (x : KPAdeles F) (g : Group R) :
    f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) *
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g)) =
    f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (Quotient.out (q + QuotientAddGroup.mk x)) * g) := by
  have hq : (QuotientAddGroup.mk (Quotient.out q) : KPAdditiveQuotient F) = q := Quotient.out_eq q
  conv_rhs => rw [← hq, ← QuotientAddGroup.mk_add, root_integrand_mk R f hf]
  rw [KPGlobalTorusFunctionData.N_add, mul_assoc]

theorem fourier_upper (dq : Measure (KPAdditiveQuotient F)) [dq.IsAddHaarMeasure]
    (f : Functions R)
    (hf : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (x : KPAdeles F) (g : Group R)
    (_hbase : PeriodIntegrable R dq f g)
    (_hshift : PeriodIntegrable R dq f
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g)) :
    MomentSources.fourier R dq f
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) =
      (adelicTraceQuotientCharacter F (QuotientAddGroup.mk x) : ℂ) * MomentSources.fourier R dq f g := by
  unfold MomentSources.fourier
  simp_rw [root_integrand_add R f hf]
  let t : KPAdditiveQuotient F := QuotientAddGroup.mk x
  have heq (q : KPAdditiveQuotient F) :
      f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out (q + t)) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ) =
      (adelicTraceQuotientCharacter F t : ℂ) *
        (f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out (q + t)) * g) *
          star (adelicTraceQuotientCharacter F (q + t) : ℂ)) := by
    rw [AddChar.map_add_eq_mul, Circle.coe_mul, star_mul]
    have hi : (adelicTraceQuotientCharacter F t : ℂ) *
        star (adelicTraceQuotientCharacter F t : ℂ) = 1 :=
      circle_mul_star (adelicTraceQuotientCharacter F t)
    calc
      _ = ((adelicTraceQuotientCharacter F t : ℂ) * star (adelicTraceQuotientCharacter F t : ℂ)) *
          (f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out (q + t)) * g) *
            star (adelicTraceQuotientCharacter F q : ℂ)) := by rw [hi, one_mul]
      _ = _ := by ring
  refine (integral_congr_ae (Filter.Eventually.of_forall heq)).trans ?_
  refine (integral_const_mul _ _).trans ?_
  exact congrArg (fun z : ℂ => (adelicTraceQuotientCharacter F t : ℂ) * z)
    (integral_add_right_eq_self (μ := dq) (fun q : KPAdditiveQuotient F =>
      f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) t)

theorem stage08_fourier_upper {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
    (v : R.A.UnitQuotient) (x : KPAdeles F) (g : Group R) :
    MomentSources.fourier R A.sources.dq (A.realization.theta v)
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) =
      (adelicTraceQuotientCharacter F (QuotientAddGroup.mk x) : ℂ) *
        MomentSources.fourier R A.sources.dq (A.realization.theta v) g := by
  letI := A.sources.quotientHaar
  exact fourier_upper R A.sources.dq (A.realization.theta v)
    (A.realization.automorphic v).2.1 x g
    (A.factorization.period_integrable v g)
    (A.factorization.period_integrable v _)

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.RootIntegrals.ArithmeticNormalization
section







noncomputable section
open scoped Classical NumberField TensorProduct NNReal
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (M : ∀ q, LocalImageData R q)

theorem traceHaar_eq_characterOne :
    ArchSelfDual.complexMeasure =
      ENNReal.ofReal (4 * Real.pi) • KPCplxCharacterHaar.characterHaar (1 : ℂˣ) := by
  unfold ArchSelfDual.complexMeasure KPCplxCharacterHaar.characterHaar
    KPCplxCharacterHaar.characterScale KPCplxCharacterHaar.euclideanArea
  simp only [Units.val_one, norm_one, smul_smul]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h : 4 * Real.pi * (1 / (2 * Real.pi)) = (2 : ℝ) := by field_simp; ring
  rw [h]
  norm_num

def arithmeticRootMeasure : ∀ p, Measure (RootPoint R p)
  | Sum.inl _ => ArchSelfDual.complexMeasure
  | Sum.inr q => N.finiteHaar q

def arithmeticRootScale (_R : PrincipalMellin.ActualRecipe S η) : KPHilbert.Place F → ℝ
  | Sum.inl _ => 4 * Real.pi
  | Sum.inr q => PoissonS.integerVolume F q

theorem arithmeticRootScale_pos (p : KPHilbert.Place F) :
    0 < arithmeticRootScale R p := by
  cases p with
  | inl w => exact mul_pos (by norm_num) Real.pi_pos
  | inr q => exact PoissonS.integerVolume_pos F q

theorem arithmeticRootMeasure_eq (p : KPHilbert.Place F) :
    arithmeticRootMeasure R N p =
      ENNReal.ofReal (arithmeticRootScale R p) • rootMeasure R M p := by
  cases p with
  | inl w => exact traceHaar_eq_characterOne
  | inr q => exact FourierContinuation.finiteHaar_transport N q (M q)

omit M in
instance arithmeticRootMeasureSigmaFinite (p : KPHilbert.Place F) :
    SigmaFinite (arithmeticRootMeasure R N p) := by
  cases p with
  | inl w =>
    change SigmaFinite ArchSelfDual.complexMeasure
    change SigmaFinite ((2 : ℝ≥0) • (volume : Measure ℂ))
    infer_instance
  | inr q =>
    letI := N.finiteHaar_add q
    exact inferInstanceAs (SigmaFinite (N.finiteHaar q))

def arithmeticStageScale (s : Finset (KPHilbert.Place F)) : ℝ :=
  ∏ p : s, arithmeticRootScale R p

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.DetectedTensorAssembly
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open scoped NumberField Classical TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

structure TensorSeed extends JointRealizedFlatSources R N where
  finiteData : ∀ q, LocalImageData R q
  references : ∀ p, actualLocal R finiteData p
  bad : Finset (KPHilbert.Place F)
  bad_exact : ∀ p, p ∈ bad ↔ (∃ w : InfinitePlace F, p = Sum.inl w) ∨
    (∃ q : KPFinitePlace F, p = Sum.inr q ∧ q ∈ R.A.Sf)
  scalarSlot : R.A.Sf
  coreMap : RestrictedTensorSimple.Core (actualLocal R finiteData) references bad →ₗ[ℂ] Functions R
  selected : R.A.UnitQuotient → RestrictedTensorSimple.Core (actualLocal R finiteData) references bad
  selected_eq : ∀ v, coreMap (selected v) = realization.theta v
  selected_frozen_stage : ∀ v, ∃ (s : RestrictedTensorSimple.Level bad)
    (x : ∀ p : s.val, actualLocal R finiteData p), s.val = bad ∧
      selected v = RestrictedTensorSimple.stageInclusion _ references bad s (PiTensorProduct.tprod ℂ x)
  core_injective : Function.Injective coreMap
  regular : ∀ x, coreMap x ∈ regularResidualFunctions R

structure TensorHC extends TensorSeed R N where
  generated : ∀ x, coreMap x ∈ hcHeckeSpan realization

structure TensorActions extends TensorHC R N where
  finite_intertwining : ∀ q (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (s : RestrictedTensorSimple.Level bad) (hq : Sum.inr q ∈ s.val)
    (x : ∀ p : s.val, actualLocal R finiteData p) g,
    coreMap (RestrictedTensorSimple.stageInclusion _ references bad s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
          q (finiteData q).inducing (finiteData q).inducing.polarization
          (finiteData q).haar (finiteData q).haar_integer
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
          (x ⟨Sum.inr q, hq⟩))))) g =
    coreMap (RestrictedTensorSimple.stageInclusion _ references bad s (PiTensorProduct.tprod ℂ x))
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a))
  complex_intertwining : ∀ (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
    (s : RestrictedTensorSimple.Level bad) (hw : Sum.inl w ∈ s.val)
    (x : ∀ p : s.val, actualLocal R finiteData p) g,
    coreMap (RestrictedTensorSimple.stageInclusion _ references bad s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w, hw⟩
        (KPGlobalResidualConstruction.complexCoreSU2Action k (x ⟨Sum.inl w, hw⟩))))) g =
    coreMap (RestrictedTensorSimple.stageInclusion _ references bad s (PiTensorProduct.tprod ℂ x))
      (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k)

structure TensorDetected extends TensorActions R N where
  detected : ∃ v, fourier R sources.dq (realization.theta v) 1 ≠ 0

structure TensorSpherical extends TensorDetected R N where
  spherical_reference : ∀ (q : KPFinitePlace F), q ∉ R.A.Sf →
    references (Sum.inr q) ≠ 0 ∧ ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q),
      k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) →
      KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        q (finiteData q).inducing (finiteData q).inducing.polarization (finiteData q).haar (finiteData q).haar_integer
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) k)
        (references (Sum.inr q)) = references (Sum.inr q)

namespace TensorHC
variable {R N}

theorem same_residue (D : TensorHC R N) (x) :
    D.coreMap x ∈ sameResidueModule D.realization :=
  ⟨D.generated x, D.regular x⟩

theorem integrable (D : TensorHC R N) (x) (g : Group R) :
    Integrable (fun q : KPAdditiveQuotient F => D.coreMap x
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) D.sources.dq :=
  sameResidue_period_integrable D.realization (D.same_residue x) g

def literalPeriod (D : TensorHC R N) (g : Group R) :
    RestrictedTensorSimple.Core (actualLocal R D.finiteData) D.references D.bad →ₗ[ℂ] ℂ where
  toFun x := fourier R D.sources.dq (D.coreMap x) g
  map_add' x y := by
    unfold MomentSources.fourier
    simp only [map_add, Pi.add_apply, add_mul]
    exact integral_add (D.integrable x g) (D.integrable y g)
  map_smul' c x := by
    unfold MomentSources.fourier
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact integral_const_mul c _

def sliceLine (D : TensorHC R N) (p : KPHilbert.Place F) :
    Submodule ℂ (actualLocal R D.finiteData p →ₗ[ℂ] ℂ) :=
  Submodule.span ℂ {l | ∃ (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ j : s.val, actualLocal R D.finiteData j) (hp : p ∈ s.val),
    l = (coreStageMultilinear (actualLocal R D.finiteData) D.references D.bad
      (D.literalPeriod 1) s).toLinearMap x ⟨p, hp⟩}

theorem slice_mem (D : TensorHC R N) (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ j : s.val, actualLocal R D.finiteData j) (i : s.val) :
    (coreStageMultilinear (actualLocal R D.finiteData) D.references D.bad
      (D.literalPeriod 1) s).toLinearMap x i ∈ D.sliceLine i :=
  Submodule.subset_span ⟨s, x, i.property, rfl⟩
end TensorHC

namespace TensorDetected
variable {R N}

theorem exists_detected_slice (D : TensorDetected R N) (p : KPHilbert.Place F) :
    ∃ l ∈ D.toTensorHC.sliceLine p, l ≠ 0 ∧
      (p ∉ D.bad → l (D.references p) ≠ 0) := by
  obtain ⟨v, hv⟩ := D.detected
  obtain ⟨s, x, hs, hx⟩ := D.selected_frozen_stage v
  have hd : D.toTensorHC.literalPeriod 1
      (RestrictedTensorSimple.stageInclusion _ D.references D.bad s (PiTensorProduct.tprod ℂ x)) ≠ 0 := by
    change fourier R D.sources.dq (D.coreMap _) 1 ≠ 0
    rw [← hx, D.selected_eq]
    exact hv
  let t : RestrictedTensorSimple.Level D.bad :=
    ⟨insert p s.val, s.property.trans (Finset.subset_insert _ _)⟩
  let y : ∀ j : t.val, actualLocal R D.finiteData j :=
    fun j => if h : j.val ∈ s.val then x ⟨j.val, h⟩ else D.references j
  have htrans : RestrictedTensorSimple.stageInclusion _ D.references D.bad t (PiTensorProduct.tprod ℂ y) =
      RestrictedTensorSimple.stageInclusion _ D.references D.bad s (PiTensorProduct.tprod ℂ x) := by
    rw [← RestrictedTensorSimple.insert_pure (actualLocal R D.finiteData) D.references s.val
      t.val (Finset.subset_insert p s.val) x]
    exact Module.DirectLimit.of_f
  let i : t.val := ⟨p, Finset.mem_insert_self _ _⟩
  let l := (coreStageMultilinear (actualLocal R D.finiteData) D.references D.bad
    (D.toTensorHC.literalPeriod 1) t).toLinearMap y i
  have hvalue : l (y i) ≠ 0 := by
    simpa only [l, MultilinearMap.toLinearMap_apply, Function.update_eq_self,
      coreStageMultilinear, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      htrans] using hd
  refine ⟨l, D.toTensorHC.slice_mem t y i, ?_, ?_⟩
  · intro hz
    exact hvalue (by rw [hz, LinearMap.zero_apply])
  · intro hp
    have hps : p ∉ s.val := by rwa [hs]
    have hy : y i = D.references p := by simp [y, i, hps]
    rwa [hy] at hvalue

theorem exists_nonzero_slice (D : TensorDetected R N) (p : KPHilbert.Place F) :
    ∃ l ∈ D.toTensorHC.sliceLine p, l ≠ 0 := by
  obtain ⟨l, hl, hn, _⟩ := D.exists_detected_slice p
  exact ⟨l, hl, hn⟩
end TensorDetected

structure TensorFiniteLines extends TensorSpherical R N where
  finite_rank : ∀ q, Module.rank ℂ (toTensorHC.sliceLine (Sum.inr q)) ≤ 1

structure TensorLocalLines extends TensorFiniteLines R N where
  complex_rank : ∀ w, Module.rank ℂ (toTensorHC.sliceLine (Sum.inl w)) ≤ 1

theorem line_finrank_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ (V →ₗ[ℂ] ℂ)) (hr : Module.rank ℂ W ≤ 1)
    (l : V →ₗ[ℂ] ℂ) (hl : l ∈ W) (hne : l ≠ 0) : Module.finrank ℂ W = 1 := by
  letI : Module.Finite ℂ W := Module.rank_lt_aleph0_iff.mp (hr.trans_lt Cardinal.one_lt_aleph0)
  have hle : Module.finrank ℂ W ≤ 1 := Module.finrank_le_of_rank_le
    (by simpa using hr : Module.rank ℂ W ≤ (1 : ℕ))
  letI : Nontrivial W := ⟨⟨⟨l, hl⟩, 0, by
    intro h; exact hne (congrArg Subtype.val h)⟩⟩
  exact le_antisymm hle (Module.finrank_pos (R := ℂ) (M := W))

namespace TensorLocalLines
variable {R N}

theorem exists_localEll (D : TensorLocalLines R N) (p : KPHilbert.Place F) :
    ∃ l ∈ D.toTensorHC.sliceLine p, l ≠ 0 ∧
      (p ∉ D.bad → l (D.references p) = 1) := by
  by_cases hp : p ∈ D.bad
  · obtain ⟨l, hl, hn⟩ := D.toTensorDetected.exists_nonzero_slice p
    exact ⟨l, hl, hn, fun h => False.elim (h hp)⟩
  · cases p with
    | inl w => exact False.elim (hp ((D.bad_exact _).mpr (Or.inl ⟨w, rfl⟩)))
    | inr q =>
      obtain ⟨l, hl, _, hreference⟩ := D.toTensorDetected.exists_detected_slice (Sum.inr q)
      have hn := hreference hp
      let m := (l (D.references (Sum.inr q)))⁻¹ • l
      have hm : m (D.references (Sum.inr q)) = 1 := by simp [m, hn]
      refine ⟨m, (D.toTensorHC.sliceLine _).smul_mem _ hl, ?_, fun _ => hm⟩
      intro hz
      have he := congrArg (fun f : actualLocal R D.finiteData (Sum.inr q) →ₗ[ℂ] ℂ =>
        f (D.references (Sum.inr q))) hz
      rw [hm, LinearMap.zero_apply] at he
      exact one_ne_zero he

def localEll (D : TensorLocalLines R N) (p : KPHilbert.Place F) :
    actualLocal R D.finiteData p →ₗ[ℂ] ℂ := Classical.choose (D.exists_localEll p)

theorem localEll_mem (D : TensorLocalLines R N) (p) :
    D.localEll p ∈ D.toTensorHC.sliceLine p := (Classical.choose_spec (D.exists_localEll p)).1

theorem localEll_ne (D : TensorLocalLines R N) (p) : D.localEll p ≠ 0 :=
  (Classical.choose_spec (D.exists_localEll p)).2.1

theorem line_dimension (D : TensorLocalLines R N) (p) :
    Module.finrank ℂ (D.toTensorHC.sliceLine p) = 1 := by
  apply line_finrank_one _ _ (D.localEll p) (D.localEll_mem p) (D.localEll_ne p)
  cases p with
  | inl w => exact D.complex_rank w
  | inr q => exact D.finite_rank q

theorem reference_value (D : TensorLocalLines R N) (p) (hp : p ∉ D.bad) :
    D.localEll p (D.references p) = 1 :=
  (Classical.choose_spec (D.exists_localEll p)).2.2 hp

theorem normalized_bad_tuple (D : TensorLocalLines R N) :
    ∃ x : ∀ p : D.bad, actualLocal R D.finiteData p,
      ∀ p : D.bad, D.localEll p (x p) = 1 := by
  have hex : ∀ p : D.bad, ∃ y : actualLocal R D.finiteData p, D.localEll p y ≠ 0 := by
    intro p
    by_contra hn
    apply D.localEll_ne p
    ext y
    simpa only [not_not, LinearMap.zero_apply] using (not_exists.mp hn y)
  choose y hy using hex
  refine ⟨fun p => (D.localEll p (y p))⁻¹ • y p, ?_⟩
  intro p
  simp [hy p]

theorem literalPeriod_ne (D : TensorLocalLines R N) : D.toTensorHC.literalPeriod 1 ≠ 0 := by
  obtain ⟨v, hv⟩ := D.detected
  intro hz
  have h := LinearMap.congr_fun hz (D.selected v)
  change fourier R D.sources.dq (D.coreMap (D.selected v)) 1 = 0 at h
  rw [D.selected_eq] at h
  exact hv h

def factorization (D : TensorLocalLines R N) :
    SourceFactorization R D.sources D.realization := by
  let x₀ := Classical.choose D.normalized_bad_tuple
  have hx₀ := Classical.choose_spec D.normalized_bad_tuple
  let V := actualLocal R D.finiteData
  let L := D.toTensorHC.literalPeriod 1
  let W := D.toTensorHC.sliceLine
  let b : RestrictedTensorSimple.Level D.bad := ⟨D.bad, le_rfl⟩
  let c : ℂ := L (RestrictedTensorSimple.stageInclusion V D.references D.bad b
    (PiTensorProduct.tprod ℂ x₀))
  let slot : D.bad := ⟨Sum.inr D.scalarSlot.val,
    (D.bad_exact _).mpr (Or.inr ⟨D.scalarSlot.val, rfl, D.scalarSlot.property⟩)⟩
  have hm := D.toTensorHC.slice_mem
  have hc : c ≠ 0 := core_reference_detected V D.references D.bad L W hm
    D.line_dimension D.localEll D.localEll_mem D.reference_value x₀ hx₀ D.literalPeriod_ne
  let ell := Function.update D.localEll slot.val (c • D.localEll slot.val)
  have hnorm : ∀ p ∉ D.bad, ell p (D.references p) = 1 :=
    absorb_reference_value V D.references D.bad D.localEll D.reference_value slot c
  have heq : L = productFunctional V D.references D.bad ell hnorm :=
    core_factorization_absorbed V D.references D.bad L W hm D.line_dimension
      D.localEll D.localEll_mem D.reference_value x₀ hx₀ slot
  refine {
    finiteData := D.finiteData
    references := D.references
    bad := D.bad
    bad_exact := D.bad_exact
    ell := ell
    reference_value := hnorm
    scalarSlot := D.scalarSlot
    coreMap := D.coreMap
    selected := D.selected
    selected_eq := D.selected_eq
    selected_frozen_stage := D.selected_frozen_stage
    core_injective := D.core_injective
    core_same_residue := D.toTensorHC.same_residue
    finite_intertwining := by
      intro q a s hq x g
      convert D.finite_intertwining q a s hq x g using 1 <;> congr!
    complex_intertwining := by
      intro w k s hw x g
      convert D.complex_intertwining w k s hw x g using 1 <;> congr!
    product_integrable := ?_
    product_exact := ?_
    spherical_reference := D.spherical_reference
    detected_tensor := ⟨b, x₀, rfl, hc⟩
    period_integrable := theta_period_integrable D.realization
    detected := D.detected }
  · intro s x
    convert D.toTensorHC.integrable
      (RestrictedTensorSimple.stageInclusion V D.references D.bad s (PiTensorProduct.tprod ℂ x)) 1 using 1 <;>
      simp only [mul_one] <;> congr!
  · intro s x
    change L (RestrictedTensorSimple.stageInclusion V D.references D.bad s
      (PiTensorProduct.tprod ℂ x)) = _
    rw [heq, productFunctional_stage]
end TensorLocalLines
end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.Induction.UnitaryRationalFiberComparison
section







noncomputable section
open scoped NumberField Classical NNReal
open IsDedekindDomain

namespace DedekindZetaZeroFree
namespace PrincipalOfKP
namespace ResidueCoreBridge
namespace CanonicalBinding

open KPGlobalTorusFiniteStages
attribute [local instance] KPGlobalTorusPeriodizationInverse.modelTopology

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def badSet (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P) :
    Finset (KPGlobalResidualConstruction.Places F) :=
  (Finset.univ.image (Sum.inl : NumberField.InfinitePlace F →
      KPGlobalResidualConstruction.Places F)) ∪
    (C.exceptional.image (Sum.inr : HeightOneSpectrum (𝓞 F) →
      KPGlobalResidualConstruction.Places F))

theorem finite_mem_badSet (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
    (q : HeightOneSpectrum (𝓞 F)) (hq : q ∈ C.exceptional) :
    Sum.inr q ∈ badSet F ζ hζ P C :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr hq)

abbrev LocalFiberOnPlaces (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P) :
    KPGlobalResidualConstruction.Places F → Type
  | Sum.inl _ => ℂ
  | Sum.inr q => LocalFiber F ζ hζ P C q

instance localFiberOnPlacesAdd (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
    (v : KPGlobalResidualConstruction.Places F) :
    AddCommGroup (LocalFiberOnPlaces F ζ hζ P C v) :=
  match v with
  | Sum.inl _ => inferInstanceAs (AddCommGroup ℂ)
  | Sum.inr q => inferInstanceAs (AddCommGroup (LocalFiber F ζ hζ P C q))

instance localFiberOnPlacesModule (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
    (v : KPGlobalResidualConstruction.Places F) :
    Module ℂ (LocalFiberOnPlaces F ζ hζ P C v) :=
  match v with
  | Sum.inl _ => inferInstanceAs (Module ℂ ℂ)
  | Sum.inr q => inferInstanceAs (Module ℂ (LocalFiber F ζ hζ P C q))

def canonRef (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P) :
    ∀ v, LocalFiberOnPlaces F ζ hζ P C v
  | Sum.inl _ => 1
  | Sum.inr q => localReference F ζ hζ P C q

theorem localReference_ne_zero (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
    (q : HeightOneSpectrum (𝓞 F)) : localReference F ζ hζ P C q ≠ 0 := by
  intro h
  have hone : (localReference F ζ hζ P C q).val 1 = 1 := by
    simp only [localReference, map_one]
    simp only [Subgroup.one_mem, dite_true]
    change (((C.polarization q).ωL 1 : ℂˣ) : ℂ) = 1
    rw [map_one, Units.val_one]
  rw [h] at hone
  exact one_ne_zero hone.symm

def productUnitaryToRational (P : CompatibleModelData F ζ hζ) :
    KPGlobalTorusPeriodizationInverse.ProductUnitary F ζ hζ P →ₗ[ℂ]
      ↥(KPGlobalResidualConstruction.smoothRationalFiber F ζ hζ) :=
  (KPGlobalTorusPeriodizationInverse.untwistRational F ζ hζ).symm.toLinearMap.comp
    (KPGlobalTorusPeriodizationInverse.unitaryPeriodization F ζ hζ P).toLinearMap

theorem productUnitaryToRational_injective (P : CompatibleModelData F ζ hζ) :
    Function.Injective (productUnitaryToRational F ζ hζ P) := by
  have hper_inj :
      Function.Injective (KPGlobalTorusPeriodizationInverse.unitaryPeriodization F ζ hζ P) := by
    intro a b h
    have h' := congrArg (KPGlobalTorusPeriodizationInverse.unitaryAveraging F ζ hζ P) h
    rw [KPGlobalTorusPeriodizationInverse.unitaryAveraging_unitaryPeriodization F ζ hζ P a,
      KPGlobalTorusPeriodizationInverse.unitaryAveraging_unitaryPeriodization F ζ hζ P b] at h'
    exact h'
  intro a b h
  have h' : (KPGlobalTorusPeriodizationInverse.untwistRational F ζ hζ).symm
        (KPGlobalTorusPeriodizationInverse.unitaryPeriodization F ζ hζ P a) =
      (KPGlobalTorusPeriodizationInverse.untwistRational F ζ hζ).symm
        (KPGlobalTorusPeriodizationInverse.unitaryPeriodization F ζ hζ P b) := h
  exact hper_inj ((KPGlobalTorusPeriodizationInverse.untwistRational F ζ hζ).symm.injective h')

@[simp] theorem canonRef_arch (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
    (w : NumberField.InfinitePlace F) : canonRef F ζ hζ P C (Sum.inl w) = 1 := rfl

@[simp] theorem canonRef_finite (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
    (q : HeightOneSpectrum (𝓞 F)) :
    canonRef F ζ hζ P C (Sum.inr q) = localReference F ζ hζ P C q := rfl

theorem badSet_eq_fullBad (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P) :
    badSet F ζ hζ P C =
      KPGlobalResidualConstruction.ScalarAbsorption.fullBad
        (A := NumberField.InfinitePlace F) C.exceptional := by
  ext x
  simp only [badSet, KPGlobalResidualConstruction.ScalarAbsorption.fullBad,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_disjSum]

end CanonicalBinding
end ResidueCoreBridge
end PrincipalOfKP
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.LocalTensorEvaluation
section









noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField IsDedekindDomain
open KPGlobalTorusFiniteStages KPLocalPrincipalSeries
open PrincipalOfKP.ResidueCoreBridge.CanonicalBinding
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)

abbrev Plus : KPHilbert.Place F → Type
  | Sum.inl _ => KPLiteralTensor.harmonicPlus
  | Sum.inr q => sectionSpace (C.canonical q).borel (C.polarization q) .plus 0

instance plusAdd (v : KPHilbert.Place F) : AddCommGroup (Plus A P C v) := by
  cases v <;> dsimp [Plus] <;> infer_instance
instance plusModule (v : KPHilbert.Place F) : Module ℂ (Plus A P C v) := by
  cases v <;> dsimp [Plus] <;> infer_instance

abbrev Fiber := KPGlobalResidualConstruction.ScalarAbsorption.FullV
  (A := InfinitePlace F) (fun q => LocalFiber F A.zeta12 A.primitive_zeta12 P C q)
abbrev reference := KPGlobalResidualConstruction.ScalarAbsorption.fullReference
  (A := InfinitePlace F) (fun q => LocalFiber F A.zeta12 A.primitive_zeta12 P C q)
  (localReference F A.zeta12 A.primitive_zeta12 P C)
abbrev bad := KPGlobalResidualConstruction.ScalarAbsorption.fullBad
  (A := InfinitePlace F) C.exceptional

def finiteTensorMap : RestrictedTensorSimple.Core
    (LocalFiber F A.zeta12 A.primitive_zeta12 P C)
    (localReference F A.zeta12 A.primitive_zeta12 P C) C.exceptional →ₗ[ℂ]
    KPGlobalTorusFunctionData.TorusSmoothUnion F A.zeta12 A.primitive_zeta12
      (productModel F A.zeta12 A.primitive_zeta12 P) :=
  (KPGlobalResidualConstruction.TorusCoreComparison.finiteTensorCore_lift_exists
    F A.zeta12 A.primitive_zeta12 P C).choose

theorem finiteTensorMap_stage (s : RestrictedTensorSimple.Level C.exceptional)
    (x : RestrictedTensorSimple.Stage (LocalFiber F A.zeta12 A.primitive_zeta12 P C) s.val) :
    finiteTensorMap A P C (RestrictedTensorSimple.stageInclusion
      (LocalFiber F A.zeta12 A.primitive_zeta12 P C)
      (localReference F A.zeta12 A.primitive_zeta12 P C) C.exceptional s x) =
      finiteTensorRealization F A.zeta12 A.primitive_zeta12 P C s.val s.property x :=
  (KPGlobalResidualConstruction.TorusCoreComparison.finiteTensorCore_lift_exists
    F A.zeta12 A.primitive_zeta12 P C).choose_spec.2.2 s.val s.property x

def comparison : RestrictedTensorSimple.Core (Fiber A P C) (reference A P C) (bad A P C) →ₗ[ℂ]
    ↥(KPGlobalResidualConstruction.smoothRationalFiber F A.zeta12 A.primitive_zeta12) :=
  (productUnitaryToRational F A.zeta12 A.primitive_zeta12 P).comp
    ((finiteTensorMap A P C).comp
      (KPGlobalResidualConstruction.ScalarAbsorption.absorb
        (A := InfinitePlace F) (LocalFiber F A.zeta12 A.primitive_zeta12 P C)
        (localReference F A.zeta12 A.primitive_zeta12 P C) C.exceptional))

theorem comparison_stage (s : RestrictedTensorSimple.Level (bad A P C))
    (x : RestrictedTensorSimple.Stage (Fiber A P C) s.val) :
    comparison A P C (RestrictedTensorSimple.stageInclusion
      (Fiber A P C) (reference A P C) (bad A P C) s x) =
    productUnitaryToRational F A.zeta12 A.primitive_zeta12 P
      (finiteTensorMap A P C (RestrictedTensorSimple.stageInclusion
        (LocalFiber F A.zeta12 A.primitive_zeta12 P C)
        (localReference F A.zeta12 A.primitive_zeta12 P C) C.exceptional
        (KPGlobalResidualConstruction.ScalarAbsorption.rightLevel C.exceptional s)
        (KPGlobalResidualConstruction.ScalarAbsorption.stageEquiv
          (LocalFiber F A.zeta12 A.primitive_zeta12 P C) s.val x))) := by
  simp only [comparison, LinearMap.comp_apply,
    KPGlobalResidualConstruction.ScalarAbsorption.absorb_stage]

def complexMatrix (w : InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F A.zeta12 A.primitive_zeta12 (Sum.inl w)) :
    KPCplxCharacterHaar.ComplexGL2 :=
  Matrix.GeneralLinearGroup.map
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).toRingHom g.g

def localValue (v : KPHilbert.Place F) (g : KPLocalCover.CubicGL2Raw F A.zeta12 A.primitive_zeta12 v)
    (f : Plus A P C v) : Fiber A P C v :=
  match v with
  | Sum.inl w => (KPSourceConvention.ordinaryGenuineCharacter F A.zeta12 A.primitive_zeta12
      g.epsilon : ℂ) * f.val (complexMatrix A w g)
  | Sum.inr q => f.val (KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) g)

def localValueMap (v : KPHilbert.Place F)
    (g : KPLocalCover.CubicGL2Raw F A.zeta12 A.primitive_zeta12 v) :
    Plus A P C v →ₗ[ℂ] Fiber A P C v where
  toFun := localValue A P C v g
  map_add' := by intro f h; cases v <;> simp [localValue, mul_add]
  map_smul' := by intro c f; cases v <;> simp [localValue, mul_left_comm]

def rationalEvaluation :
    ↥(KPGlobalResidualConstruction.smoothRationalFiber F A.zeta12 A.primitive_zeta12) →ₗ[ℂ] ℂ where
  toFun f := f.val.val 1
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

abbrev Raw := KPAdelicCoverRestrictedProduct.RestrictedCover F A.zeta12 A.primitive_zeta12

def rawStageValue (s : RestrictedTensorSimple.Level (bad A P C)) (g : Raw A) :
    PiTensorProduct ℂ (fun j : s.val => Plus A P C j.val) →ₗ[ℂ] ℂ :=
  ((rationalEvaluation A).comp ((comparison A P C).comp
    (RestrictedTensorSimple.stageInclusion (Fiber A P C) (reference A P C) (bad A P C) s))).comp
      (PiTensorProduct.map (fun j => localValueMap A P C j.val (g j.val)))

def rawStageInsertion (s : RestrictedTensorSimple.Level (bad A P C)) :
    PiTensorProduct ℂ (fun j : s.val => Plus A P C j.val) →ₗ[ℂ] (Raw A → ℂ) where
  toFun x g := rawStageValue A P C s g x
  map_add' := by intro x y; funext g; exact map_add _ x y
  map_smul' := by intro c x; funext g; exact map_smul _ c x

theorem rawStageInsertion_pure (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g : Raw A) :
    rawStageInsertion A P C s (PiTensorProduct.tprod ℂ x) g =
      (comparison A P C (RestrictedTensorSimple.stageInclusion
        (Fiber A P C) (reference A P C) (bad A P C) s
        (PiTensorProduct.tprod ℂ (fun j => localValue A P C j.val (g j.val) (x j))))).val.val 1 := by
  simp [rawStageInsertion, rawStageValue, localValueMap, rationalEvaluation,
    PiTensorProduct.map_tprod]

def archScalar (v : KPHilbert.Place F)
    (g : KPLocalCover.CubicGL2Raw F A.zeta12 A.primitive_zeta12 v) (f : Plus A P C v) : ℂ :=
  match v with
  | Sum.inl w => localValue A P C (Sum.inl w) g f
  | Sum.inr _ => 1

def finiteValue (v : KPHilbert.Place F)
    (g : KPLocalCover.CubicGL2Raw F A.zeta12 A.primitive_zeta12 v) (f : Plus A P C v) : Fiber A P C v :=
  match v with
  | Sum.inl _ => 1
  | Sum.inr q => localValue A P C (Sum.inr q) g f

theorem localValue_factor (v : KPHilbert.Place F)
    (g : KPLocalCover.CubicGL2Raw F A.zeta12 A.primitive_zeta12 v) (f : Plus A P C v) :
    localValue A P C v g f = archScalar A P C v g f • finiteValue A P C v g f := by
  cases v <;> simp [archScalar, finiteValue]

theorem rawStageInsertion_arch_factorization (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g : Raw A) :
    rawStageInsertion A P C s (PiTensorProduct.tprod ℂ x) g =
      (∏ j : s.val, archScalar A P C j.val (g j.val) (x j)) *
        (comparison A P C (RestrictedTensorSimple.stageInclusion
          (Fiber A P C) (reference A P C) (bad A P C) s
          (PiTensorProduct.tprod ℂ (fun j => finiteValue A P C j.val (g j.val) (x j))))).val.val 1 := by
  rw [rawStageInsertion_pure]
  simp_rw [localValue_factor]
  rw [(PiTensorProduct.tprod ℂ).map_smul_univ]
  simp only [map_smul, RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def atFrozenPlaces (R : PrincipalMellin.ActualRecipe S η)
    (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
    (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
    (hCS : C.exceptional ⊆ R.A.Sf) : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P where
  canonical := C.canonical
  polarization := C.polarization
  subgroup_matches := C.subgroup_matches
  character_matches := C.character_matches
  exceptional := R.A.Sf
  unramified q hq := C.unramified q (fun h => hq (hCS h))
  actual_compact q hq := C.actual_compact q (fun h => hq (hCS h))

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RationalPeriodization.FiberComparison
section







noncomputable section
open scoped Classical NumberField NNReal TensorProduct
open NumberField MeasureTheory ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources KPGlobalTorusFiniteStages
open PrincipalOfKP.ResidueCoreBridge.CanonicalBinding
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

def integerHaar (q : KPFinitePlace F) : Measure (q.adicCompletion F) :=
  (ENNReal.ofReal (PoissonS.integerVolume F q))⁻¹ • N.finiteHaar q

instance integerHaar_add (q : KPFinitePlace F) : (integerHaar R N q).IsAddHaarMeasure := by
  letI := N.finiteHaar_add q
  apply Measure.IsAddHaarMeasure.smul
  · exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (PoissonS.integerVolume_pos F q))

theorem integerHaar_integer (q : KPFinitePlace F) :
    integerHaar R N q ((valuation (q.adicCompletion F)).integer : Set (q.adicCompletion F)) = 1 := by
  rw [integerHaar, Measure.smul_apply, FourierContinuation.integer_eq_normBall, N.finite_mass]
  change (ENNReal.ofReal (PoissonS.integerVolume F q))⁻¹ * ENNReal.ofReal (PoissonS.integerVolume F q) = 1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (PoissonS.integerVolume_pos F q)) ENNReal.ofReal_ne_top

def imageData (q : KPFinitePlace F) : LocalImageData R q where
  inducing := { C.canonical q with polarization := C.polarization q }
  haar := integerHaar R N q
  haar_integer := integerHaar_integer R N q

abbrev Fiber : KPHilbert.Place F → Type :=
  KPGlobalResidualConstruction.ScalarAbsorption.FullV
    (LocalFiber F R.A.zeta12 R.A.primitive_zeta12 P C)

abbrev sourceFiber : KPHilbert.Place F → Type
  | Sum.inl _ => ℂ
  | Sum.inr q => KPLocalStoneVonNeumann.InducedModule (imageData R N P C q).inducing.polarization

abbrev reference : ∀ p, Fiber R P C p :=
  KPGlobalResidualConstruction.ScalarAbsorption.fullReference
    (LocalFiber F R.A.zeta12 R.A.primitive_zeta12 P C)
    (localReference F R.A.zeta12 R.A.primitive_zeta12 P C)

abbrev bad : Finset (KPHilbert.Place F) :=
  badSet F R.A.zeta12 R.A.primitive_zeta12 P C

def finiteTensorMap :
    RestrictedTensorSimple.Core (LocalFiber F R.A.zeta12 R.A.primitive_zeta12 P C)
      (localReference F R.A.zeta12 R.A.primitive_zeta12 P C) C.exceptional →ₗ[ℂ]
      KPGlobalTorusPeriodizationInverse.ProductUnitary F R.A.zeta12 R.A.primitive_zeta12 P :=
  (KPGlobalResidualConstruction.TorusCoreComparison.finiteTensorCore_lift_exists
    F R.A.zeta12 R.A.primitive_zeta12 P C).choose

theorem finiteTensorMap_stage (s : Finset (KPFinitePlace F)) (hs : C.exceptional ⊆ s)
    (x : RestrictedTensorSimple.Stage (LocalFiber F R.A.zeta12 R.A.primitive_zeta12 P C) s) :
    finiteTensorMap R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨s, hs⟩ x) =
      finiteTensorRealization F R.A.zeta12 R.A.primitive_zeta12 P C s hs x :=
  (KPGlobalResidualConstruction.TorusCoreComparison.finiteTensorCore_lift_exists
    F R.A.zeta12 R.A.primitive_zeta12 P C).choose_spec.2.2 s hs x

def finiteCoreEquiv :
    RestrictedTensorSimple.Core (Fiber R P C) (reference R P C) (bad R P C) ≃ₗ[ℂ]
      RestrictedTensorSimple.Core (LocalFiber F R.A.zeta12 R.A.primitive_zeta12 P C)
        (localReference F R.A.zeta12 R.A.primitive_zeta12 P C) C.exceptional := by
  change RestrictedTensorSimple.Core
    (KPGlobalResidualConstruction.ScalarAbsorption.FullV
      (LocalFiber F R.A.zeta12 R.A.primitive_zeta12 P C))
    (KPGlobalResidualConstruction.ScalarAbsorption.fullReference
      (LocalFiber F R.A.zeta12 R.A.primitive_zeta12 P C)
      (localReference F R.A.zeta12 R.A.primitive_zeta12 P C))
    (badSet F R.A.zeta12 R.A.primitive_zeta12 P C) ≃ₗ[ℂ]
      RestrictedTensorSimple.Core (LocalFiber F R.A.zeta12 R.A.primitive_zeta12 P C)
        (localReference F R.A.zeta12 R.A.primitive_zeta12 P C) C.exceptional
  rw [badSet_eq_fullBad]
  exact KPGlobalResidualConstruction.ScalarAbsorption.equivalence
    (A := InfinitePlace F)
    (LocalFiber F R.A.zeta12 R.A.primitive_zeta12 P C)
    (localReference F R.A.zeta12 R.A.primitive_zeta12 P C) C.exceptional
    (fun q _ => localReference_ne_zero F R.A.zeta12 R.A.primitive_zeta12 P C q)

def comparisonSmooth :
    RestrictedTensorSimple.Core (Fiber R P C) (reference R P C) (bad R P C) →ₗ[ℂ]
      KPGlobalResidualConstruction.smoothRationalFiber F R.A.zeta12 R.A.primitive_zeta12 :=
  (productUnitaryToRational F R.A.zeta12 R.A.primitive_zeta12 P).comp
    ((finiteTensorMap R P C).comp (finiteCoreEquiv R P C).toLinearMap)

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.PrincipalSeries.InducingModelEquivalence
section








noncomputable section
open scoped NumberField Classical NNReal
open IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalInducingAdapter
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)

 def fiberCongr (q : HeightOneSpectrum (𝓞 F))
    (S T : KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ q)
    (h : S = T) : KPLocalStoneVonNeumann.InducedModule S.polarization ≃ₗ[ℂ]
      KPLocalStoneVonNeumann.InducedModule T.polarization := by
  cases h
  exact LinearEquiv.refl ℂ _

def bad : Finset (Places F) := PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.badSet F ζ hζ P C

 instance level_nonempty {J : Type*} (E : Finset J) :
    Nonempty (RestrictedTensorSimple.Level E) := ⟨⟨E, le_rfl⟩⟩

 def coreCongr {J : Type*} {V W : J → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    (e : ∀ j, V j) (f : ∀ j, W j) (E : Finset J)
    (a : ∀ j, V j ≃ₗ[ℂ] W j) (ha : ∀ j, a j (e j) = f j) :
    RestrictedTensorSimple.Core V e E ≃ₗ[ℂ] RestrictedTensorSimple.Core W f E :=
  Module.DirectLimit.congr (fun s => PiTensorProduct.congr (fun j : s.val => a j.val))
    (by
      intro s t hst
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro x
      change PiTensorProduct.congr (fun j : t.val => a j.val)
        (RestrictedTensorSimple.insert V e s.val t.val hst (PiTensorProduct.tprod ℂ x)) =
        RestrictedTensorSimple.insert W f s.val t.val hst
          (PiTensorProduct.congr (fun j : s.val => a j.val) (PiTensorProduct.tprod ℂ x))
      rw [RestrictedTensorSimple.insert_pure, PiTensorProduct.congr_tprod,
        PiTensorProduct.congr_tprod, RestrictedTensorSimple.insert_pure]
      congr 1
      funext j
      split_ifs with h
      · rfl
      · exact ha j.val)

 theorem bad_eq : bad F ζ hζ P C = ScalarAbsorption.fullBad (A := NumberField.InfinitePlace F) C.exceptional := by
  ext v
  cases v <;> simp [bad, PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.badSet, ScalarAbsorption.fullBad]

 def archAbsorption :
    RestrictedTensorSimple.Core (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.LocalFiberOnPlaces F ζ hζ P C)
      (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.canonRef F ζ hζ P C) (bad F ζ hζ P C) ≃ₗ[ℂ]
    RestrictedTensorSimple.Core (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C)
      (KPGlobalTorusFiniteStages.localReference F ζ hζ P C) C.exceptional := by
  rw [bad_eq]
  let a : ∀ v : Places F,
      PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.LocalFiberOnPlaces F ζ hζ P C v ≃ₗ[ℂ]
      ScalarAbsorption.FullV (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C) v :=
    fun v => match v with
      | .inl _ => LinearEquiv.refl ℂ ℂ
      | .inr q => LinearEquiv.refl ℂ (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C q)
  exact (coreCongr (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.canonRef F ζ hζ P C)
    (ScalarAbsorption.fullReference _ (KPGlobalTorusFiniteStages.localReference F ζ hζ P C))
    (ScalarAbsorption.fullBad (A := NumberField.InfinitePlace F) C.exceptional) a
    (by intro v; cases v <;> rfl)).trans
      (ScalarAbsorption.equivalence (A := NumberField.InfinitePlace F)
        (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C)
        (KPGlobalTorusFiniteStages.localReference F ζ hζ P C) C.exceptional
        (fun q _ => PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.localReference_ne_zero F ζ hζ P C q))

def finiteTensorMap :
    RestrictedTensorSimple.Core (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C)
      (KPGlobalTorusFiniteStages.localReference F ζ hζ P C) C.exceptional →ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ
        (KPGlobalTorusFiniteStages.productModel F ζ hζ P) :=
  (TorusCoreComparison.finiteTensorCore_lift_exists F ζ hζ P C).choose

 def finiteComparison :
    RestrictedTensorSimple.Core (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C)
      (KPGlobalTorusFiniteStages.localReference F ζ hζ P C) C.exceptional →ₗ[ℂ]
      ↥(smoothRationalFiber F ζ hζ) :=
  (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P).comp
    (finiteTensorMap F ζ hζ P C)

def rationalTau : Representation ℂ (B F ζ hζ) (RationalFiber F ζ hζ) :=
  (KPGlobalTorusFunctionData.rightTranslation
    (KPGlobalCenterRationalCharacter.R F ζ hζ)
    (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ).toMonoidHom).comp
      (ActualBorelRetraction.retraction F ζ hζ)

theorem rationalTau_center (z : KPGlobalCenterRationalCharacter.Z F ζ hζ)
    (b : B F ζ hζ) (hb : b.val = z.val.val) (f : RationalFiber F ζ hζ) :
    rationalTau F ζ hζ b f =
      (KPGlobalCenterRationalCharacter.omegaA F ζ hζ z : ℂ) • f := by
  have hbb : b = ActualBorelRetraction.torusInBorel F ζ hζ z.val := Subtype.ext hb
  subst b
  let r : KPGlobalCenterRationalCharacter.R F ζ hζ :=
    ⟨z.val, (KPGlobalCenterRationalCharacter.R_eq_product F ζ hζ z.val).mpr
      ⟨1, z, by simp⟩⟩
  have hr : KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r =
      KPGlobalCenterRationalCharacter.omegaA F ζ hζ z :=
    KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ r 1 z (by simp [r])
  apply Subtype.ext
  funext g
  change f.val (g * ActualBorelRetraction.retraction F ζ hζ
      (ActualBorelRetraction.torusInBorel F ζ hζ z.val)) = _
  rw [ActualBorelRetraction.retraction_torus,
    Subgroup.mem_center_iff.mp z.property g]
  change f.val (z.val * g) =
    (KPGlobalCenterRationalCharacter.omegaA F ζ hζ z : ℂ) * f.val g
  have hf := f.property r g
  change f.val (z.val * g) =
    (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) * f.val g at hf
  rwa [hr] at hf

def delta : B F ζ hζ →* (ℝ≥0)ˣ :=
  (KPGlobalTorusFunctionData.delta F ζ hζ).comp (ActualBorelRetraction.retraction F ζ hζ)

 def sqrtHom : (ℝ≥0)ˣ →* (ℝ≥0)ˣ where
  toFun x := Units.mk0 (NNReal.sqrt x.val) (by intro h; have := congrArg (fun z : ℝ≥0 => z * z) h; rw [NNReal.mul_self_sqrt] at this; exact x.ne_zero (by simpa using this))
  map_one' := by apply Units.ext; simp
  map_mul' x y := by apply Units.ext; exact NNReal.sqrt_mul _ _

def deltaHalf : B F ζ hζ →* (ℝ≥0)ˣ := sqrtHom.comp (delta F ζ hζ)

theorem deltaHalf_square (b : B F ζ hζ) :
    deltaHalf F ζ hζ b * deltaHalf F ζ hζ b = delta F ζ hζ b := by
  apply Units.ext
  exact NNReal.mul_self_sqrt _

theorem delta_torus (t : KPGlobalTorusFunctionData.E F ζ hζ)
    (b : B F ζ hζ) (hb : b.val = t.val) :
    delta F ζ hζ b = KPGlobalTorusFunctionData.delta F ζ hζ t := by
  have hbb : b = ActualBorelRetraction.torusInBorel F ζ hζ t := Subtype.ext hb
  subst b
  change KPGlobalTorusFunctionData.delta F ζ hζ
    (ActualBorelRetraction.retraction F ζ hζ
      (ActualBorelRetraction.torusInBorel F ζ hζ t)) = _
  rw [ActualBorelRetraction.retraction_torus]

 def smoothTau : Representation ℂ (B F ζ hζ) ↥(smoothRationalFiber F ζ hζ) :=
  (KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
    (KPGlobalTorusPeriodizationInverse.rationalModel F ζ hζ)).comp
      (ActualBorelRetraction.retraction F ζ hζ)

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalInducingAdapter

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RestrictedTensorProduct
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField IsDedekindDomain KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPLocalGoodSphericalImage KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

 theorem normalized_reference (q : KPFinitePlace F) (hq : q ∉ C.exceptional) :
    ∃ f : Plus A P C (Sum.inr q),
      f ∈ fixedSubmodule (IPlus (C.canonical q).borel (C.polarization q))
        (C.canonical q).iwasawa.compact.toOpenSubgroup ∧
      f.val 1 = localReference F A.zeta12 A.primitive_zeta12 P C q := by
  obtain ⟨f, hf, _⟩ := normalized_plus_spherical_vector (C.canonical q).borel
    (C.polarization q) (C.canonical q).iwasawa (C.unramified q hq)
  refine ⟨f, hf.1, ?_⟩
  apply (referenceGoodSpherical F A.zeta12 A.primitive_zeta12 P C q hq).2.2
  · intro j
    have hj : ((C.canonical q).borel.torus j.val : KPLocalExceptionalConstruction.ActualCover
        F A.zeta12 A.primitive_zeta12 q) ∈ (C.canonical q).iwasawa.compact.toOpenSubgroup := j.property
    have hfix := congrArg (fun u : Plus A P C (Sum.inr q) => u.val 1)
      (hf.1 ⟨(C.canonical q).borel.torus j.val, hj⟩)
    have hcov := f.property.1 ((C.canonical q).borel.torus j.val) 1
    have hs : inducingScalar (C.canonical q).borel 0 ((C.canonical q).borel.torus j.val) = 1 := by
      simp [inducingScalar, deltaHalf, normPower, (C.canonical q).iwasawa.intersection_norm _ hj]
    change f.val (1 * (C.canonical q).borel.torus j.val) = f.val 1 at hfix
    rw [mul_one] at hcov
    rw [one_mul] at hfix
    change f.val ((C.canonical q).borel.torus j.val) =
      inducingScalar (C.canonical q).borel 0 ((C.canonical q).borel.torus j.val) •
        tau (C.polarization q) ((C.canonical q).borel.retract ((C.canonical q).borel.torus j.val))
          (f.val 1) at hcov
    rw [hs, one_smul, (C.canonical q).borel.retract_torus] at hcov
    exact hcov.symm.trans hfix
  · exact hf.2

def plusReference (v : KPHilbert.Place F) : Plus A P C v :=
  match v with
  | Sum.inl _ => ⟨KPCplxPrincipalSeriesCharts.sphericalSection
      KPCplxPrincipalSeriesCharts.positiveParameter, by
      apply (le_iSup (KPCplxIntertwinerEigenvalues.harmonicKType
        KPCplxPrincipalSeriesCharts.positiveParameter) 0)
      rw [KPCplxIntertwinerEigenvalues.harmonicKType_zero_eq_span]
      exact Submodule.subset_span (Set.mem_singleton _)⟩
  | Sum.inr q => if hq : q ∉ C.exceptional then (normalized_reference A P C q hq).choose else 0

theorem plusReference_fixed (q : KPFinitePlace F) (hq : q ∉ C.exceptional)
    (k : (C.canonical q).iwasawa.compact.toOpenSubgroup) :
    IPlus (C.canonical q).borel (C.polarization q) k.val (plusReference A P C (Sum.inr q)) =
      plusReference A P C (Sum.inr q) := by
  simpa only [plusReference, dite_eq_left hq] using
    (normalized_reference A P C q hq).choose_spec.1 k

theorem plusReference_compact_value (q : KPFinitePlace F) (hq : q ∉ C.exceptional)
    (k : KPTameCompact.K0 F q) :
    localValue A P C (Sum.inr q)
      (KPGoodCompactSplitting.kStar F A.zeta12 A.primitive_zeta12 q
        (C.actual_compact q hq).choose k) (plusReference A P C (Sum.inr q)) =
      reference A P C (Sum.inr q) := by
  have hk : KPLocalExceptionalConstruction.actualGoodCompactSplit F A.zeta12 A.primitive_zeta12 q
      (C.actual_compact q hq).choose k ∈ (C.canonical q).iwasawa.compact.toOpenSubgroup := by
    change _ ∈ ((C.canonical q).iwasawa.compact.toOpenSubgroup :
      Subgroup (KPLocalExceptionalConstruction.ActualCover F A.zeta12 A.primitive_zeta12 q))
    have hm : KPLocalExceptionalConstruction.actualGoodCompactSplit F A.zeta12 A.primitive_zeta12 q
        (C.actual_compact q hq).choose k ∈
        (KPLocalExceptionalConstruction.actualGoodCompactSplit F A.zeta12 A.primitive_zeta12 q
          (C.actual_compact q hq).choose).range := MonoidHom.mem_range.mpr ⟨k, rfl⟩
    exact Eq.mpr (congrArg (fun K : Subgroup
      (KPLocalExceptionalConstruction.ActualCover F A.zeta12 A.primitive_zeta12 q) =>
        KPLocalExceptionalConstruction.actualGoodCompactSplit F A.zeta12 A.primitive_zeta12 q
          (C.actual_compact q hq).choose k ∈ K) (C.actual_compact q hq).choose_spec) hm
  have h := congrArg (fun f : Plus A P C (Sum.inr q) => f.val 1)
    ((normalized_reference A P C q hq).choose_spec.1 ⟨_, hk⟩)
  change (normalized_reference A P C q hq).choose.val (1 * _) =
    (normalized_reference A P C q hq).choose.val 1 at h
  rw [one_mul, (normalized_reference A P C q hq).choose_spec.2] at h
  simpa only [localValue, plusReference, dite_eq_left hq, reference,
    KPGlobalResidualConstruction.ScalarAbsorption.fullReference,
    KPLocalExceptionalConstruction.actualGoodCompactSplit, MonoidHom.comp_apply] using h

theorem exists_reference_stage (g : Raw A) :
    ∃ s : RestrictedTensorSimple.Level (bad A P C),
      ∀ v, v ∉ s.val → localValue A P C v (g v) (plusReference A P C v) = reference A P C v := by
  let E : Finset (KPHilbert.Place F) :=
    (KPAdelicCoverRestrictedProduct.bad_finite F).toFinset.image Sum.inr
  let Gbad : Finset (KPHilbert.Place F) := (Filter.eventually_cofinite.mp g.eventually).toFinset
  let s : RestrictedTensorSimple.Level (bad A P C) := ⟨bad A P C ∪ E ∪ Gbad, by simp⟩
  refine ⟨s, fun v hv => ?_⟩
  have hvb : v ∉ bad A P C := fun h => hv (by simp [s, h])
  have hvE : v ∉ E := fun h => hv (by simp [s, h])
  have hvG : v ∉ Gbad := fun h => hv (by simp [s, h])
  have hcompact : g v ∈ KPAdelicCoverRestrictedProduct.compact F A.zeta12 A.primitive_zeta12 v := by
    change g v ∈ (KPAdelicCoverRestrictedProduct.compact F A.zeta12 A.primitive_zeta12 v : Set _)
    simpa only [Gbad, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hvG
  cases v with
  | inl w => simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad] at hvb
  | inr q =>
    have hq : ¬ KPAdelicCoverRestrictedProduct.Bad F q := by
      intro h
      exact hvE (Finset.mem_image.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr h, rfl⟩)
    have hC : q ∉ C.exceptional := by
      simpa [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad] using hvb
    change g (Sum.inr q) ∈ KPAdelicCoverRestrictedProduct.finiteCompact F A.zeta12 A.primitive_zeta12 q at hcompact
    simp only [KPAdelicCoverRestrictedProduct.finiteCompact, dite_eq_right hq, MonoidHom.mem_range] at hcompact
    obtain ⟨k, hk⟩ := hcompact
    rw [← hk]
    exact plusReference_compact_value A P C q hC k

private theorem rawStageValue_transition (s t : RestrictedTensorSimple.Level (bad A P C))
    (hst : s ≤ t) (g : Raw A)
    (hnew : ∀ v ∈ t.val, v ∉ s.val →
      localValue A P C v (g v) (plusReference A P C v) = reference A P C v)
    (x : PiTensorProduct ℂ (fun j : s.val => Plus A P C j.val)) :
    rawStageValue A P C t g (RestrictedTensorSimple.transition (Plus A P C)
      (plusReference A P C) (bad A P C) s t hst x) = rawStageValue A P C s g x := by
  have hm : PiTensorProduct.map (fun j : t.val => localValueMap A P C j.val (g j.val))
      (RestrictedTensorSimple.insert (Plus A P C) (plusReference A P C) s.val t.val hst x) =
      RestrictedTensorSimple.insert (Fiber A P C) (reference A P C) s.val t.val hst
        (PiTensorProduct.map (fun j : s.val => localValueMap A P C j.val (g j.val)) x) := by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [map_smul]
      congr 1
      rw [RestrictedTensorSimple.insert_pure, PiTensorProduct.map_tprod,
        PiTensorProduct.map_tprod, RestrictedTensorSimple.insert_pure]
      congr 1
      funext j
      by_cases hj : j.val ∈ s.val
      · simp [hj, localValueMap]
      · simpa [hj, localValueMap] using hnew j.val j.property hj
    | add x y hx hy => simp only [map_add, hx, hy]
  unfold rawStageValue
  simp only [LinearMap.comp_apply, RestrictedTensorSimple.transition]
  rw [hm]
  exact congrArg (fun y => rationalEvaluation A (comparison A P C y)) Module.DirectLimit.of_f

 def referenceStage (g : Raw A) : RestrictedTensorSimple.Level (bad A P C) :=
  (exists_reference_stage A P C g).choose
 def expand (s : RestrictedTensorSimple.Level (bad A P C)) (g : Raw A) :
    RestrictedTensorSimple.Level (bad A P C) :=
  ⟨s.val ∪ (referenceStage A P C g).val, s.property.trans Finset.subset_union_left⟩
 theorem le_expand (s : RestrictedTensorSimple.Level (bad A P C)) (g : Raw A) :
    s ≤ expand A P C s g := Finset.subset_union_left
 theorem expand_mono {s t : RestrictedTensorSimple.Level (bad A P C)} (hst : s ≤ t)
    (g : Raw A) : expand A P C s g ≤ expand A P C t g :=
  Finset.union_subset_union hst (Finset.Subset.refl _)
 theorem expand_tail (s : RestrictedTensorSimple.Level (bad A P C)) (g : Raw A)
    (v : KPHilbert.Place F) (hv : v ∉ (expand A P C s g).val) :
    localValue A P C v (g v) (plusReference A P C v) = reference A P C v :=
  (exists_reference_stage A P C g).choose_spec v
    (fun h => hv (Finset.mem_union_right _ h))
 def stageLift (s : RestrictedTensorSimple.Level (bad A P C)) (g : Raw A) :
    PiTensorProduct ℂ (fun j : s.val => Plus A P C j.val) →ₗ[ℂ] ℂ :=
  (rawStageValue A P C (expand A P C s g) g).comp
    (RestrictedTensorSimple.transition (Plus A P C) (plusReference A P C)
      (bad A P C) s (expand A P C s g) (le_expand A P C s g))
 theorem stageLift_transition (s t : RestrictedTensorSimple.Level (bad A P C))
    (hst : s ≤ t) (g : Raw A)
    (x : PiTensorProduct ℂ (fun j : s.val => Plus A P C j.val)) :
    stageLift A P C t g (RestrictedTensorSimple.transition (Plus A P C)
      (plusReference A P C) (bad A P C) s t hst x) = stageLift A P C s g x := by
  dsimp only [stageLift, LinearMap.comp_apply]
  rw [(RestrictedTensorSimple.directedSystem (Plus A P C) (plusReference A P C)
    (bad A P C)).map_map hst (le_expand A P C t g)]
  rw [← (RestrictedTensorSimple.directedSystem (Plus A P C) (plusReference A P C)
    (bad A P C)).map_map (le_expand A P C s g) (expand_mono A P C hst g)]
  exact rawStageValue_transition A P C _ _ (expand_mono A P C hst g) g
    (fun v _ hv => expand_tail A P C s g v hv) _

def rawCoreValue (g : Raw A) :
    RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C) →ₗ[ℂ] ℂ :=
  Module.DirectLimit.lift ℂ (RestrictedTensorSimple.Level (bad A P C))
    (fun s => RestrictedTensorSimple.Stage (Plus A P C) s.val)
    (RestrictedTensorSimple.transition (Plus A P C) (plusReference A P C) (bad A P C))
    (fun s => stageLift A P C s g) (fun s t hst x => stageLift_transition A P C s t hst g x)
def rawCoreInsertion :
    RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C) →ₗ[ℂ] (Raw A → ℂ) where
  toFun x g := rawCoreValue A P C g x
  map_add' := by intro x y; funext g; exact map_add _ x y
  map_smul' := by intro c x; funext g; exact map_smul _ c x

theorem rawCoreInsertion_stage (s : RestrictedTensorSimple.Level (bad A P C))
    (x : PiTensorProduct ℂ (fun j : s.val => Plus A P C j.val)) (g : Raw A)
    (htail : ∀ v, v ∉ s.val → localValue A P C v (g v) (plusReference A P C v) = reference A P C v) :
    rawCoreInsertion A P C (RestrictedTensorSimple.stageInclusion (Plus A P C)
      (plusReference A P C) (bad A P C) s x) g = rawStageValue A P C s g x := by
  change rawCoreValue A P C g (RestrictedTensorSimple.stageInclusion (Plus A P C)
    (plusReference A P C) (bad A P C) s x) = _
  unfold rawCoreValue RestrictedTensorSimple.stageInclusion
  rw [Module.DirectLimit.lift_of]
  exact rawStageValue_transition A P C s _ (le_expand A P C s g) g (fun v _ hv => htail v hv) x

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarSections.CentralDescent
section






noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField IsDedekindDomain KPGlobalTorusFiniteStages KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
local notation "Places" => KPHilbert.Place

theorem localValue_scalar (v : Places F) (f : Plus A P C v)
 (z : (KPHilbert.Completion F v)ˣ)
 (g : KPLocalCover.CubicGL2Raw F ζ hζ v) :
 localValue A P C v (KPScalarSplitCentral.scalarHom F ζ hζ v z * g) f = localValue A P C v g f := by
 cases v with
 | inr q =>
   change f.val (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (_ * _)) = _
   rw [map_mul]
   have hs : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
     (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) z) = 1 :=
     (QuotientGroup.eq_one_iff _).mpr (MonoidHom.mem_range.mpr ⟨z,rfl⟩)
   rw [hs, one_mul]
   rfl
 | inl w =>
   have he : (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w) z * g).epsilon = g.epsilon := by
     change 1 * g.epsilon * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) _ _ = _
     rw [KPLocalChartTopology.complex_sigmaTwo_eq_one]
     simp
   have hm : complexMatrix A w (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w) z * g) =
     Matrix.GeneralLinearGroup.scalar (Fin 2)
       (Units.map (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
         (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom z) * complexMatrix A w g := by
     unfold complexMatrix
     change Matrix.GeneralLinearGroup.map _ (_ * g.g) = _
     rw [map_mul]
     congr 1
     apply Units.ext
     ext i j
     simp [KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift,
       KPScalarSplitCentral.scalarMatrix, KPLocalCover.sectionMap,
       Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.GeneralLinearGroup.map,
       Matrix.diagonal, Pi.algebraMap_def]
     split_ifs <;> simp
   change (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ _ : ℂ) * f.val _ = _
   rw [he, hm, KPCplxPrincipalSeriesCharts.central_invariance]
   rfl

theorem rawCoreInsertion_congr (g h : Raw A)
    (hlocal : ∀ v f, localValue A P C v (g v) f = localValue A P C v (h v) f)
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C)) :
    rawCoreInsertion A P C x g = rawCoreInsertion A P C x h := by
  let : Nonempty (RestrictedTensorSimple.Level (bad A P C)) := ⟨⟨bad A P C, le_rfl⟩⟩
  induction x using Module.DirectLimit.induction_on with
  | ih s x =>
    obtain ⟨u, hu⟩ := exists_reference_stage A P C g
    let t : RestrictedTensorSimple.Level (bad A P C) := ⟨s.val ∪ u.val,
      s.property.trans Finset.subset_union_left⟩
    have hst : s ≤ t := Finset.subset_union_left
    have htail : ∀ v, v ∉ t.val → localValue A P C v (g v) (plusReference A P C v) = reference A P C v :=
      fun v hv => hu v (fun hvu => hv (Finset.mem_union_right _ hvu))
    have htail' : ∀ v, v ∉ t.val → localValue A P C v (h v) (plusReference A P C v) = reference A P C v :=
      fun v hv => (hlocal v _).symm.trans (htail v hv)
    have heq : RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C)
        (bad A P C) s x = RestrictedTensorSimple.stageInclusion (Plus A P C)
        (plusReference A P C) (bad A P C) t
        (RestrictedTensorSimple.transition (Plus A P C) (plusReference A P C) (bad A P C) s t hst x) :=
      Module.DirectLimit.of_f.symm
    change rawCoreInsertion A P C (RestrictedTensorSimple.stageInclusion _ _ _ s x) g =
      rawCoreInsertion A P C (RestrictedTensorSimple.stageInclusion _ _ _ s x) h
    rw [heq, rawCoreInsertion_stage A P C t _ g htail,
      rawCoreInsertion_stage A P C t _ h htail']
    have hm : (fun j : t.val => localValueMap A P C j.val (g j.val)) =
        (fun j : t.val => localValueMap A P C j.val (h j.val)) := by
      funext j
      ext f
      exact hlocal j.val f
    simp only [rawStageValue, LinearMap.comp_apply, hm]

theorem rawCoreInsertion_scalar (z : KPAdelicCoverRestrictedProduct.Ideles F)
    (g : Raw A) (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C)) :
    rawCoreInsertion A P C x (KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ z * g) =
      rawCoreInsertion A P C x g := by
  apply rawCoreInsertion_congr
  intro v f
  exact localValue_scalar A P C v f _ (g v)

theorem localValue_central (v : Places F) (f : Plus A P C v) (e : rootsOfUnity 3 F)
 (g : KPLocalCover.CubicGL2Raw F ζ hζ v) :
 localValue A P C v (KPLocalCover.centralInjection F ζ hζ v e * g) f =
   (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ e : ℂ) • localValue A P C v g f := by
 cases v with
 | inl w =>
   change (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ _ : ℂ) * f.val _ = _
   have he : (KPLocalCover.centralInjection F ζ hζ (Sum.inl w) e * g).epsilon = e * g.epsilon := by
     change e * g.epsilon * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) 1 g.g = _
     rw [KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one]
   have hm : complexMatrix A w (KPLocalCover.centralInjection F ζ hζ (Sum.inl w) e * g) =
     complexMatrix A w g := by
     unfold complexMatrix
     congr 1
     exact one_mul g.g
   rw [he, hm, map_mul, Units.val_mul]
   exact mul_assoc _ _ _
 | inr q =>
   let S := C.canonical q
   let B := S.openCell (C.polarization q)
   have hv := f.property.1 (S.borel.torus (B.centralTorus e))
     (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g)
   have hs : KPLocalPrincipalSeries.inducingScalar S.borel 0
     (S.borel.torus (B.centralTorus e)) = 1 := by
     simp [KPLocalPrincipalSeries.inducingScalar, KPLocalPrincipalSeries.deltaHalf,
       KPLocalPrincipalSeries.normPower, S.borel.retract_torus, B.central_coordinate,
       KPLocalPrincipalSeries.localAbs_one]
   change f.val (_ * _) = _ at hv
   rw [B.central_eq] at hv
   change f.val _ = KPLocalPrincipalSeries.inducingScalar S.borel 0
     (S.borel.torus (B.centralTorus e)) •
       KPLocalPrincipalSeries.borelAction S.borel (C.polarization q) .plus
         (S.borel.torus (B.centralTorus e)) (f.val _) at hv
   rw [hs, one_smul, B.genuine] at hv
   change f.val (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (_ * _)) = _
   rw [map_mul]
   have heta : B.eta = KPSourceConvention.ordinaryGenuineCharacter F ζ hζ := S.openCell_ordinary (C.polarization q)
   rw [heta] at hv
   exact hv

theorem rawStageValue_centralTuple (s : RestrictedTensorSimple.Level (bad A P C))
    (e : KPAdelicCoverRestrictedProduct.CentralTuples F) (g : Raw A)
    (x : RestrictedTensorSimple.Stage (Plus A P C) s.val) :
    rawStageValue A P C s (KPAdelicCoverRestrictedProduct.centralTupleMap F ζ hζ e * g) x =
      (∏ j : s.val, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (e j.val) : ℂ)) *
        rawStageValue A P C s g x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, smul_eq_mul]
    rw [← mul_left_comm c]
    congr 1
    unfold rawStageValue
    simp only [LinearMap.comp_apply, PiTensorProduct.map_tprod]
    change (rationalEvaluation A) (comparison A P C
      (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ
        (fun j => localValue A P C j.val
          (KPLocalCover.centralInjection F ζ hζ j.val (e j.val) * g j.val) (x j))))) = _
    simp_rw [localValue_central]
    rw [(PiTensorProduct.tprod ℂ).map_smul_univ]
    simp only [map_smul, smul_eq_mul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

theorem rawCoreInsertion_centralTuple
    (e : KPAdelicCoverRestrictedProduct.CentralTuples F) (g : Raw A)
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C)) :
    rawCoreInsertion A P C x (KPAdelicCoverRestrictedProduct.centralTupleMap F ζ hζ e * g) =
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ
        (KPAdelicCoverRestrictedProduct.centralProduct F e) : ℂ) * rawCoreInsertion A P C x g := by
  let : Nonempty (RestrictedTensorSimple.Level (bad A P C)) := ⟨⟨bad A P C, le_rfl⟩⟩
  induction x using Module.DirectLimit.induction_on with
  | ih s x =>
    obtain ⟨u, hu⟩ := exists_reference_stage A P C g
    let E := (KPAdelicCoverRestrictedProduct.centralTuples_finiteSupport F e).toFinset
    let t : RestrictedTensorSimple.Level (bad A P C) := ⟨s.val ∪ u.val ∪ E,
      (s.property.trans Finset.subset_union_left).trans Finset.subset_union_left⟩
    have hst : s ≤ t := Finset.subset_union_left.trans Finset.subset_union_left
    have he : ∀ v, v ∉ t.val → e v = 1 := by
      intro v hv
      by_contra hn
      exact hv (Finset.mem_union_right _ (Set.Finite.mem_toFinset _ |>.mpr hn))
    have ht : ∀ v, v ∉ t.val → localValue A P C v (g v) (plusReference A P C v) = reference A P C v :=
      fun v hv => hu v (fun hvu => hv (Finset.mem_union_left _ (Finset.mem_union_right _ hvu)))
    have ht' : ∀ v, v ∉ t.val → localValue A P C v
        ((KPAdelicCoverRestrictedProduct.centralTupleMap F ζ hζ e * g) v)
        (plusReference A P C v) = reference A P C v := by
      intro v hv
      change localValue A P C v (KPLocalCover.centralInjection F ζ hζ v (e v) * g v) _ = _
      rw [localValue_central, he v hv, map_one, Units.val_one, one_smul]
      exact ht v hv
    have heq : RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C)
        (bad A P C) s x = RestrictedTensorSimple.stageInclusion (Plus A P C)
        (plusReference A P C) (bad A P C) t
        (RestrictedTensorSimple.transition (Plus A P C) (plusReference A P C) (bad A P C) s t hst x) :=
      Module.DirectLimit.of_f.symm
    change rawCoreInsertion A P C (RestrictedTensorSimple.stageInclusion _ _ _ s x) _ =
      _ * rawCoreInsertion A P C (RestrictedTensorSimple.stageInclusion _ _ _ s x) g
    rw [heq, rawCoreInsertion_stage A P C t _ _ ht', rawCoreInsertion_stage A P C t _ g ht,
      rawStageValue_centralTuple]
    congr 1
    change _ = ((KPSourceConvention.ordinaryGenuineCharacter F ζ hζ) (∏ᶠ v, e v) : ℂ)
    rw [finprod_eq_prod_of_mulSupport_subset _ (fun v hv => by
      by_contra hn
      exact hv (he v hn))]
    rw [map_prod]
    exact (Finset.prod_coe_sort t.val (fun v => (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (e v) : ℂ))).trans
      (map_prod (Units.coeHom ℂ) (fun v => KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (e v)) t.val).symm

theorem rawCoreValue_amalgamation_invariant
 (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C))
 (m : KPAdelicCoverRestrictedProduct.M F ζ hζ) (g : Raw A) :
 rawCoreValue A P C (m.val * g) x = rawCoreValue A P C g x := by
 obtain ⟨e, he, hm⟩ := Subgroup.mem_map.mp m.property
 change KPAdelicCoverRestrictedProduct.centralProduct F e = 1 at he
 change rawCoreInsertion A P C x _ = rawCoreInsertion A P C x g
 rw [← hm, rawCoreInsertion_centralTuple, he, map_one, Units.val_one, one_mul]

set_option quotPrecheck false
local notation "Core" => RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C)
local notation "GL" => KPAdelicCoverRestrictedProduct.CubicGL2Adelic F ζ hζ
theorem rawCoreValue_amalgamation_eq (x : Core) (g h : Raw A)
 (he : KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ g =
   KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ h) :
 rawCoreValue A P C g x = rawCoreValue A P C h x := by
 have hm : g⁻¹ * h ∈ KPAdelicCoverRestrictedProduct.M F ζ hζ := QuotientGroup.eq.mp he
 have hc := KPAdelicCoverRestrictedProduct.M_central F ζ hζ hm
 have hh : (⟨g⁻¹ * h, hm⟩ : KPAdelicCoverRestrictedProduct.M F ζ hζ).val * g = h := by
   change (g⁻¹ * h) * g = h
   rw [← Subgroup.mem_center_iff.mp hc g, ← mul_assoc, mul_inv_cancel, one_mul]
 have hi := rawCoreValue_amalgamation_invariant A P C x ⟨_,hm⟩ g
 rw [hh] at hi
 exact hi.symm

def amalgamatedCoreValue (x : Core) : GL → ℂ :=
 Quotient.lift (fun g : Raw A => rawCoreValue A P C g x)
   (fun g h he => rawCoreValue_amalgamation_eq A P C x g h (Quotient.sound he))
@[simp] theorem amalgamatedCoreValue_raw (x : Core) (g : Raw A) :
 amalgamatedCoreValue A P C x (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ g) =
 rawCoreValue A P C g x := rfl

theorem amalgamatedCoreValue_scalar (x : Core)
 (z : KPAdelicCoverRestrictedProduct.Ideles F) (g : GL) :
 amalgamatedCoreValue A P C x (KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ z * g) =
 amalgamatedCoreValue A P C x g := by
 induction g using QuotientGroup.induction_on with
 | H g =>
   change amalgamatedCoreValue A P C x
     (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ z) *
       KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ g) = _
   rw [← map_mul, amalgamatedCoreValue_raw]
   change _ = rawCoreValue A P C g x
   exact rawCoreInsertion_scalar A P C z g x

theorem amalgamatedCoreValue_quotient_eq (x : Core) (g h : GL)
 (he : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ g =
   KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ h) :
 amalgamatedCoreValue A P C x g = amalgamatedCoreValue A P C x h := by
 obtain ⟨z, hz⟩ := QuotientGroup.eq.mp he
 have hc := KPAdelicCoverRestrictedProduct.scalarHom_central F ζ hζ (MonoidHom.mem_range.mpr ⟨z,rfl⟩)
 have hh : KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ z * g = h := by
   rw [← Subgroup.mem_center_iff.mp hc g, hz, ← mul_assoc, mul_inv_cancel, one_mul]
 have hi := amalgamatedCoreValue_scalar A P C x z g
 rw [hh] at hi
 exact hi.symm

def quotientCoreValue (x : Core) : G F ζ hζ → ℂ :=
 Quotient.lift (fun g : GL => amalgamatedCoreValue A P C x g)
   (fun g h he => amalgamatedCoreValue_quotient_eq A P C x g h (Quotient.sound he))
@[simp] theorem quotientCoreValue_raw (x : Core) (g : Raw A) :
 quotientCoreValue A P C x (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
   (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ g)) = rawCoreValue A P C g x := rfl

def quotientCoreEvaluator : Core →ₗ[ℂ] (G F ζ hζ → ℂ) where
 toFun := quotientCoreValue A P C
 map_add' x y := by
   funext g
   induction g using QuotientGroup.induction_on with
   | H g =>
     induction g using QuotientGroup.induction_on with
     | H g => exact map_add (rawCoreValue A P C g) x y
 map_smul' c x := by
   funext g
   induction g using QuotientGroup.induction_on with
   | H g =>
     induction g using QuotientGroup.induction_on with
     | H g => exact map_smul (rawCoreValue A P C g) c x

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Scattering.RationalFiberSlices
section






noncomputable section
open scoped Classical NumberField BigOperators
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLocalExceptionalConstruction KPLocalPrincipalSeries
open KPRankOneShellRepair KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def rationalSlotContraction (s : RestrictedTensorSimple.Level (bad A P C))
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (v : ∀ j : s.val, Fiber A P C j.val) :
    LocalFiber F ζ hζ P C q →ₗ[ℂ] ℂ :=
  ((rationalEvaluation A).comp ((comparison A P C).comp
    (RestrictedTensorSimple.stageInclusion _ _ _ s))).comp
      ((PiTensorProduct.tprod ℂ).toLinearMap v ⟨Sum.inr q,hq⟩)

@[simp] theorem rationalSlotContraction_apply
    (s : RestrictedTensorSimple.Level (bad A P C)) (q : KPFinitePlace F)
    (hq : Sum.inr q ∈ s.val) (v : ∀ j : s.val, Fiber A P C j.val)
    (w : LocalFiber F ζ hζ P C q) :
    rationalSlotContraction A P C s q hq v w =
      (comparison A P C (RestrictedTensorSimple.stageInclusion _ _ _ s
        (PiTensorProduct.tprod ℂ (Function.update v ⟨Sum.inr q,hq⟩ w)))).val.val 1 := rfl

def rationalScatteringSlice (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g : Raw A)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val) (y : q.adicCompletion F) : ℂ :=
  rationalSlotContraction A P C s q hq
    (fun j => localValue A P C j.val (g j.val) (x j))
    ((x ⟨Sum.inr q,hq⟩).val ((C.canonical q).borel.liftedW⁻¹ *
      (C.canonical q).borel.upperRoot (Multiplicative.ofAdd y) *
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (g (Sum.inr q))))

def finiteScatteringRaw (q : KPFinitePlace F) (y : q.adicCompletion F) :
    KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q) :=
  (KPRankOneOpenCellKernel.signedWeylRaw F ζ hζ q)⁻¹ *
    KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) y

theorem finiteScatteringRaw_quotient (q : KPFinitePlace F) (y : q.adicCompletion F) :
    KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (finiteScatteringRaw A q y) =
      (C.canonical q).borel.liftedW⁻¹ *
        (C.canonical q).borel.upperRoot (Multiplicative.ofAdd y) := by
  rw [finiteScatteringRaw, map_mul, map_inv,
    (C.canonical q).openCell (C.polarization q) |>.weyl_eq,
    (C.canonical q).openCell (C.polarization q) |>.upper_eq]
  rfl

theorem rawStageInsertion_scattering
    (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g : Raw A)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val) (y : q.adicCompletion F) :
    rawStageInsertion A P C s (PiTensorProduct.tprod ℂ x)
      (localToRestricted F ζ hζ (Sum.inr q) (finiteScatteringRaw A q y) * g) =
      rationalScatteringSlice A P C s x g q hq y := by
  rw [rawStageInsertion_pure]
  unfold rationalScatteringSlice
  rw [rationalSlotContraction_apply]
  have he : (fun j : s.val => localValue A P C j.val
      ((localToRestricted F ζ hζ (Sum.inr q) (finiteScatteringRaw A q y) * g) j.val) (x j)) =
      Function.update (fun j : s.val => localValue A P C j.val (g j.val) (x j))
        ⟨Sum.inr q,hq⟩ ((x ⟨Sum.inr q,hq⟩).val ((C.canonical q).borel.liftedW⁻¹ *
          (C.canonical q).borel.upperRoot (Multiplicative.ofAdd y) *
          KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (g (Sum.inr q)))) := by
    funext j
    by_cases hj : j.val = Sum.inr q
    · have hji : j = ⟨Sum.inr q,hq⟩ := Subtype.ext hj
      subst j
      rw [Function.update_self]
      simp only [RestrictedProduct.mul_apply, localToRestricted,
        RestrictedProduct.mulSingleMonoidHom_apply,
        RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_same]
      change (x ⟨Sum.inr q,hq⟩).val
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (_ * _)) = _
      rw [map_mul, finiteScatteringRaw_quotient]
    · rw [Function.update_of_ne (fun h => hj (congrArg Subtype.val h))]
      simp only [RestrictedProduct.mul_apply, localToRestricted,
        RestrictedProduct.mulSingleMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply,
        Pi.mulSingle_eq_of_ne hj, one_mul]
  exact congrArg (fun v => (comparison A P C
    (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ v))).val.val 1) he

theorem finiteScatteringRaw_tail
    (s : RestrictedTensorSimple.Level (bad A P C)) (g : Raw A)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (hg : ∀ v, v ∉ s.val → localValue A P C v (g v) (plusReference A P C v) = reference A P C v)
    (y : q.adicCompletion F) :
    ∀ v, v ∉ s.val → localValue A P C v
      ((localToRestricted F ζ hζ (Sum.inr q) (finiteScatteringRaw A q y) * g) v)
      (plusReference A P C v) = reference A P C v := by
  intro v hv
  have hne : v ≠ Sum.inr q := fun h => hv (h ▸ hq)
  simpa only [RestrictedProduct.mul_apply, localToRestricted,
    RestrictedProduct.mulSingleMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply,
    Pi.mulSingle_eq_of_ne hne, one_mul] using hg v hv

theorem rawCoreInsertion_scattering_stage
    (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g : Raw A)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (hg : ∀ v, v ∉ s.val → localValue A P C v (g v) (plusReference A P C v) = reference A P C v)
    (y : q.adicCompletion F) :
    rawCoreInsertion A P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ x))
      (localToRestricted F ζ hζ (Sum.inr q) (finiteScatteringRaw A q y) * g) =
      rationalScatteringSlice A P C s x g q hq y := by
  exact (rawCoreInsertion_stage A P C s _ _
    (finiteScatteringRaw_tail A P C s g q hq hg y)).trans
      (rawStageInsertion_scattering A P C s x g q hq y)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.TensorProducts.ZeroReferenceLimit
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.FourierContinuation.TensorActionSource
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

 def primeAbove {F : Type} [Field F] [NumberField F] (p : Nat.Primes) :
    HeightOneSpectrum (𝓞 F) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  let P : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  letI : P.IsPrime := inferInstanceAs (Ideal.span {(p.val : ℤ)}).IsPrime
  let Q := Classical.choice (Ideal.nonempty_primesOver (S := 𝓞 F) P)
  refine ⟨Q.val, Q.property.1, ?_⟩
  intro hQ
  have he := Q.property.2.over
  rw [hQ, Ideal.under_bot] at he
  have hp0 := Ideal.span_singleton_eq_bot.mp he
  exact (by exact_mod_cast p.property.ne_zero : (p.val : ℤ) ≠ 0) hp0

private theorem primeAbove_under {F : Type} [Field F] [NumberField F] (p : Nat.Primes) :
    Ideal.under ℤ (primeAbove (F := F) p).asIdeal = Ideal.span {(p.val : ℤ)} := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  exact (Classical.choice (Ideal.nonempty_primesOver (S := 𝓞 F)
    (Ideal.span {(p.val : ℤ)}))).property.2.over.symm

theorem finitePlaces_infinite (F : Type) [Field F] [NumberField F] :
    Infinite (KPFinitePlace F) := by
  apply Infinite.of_injective (primeAbove (F := F))
  intro p q hpq
  have he := congrArg (fun P : HeightOneSpectrum (𝓞 F) => Ideal.under ℤ P.asIdeal) hpq
  rw [primeAbove_under, primeAbove_under] at he
  apply Subtype.ext
  exact Int.associated_iff_natAbs.mp (Ideal.span_singleton_eq_span_singleton.mp he)

theorem zeroReferenceCore_subsingleton {J : Type*} [Infinite J]
    (V : J → Type*) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (E : Finset J) : Subsingleton (RestrictedTensorSimple.Core V (fun _ => 0) E) := by
  suffices h : ∀ z : RestrictedTensorSimple.Core V (fun _ => 0) E, z = 0 from
    ⟨fun x y => (h x).trans (h y).symm⟩
  intro z
  letI : Nonempty (RestrictedTensorSimple.Level E) := ⟨⟨E, le_rfl⟩⟩
  obtain ⟨s, x, rfl⟩ := Module.DirectLimit.exists_of z
  have hex : ∃ j : J, j ∉ s.val := by
    by_contra h
    have hall : ∀ j : J, j ∈ s.val := by simpa using h
    have hf : (Set.univ : Set J).Finite :=
      s.val.finite_toSet.subset (fun j _ => hall j)
    exact Set.infinite_univ hf
  obtain ⟨j, hj⟩ := hex
  let t : RestrictedTensorSimple.Level E :=
    ⟨insert j s.val, s.property.trans (Finset.subset_insert j s.val)⟩
  have hst : s ≤ t := Finset.subset_insert j s.val
  have ht : RestrictedTensorSimple.transition V (fun _ => 0) E s t hst = 0 := by
    apply PiTensorProduct.ext
    ext u
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply]
    rw [RestrictedTensorSimple.transition, RestrictedTensorSimple.insert_pure]
    have hu : (fun k : t.val => if h : (k : J) ∈ s.val then u ⟨k, h⟩ else (0 : V k))
        ⟨j, Finset.mem_insert_self _ _⟩ = 0 := by simp [hj]
    exact (PiTensorProduct.tprod ℂ).map_coord_zero ⟨j, Finset.mem_insert_self _ _⟩ hu
  change RestrictedTensorSimple.stageInclusion V (fun _ => 0) E s x = 0
  have hm : RestrictedTensorSimple.stageInclusion V (fun _ => 0) E t
      (RestrictedTensorSimple.transition V (fun _ => 0) E s t hst x) =
      RestrictedTensorSimple.stageInclusion V (fun _ => 0) E s x := Module.DirectLimit.of_f
  rw [← hm, ht, LinearMap.zero_apply, map_zero]

end DedekindZetaZeroFree.FourierContinuation.TensorActionSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Scattering.TraceHaarContraction
section







noncomputable section
open scoped Classical NumberField BigOperators
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLocalExceptionalConstruction KPRankOneShellRepair
open KPAdelicCoverRestrictedProduct MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

include P C in

theorem traceHaar_eq_smul_unit (q : KPFinitePlace F)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (q.adicCompletion F)).integer : Set _) = 1) :
    N.finiteHaar q = ENNReal.ofReal (PoissonS.integerVolume F q) • μ :=
  FourierContinuation.finiteHaar_transport N q ⟨C.canonical q, μ, hμ⟩

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.TensorProducts.ZeroSourceActions
section







noncomputable section
open scoped Classical NumberField Topology TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.TensorActionSource
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

def zeroFlat (Q : AdmissibleFlatSources R) :
    KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 Q.K := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
  · intro s
    refine ⟨⟨continuous_const, fun _ => contDiffOn_const, Q.level, ?_⟩, ?_⟩
    · intros; rfl
    · intros; simp
  · intros; simp
  · refine ⟨⊥, inferInstance, Submodule.zero_mem _, ?_⟩
    intro k v hv
    have hv0 : v = 0 := by simpa using hv
    subst v
    exact Submodule.zero_mem _

def zeroSources (Q : AdmissibleFlatSources R) : AdmissibleFlatSources R where
  K := Q.K
  iwasawa := Q.iwasawa
  flat := fun _ => zeroFlat Q
  finite_companions := Q.finite_companions
  level := Q.level
  common_level := by intros; rfl
  ordinary := by intros; simp [zeroFlat]
  exterior_spherical := by intros; rfl
  dq := Q.dq
  quotientHaar := Q.quotientHaar
  probability := Q.probability

def zeroRealization (Q : AdmissibleFlatSources R) (T : Realization R Q) :
    Realization R (zeroSources Q) where
  E := fun _ _ => 0
  meromorphic := by intros; exact analyticOnNhd_const.meromorphicOn
  chamber := by intros; simp [KPLiteralRaw.eisenstein, zeroSources, zeroFlat]
  radius := T.radius
  radius_pos := T.radius_pos
  disc_domain := T.disc_domain
  cleared := fun _ _ => 0
  clears := by intros; simp
  smooth := by
    intros
    exact ⟨continuous_const, fun _ => contDiffOn_const, Q.level, by intros; rfl⟩
  common_cleared_level := by intros; rfl
  analytic := by intros; exact analyticOnNhd_const
  coefficients := fun _ _ => 0
  coefficients_smooth := by
    intros
    exact ⟨continuous_const, fun _ => contDiffOn_const, Q.level, by intros; rfl⟩
  compact_smooth_taylor := by
    intro v g m C hC hsub r hr hrR ε hε
    refine ⟨0, ?_⟩
    intro M hM s hs x hx
    simpa using hε
  automorphic := by
    intro v
    refine ⟨⟨continuous_const, fun _ => contDiffOn_const, Q.level, by intros; rfl⟩, ?_, ?_⟩
    · intros; rfl
    · intros; simp

def zeroTensorActions (D : TensorHC R N) : TensorActions R N := by
  letI : Infinite (KPFinitePlace F) := finitePlaces_infinite F
  letI : Infinite (KPHilbert.Place F) := Infinite.of_injective
    (Sum.inr : KPFinitePlace F → KPHilbert.Place F) Sum.inr_injective
  letI : Subsingleton (RestrictedTensorSimple.Core (actualLocal R D.finiteData)
    (fun _ => 0) D.bad) := zeroReferenceCore_subsingleton _ _
  refine {
    aligned := D.aligned
    transport := D.transport
    transport_exact := D.transport_exact
    sources := zeroSources D.sources
    realization := zeroRealization D.sources D.realization
    finiteData := D.finiteData
    references := fun _ => 0
    bad := D.bad
    bad_exact := D.bad_exact
    scalarSlot := D.scalarSlot
    coreMap := 0
    selected := fun _ => 0
    selected_eq := ?_
    selected_frozen_stage := ?_
    core_injective := ?_
    regular := ?_
    generated := ?_
    finite_intertwining := ?_
    complex_intertwining := ?_ }
  · intro v; rfl
  · intro v
    refine ⟨⟨D.bad, le_rfl⟩, fun _ => 0, rfl, ?_⟩
    exact Subsingleton.elim _ _
  · intro x y _; exact Subsingleton.elim _ _
  · intro x; exact Submodule.zero_mem _
  · intro x; exact Submodule.zero_mem _
  · intros; rfl
  · intros; rfl

theorem tensorActions_nonempty (prior : Nonempty (TensorHC R N)) :
    Nonempty (TensorActions R N) := by
  obtain ⟨D⟩ := prior
  exact ⟨zeroTensorActions D⟩

end DedekindZetaZeroFree.FourierContinuation.TensorActionSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.HarishChandra.ZeroTensorModule
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.TensorHCSource
open MomentSources TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

def zeroTensorHC (D : TensorSeed R N) : TensorHC R N := by
  letI : Infinite (KPFinitePlace F) := finitePlaces_infinite F
  letI : Infinite (KPHilbert.Place F) := Infinite.of_injective
    (Sum.inr : KPFinitePlace F → KPHilbert.Place F) Sum.inr_injective
  letI : Subsingleton (RestrictedTensorSimple.Core (actualLocal R D.finiteData)
    (fun _ => 0) D.bad) := zeroReferenceCore_subsingleton _ _
  refine {
    aligned := D.aligned
    transport := D.transport
    transport_exact := D.transport_exact
    sources := zeroSources D.sources
    realization := zeroRealization D.sources D.realization
    finiteData := D.finiteData
    references := fun _ => 0
    bad := D.bad
    bad_exact := D.bad_exact
    scalarSlot := D.scalarSlot
    coreMap := 0
    selected := fun _ => 0
    selected_eq := ?_
    selected_frozen_stage := ?_
    core_injective := ?_
    regular := ?_
    generated := ?_ }
  · intro v; rfl
  · intro v
    refine ⟨⟨D.bad, le_rfl⟩, fun _ => 0, rfl, ?_⟩
    exact Subsingleton.elim _ _
  · intro x y _; exact Subsingleton.elim _ _
  · intro x; exact Submodule.zero_mem _
  · intro x; exact Submodule.zero_mem _

theorem tensorHC_nonempty (prior : Nonempty (TensorSeed R N)) :
    Nonempty (TensorHC R N) := by
  obtain ⟨D⟩ := prior
  exact ⟨zeroTensorHC D⟩

end DedekindZetaZeroFree.FourierContinuation.TensorHCSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.TensorRealization.LocalAndSU2Actions
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem tensorActions_nonempty
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (prior : Nonempty (TensorHC R N)) :
    Nonempty (TensorActions R N) := by
  exact TensorActionSource.tensorActions_nonempty prior
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.TensorRealization.HarishChandraHeckeGeneration
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem tensorHC_nonempty
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (prior : Nonempty (TensorSeed R N)) :
    Nonempty (TensorHC R N) := by
  exact TensorHCSource.tensorHC_nonempty prior
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.ReferenceTensorEvaluation
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
local notation "KPFinitePlace" F => HeightOneSpectrum (𝓞 F)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.EisensteinReferenceSections.TorusReference
open KPGlobalTorusFiniteStages
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)

theorem localReference_one (q : KPFinitePlace F) :
    (localReference F ζ hζ P C q).val 1 = 1 := by
  simp only [localReference, map_one]
  simp only [Subgroup.one_mem, dite_true]
  change (((C.polarization q).ωL 1 : ℂˣ) : ℂ) = 1
  rw [map_one, Units.val_one]

theorem localUntwistedEvaluation_reference_one (q : KPFinitePlace F) :
    localUntwistedEvaluation F ζ hζ P C q (localReference F ζ hζ P C q) 1 = 1 := by
  unfold localUntwistedEvaluation
  rw [localReference_one, map_one]
  simp [KPGlobalCenterRationalCharacter.localAbs]

def finiteReference (T : Finset (KPFinitePlace F)) (hT : C.exceptional ⊆ T) :
    KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ (productModel F ζ hζ P) :=
  finiteTensorRealization F ζ hζ P C T hT
    (PiTensorProduct.tprod ℂ (fun q : T => localReference F ζ hζ P C q.val))

theorem finiteReference_one (T : Finset (KPFinitePlace F)) (hT : C.exceptional ⊆ T) :
    (finiteReference F ζ hζ P C T hT).val.val 1 = 1 := by
  have he := finiteTensorRealization_formula F ζ hζ P C T hT
    (fun q : T => localReference F ζ hζ P C q.val)
    1 (fun _ => 1) 1 (by intro w; rfl) (by intro q; simp) (by simp)
  change (finiteReference F ζ hζ P C T hT).val.val 1 = _ at he
  rw [he]
  have hvalues : (fun q : KPFinitePlace F => localUntwistedEvaluation F ζ hζ P C q
      (if h : q ∈ T then localReference F ζ hζ P C q else localReference F ζ hζ P C q) 1) =
      fun _ => (1 : ℂ) := by
    funext q
    simp only [dite_eq_ite, ite_self]
    exact localUntwistedEvaluation_reference_one F ζ hζ P C q
  rw [hvalues]
  exact finprod_one

end DedekindZetaZeroFree.EisensteinReferenceSections.TorusReference

end

section

noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
local notation "KPFinitePlace" F => HeightOneSpectrum (𝓞 F)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.EisensteinReferenceSections.TorusReference
open KPGlobalTorusFiniteStages
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)

theorem localReference_ne_zero (q : KPFinitePlace F) :
    localReference F ζ hζ P C q ≠ 0 := by
  intro h
  have he := congrArg (fun v : LocalFiber F ζ hζ P C q => v.val 1) h
  rw [localReference_one] at he
  exact one_ne_zero he

end DedekindZetaZeroFree.EisensteinReferenceSections.TorusReference

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.TensorProducts.IntegralQuotientActions
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.TensorActionSource
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (M : ∀ q, LocalImageData R q)

abbrev plusLocal : KPHilbert.Place F → Type
  | Sum.inl _ => KPLiteralTensor.harmonicPlus
  | Sum.inr q => KPLocalPrincipalSeries.sectionSpace (M q).inducing.borel
      (M q).inducing.polarization .plus 0

instance plusLocalAdd (p : KPHilbert.Place F) : AddCommGroup (plusLocal R M p) := by
  cases p <;> infer_instance
instance plusLocalModule (p : KPHilbert.Place F) : Module ℂ (plusLocal R M p) := by
  cases p <;> infer_instance

def finiteSourceQuotient (q : KPFinitePlace F) :
    plusLocal R M (Sum.inr q) →ₗ[ℂ] actualLocal R M (Sum.inr q) :=
  (KPRankOneShellRepair.actualCanonicalForwardMap F R.A.zeta12 R.A.primitive_zeta12
    q (M q).inducing (M q).inducing.polarization (M q).haar (M q).haar_integer).toLinearMap.rangeRestrict

theorem finiteSourceQuotient_surjective (q : KPFinitePlace F) :
    Function.Surjective (finiteSourceQuotient R M q) := by
  rintro ⟨f, x, rfl⟩
  exact ⟨x, rfl⟩

def sourceQuotient (p : KPHilbert.Place F) : plusLocal R M p →ₗ[ℂ] actualLocal R M p := by
  cases p with
  | inl w => exact KPLiteralTensor.harmonicQuotient
  | inr q => exact finiteSourceQuotient R M q

theorem sourceQuotient_surjective (p : KPHilbert.Place F) :
    Function.Surjective (sourceQuotient R M p) := by
  cases p with
  | inl w => exact KPLiteralTensor.harmonicQuotient_surjective
  | inr q => exact finiteSourceQuotient_surjective R M q

def sourceStageQuotient (s : Finset (KPHilbert.Place F)) :
    RestrictedTensorSimple.Stage (plusLocal R M) s →ₗ[ℂ]
      RestrictedTensorSimple.Stage (actualLocal R M) s :=
  PiTensorProduct.map (fun p : s => sourceQuotient R M p)

theorem sourceStageQuotient_surjective (s : Finset (KPHilbert.Place F)) :
    Function.Surjective (sourceStageQuotient R M s) := by
  intro y
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
      choose z hz using fun p : s => sourceQuotient_surjective R M p (x p)
      refine ⟨c • PiTensorProduct.tprod ℂ z, ?_⟩
      simp only [sourceStageQuotient, map_smul, PiTensorProduct.map_tprod]
      rw [show (fun p : s => sourceQuotient R M p (z p)) = x from funext hz]
  | add x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, map_add _ _ _⟩

theorem harmonicSource_compact_mem (k : KPCplxCharacterHaar.ComplexSU2)
    (x : KPLiteralTensor.harmonicPlus) :
    KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.positiveParameter
      (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k)) x.val ∈
      KPLiteralTensor.harmonicPlus := by
  let a := Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k)
  have ha : a ∈ KPCplxPrincipalSeriesCharts.compactSubgroup := ⟨k, rfl⟩
  apply Submodule.iSup_induction
    (fun l : ℕ => KPCplxIntertwinerEigenvalues.harmonicKType
      KPCplxPrincipalSeriesCharts.positiveParameter l) x.property
    (motive := fun y => KPCplxPrincipalSeriesCharts.pi
      KPCplxPrincipalSeriesCharts.positiveParameter a y ∈ KPLiteralTensor.harmonicPlus)
  · intro l y hy
    exact Submodule.mem_iSup_of_mem l
      ((KPCplxIntertwinerEigenvalues.harmonicKType_multiplicity_one
        KPCplxPrincipalSeriesCharts.positiveParameter l).1 ⟨a, ha⟩ y hy)
  · rw [KPGlobalResidualConstruction.pi_zero]
    exact Submodule.zero_mem _
  · intro y z hy hz
    rw [KPGlobalResidualConstruction.pi_add]
    exact Submodule.add_mem _ hy hz

def harmonicSourceAction (k : KPCplxCharacterHaar.ComplexSU2) :
    KPLiteralTensor.harmonicPlus →ₗ[ℂ] KPLiteralTensor.harmonicPlus where
  toFun x := ⟨KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.positiveParameter
    (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k)) x.val,
    harmonicSource_compact_mem k x⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Submodule.coe_add]
    exact KPGlobalResidualConstruction.pi_add _ _ _ _
  map_smul' c x := by
    apply Subtype.ext
    simp only [SetLike.val_smul, RingHom.id_apply]
    exact KPGlobalResidualConstruction.pi_smul _ _ _ _

theorem harmonicSourceQuotient_intertwines (k : KPCplxCharacterHaar.ComplexSU2)
    (x : KPLiteralTensor.harmonicPlus) :
    KPLiteralTensor.harmonicQuotient (harmonicSourceAction k x) =
      KPGlobalResidualConstruction.complexCoreSU2Action k
        (KPLiteralTensor.harmonicQuotient x) := by
  apply Subtype.ext
  simp only [KPLiteralTensor.harmonicQuotient_val]
  change KPCplxIntertwinerEigenvalues.standardIntertwiner (1 : ℂˣ)
      (KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.positiveParameter
        (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k)) x.val) =
    KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.negativeParameter
      (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k))
      (KPCplxIntertwinerEigenvalues.standardIntertwiner (1 : ℂˣ) x.val)
  exact KPCplxIntertwinerEigenvalues.standardIntertwiner_equivariant (1 : ℂˣ) _ x.val

end DedekindZetaZeroFree.FourierContinuation.TensorActionSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RationalPeriodization.SphericalReferences
section







noncomputable section
open scoped Classical NumberField
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPLocalGoodSphericalImage
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

theorem value_one_fixed (q : KPFinitePlace F)
    (f : plusLocal R (imageData R N P C) (Sum.inr q))
    (hf : f ∈ fixedSubmodule (IPlus (C.canonical q).borel (C.polarization q))
      (C.canonical q).iwasawa.compact.toOpenSubgroup) :
    f.val 1 ∈ fixedSubmodule (tau (C.polarization q))
      (compactTorus (C.canonical q).borel (C.canonical q).iwasawa) := by
  intro j
  have hj : ((C.canonical q).borel.torus j.val :
      KPLocalExceptionalConstruction.ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) ∈
      (C.canonical q).iwasawa.compact.toOpenSubgroup := j.property
  have hfix := congrArg (fun u : plusLocal R (imageData R N P C) (Sum.inr q) => u.val 1)
    (hf ⟨(C.canonical q).borel.torus j.val, hj⟩)
  have hcov := f.property.1 ((C.canonical q).borel.torus j.val) 1
  have hs : inducingScalar (C.canonical q).borel 0 ((C.canonical q).borel.torus j.val) = 1 := by
    simp [inducingScalar, deltaHalf, normPower, (C.canonical q).iwasawa.intersection_norm _ hj]
  change f.val (1 * (C.canonical q).borel.torus j.val) = f.val 1 at hfix
  rw [mul_one] at hcov
  rw [one_mul] at hfix
  change f.val ((C.canonical q).borel.torus j.val) =
    inducingScalar (C.canonical q).borel 0 ((C.canonical q).borel.torus j.val) •
      tau (C.polarization q) ((C.canonical q).borel.retract
        ((C.canonical q).borel.torus j.val)) (f.val 1) at hcov
  rw [hs, one_smul, (C.canonical q).borel.retract_torus] at hcov
  exact hcov.symm.trans hfix

theorem normalized_section (q : KPFinitePlace F) (hq : q ∉ C.exceptional) :
    ∃ f : plusLocal R (imageData R N P C) (Sum.inr q),
      f ∈ fixedSubmodule (IPlus (C.canonical q).borel (C.polarization q))
        (C.canonical q).iwasawa.compact.toOpenSubgroup ∧
      f.val 1 = localReference F R.A.zeta12 R.A.primitive_zeta12 P C q := by
  obtain ⟨f, hf, _⟩ := normalized_plus_spherical_vector (C.canonical q).borel
    (C.polarization q) (C.canonical q).iwasawa (C.unramified q hq)
  exact ⟨f, hf.1,
    (referenceGoodSpherical F R.A.zeta12 R.A.primitive_zeta12 P C q hq).2.2
      (f.val 1) (value_one_fixed R N P C q f hf.1) hf.2⟩

def plusReference : ∀ p, plusLocal R (imageData R N P C) p
  | Sum.inl _ => ⟨KPCplxPrincipalSeriesCharts.sphericalSection
      KPCplxPrincipalSeriesCharts.positiveParameter, by
      apply le_iSup (KPCplxIntertwinerEigenvalues.harmonicKType
        KPCplxPrincipalSeriesCharts.positiveParameter) 0
      rw [KPCplxIntertwinerEigenvalues.harmonicKType_zero_eq_span]
      exact Submodule.subset_span (Set.mem_singleton _)⟩
  | Sum.inr q => if hq : q ∉ C.exceptional then (normalized_section R N P C q hq).choose else 0

theorem finite_not_bad (q : KPFinitePlace F) (hq : Sum.inr q ∉ bad R P C) :
    q ∉ C.exceptional := by
  intro h
  exact hq (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.finite_mem_badSet
    F R.A.zeta12 R.A.primitive_zeta12 P C q h)

theorem plusReference_one (q : KPFinitePlace F) (hq : Sum.inr q ∉ bad R P C) :
    (plusReference R N P C (Sum.inr q)).val 1 = reference R P C (Sum.inr q) := by
  rw [plusReference, dif_pos (finite_not_bad R P C q hq)]
  exact (normalized_section R N P C q (finite_not_bad R P C q hq)).choose_spec.2

def tame (q : KPFinitePlace F) (hq : Sum.inr q ∉ bad R P C) :
    ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3 :=
  (C.actual_compact q (finite_not_bad R P C q hq)).choose

theorem plusReference_spherical (q : KPFinitePlace F)
    (hq : Sum.inr q ∉ bad R P C) (k : KPTameCompact.K0 F q) :
    IPlus (imageData R N P C q).inducing.borel (imageData R N P C q).inducing.polarization
      (KPLocalExceptionalConstruction.actualGoodCompactSplit F R.A.zeta12 R.A.primitive_zeta12
        q (tame R P C q hq) k) (plusReference R N P C (Sum.inr q)) =
      plusReference R N P C (Sum.inr q) := by
  have hc := (C.actual_compact q (finite_not_bad R P C q hq)).choose_spec
  have hk : KPLocalExceptionalConstruction.actualGoodCompactSplit F R.A.zeta12
      R.A.primitive_zeta12 q (tame R P C q hq) k ∈
      (C.canonical q).iwasawa.compact.toOpenSubgroup := by
    change _ ∈ ((C.canonical q).iwasawa.compact.toOpenSubgroup :
      Subgroup (KPLocalExceptionalConstruction.ActualCover F R.A.zeta12 R.A.primitive_zeta12 q))
    rw [hc]
    exact MonoidHom.mem_range.mpr ⟨k, rfl⟩
  rw [plusReference, dif_pos (finite_not_bad R P C q hq)]
  exact (normalized_section R N P C q (finite_not_bad R P C q hq)).choose_spec.1 ⟨_, hk⟩

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.TensorProducts.ProductCompactCovariance
section







noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.TensorActionSource
open KPGlobalResidualConstruction KPActualReflectionData.LiteralProductEvaluator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)

def literalLocalCompact (w : NumberField.InfinitePlace F)
    (k : KPCplxCharacterHaar.ComplexSU2) :
    KPLocalCover.CubicGL2Raw F A.zeta12 A.primitive_zeta12 (Sum.inl w) :=
  KPLocalCover.sectionMap F A.zeta12 A.primitive_zeta12 (Sum.inl w)
    (Matrix.GeneralLinearGroup.map
      (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F A.zeta12 A.primitive_zeta12 w)).symm.toRingHom
      (KPCplxCharacterHaar.complexSU2Embedding k))

theorem literalLocalCompact_global (w : NumberField.InfinitePlace F)
    (k : KPCplxCharacterHaar.ComplexSU2) :
    KPAdelicCoverRestrictedProduct.scalarQuotient F A.zeta12 A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.localInjection F A.zeta12 A.primitive_zeta12
        (Sum.inl w) (literalLocalCompact A w k)) =
    complexCompactLift F A.zeta12 A.primitive_zeta12 w k := rfl

theorem complexMatrix_literalLocalCompact (w : NumberField.InfinitePlace F)
    (k : KPCplxCharacterHaar.ComplexSU2) :
    complexMatrix A w (literalLocalCompact A w k) =
      KPCplxCharacterHaar.complexSU2Embedding k := by
  unfold complexMatrix literalLocalCompact
  change Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _ _) = _
  apply Units.ext
  ext i j
  simp [Matrix.GeneralLinearGroup.map]

theorem literalLocalValue_compact
    (w : NumberField.InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
    (x : KPLiteralTensor.harmonicPlus)
    (g : KPLocalCover.CubicGL2Raw F A.zeta12 A.primitive_zeta12 (Sum.inl w)) :
    (KPSourceConvention.ordinaryGenuineCharacter F A.zeta12 A.primitive_zeta12
      g.epsilon : ℂ) * (harmonicSourceAction k x).val (complexMatrix A w g) =
    (KPSourceConvention.ordinaryGenuineCharacter F A.zeta12 A.primitive_zeta12
      (g * literalLocalCompact A w k).epsilon : ℂ) *
        x.val (complexMatrix A w (g * literalLocalCompact A w k)) := by
  have he : (g * literalLocalCompact A w k).epsilon = g.epsilon := by
    change g.epsilon * 1 * KPLocalCover.sigmaTwo F A.zeta12 A.primitive_zeta12 (Sum.inl w) g.g
      (literalLocalCompact A w k).g = _
    rw [KPLocalChartTopology.complex_sigmaTwo_eq_one]
    simp
  have hm : complexMatrix A w (g * literalLocalCompact A w k) =
      complexMatrix A w g * KPCplxCharacterHaar.complexSU2Embedding k := by
    unfold complexMatrix
    change Matrix.GeneralLinearGroup.map _ (g.g * (literalLocalCompact A w k).g) = _
    rw [map_mul]
    exact congrArg (Matrix.GeneralLinearGroup.map _ g.g * ·)
      (complexMatrix_literalLocalCompact A w k)
  rw [he, hm]
  rfl

end DedekindZetaZeroFree.FourierContinuation.TensorActionSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RationalPeriodization.RestrictedTensorVectors
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

abbrev Raw := KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12
abbrev Plus := plusLocal R (imageData R N P C)
abbrev PlusCore := RestrictedTensorSimple.Core (Plus R N P C)
  (plusReference R N P C) (bad R P C)
abbrev FiberCore := RestrictedTensorSimple.Core (Fiber R P C) (reference R P C) (bad R P C)

def complexMatrix (w : InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)) :
    KPCplxCharacterHaar.ComplexGL2 :=
  Matrix.GeneralLinearGroup.map
    (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).toRingHom g.g

def localValue : ∀ p, KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p →
    Plus R N P C p →ₗ[ℂ] Fiber R P C p
  | Sum.inl w, g =>
    { toFun := fun f => (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
        R.A.primitive_zeta12 g.epsilon : ℂ) * f.val
          (complexMatrix R w g)
      map_add' := by intros; exact mul_add _ _ _
      map_smul' := by intros; exact mul_left_comm _ _ _ }
  | Sum.inr q, g =>
    { toFun := fun f => f.val (KPPGLLocalCover.coverQuotient F R.A.zeta12
        R.A.primitive_zeta12 (Sum.inr q) g)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem reference_value_good_compact (q : KPFinitePlace F)
    (hq : Sum.inr q ∉ bad R P C) (k : KPTameCompact.K0 F q) :
    localValue R N P C (Sum.inr q)
      (KPGoodCompactSplitting.kStar F R.A.zeta12 R.A.primitive_zeta12 q
        (tame R P C q hq) k) (plusReference R N P C (Sum.inr q)) =
      reference R P C (Sum.inr q) := by
  have h := congrArg (fun f : Plus R N P C (Sum.inr q) => f.val 1)
    (plusReference_spherical R N P C q hq k)
  change (plusReference R N P C (Sum.inr q)).val
    (1 * KPLocalExceptionalConstruction.actualGoodCompactSplit F R.A.zeta12
      R.A.primitive_zeta12 q (tame R P C q hq) k) = _ at h
  simpa only [localValue, LinearMap.coe_mk, AddHom.coe_mk, one_mul,
    KPLocalExceptionalConstruction.actualGoodCompactSplit, MonoidHom.comp_apply,
    plusReference_one R N P C q hq] using h

theorem arch_bad (w : InfinitePlace F) : Sum.inl w ∈ bad R P C := by
  simp [bad, PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.badSet]

theorem exists_reference_stage (g : Raw R) :
    ∃ s : RestrictedTensorSimple.Level (bad R P C), ∀ p, p ∉ s.val →
      localValue R N P C p (g p) (plusReference R N P C p) = reference R P C p := by
  let E : Finset (KPHilbert.Place F) :=
    (KPAdelicCoverRestrictedProduct.bad_finite F).toFinset.image Sum.inr
  let Gbad : Finset (KPHilbert.Place F) :=
    (Filter.eventually_cofinite.mp g.eventually).toFinset
  let s : RestrictedTensorSimple.Level (bad R P C) := ⟨bad R P C ∪ E ∪ Gbad, by simp⟩
  refine ⟨s, fun p hp => ?_⟩
  have hpI : p ∉ bad R P C := fun h => hp (by simp [s, h])
  have hpE : p ∉ E := fun h => hp (by simp [s, h])
  have hpG : p ∉ Gbad := fun h => hp (by simp [s, h])
  have hcompact : g p ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12
      R.A.primitive_zeta12 p := by
    change g p ∈ (KPAdelicCoverRestrictedProduct.compact F R.A.zeta12
      R.A.primitive_zeta12 p : Set _)
    simpa only [Gbad, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] using hpG
  cases p with
  | inl w => exact False.elim (hpI (arch_bad R P C w))
  | inr q =>
    have hq : ¬ KPAdelicCoverRestrictedProduct.Bad F q := by
      intro h
      exact hpE (Finset.mem_image.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr h, rfl⟩)
    change g (Sum.inr q) ∈ KPAdelicCoverRestrictedProduct.finiteCompact F R.A.zeta12
      R.A.primitive_zeta12 q at hcompact
    simp only [KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hq,
      MonoidHom.mem_range] at hcompact
    obtain ⟨k, hk⟩ := hcompact
    rw [← hk]
    exact reference_value_good_compact R N P C q hpI k

def stageVector (s : RestrictedTensorSimple.Level (bad R P C)) (g : Raw R) :
    RestrictedTensorSimple.Stage (Plus R N P C) s.val →ₗ[ℂ] FiberCore R P C :=
  (RestrictedTensorSimple.stageInclusion (Fiber R P C) (reference R P C) (bad R P C) s).comp
    (PiTensorProduct.map (fun p : s.val => localValue R N P C p (g p)))

@[simp] theorem stageVector_pure (s : RestrictedTensorSimple.Level (bad R P C))
    (g : Raw R) (x : ∀ p : s.val, Plus R N P C p) :
    stageVector R N P C s g (PiTensorProduct.tprod ℂ x) =
      RestrictedTensorSimple.stageInclusion (Fiber R P C) (reference R P C) (bad R P C) s
        (PiTensorProduct.tprod ℂ (fun p : s.val => localValue R N P C p (g p) (x p))) := by
  simp [stageVector, PiTensorProduct.map_tprod]

theorem stageVector_transition (s t : RestrictedTensorSimple.Level (bad R P C))
    (hst : s ≤ t) (g : Raw R)
    (hnew : ∀ p ∈ t.val, p ∉ s.val → localValue R N P C p (g p)
      (plusReference R N P C p) = reference R P C p)
    (x : RestrictedTensorSimple.Stage (Plus R N P C) s.val) :
    stageVector R N P C t g
      (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
        (bad R P C) s t hst x) = stageVector R N P C s g x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul]
    congr 1
    rw [RestrictedTensorSimple.transition, RestrictedTensorSimple.insert_pure,
      stageVector_pure, stageVector_pure]
    have hvec : (fun p : t.val => localValue R N P C p (g p)
        (if h : p.val ∈ s.val then x ⟨p.val, h⟩ else plusReference R N P C p.val)) =
        (fun p : t.val => if h : p.val ∈ s.val then
          localValue R N P C p (g p) (x ⟨p.val, h⟩) else reference R P C p.val) := by
      funext p
      split_ifs with h
      · rfl
      · exact hnew p p.property h
    have he := congrArg (PiTensorProduct.tprod ℂ) hvec
    have hi := RestrictedTensorSimple.insert_pure (Fiber R P C) (reference R P C)
      s.val t.val hst (fun p : s.val => localValue R N P C p (g p) (x p))
    have hi' : PiTensorProduct.tprod ℂ (fun p : t.val => if h : p.val ∈ s.val then
        localValue R N P C p (g p) (x ⟨p.val, h⟩) else reference R P C p.val) =
        RestrictedTensorSimple.insert (Fiber R P C) (reference R P C) s.val t.val hst
          (PiTensorProduct.tprod ℂ (fun p : s.val => localValue R N P C p (g p) (x p))) := by
      exact hi.symm
    exact (congrArg (RestrictedTensorSimple.stageInclusion (Fiber R P C)
      (reference R P C) (bad R P C) t) (he.trans hi')).trans Module.DirectLimit.of_f
  | add x y hx hy => simp only [map_add, hx, hy]

 def expanded (s : RestrictedTensorSimple.Level (bad R P C)) (g : Raw R) :
    RestrictedTensorSimple.Level (bad R P C) :=
  ⟨s.val ∪ (exists_reference_stage R N P C g).choose.val,
    s.property.trans Finset.subset_union_left⟩
 theorem expanded_ge (s : RestrictedTensorSimple.Level (bad R P C)) (g : Raw R) :
    s ≤ expanded R N P C s g := Finset.subset_union_left
private theorem expanded_tail (s : RestrictedTensorSimple.Level (bad R P C)) (g : Raw R) :
    ∀ p, p ∉ (expanded R N P C s g).val → localValue R N P C p (g p)
      (plusReference R N P C p) = reference R P C p := by
  intro p hp
  exact (exists_reference_stage R N P C g).choose_spec p
    (fun h => hp (Finset.mem_union_right _ h))

def rawStageVector (s : RestrictedTensorSimple.Level (bad R P C)) (g : Raw R) :
    RestrictedTensorSimple.Stage (Plus R N P C) s.val →ₗ[ℂ] FiberCore R P C :=
  (stageVector R N P C (expanded R N P C s g) g).comp
    (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
      (bad R P C) s (expanded R N P C s g) (expanded_ge R N P C s g))

theorem rawStageVector_enlarge (s t : RestrictedTensorSimple.Level (bad R P C))
    (hst : s ≤ t) (g : Raw R)
    (htail : ∀ p, p ∉ t.val → localValue R N P C p (g p)
      (plusReference R N P C p) = reference R P C p) :
    rawStageVector R N P C s g = (stageVector R N P C t g).comp
      (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
        (bad R P C) s t hst) := by
  let u : RestrictedTensorSimple.Level (bad R P C) :=
    ⟨(expanded R N P C s g).val ∪ t.val,
      (expanded R N P C s g).property.trans Finset.subset_union_left⟩
  have hsu : expanded R N P C s g ≤ u := Finset.subset_union_left
  have htu : t ≤ u := Finset.subset_union_right
  apply LinearMap.ext
  intro x
  change stageVector R N P C (expanded R N P C s g) g _ = stageVector R N P C t g _
  rw [← stageVector_transition R N P C _ u hsu g
      (fun p _ hp => expanded_tail R N P C s g p hp),
    ← stageVector_transition R N P C t u htu g (fun p _ hp => htail p hp)]
  congr 1
  exact ((RestrictedTensorSimple.directedSystem (Plus R N P C)
    (plusReference R N P C) (bad R P C)).map_map _ _ x).trans
      ((RestrictedTensorSimple.directedSystem (Plus R N P C)
        (plusReference R N P C) (bad R P C)).map_map _ _ x).symm

theorem rawStageVector_transition (s t : RestrictedTensorSimple.Level (bad R P C))
    (hst : s ≤ t) (g : Raw R) (x : RestrictedTensorSimple.Stage (Plus R N P C) s.val) :
    rawStageVector R N P C t g
      (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
        (bad R P C) s t hst x) = rawStageVector R N P C s g x := by
  let u := expanded R N P C t g
  have htu : t ≤ u := expanded_ge R N P C t g
  rw [rawStageVector_enlarge R N P C t u htu g (expanded_tail R N P C t g),
    rawStageVector_enlarge R N P C s u (hst.trans htu) g (expanded_tail R N P C t g)]
  simp only [LinearMap.comp_apply]
  congr 1
  exact (RestrictedTensorSimple.directedSystem (Plus R N P C)
    (plusReference R N P C) (bad R P C)).map_map _ _ x

def rawCoreVector (g : Raw R) : PlusCore R N P C →ₗ[ℂ] FiberCore R P C :=
  Module.DirectLimit.lift ℂ (RestrictedTensorSimple.Level (bad R P C))
    (fun s => RestrictedTensorSimple.Stage (Plus R N P C) s.val)
    (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C) (bad R P C))
    (fun s => rawStageVector R N P C s g)
    (fun s t hst x => rawStageVector_transition R N P C s t hst g x)

theorem rawCoreVector_stage (s : RestrictedTensorSimple.Level (bad R P C)) (g : Raw R)
    (htail : ∀ p, p ∉ s.val → localValue R N P C p (g p)
      (plusReference R N P C p) = reference R P C p)
    (x : RestrictedTensorSimple.Stage (Plus R N P C) s.val) :
    rawCoreVector R N P C g (RestrictedTensorSimple.stageInclusion
      (Plus R N P C) (plusReference R N P C) (bad R P C) s x) =
      stageVector R N P C s g x := by
  rw [rawCoreVector, RestrictedTensorSimple.stageInclusion, Module.DirectLimit.lift_of]
  rw [rawStageVector_enlarge R N P C s s le_rfl g htail]
  change stageVector R N P C s g (RestrictedTensorSimple.insert
    (Plus R N P C) (plusReference R N P C) s.val s.val le_rfl x) = _
  have he : RestrictedTensorSimple.insert (Plus R N P C) (plusReference R N P C)
      s.val s.val le_rfl = LinearMap.id := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    simp only [LinearMap.compMultilinearMap_apply, RestrictedTensorSimple.insert_pure,
      LinearMap.id_apply]
    congr 1
    funext p
    simp [p.property]
  rw [he, LinearMap.id_apply]

theorem rawCoreVector_congr (s : RestrictedTensorSimple.Level (bad R P C))
    (g h : Raw R) (x : RestrictedTensorSimple.Stage (Plus R N P C) s.val)
    (he : ∀ p f, localValue R N P C p (g p) f = localValue R N P C p (h p) f) :
    rawCoreVector R N P C g (RestrictedTensorSimple.stageInclusion
      (Plus R N P C) (plusReference R N P C) (bad R P C) s x) =
    rawCoreVector R N P C h (RestrictedTensorSimple.stageInclusion
      (Plus R N P C) (plusReference R N P C) (bad R P C) s x) := by
  let u := expanded R N P C s g
  let y := RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
    (bad R P C) s u (expanded_ge R N P C s g) x
  have hins : RestrictedTensorSimple.stageInclusion (Plus R N P C) (plusReference R N P C)
      (bad R P C) u y = RestrictedTensorSimple.stageInclusion (Plus R N P C)
        (plusReference R N P C) (bad R P C) s x := Module.DirectLimit.of_f
  rw [← hins, rawCoreVector_stage R N P C u g (expanded_tail R N P C s g),
    rawCoreVector_stage R N P C u h (fun p hp =>
      (he p (plusReference R N P C p)).symm.trans (expanded_tail R N P C s g p hp))]
  have hm : ∀ p, localValue R N P C p (g p) = localValue R N P C p (h p) :=
    fun p => LinearMap.ext (he p)
  simp only [stageVector, hm]

def rawRationalVector (g : Raw R) : PlusCore R N P C →ₗ[ℂ]
    KPGlobalResidualConstruction.smoothRationalFiber F R.A.zeta12 R.A.primitive_zeta12 :=
  (comparisonSmooth R P C).comp (rawCoreVector R N P C g)

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.CentralDescentAndRationalPeriodization
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

theorem localValue_scalar (p : KPHilbert.Place F) (f : Plus R N P C p)
    (z : (KPHilbert.Completion F p)ˣ)
    (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p) :
    localValue R N P C p (KPScalarSplitCentral.scalarHom F R.A.zeta12
      R.A.primitive_zeta12 p z * g) f = localValue R N P C p g f := by
  cases p with
  | inr q =>
    change f.val (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12
      (Sum.inr q) (_ * _)) = _
    rw [map_mul]
    have hs : KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
        (KPScalarSplitCentral.scalarHom F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) z) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (MonoidHom.mem_range.mpr ⟨z, rfl⟩)
    rw [hs, one_mul]
    rfl
  | inl w =>
    have he : (KPScalarSplitCentral.scalarHom F R.A.zeta12 R.A.primitive_zeta12
        (Sum.inl w) z * g).epsilon = g.epsilon := by
      change 1 * g.epsilon * KPLocalCover.sigmaTwo F R.A.zeta12 R.A.primitive_zeta12
        (Sum.inl w) _ _ = _
      rw [KPLocalChartTopology.complex_sigmaTwo_eq_one]
      simp
    have hm : complexMatrix R w (KPScalarSplitCentral.scalarHom F R.A.zeta12
        R.A.primitive_zeta12 (Sum.inl w) z * g) =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).toRingHom z) *
          complexMatrix R w g := by
      unfold complexMatrix
      change Matrix.GeneralLinearGroup.map _ (_ * g.g) = _
      rw [map_mul]
      congr 1
      apply Units.ext
      ext i j
      simp [KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift,
        KPScalarSplitCentral.scalarMatrix, KPLocalCover.sectionMap,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.GeneralLinearGroup.map,
        Matrix.diagonal, Pi.algebraMap_def]
      split_ifs <;> simp
    change (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
      R.A.primitive_zeta12 _ : ℂ) * f.val _ = _
    rw [he, hm, KPCplxPrincipalSeriesCharts.central_invariance]
    rfl

theorem rawCoreVector_scalar (x : PlusCore R N P C)
    (z : KPAdelicCoverRestrictedProduct.Ideles F) (g : Raw R) :
    rawCoreVector R N P C (KPAdelicCoverRestrictedProduct.scalarTuple F R.A.zeta12
      R.A.primitive_zeta12 z * g) x = rawCoreVector R N P C g x := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad R P C)) := ⟨⟨bad R P C, le_rfl⟩⟩
  obtain ⟨s, y, rfl⟩ := Module.DirectLimit.exists_of x
  apply rawCoreVector_congr
  intro p f
  exact localValue_scalar R N P C p f (Units.map (KPAdelicCoverRestrictedProduct.adeleEval F p) z) (g p)

theorem localValue_central (p : KPHilbert.Place F) (f : Plus R N P C p)
    (e : rootsOfUnity 3 F)
    (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p) :
    localValue R N P C p (KPLocalCover.centralInjection F R.A.zeta12
      R.A.primitive_zeta12 p e * g) f =
      (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
        R.A.primitive_zeta12 e : ℂ) • localValue R N P C p g f := by
  cases p with
  | inl w =>
    change (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
      R.A.primitive_zeta12 _ : ℂ) * f.val _ = _
    have he : (KPLocalCover.centralInjection F R.A.zeta12 R.A.primitive_zeta12
        (Sum.inl w) e * g).epsilon = e * g.epsilon := by
      change e * g.epsilon * KPLocalCover.sigmaTwo F R.A.zeta12 R.A.primitive_zeta12
        (Sum.inl w) 1 g.g = _
      rw [KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one]
    have hm : complexMatrix R w (KPLocalCover.centralInjection F R.A.zeta12
        R.A.primitive_zeta12 (Sum.inl w) e * g) = complexMatrix R w g := by
      unfold complexMatrix
      congr 1
      exact one_mul g.g
    rw [he, hm, map_mul, Units.val_mul]
    exact mul_assoc _ _ _
  | inr q =>
    let T := (imageData R N P C q).inducing
    let B := T.openCell T.polarization
    have hv := f.property.1 (T.borel.torus (B.centralTorus e))
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) g)
    have hs : KPLocalPrincipalSeries.inducingScalar T.borel 0
        (T.borel.torus (B.centralTorus e)) = 1 := by
      simp [KPLocalPrincipalSeries.inducingScalar, KPLocalPrincipalSeries.deltaHalf,
        KPLocalPrincipalSeries.normPower, T.borel.retract_torus, B.central_coordinate,
        KPLocalPrincipalSeries.localAbs_one]
    change f.val (_ * _) = _ at hv
    rw [B.central_eq] at hv
    change f.val _ = KPLocalPrincipalSeries.inducingScalar T.borel 0
      (T.borel.torus (B.centralTorus e)) •
        KPLocalPrincipalSeries.borelAction T.borel T.polarization .plus
          (T.borel.torus (B.centralTorus e)) (f.val _) at hv
    rw [hs, one_smul, B.genuine] at hv
    change f.val (KPPGLLocalCover.coverQuotient F R.A.zeta12
      R.A.primitive_zeta12 (Sum.inr q) (_ * _)) = _
    rw [map_mul]
    have heta : B.eta = KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
        R.A.primitive_zeta12 := T.openCell_ordinary T.polarization
    rw [heta] at hv
    exact hv

theorem rawCoreVector_centralTuple (x : PlusCore R N P C)
    (e : KPAdelicCoverRestrictedProduct.CentralTuples F) (g : Raw R) :
    rawCoreVector R N P C (KPAdelicCoverRestrictedProduct.centralTupleMap F R.A.zeta12
      R.A.primitive_zeta12 e * g) x =
      (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.centralProduct F e) : ℂ) • rawCoreVector R N P C g x := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad R P C)) := ⟨⟨bad R P C, le_rfl⟩⟩
  obtain ⟨s, y, rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨u, hu⟩ := exists_reference_stage R N P C g
  let t : RestrictedTensorSimple.Level (bad R P C) :=
    ⟨s.val ∪ u.val ∪ (KPAdelicCoverRestrictedProduct.centralTuples_finiteSupport F e).toFinset,
      (s.property.trans Finset.subset_union_left).trans Finset.subset_union_left⟩
  have hst : s ≤ t := Finset.subset_union_left.trans Finset.subset_union_left
  have he : ∀ p, p ∉ t.val → e p = 1 := by
    intro p hp
    by_contra h
    exact hp (Finset.mem_union_right _
      ((KPAdelicCoverRestrictedProduct.centralTuples_finiteSupport F e).mem_toFinset.mpr h))
  have ht : ∀ p, p ∉ t.val → localValue R N P C p (g p)
      (plusReference R N P C p) = reference R P C p :=
    fun p hp => hu p (fun h => hp (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have ht' : ∀ p, p ∉ t.val → localValue R N P C p
      ((KPAdelicCoverRestrictedProduct.centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 e * g) p)
      (plusReference R N P C p) = reference R P C p := by
    intro p hp
    change localValue R N P C p (KPLocalCover.centralInjection F R.A.zeta12
      R.A.primitive_zeta12 p (e p) * g p) _ = _
    rw [localValue_central, he p hp, map_one, Units.val_one, one_smul]
    exact ht p hp
  let z := RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
    (bad R P C) s t hst y
  have hins : RestrictedTensorSimple.stageInclusion (Plus R N P C) (plusReference R N P C)
      (bad R P C) t z = RestrictedTensorSimple.stageInclusion (Plus R N P C)
        (plusReference R N P C) (bad R P C) s y := Module.DirectLimit.of_f
  change rawCoreVector R N P C _ (RestrictedTensorSimple.stageInclusion
    (Plus R N P C) (plusReference R N P C) (bad R P C) s y) =
      _ • rawCoreVector R N P C g (RestrictedTensorSimple.stageInclusion
        (Plus R N P C) (plusReference R N P C) (bad R P C) s y)
  rw [← hins, rawCoreVector_stage R N P C t _ ht', rawCoreVector_stage R N P C t g ht]
  have hp : (∏ p : t.val, (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
      R.A.primitive_zeta12 (e p) : ℂ)) =
      (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.centralProduct F e) : ℂ) := by
    change _ = ((KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
      R.A.primitive_zeta12) (∏ᶠ p, e p) : ℂ)
    rw [finprod_eq_prod_of_mulSupport_subset _ (fun p hp => by
      by_contra h
      exact hp (he p h))]
    rw [map_prod]
    exact (Finset.prod_coe_sort t.val (fun p => (KPSourceConvention.ordinaryGenuineCharacter
      F R.A.zeta12 R.A.primitive_zeta12 (e p) : ℂ))).trans
      (map_prod (Units.coeHom ℂ) (fun p => KPSourceConvention.ordinaryGenuineCharacter
        F R.A.zeta12 R.A.primitive_zeta12 (e p)) t.val).symm
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c z =>
    simp only [map_smul]
    rw [stageVector_pure, stageVector_pure]
    have hv : (fun p : t.val => localValue R N P C p
        ((KPAdelicCoverRestrictedProduct.centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 e * g) p)
        (z p)) = (fun p : t.val => (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
          R.A.primitive_zeta12 (e p) : ℂ) • localValue R N P C p (g p) (z p)) := by
      funext p
      exact localValue_central R N P C p (z p) (e p) (g p)
    rw [hv, MultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    rw [hp, map_smul]
    exact smul_comm _ _ _
  | add z w hz hw => simp only [map_add, hz, hw, smul_add]

theorem rawCoreVector_amalgamation_invariant (x : PlusCore R N P C)
    (m : KPAdelicCoverRestrictedProduct.M F R.A.zeta12 R.A.primitive_zeta12) (g : Raw R) :
    rawCoreVector R N P C (m.val * g) x = rawCoreVector R N P C g x := by
  obtain ⟨e, he, hm⟩ := Subgroup.mem_map.mp m.property
  change KPAdelicCoverRestrictedProduct.centralProduct F e = 1 at he
  rw [← hm, rawCoreVector_centralTuple, he, map_one, Units.val_one, one_smul]

local notation "GL" => KPAdelicCoverRestrictedProduct.CubicGL2Adelic F R.A.zeta12 R.A.primitive_zeta12

 theorem rawCoreVector_amalgamation_eq (x : PlusCore R N P C) (g h : Raw R)
    (he : KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g =
      KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 h) :
    rawCoreVector R N P C g x = rawCoreVector R N P C h x := by
  have hm : g⁻¹ * h ∈ KPAdelicCoverRestrictedProduct.M F R.A.zeta12 R.A.primitive_zeta12 :=
    QuotientGroup.eq.mp he
  have hc := KPAdelicCoverRestrictedProduct.M_central F R.A.zeta12 R.A.primitive_zeta12 hm
  have hh : (⟨g⁻¹ * h, hm⟩ : KPAdelicCoverRestrictedProduct.M
      F R.A.zeta12 R.A.primitive_zeta12).val * g = h := by
    change (g⁻¹ * h) * g = h
    rw [← Subgroup.mem_center_iff.mp hc g, ← mul_assoc, mul_inv_cancel, one_mul]
  have hi := rawCoreVector_amalgamation_invariant R N P C x ⟨_, hm⟩ g
  rw [hh] at hi
  exact hi.symm

def amalgamatedCoreVector (x : PlusCore R N P C) : GL → FiberCore R P C :=
  Quotient.lift (fun g : Raw R => rawCoreVector R N P C g x)
    (fun g h he => rawCoreVector_amalgamation_eq R N P C x g h (Quotient.sound he))

@[simp] theorem amalgamatedCoreVector_raw (x : PlusCore R N P C) (g : Raw R) :
    amalgamatedCoreVector R N P C x
      (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g) =
      rawCoreVector R N P C g x := rfl

theorem amalgamatedCoreVector_scalar (x : PlusCore R N P C)
    (z : KPAdelicCoverRestrictedProduct.Ideles F) (g : GL) :
    amalgamatedCoreVector R N P C x (KPAdelicCoverRestrictedProduct.scalarHom F R.A.zeta12
      R.A.primitive_zeta12 z * g) = amalgamatedCoreVector R N P C x g := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    change amalgamatedCoreVector R N P C x
      (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.scalarTuple F R.A.zeta12 R.A.primitive_zeta12 z) *
        KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g) = _
    rw [← map_mul, amalgamatedCoreVector_raw]
    change _ = rawCoreVector R N P C g x
    exact rawCoreVector_scalar R N P C x z g

 theorem amalgamatedCoreVector_quotient_eq (x : PlusCore R N P C) (g h : GL)
    (he : KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 g =
      KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 h) :
    amalgamatedCoreVector R N P C x g = amalgamatedCoreVector R N P C x h := by
  obtain ⟨z, hz⟩ := QuotientGroup.eq.mp he
  have hc := KPAdelicCoverRestrictedProduct.scalarHom_central F R.A.zeta12
    R.A.primitive_zeta12 (MonoidHom.mem_range.mpr ⟨z, rfl⟩)
  have hh : KPAdelicCoverRestrictedProduct.scalarHom F R.A.zeta12
      R.A.primitive_zeta12 z * g = h := by
    rw [← Subgroup.mem_center_iff.mp hc g, hz, ← mul_assoc, mul_inv_cancel, one_mul]
  have hi := amalgamatedCoreVector_scalar R N P C x z g
  rw [hh] at hi
  exact hi.symm

def quotientCoreVector (x : PlusCore R N P C) : Group R → FiberCore R P C :=
  Quotient.lift (fun g : GL => amalgamatedCoreVector R N P C x g)
    (fun g h he => amalgamatedCoreVector_quotient_eq R N P C x g h (Quotient.sound he))

@[simp] theorem quotientCoreVector_raw (x : PlusCore R N P C) (g : Raw R) :
    quotientCoreVector R N P C x (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12
      R.A.primitive_zeta12 (KPAdelicCoverRestrictedProduct.amalgamation
        F R.A.zeta12 R.A.primitive_zeta12 g)) = rawCoreVector R N P C g x := rfl

def quotientCoreEvaluator : PlusCore R N P C →ₗ[ℂ] (Group R → FiberCore R P C) where
  toFun := quotientCoreVector R N P C
  map_add' x y := by
    funext g
    induction g using QuotientGroup.induction_on with
    | H g =>
      induction g using QuotientGroup.induction_on with
      | H g => exact map_add (rawCoreVector R N P C g) x y
  map_smul' c x := by
    funext g
    induction g using QuotientGroup.induction_on with
    | H g =>
      induction g using QuotientGroup.induction_on with
      | H g => exact map_smul (rawCoreVector R N P C g) c x

def quotientRationalEvaluator : PlusCore R N P C →ₗ[ℂ]
    (Group R → KPGlobalResidualConstruction.smoothRationalFiber
      F R.A.zeta12 R.A.primitive_zeta12) where
  toFun x g := comparisonSmooth R P C (quotientCoreVector R N P C x g)
  map_add' x y := by
    funext g
    rw [show quotientCoreVector R N P C (x + y) g =
      quotientCoreVector R N P C x g + quotientCoreVector R N P C y g from
        congrFun ((quotientCoreEvaluator R N P C).map_add x y) g, map_add]
    rfl
  map_smul' c x := by
    funext g
    rw [show quotientCoreVector R N P C (c • x) g = c • quotientCoreVector R N P C x g from
      congrFun ((quotientCoreEvaluator R N P C).map_smul c x) g, map_smul]
    rfl

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.TensorProducts.CompactSlotInsertion
section







noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages TensorActionSource
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)

theorem localValue_compact (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
    (f : Plus A P C (Sum.inl w))
    (g : KPLocalCover.CubicGL2Raw F A.zeta12 A.primitive_zeta12 (Sum.inl w)) :
    localValue A P C (Sum.inl w) g (harmonicSourceAction k f) =
      localValue A P C (Sum.inl w) (g * literalLocalCompact A w k) f :=
  literalLocalValue_compact A w k f g

def compactSlot (s : Finset (KPHilbert.Place F)) (w : InfinitePlace F)
    (hw : Sum.inl w ∈ s) (k : KPCplxCharacterHaar.ComplexSU2) :
    Module.End ℂ (RestrictedTensorSimple.Stage (Plus A P C) s) :=
  PiTensorProduct.map (Function.update
    (fun j : s => LinearMap.id (R := ℂ) (M := Plus A P C j.val))
    ⟨Sum.inl w, hw⟩ (harmonicSourceAction k))

theorem compactSlot_pure (s : Finset (KPHilbert.Place F)) (w : InfinitePlace F)
    (hw : Sum.inl w ∈ s) (k : KPCplxCharacterHaar.ComplexSU2)
    (x : ∀ j : s, Plus A P C j.val) :
    compactSlot A P C s w hw k (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩
        (harmonicSourceAction k (x ⟨Sum.inl w,hw⟩))) := by
  rw [compactSlot, PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases hj : j = ⟨Sum.inl w,hw⟩
  · subst j; simp
  · simp [Function.update_of_ne hj]

theorem rawStageInsertion_compact_pure (s : RestrictedTensorSimple.Level (bad A P C))
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (k : KPCplxCharacterHaar.ComplexSU2) (x : ∀ j : s.val, Plus A P C j.val)
    (g : Raw A) :
    rawStageInsertion A P C s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩
        (harmonicSourceAction k (x ⟨Sum.inl w,hw⟩)))) g =
    rawStageInsertion A P C s (PiTensorProduct.tprod ℂ x)
      (g * KPAdelicCoverRestrictedProduct.localToRestricted F A.zeta12
        A.primitive_zeta12 (Sum.inl w) (literalLocalCompact A w k)) := by
  rw [rawStageInsertion_pure, rawStageInsertion_pure]
  apply congrArg (fun y => (comparison A P C
    (RestrictedTensorSimple.stageInclusion (Fiber A P C) (reference A P C)
      (bad A P C) s (PiTensorProduct.tprod ℂ y))).val.val 1)
  funext j
  by_cases hj : j = ⟨Sum.inl w,hw⟩
  · subst j
    simp only [Function.update_self, RestrictedProduct.mul_apply,
      KPAdelicCoverRestrictedProduct.localToRestricted,
      RestrictedProduct.mulSingleMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply,
      Pi.mulSingle_eq_same]
    exact localValue_compact A P C w k _ _
  · have hv : j.val ≠ Sum.inl w := fun h => hj (Subtype.ext h)
    simp only [Function.update_of_ne hj, RestrictedProduct.mul_apply,
      KPAdelicCoverRestrictedProduct.localToRestricted,
      RestrictedProduct.mulSingleMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply,
      Pi.mulSingle_eq_of_ne hv, mul_one]

theorem rawStageInsertion_compact (s : RestrictedTensorSimple.Level (bad A P C))
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (k : KPCplxCharacterHaar.ComplexSU2)
    (x : RestrictedTensorSimple.Stage (Plus A P C) s.val) (g : Raw A) :
    rawStageInsertion A P C s (compactSlot A P C s.val w hw k x) g =
    rawStageInsertion A P C s x
      (g * KPAdelicCoverRestrictedProduct.localToRestricted F A.zeta12
        A.primitive_zeta12 (Sum.inl w) (literalLocalCompact A w k)) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, Pi.smul_apply, compactSlot_pure, rawStageInsertion_compact_pure]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem compactSlot_insert (r : ∀ p, Plus A P C p)
    (s t : Finset (KPHilbert.Place F)) (hst : s ⊆ t)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s) (k : KPCplxCharacterHaar.ComplexSU2)
    (x : RestrictedTensorSimple.Stage (Plus A P C) s) :
    RestrictedTensorSimple.insert (Plus A P C) r s t hst (compactSlot A P C s w hw k x) =
      compactSlot A P C t w (hst hw) k
        (RestrictedTensorSimple.insert (Plus A P C) r s t hst x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, compactSlot_pure, RestrictedTensorSimple.insert_pure]
    congr 1
    apply congrArg (PiTensorProduct.tprod ℂ)
    funext j
    by_cases hj : j.val = Sum.inl w
    · have hje : j = (⟨Sum.inl w,hst hw⟩ : t) := Subtype.ext hj
      subst j
      simp only [Function.update_self, dite_eq_left hw]
    · have hje : j ≠ (⟨Sum.inl w,hst hw⟩ : t) := fun h => hj (congrArg Subtype.val h)
      rw [Function.update_of_ne hje]
      split_ifs with h
      · have hjs : (⟨j.val,h⟩ : s) ≠ ⟨Sum.inl w,hw⟩ := fun h => hj (congrArg Subtype.val h)
        rw [Function.update_of_ne hjs]
      · rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.TensorProducts.CoreCompactCovariance
section







noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages TensorActionSource
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)

theorem rawCoreInsertion_expanded (s t : RestrictedTensorSimple.Level (bad A P C))
    (hst : s ≤ t) (x : RestrictedTensorSimple.Stage (Plus A P C) s.val) (g : Raw A)
    (ht : ∀ p, p ∉ t.val → localValue A P C p (g p) (plusReference A P C p) = reference A P C p) :
    rawCoreInsertion A P C (RestrictedTensorSimple.stageInclusion _ (plusReference A P C)
      (bad A P C) s x) g =
      rawStageValue A P C t g
        (RestrictedTensorSimple.insert (Plus A P C) (plusReference A P C) s.val t.val hst x) := by
  have he : RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C)
      (bad A P C) s x = RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C)
        (bad A P C) t
        (RestrictedTensorSimple.insert (Plus A P C) (plusReference A P C) s.val t.val hst x) :=
    Module.DirectLimit.of_f.symm
  rw [he, rawCoreInsertion_stage A P C t _ g ht]

theorem rawCoreInsertion_stage_compact (s : RestrictedTensorSimple.Level (bad A P C))
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (k : KPCplxCharacterHaar.ComplexSU2)
    (x : RestrictedTensorSimple.Stage (Plus A P C) s.val) (g : Raw A) :
    rawCoreInsertion A P C (RestrictedTensorSimple.stageInclusion _ (plusReference A P C)
      (bad A P C) s (compactSlot A P C s.val w hw k x)) g =
    rawCoreInsertion A P C (RestrictedTensorSimple.stageInclusion _ (plusReference A P C)
      (bad A P C) s x)
      (g * KPAdelicCoverRestrictedProduct.localToRestricted F A.zeta12
        A.primitive_zeta12 (Sum.inl w) (literalLocalCompact A w k)) := by
  obtain ⟨u,hu⟩ := exists_reference_stage A P C g
  let t : RestrictedTensorSimple.Level (bad A P C) :=
    ⟨s.val ∪ u.val, s.property.trans Finset.subset_union_left⟩
  have hst : s ≤ t := Finset.subset_union_left
  have ht : ∀ p, p ∉ t.val → localValue A P C p (g p) (plusReference A P C p) = reference A P C p :=
    fun p hp => hu p (fun h => hp (Finset.mem_union_right _ h))
  have ht' : ∀ p, p ∉ t.val → localValue A P C p
      ((g * KPAdelicCoverRestrictedProduct.localToRestricted F A.zeta12
        A.primitive_zeta12 (Sum.inl w) (literalLocalCompact A w k)) p)
      (plusReference A P C p) = reference A P C p := by
    intro p hp
    have hne : p ≠ Sum.inl w := fun h => hp (h ▸ hst hw)
    simp only [RestrictedProduct.mul_apply, KPAdelicCoverRestrictedProduct.localToRestricted,
      RestrictedProduct.mulSingleMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply,
      Pi.mulSingle_eq_of_ne hne, mul_one]
    exact ht p hp
  rw [rawCoreInsertion_expanded A P C s t hst _ g ht,
    rawCoreInsertion_expanded A P C s t hst _ _ ht',
    compactSlot_insert A P C (plusReference A P C) s.val t.val hst w hw k x]
  exact rawStageInsertion_compact A P C t w (hst hw) k _ g

theorem arch_mem_stage (s : RestrictedTensorSimple.Level (bad A P C)) (w : InfinitePlace F) :
    Sum.inl w ∈ s.val := s.property (by simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad])

def coreCompactSlot (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2) :
    Module.End ℂ (RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C)) :=
  Module.DirectLimit.lift ℂ (RestrictedTensorSimple.Level (bad A P C))
    (fun s => RestrictedTensorSimple.Stage (Plus A P C) s.val)
    (RestrictedTensorSimple.transition (Plus A P C) (plusReference A P C) (bad A P C))
    (fun s => (RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C)
      (bad A P C) s).comp (compactSlot A P C s.val w (arch_mem_stage A P C s w) k))
    (by
      intro s t hst x
      change RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C)
        (bad A P C) t (compactSlot A P C t.val w _ k
          (RestrictedTensorSimple.insert _ _ s.val t.val hst x)) = _
      rw [← compactSlot_insert A P C (plusReference A P C) s.val t.val hst w
        (arch_mem_stage A P C s w) k x]
      exact Module.DirectLimit.of_f)

@[simp] theorem coreCompactSlot_stage (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
    (s : RestrictedTensorSimple.Level (bad A P C))
    (x : RestrictedTensorSimple.Stage (Plus A P C) s.val) :
    coreCompactSlot A P C w k
      (RestrictedTensorSimple.stageInclusion _ (plusReference A P C) (bad A P C) s x) =
    RestrictedTensorSimple.stageInclusion _ (plusReference A P C) (bad A P C) s
      (compactSlot A P C s.val w (arch_mem_stage A P C s w) k x) := by
  unfold coreCompactSlot RestrictedTensorSimple.stageInclusion
  rw [Module.DirectLimit.lift_of, LinearMap.comp_apply]

theorem rawCoreInsertion_compact (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C)) (g : Raw A) :
    rawCoreInsertion A P C (coreCompactSlot A P C w k x) g =
    rawCoreInsertion A P C x
      (g * KPAdelicCoverRestrictedProduct.localToRestricted F A.zeta12
        A.primitive_zeta12 (Sum.inl w) (literalLocalCompact A w k)) := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad A P C)) := ⟨⟨bad A P C, le_rfl⟩⟩
  induction x using Module.DirectLimit.induction_on with
  | ih s x =>
    change rawCoreInsertion A P C (coreCompactSlot A P C w k
      (RestrictedTensorSimple.stageInclusion _ _ _ s x)) g = _
    rw [coreCompactSlot_stage]
    exact rawCoreInsertion_stage_compact A P C s w (arch_mem_stage A P C s w) k x g

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.TensorProducts.QuotientCompactCovariance
section







noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages TensorActionSource KPGlobalResidualConstruction
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)

theorem quotientCoreEvaluator_compact (w : InfinitePlace F)
    (k : KPCplxCharacterHaar.ComplexSU2)
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C))
    (g : G F A.zeta12 A.primitive_zeta12) :
    quotientCoreEvaluator A P C (coreCompactSlot A P C w k x) g =
      quotientCoreEvaluator A P C x
        (g * complexCompactLift F A.zeta12 A.primitive_zeta12 w k) := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H a =>
      change quotientCoreValue A P C _
        (KPAdelicCoverRestrictedProduct.scalarQuotient F A.zeta12 A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.amalgamation F A.zeta12 A.primitive_zeta12 a)) =
        quotientCoreValue A P C x
          (KPAdelicCoverRestrictedProduct.scalarQuotient F A.zeta12 A.primitive_zeta12
            (KPAdelicCoverRestrictedProduct.amalgamation F A.zeta12 A.primitive_zeta12 a) *
            complexCompactLift F A.zeta12 A.primitive_zeta12 w k)
      rw [← literalLocalCompact_global A w k]
      change _ = quotientCoreValue A P C x
        (KPAdelicCoverRestrictedProduct.scalarQuotient F A.zeta12 A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.amalgamation F A.zeta12 A.primitive_zeta12 a) *
         KPAdelicCoverRestrictedProduct.scalarQuotient F A.zeta12 A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.amalgamation F A.zeta12 A.primitive_zeta12
            (KPAdelicCoverRestrictedProduct.localToRestricted F A.zeta12 A.primitive_zeta12
              (Sum.inl w) (literalLocalCompact A w k))))
      rw [← map_mul, ← map_mul, quotientCoreValue_raw, quotientCoreValue_raw]
      exact rawCoreInsertion_compact A P C w k x a

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.HarmonicClearing
section






noncomputable section

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar
open scoped Matrix

theorem native_harmonic_finite_words
    (ℓ : ℕ) (f : PrincipalSeries positiveParameter)
    (hf : f ∈ KPCplxIntertwinerEigenvalues.harmonicKType positiveParameter ℓ) :
    ∃ n : ℕ, ∃ w : Fin n → KPContHolomorphicKGeneration.RealLieWord,
      ∃ c : Fin n → ℂ, ∀ a : ComplexGL2,
        f a = ∑ j, c j * KPContHolomorphicKGeneration.complexSphericalWord (w j) 0 a := by
  classical
  obtain ⟨D, hD⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (RepresentationTheory.KPContHolomorphicKGenerationProve.harmonic_mem_raw_spherical_span ℓ f hf)
  let e := D.support.equivFin.symm
  refine ⟨D.support.card, fun j => (e j).val, fun j => D (e j).val, ?_⟩
  intro a
  have he := congrFun hD a
  change (∑ w ∈ D.support, D w •
    RepresentationTheory.KPContHolomorphicKGenerationProve.rawWord w
      (sphericalSection positiveParameter : ComplexGL2 → ℂ)) a = f a at he
  rw [← he]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_coe_sort D.support]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro j hj
  have hword : ∀ w : KPContHolomorphicKGeneration.RealLieWord,
      (KPContHolomorphicKGeneration.rightWord positiveParameter w
        (sphericalSection positiveParameter) : ComplexGL2 → ℂ) =
      RepresentationTheory.KPContHolomorphicKGenerationProve.rawWord w
        (sphericalSection positiveParameter : ComplexGL2 → ℂ) := by
    intro w
    have hall : ∀ (h : PrincipalSeries positiveParameter),
        (KPContHolomorphicKGeneration.rightWord positiveParameter w h : ComplexGL2 → ℂ) =
        RepresentationTheory.KPContHolomorphicKGenerationProve.rawWord w (h : ComplexGL2 → ℂ) := by
      induction w with
      | nil => intro h; rfl
      | cons X w ih =>
        intro h
        change KPContHolomorphicKGeneration.rightLieFunction X
          (KPContHolomorphicKGeneration.rightWord positiveParameter w h : ComplexGL2 → ℂ) = _
        rw [ih h]
        rfl
    exact hall _
  rw [KPContHolomorphicKGeneration.complexSphericalWord_zero]
  exact congrArg (fun h : ComplexGL2 → ℂ => D (e j).val * h a) (hword (e j).val).symm

section PolynomialWords
open scoped ContDiff Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

 abbrev WordMat := KPContHolomorphicKGeneration.Mat
 def wordDomain : Set WordMat := {g | g.det ≠ 0}
private theorem wordDomain_open : IsOpen wordDomain := by
  have hc : Continuous (fun g : WordMat => g.det) := by
    simp only [Matrix.det_fin_two]; fun_prop
  exact isOpen_ne_fun hc continuous_const
 def wordPhase (g : WordMat) : ℂ :=
  (Real.log (‖g.det‖ / (‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2)) : ℂ)
 def wordExponent : Polynomial ℂ :=
  Polynomial.C (1 + 2 * (positiveParameter : ℂ)) + Polynomial.C 2 * Polynomial.X
private theorem word_row_pos (g : WordMat) (hg : g ∈ wordDomain) :
    0 < ‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2 := by
  by_contra h
  push Not at h
  have h10 : g 1 0 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (g 1 0), norm_nonneg (g 1 1)])
  have h11 : g 1 1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (g 1 0), norm_nonneg (g 1 1)])
  exact hg (by rw [Matrix.det_fin_two, h10, h11]; ring)
private theorem wordPhase_smooth : ContDiffOn ℝ ∞ wordPhase wordDomain := by
  have hd : ContDiff ℝ ∞ (fun g : WordMat => g.det) := by
    simp only [Matrix.det_fin_two]; fun_prop
  have hr : ContDiff ℝ ∞ (fun g : WordMat => ‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2) := by
    apply ContDiff.add
    · exact (by fun_prop : ContDiff ℝ ∞ (fun g : WordMat => g 1 0)).norm_sq (𝕜 := ℂ)
    · exact (by fun_prop : ContDiff ℝ ∞ (fun g : WordMat => g 1 1)).norm_sq (𝕜 := ℂ)
  have hl := (((hd.contDiffOn (s := wordDomain)).norm ℂ (fun g hg => hg)).div hr.contDiffOn
    (fun g hg => ne_of_gt (word_row_pos g hg))).log
    (fun g hg => ne_of_gt (div_pos (norm_pos_iff.mpr hg) (word_row_pos g hg)))
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hl
 def wordDirection (X : WordMat) (h : WordMat → ℂ) (g : WordMat) : ℂ :=
  fderiv ℝ h g (g * X)
private theorem wordDirection_smooth (X : WordMat) {h : WordMat → ℂ}
    (hh : ContDiffOn ℝ ∞ h wordDomain) :
    ContDiffOn ℝ ∞ (wordDirection X h) wordDomain := by
  apply (hh.fderiv_of_isOpen wordDomain_open (m := ∞) (by simp)).clm_apply
  have hv : ContDiff ℝ ∞ (fun g : WordMat => g * X) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    fun_prop
  exact hv.contDiffOn
 def wordAtom (p : Polynomial ℂ) (h : WordMat → ℂ) (s : ℂ) (g : WordMat) : ℂ :=
  Complex.exp (wordExponent.eval s * wordPhase g) * p.eval s * h g
 inductive PolynomialSeparated : (ℂ → WordMat → ℂ) → Prop
  | atom (p : Polynomial ℂ) (h : WordMat → ℂ) (hh : ContDiffOn ℝ ∞ h wordDomain) :
      PolynomialSeparated (wordAtom p h)
  | add {f g} : PolynomialSeparated f → PolynomialSeparated g →
      PolynomialSeparated (fun s a => f s a + g s a)
private theorem polynomialSeparated_smooth {H} (hH : PolynomialSeparated H) (s : ℂ) :
    ContDiffOn ℝ ∞ (H s) wordDomain := by
  induction hH with
  | atom p h hh =>
    exact ((contDiffOn_const.mul wordPhase_smooth).cexp.mul contDiffOn_const).mul hh
  | add hf hg ihf ihg => exact ihf.add ihg
private theorem polynomialSeparated_derivative {H} (hH : PolynomialSeparated H) (X : WordMat) :
    ∃ H', PolynomialSeparated H' ∧ ∀ s g, g ∈ wordDomain →
      H' s g = wordDirection X (H s) g := by
  induction hH with
  | atom p h hh =>
    refine ⟨fun s g => wordAtom (p * wordExponent)
      (fun g => h g * wordDirection X wordPhase g) s g + wordAtom p (wordDirection X h) s g,
      PolynomialSeparated.add (PolynomialSeparated.atom _ _ (hh.mul (wordDirection_smooth X wordPhase_smooth)))
        (PolynomialSeparated.atom _ _ (wordDirection_smooth X hh)), ?_⟩
    intro s g hg
    have hp := (wordPhase_smooth.contDiffAt (wordDomain_open.mem_nhds hg)).differentiableAt (by simp)
    have hd := (hh.contDiffAt (wordDomain_open.mem_nhds hg)).differentiableAt (by simp)
    have he := (((hp.hasFDerivAt.const_mul (wordExponent.eval s)).cexp).mul_const (p.eval s)).mul hd.hasFDerivAt
    change _ = fderiv ℝ (((fun a => Complex.exp (wordExponent.eval s * wordPhase a) * p.eval s) * h)) g (g * X)
    rw [he.fderiv]
    simp [wordAtom, Polynomial.eval_mul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, wordDirection]
    ring
  | @add H G hf hG ihf ihg =>
    obtain ⟨H', hH', eH⟩ := ihf
    obtain ⟨G', hG', eG⟩ := ihg
    refine ⟨fun s g => H' s g + G' s g, PolynomialSeparated.add hH' hG', ?_⟩
    intro s g hg
    change H' s g + G' s g = wordDirection X (fun a => H s a + G s a) g
    rw [eH s g hg, eG s g hg]
    have hdH := ((polynomialSeparated_smooth hf s).contDiffAt (wordDomain_open.mem_nhds hg)).differentiableAt (by simp)
    have hdG := ((polynomialSeparated_smooth hG s).contDiffAt (wordDomain_open.mem_nhds hg)).differentiableAt (by simp)
    simp only [wordDirection, fderiv_fun_add hdH hdG, ContinuousLinearMap.add_apply]

private theorem polynomialSeparated_finite {H} (hH : PolynomialSeparated H) :
    ∃ (n : ℕ) (p : Fin n → Polynomial ℂ) (h : Fin n → WordMat → ℂ),
      (∀ j, ContDiffOn ℝ ∞ (h j) wordDomain) ∧
      ∀ s g, H s g = Complex.exp (wordExponent.eval s * wordPhase g) *
        ∑ j, (p j).eval s * h j g := by
  induction hH with
  | atom p h hh =>
    exact ⟨1, fun _ => p, fun _ => h, fun _ => hh, by
      intro s g
      simp [Fin.sum_univ_one, wordAtom, mul_assoc]⟩
  | @add H G hf hg ihf ihg =>
    obtain ⟨n, p, h, hh, he⟩ := ihf
    obtain ⟨m, q, k, hk, ke⟩ := ihg
    refine ⟨n + m, Fin.append p q, Fin.append h k, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using hh i
      · simpa using hk i
    · intro s g
      change H s g + G s g = _
      rw [he, ke, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, mul_add]

private theorem polynomial_word_separated (w : KPContHolomorphicKGeneration.RealLieWord) :
    ∃ H, PolynomialSeparated H ∧ ∀ s a,
      KPContHolomorphicKGeneration.complexSphericalWord w s a = H s (a : WordMat) := by
  induction w with
  | nil =>
    refine ⟨wordAtom 1 (fun _ => 1), PolynomialSeparated.atom _ _ contDiffOn_const, ?_⟩
    intro s a
    simp only [KPContHolomorphicKGeneration.complexSphericalWord, List.foldr_nil,
      KPContHolomorphicKGeneration.complexSpherical, wordAtom, wordExponent,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, mul_one, wordPhase, bottomRowNormSq]
    congr 1
    congr 1
    ring
  | cons X w ih =>
    obtain ⟨H, hH, he⟩ := ih
    obtain ⟨H', hH', hd⟩ := polynomialSeparated_derivative hH X
    refine ⟨H', hH', ?_⟩
    intro s a
    have heq : matrixFunction (KPContHolomorphicKGeneration.complexSphericalWord w s) =ᶠ[nhds (a : WordMat)] H s := by
      filter_upwards [wordDomain_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero a)] with g hg
      unfold matrixFunction
      change g.det ≠ 0 at hg
      rw [dif_pos hg]
      exact he s (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)
    change fderiv ℝ (matrixFunction (KPContHolomorphicKGeneration.complexSphericalWord w s))
      (a : WordMat) ((a : WordMat) * X) = _
    rw [heq.fderiv_eq]
    exact (hd s (a : WordMat) (Matrix.GeneralLinearGroup.det_ne_zero a)).symm

theorem sphericalWord_polynomial_smooth_factors
    (w : KPContHolomorphicKGeneration.RealLieWord) :
    ∃ (n : ℕ) (p : Fin n → Polynomial ℂ)
      (h : Fin n → KPContHolomorphicKGeneration.Mat → ℂ),
      (∀ j, ContDiffOn ℝ ∞ (h j) {g | g.det ≠ 0}) ∧
      ∀ (s : ℂ) (a : ComplexGL2),
        KPContHolomorphicKGeneration.complexSphericalWord w s a =
          KPContHolomorphicKGeneration.complexSpherical s a *
            ∑ j, (p j).eval s * h j (a : KPContHolomorphicKGeneration.Mat) := by
  obtain ⟨H, hH, he⟩ := polynomial_word_separated w
  obtain ⟨n, p, h, hh, hrep⟩ := polynomialSeparated_finite hH
  refine ⟨n, p, h, hh, ?_⟩
  intro s a
  rw [he, hrep]
  have heq : Complex.exp (wordExponent.eval s * wordPhase (a : WordMat)) =
      KPContHolomorphicKGeneration.complexSpherical s a := by
    simp only [wordExponent, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X,
      KPContHolomorphicKGeneration.complexSpherical, wordPhase, bottomRowNormSq]
    congr 1
    congr 1
    ring
  rw [heq]

end PolynomialWords

private theorem entire_det {m : ℕ} (A : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun s => A s i j) Set.univ) :
    AnalyticOnNhd ℂ (fun s => (A s).det) Set.univ := by
  simp only [Matrix.det_apply']
  apply Finset.analyticOnNhd_fun_sum
  intro σ hσ
  exact analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ (fun i hi => hA (σ i) i))

private theorem entire_adjugate {m : ℕ} (A : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun s => A s i j) Set.univ) (i j : Fin m) :
    AnalyticOnNhd ℂ (fun s => (A s).adjugate i j) Set.univ := by
  simp only [Matrix.adjugate_apply]
  apply entire_det
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_apply]
    exact analyticOnNhd_const
  · simpa [Matrix.updateRow_apply, ha] using hA a b

theorem normalized_adjugate_clearing {m : ℕ}
    (A : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun s => A s i j) Set.univ)
    (h0 : (A 0).det ≠ 0) (v : Fin m → ℂ) :
    ∃ (q : ℂ → ℂ) (b : Fin m → ℂ → ℂ),
      AnalyticOnNhd ℂ q Set.univ ∧ q 0 = 1 ∧
      (∀ j, AnalyticOnNhd ℂ (b j) Set.univ) ∧
      ∀ s i, ∑ j, A s i j * b j s = q s * v i := by
  classical
  let d := (A 0).det
  let q := fun s => (A s).det / d
  let b := fun j s => ((A s).adjugate *ᵥ v) j / d
  refine ⟨q, b, (entire_det A hA).div_const, div_self h0, ?_, ?_⟩
  · intro j
    exact (Finset.analyticOnNhd_fun_sum _ (fun k hk =>
      (entire_adjugate A hA j k).mul analyticOnNhd_const)).div_const
  · intro s i
    have h := congrArg (fun w : Fin m → ℂ => w i)
      (show A s *ᵥ ((A s).adjugate *ᵥ v) = (A s).det • v by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
          Matrix.one_mulVec])
    change (∑ j, A s i j * (((A s).adjugate *ᵥ v) j / d)) =
      ((A s).det / d) * v i
    calc
      _ = (∑ j, A s i j * ((A s).adjugate *ᵥ v) j) / d := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j hj
        exact (mul_div_assoc _ _ _).symm
      _ = ((A s).det * v i) / d := congrArg (fun z : ℂ => z / d) h
      _ = _ := by ring

section HarmonicClearingAssembly
open KPCplxIntertwinerEigenvalues KPCplxHarmonicExtraction MeasureTheory
open scoped Matrix ContDiff Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

 abbrev HS (ℓ : ℕ) := harmonicKType positiveParameter ℓ
 def cProj (μ : Measure ComplexSU2) (hp : IsProbabilityMeasure μ) (ℓ : ℕ)
    (h : PrincipalSeries positiveParameter) : PrincipalSeries positiveParameter :=
  (characterAverage_section_exists positiveParameter μ hp ℓ h).choose
private theorem cProj_eval (μ : Measure ComplexSU2) (hp : IsProbabilityMeasure μ) (ℓ : ℕ)
    (h : PrincipalSeries positiveParameter) (g : ComplexGL2) :
    cProj μ hp ℓ h g = characterAverage positiveParameter μ ℓ h g :=
  (characterAverage_section_exists positiveParameter μ hp ℓ h).choose_spec g
private theorem cProj_mem (μ : Measure ComplexSU2) (hhaar : μ.IsHaarMeasure)
    (hp : IsProbabilityMeasure μ) (ℓ : ℕ) (h : PrincipalSeries positiveParameter) :
    cProj μ hp ℓ h ∈ HS ℓ := by
  obtain ⟨p,hp',he⟩ := characterAverage_compact_polynomial positiveParameter μ hhaar hp ℓ h
  refine ⟨p,hp',?_⟩
  ext k
  exact (he k).trans (cProj_eval μ hp ℓ h (complexSU2Embedding k)).symm
private theorem cProj_self_compact (μ : Measure ComplexSU2) (hhaar : μ.IsHaarMeasure)
    (hp : IsProbabilityMeasure μ) (ℓ : ℕ) (h : PrincipalSeries positiveParameter)
    (hh : h ∈ HS ℓ) (k : ComplexSU2) :
    cProj μ hp ℓ h (complexSU2Embedding k) = h (complexSU2Embedding k) := by
  obtain ⟨p,hp',he⟩ := hh
  have he' := congrFun he
  rw [cProj_eval, characterAverage_formula]
  have e1 : (fun t : ComplexSU2 => star (su2HarmonicCharacter ℓ t) *
      h (complexSU2Embedding k * complexSU2Embedding t)) =
      (fun t => star (su2HarmonicCharacter ℓ t) * polynomialCompactRestriction p (k*t)) := by
    funext t
    rw [← complexSU2Embedding.map_mul]
    exact congrArg (star (su2HarmonicCharacter ℓ t) * ·) (he' (k*t)).symm
  rw [e1, CompactPolynomial.harmonic_character_projection_diagonal μ hhaar hp ℓ p hp' k]
  exact he' k
private theorem cProj_sum_eval (μ : Measure ComplexSU2) (hp : IsProbabilityMeasure μ)
    (ℓ : ℕ) {ι : Type} [Fintype ι] (h : ι → PrincipalSeries positiveParameter)
    (c : ι → ℂ) (g : ComplexGL2) :
    characterAverage positiveParameter μ ℓ (∑ j, c j • h j) g =
      ∑ j, c j * cProj μ hp ℓ (h j) g := by
  simp only [characterAverage_formula, Submodule.coe_sum, Submodule.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hint : ∀ j : ι, Integrable (fun k => c j *
      (star (su2HarmonicCharacter ℓ k) * h j (g * complexSU2Embedding k))) μ := by
    intro j
    exact (characterAverage_integrable positiveParameter μ hp ℓ (h j) g).const_mul _
  have he : (fun k : ComplexSU2 => ∑ j, star (su2HarmonicCharacter ℓ k) *
      (c j * h j (g * complexSU2Embedding k))) =
      (fun k => ∑ j, c j * (star (su2HarmonicCharacter ℓ k) * h j (g * complexSU2Embedding k))) := by
    funext k; apply Finset.sum_congr rfl; intro j hj; ring
  rw [he, integral_finsetSum _ (fun j _ => hint j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul, cProj_eval, characterAverage_formula]
  ring
 def tw (s : ℂ) (g : ComplexGL2) : ℂ :=
  Complex.exp (2 * s * (Real.log (sphericalRatio g) : ℂ))

 theorem entire_of_real {f h : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hh : AnalyticOnNhd ℂ h Set.univ)
    (he : ∀ t : ℝ, f t = h t) : f = h := by
  have hc : (0 : ℂ) ∈ closure ({z | f z = h z} \ {0}) := by
    apply mem_closure_of_tendsto
      (Complex.continuous_ofReal.tendsto 0 |>.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    apply Filter.Eventually.of_forall
    intro n
    refine ⟨he _, ?_⟩
    simp only [Set.mem_singleton_iff, Function.comp_apply, Complex.ofReal_eq_zero]
    positivity
  exact funext (fun z => hf.eqOn_of_preconnected_of_mem_closure hh
    isPreconnected_univ (Set.mem_univ 0) hc (Set.mem_univ z))
private theorem clear_ratio_pos (g : ComplexGL2) : 0 < sphericalRatio g := by
  have hb := RepresentationTheory.KPContHolomorphicKGenerationProve.RaisingCalculation.rowB_pos g
  exact div_pos (norm_pos_iff.mpr (Units.ne_zero _)) hb
private theorem clear_spherical_real (t : ℝ) (g : ComplexGL2) :
    KPContHolomorphicKGeneration.complexSpherical t g = sphericalSection (positiveParameter + t) g := by
  change Complex.exp (_ * (Real.log (sphericalRatio g) : ℂ)) =
    ((sphericalRatio g ^ (1 + 2 * (positiveParameter + t)) : ℝ) : ℂ)
  rw [Real.rpow_def_of_pos (clear_ratio_pos g), Complex.ofReal_exp]
  congr 1
  push_cast
  ring
private theorem clear_word_real (w : KPContHolomorphicKGeneration.RealLieWord) (t : ℝ) (g : ComplexGL2) :
    KPContHolomorphicKGeneration.complexSphericalWord w t g =
      KPContHolomorphicKGeneration.rightWord (positiveParameter + t) w
        (sphericalSection (positiveParameter + t)) g := by
  have hw (f : PrincipalSeries (positiveParameter + t)) :
      (KPContHolomorphicKGeneration.rightWord (positiveParameter + t) w f : ComplexGL2 → ℂ) =
        w.foldr (fun X h => KPContHolomorphicKGeneration.rightLieFunction X h) (f : ComplexGL2 → ℂ) := by
    induction w with
    | nil => rfl
    | cons X w ih =>
      change KPContHolomorphicKGeneration.rightLieFunction X
        ↑(KPContHolomorphicKGeneration.rightWord (positiveParameter + t) w f) = _
      rw [ih]; rfl
  unfold KPContHolomorphicKGeneration.complexSphericalWord
  rw [show KPContHolomorphicKGeneration.complexSpherical (t : ℂ) =
    (sphericalSection (positiveParameter + t) : ComplexGL2 → ℂ) from funext (clear_spherical_real t)]
  exact congrFun (hw _).symm g
private theorem clear_word_factor (w : KPContHolomorphicKGeneration.RealLieWord) (s : ℂ) (g : ComplexGL2)
    (a d : ℂˣ) (b : ℂ) (k : ComplexSU2)
    (hg : g = upperTriangular a d b * complexSU2Embedding k) :
    KPContHolomorphicKGeneration.complexSphericalWord w s g =
      KPContHolomorphicKGeneration.complexSpherical s g *
        KPContHolomorphicKGeneration.complexSphericalWord w s (complexSU2Embedding k) := by
  have hr : ∀ t : ℝ, KPContHolomorphicKGeneration.complexSphericalWord w t g =
      KPContHolomorphicKGeneration.complexSpherical t g *
        KPContHolomorphicKGeneration.complexSphericalWord w t (complexSU2Embedding k) := by
    intro t
    rw [clear_word_real, clear_word_real, hg,
      (KPContHolomorphicKGeneration.rightWord (positiveParameter + t) w
        (sphericalSection (positiveParameter + t))).property.1]
    rw [clear_spherical_real, (sphericalSection (positiveParameter + t)).property.1]
    rw [RepresentationTheory.KPContHolomorphicKGenerationProve.RaisingCalculation.spherical_compact,
      mul_one]
  exact congrFun (entire_of_real (KPContHolomorphicKGeneration.complexSphericalWord_holomorphic w g)
    ((KPContHolomorphicKGeneration.complexSphericalWord_holomorphic [] g).mul
      (KPContHolomorphicKGeneration.complexSphericalWord_holomorphic w (complexSU2Embedding k))) hr) s
private theorem clear_section_factor (h : PrincipalSeries positiveParameter) (g : ComplexGL2)
    (a d : ℂˣ) (b : ℂ) (k : ComplexSU2)
    (hg : g = upperTriangular a d b * complexSU2Embedding k) :
    h g = sphericalSection positiveParameter g * h (complexSU2Embedding k) := by
  rw [hg, h.property.1, (sphericalSection positiveParameter).property.1,
    RepresentationTheory.KPContHolomorphicKGenerationProve.RaisingCalculation.spherical_compact, mul_one]
private theorem clear_spherical_tw (s : ℂ) (g : ComplexGL2) :
    KPContHolomorphicKGeneration.complexSpherical s g = tw s g * sphericalSection positiveParameter g := by
  rw [← KPContHolomorphicKGeneration.complexSpherical_zero]
  unfold KPContHolomorphicKGeneration.complexSpherical tw sphericalRatio
  rw [← Complex.exp_add]
  congr 1 <;> ring
private theorem compact_to_global {ι : Type} [Fintype ι]
    (s : ℂ) (h : PrincipalSeries positiveParameter)
    (w : ι → KPContHolomorphicKGeneration.RealLieWord) (c : ι → ℂ)
    (he : ∀ k, h (complexSU2Embedding k) = ∑ j, c j *
      KPContHolomorphicKGeneration.complexSphericalWord (w j) s (complexSU2Embedding k)) :
    ∀ g, tw s g * h g = ∑ j, c j * KPContHolomorphicKGeneration.complexSphericalWord (w j) s g := by
  intro g
  obtain ⟨a,d,b,hg⟩ := RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives.noncompactNormalizedSU2_factor g
  let k := RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives.noncompactNormalizedSU2 g
  rw [clear_section_factor h g a d b k hg, ← mul_assoc, ← clear_spherical_tw, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [clear_word_factor (w j) s g a d b k hg]
  ring

private theorem projected_word_polynomial (μ : Measure ComplexSU2) (hhaar : μ.IsHaarMeasure)
    (hp : IsProbabilityMeasure μ) (ℓ : ℕ) (w : KPContHolomorphicKGeneration.RealLieWord) :
    ∃ (n m : ℕ) (v : Fin n → KPContHolomorphicKGeneration.RealLieWord) (c : Fin n → ℂ)
      (p : Fin m → Polynomial ℂ) (h : Fin m → HS ℓ),
      (∀ s g, tw s g * (∑ r, (p r).eval s • (h r : PrincipalSeries positiveParameter)) g =
        ∑ j, c j * KPContHolomorphicKGeneration.complexSphericalWord (v j) s g) ∧
      ∀ k, (∑ r, (p r).eval 0 • (h r : PrincipalSeries positiveParameter)) (complexSU2Embedding k) =
        characterAverage positiveParameter μ ℓ
          (KPContHolomorphicKGeneration.rightWord positiveParameter w (sphericalSection positiveParameter))
          (complexSU2Embedding k) := by
  classical
  letI := hhaar
  obtain ⟨n,v,c,ev⟩ := sphericalWord_character_projector_words μ hp.measure_univ ℓ w
  obtain ⟨N,m,h,p,hh,eh⟩ := sphericalWord_polynomial_harmonic_band w
  let u : Fin m → HS ℓ := fun r => ⟨cProj μ hp ℓ (h r), cProj_mem μ hhaar hp ℓ (h r)⟩
  have ec (s : ℂ) (k : ComplexSU2) :
      (∑ r, (p r).eval s • (u r : PrincipalSeries positiveParameter)) (complexSU2Embedding k) =
        ∑ j, c j * KPContHolomorphicKGeneration.complexSphericalWord (v j) s (complexSU2Embedding k) := by
    rw [← ev]
    have ee : (fun t : ComplexSU2 => star (su2HarmonicCharacter ℓ t) *
        KPContHolomorphicKGeneration.complexSphericalWord w s (complexSU2Embedding k * complexSU2Embedding t)) =
        (fun t => star (su2HarmonicCharacter ℓ t) *
          (∑ r, (p r).eval s • h r) (complexSU2Embedding k * complexSU2Embedding t)) := by
      funext t
      rw [← complexSU2Embedding.map_mul, eh]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [ee]
    have eavg := cProj_sum_eval μ hp ℓ h (fun r => (p r).eval s) (complexSU2Embedding k)
    rw [characterAverage_formula] at eavg
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at eavg
    rw [eavg]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u]
  refine ⟨n,m,v,c,p,u,?_,?_⟩
  · intro s
    exact compact_to_global s _ v c (ec s)
  · intro k
    rw [ec, ← ev]
    rw [characterAverage_formula]
    push_cast
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    rw [KPContHolomorphicKGeneration.complexSphericalWord_zero]

private theorem harmonic_polynomial_word_family (μ : Measure ComplexSU2) (hhaar : μ.IsHaarMeasure)
    (hp : IsProbabilityMeasure μ) (ℓ : ℕ) (f : HS ℓ) :
    ∃ (n m : ℕ) (v : Fin n → KPContHolomorphicKGeneration.RealLieWord)
      (c : Fin n → Polynomial ℂ) (p : Fin m → Polynomial ℂ) (h : Fin m → HS ℓ),
      (∀ s g, tw s g * (∑ r, (p r).eval s • (h r : PrincipalSeries positiveParameter)) g =
        ∑ j, (c j).eval s * KPContHolomorphicKGeneration.complexSphericalWord (v j) s g) ∧
      (∑ r, (p r).eval 0 • h r) = f := by
  classical
  obtain ⟨t,w,d,ew⟩ := native_harmonic_finite_words ℓ f f.property
  choose n m v c p h eg e0 using (fun j => projected_word_polynomial μ hhaar hp ℓ (w j))
  let I := (j : Fin t) × Fin (n j)
  let J := (j : Fin t) × Fin (m j)
  let ei : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let ej : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card I,Fintype.card J,fun j => v (ei j).1 (ei j).2,
    fun j => Polynomial.C (d (ei j).1 * c (ei j).1 (ei j).2),
    fun r => Polynomial.C (d (ej r).1) * p (ej r).1 (ej r).2,
    fun r => h (ej r).1 (ej r).2, ?_, ?_⟩
  · intro s g
    simp only [Polynomial.eval_C, Polynomial.eval_mul, Submodule.coe_sum,
      Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [ei.sum_comp (fun j : I => d j.1 * c j.1 j.2 *
      KPContHolomorphicKGeneration.complexSphericalWord (v j.1 j.2) s g),
      ej.sum_comp (fun r : J => d r.1 * (p r.1 r.2).eval s * (h r.1 r.2 : PrincipalSeries positiveParameter) g),
      Fintype.sum_sigma, Fintype.sum_sigma]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have he := eg j s g
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at he
    calc
      ∑ r, tw s g * (d j * (p j r).eval s * (h j r : PrincipalSeries positiveParameter) g) =
          d j * (tw s g * ∑ r, (p j r).eval s * (h j r : PrincipalSeries positiveParameter) g) := by
        simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r hr; ring
      _ = d j * ∑ r, c j r * KPContHolomorphicKGeneration.complexSphericalWord (v j r) s g := by rw [he]
      _ = _ := by simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r hr; ring
  · apply Subtype.ext
    apply compactRestriction_injective positiveParameter
    ext k
    change ((∑ r, (Polynomial.C (d (ej r).1) * p (ej r).1 (ej r).2).eval 0 •
      h (ej r).1 (ej r).2 : HS ℓ) : PrincipalSeries positiveParameter) (complexSU2Embedding k) = _
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rw [ej.sum_comp (fun r : J => d r.1 * (p r.1 r.2).eval 0 *
      (h r.1 r.2 : PrincipalSeries positiveParameter) (complexSU2Embedding k)), Fintype.sum_sigma]
    have hp0 (j : Fin t) := e0 j k
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hp0
    have eqsum : (∑ j, d j * ∑ r, (p j r).eval 0 * (h j r : PrincipalSeries positiveParameter) (complexSU2Embedding k)) =
        ∑ j, d j * characterAverage positiveParameter μ ℓ
          (KPContHolomorphicKGeneration.rightWord positiveParameter (w j) (sphericalSection positiveParameter))
          (complexSU2Embedding k) := by simp_rw [hp0]
    have hnative : (∑ j, d j • KPContHolomorphicKGeneration.rightWord positiveParameter (w j)
        (sphericalSection positiveParameter)) = (f : PrincipalSeries positiveParameter) := by
      apply Subtype.ext
      funext g
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [ew]
      simp_rw [KPContHolomorphicKGeneration.complexSphericalWord_zero]
    have hsum := cProj_sum_eval μ hp ℓ
      (fun j => KPContHolomorphicKGeneration.rightWord positiveParameter (w j) (sphericalSection positiveParameter)) d
      (complexSU2Embedding k)
    rw [hnative] at hsum
    simp_rw [cProj_eval] at hsum
    have hself := cProj_self_compact μ hhaar hp ℓ f f.property k
    rw [cProj_eval] at hself
    change _ = (f : PrincipalSeries positiveParameter) (complexSU2Embedding k)
    calc
      _ = ∑ j, d j * ∑ r, (p j r).eval 0 * (h j r : PrincipalSeries positiveParameter) (complexSU2Embedding k) := by
        apply Finset.sum_congr rfl; intro j hj; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r hr; ring
      _ = _ := eqsum
      _ = _ := hsum.symm.trans hself

private theorem harmonic_clearing_assembly (ℓ : ℕ) (f : HS ℓ) :
    ∃ (n : ℕ) (w : Fin n → KPContHolomorphicKGeneration.RealLieWord)
      (q : ℂ → ℂ) (b : Fin n → ℂ → ℂ),
      AnalyticOnNhd ℂ q Set.univ ∧ q 0 = 1 ∧
      (∀ j, AnalyticOnNhd ℂ (b j) Set.univ) ∧
      ∀ s g, q s * tw s g * (f : PrincipalSeries positiveParameter) g =
        ∑ j, b j s * KPContHolomorphicKGeneration.complexSphericalWord (w j) s g := by
  classical
  obtain ⟨μ,hhaar,hprob⟩ := exists_su2_probability_haar
  letI : Module.Finite ℂ (HS ℓ) := KPCplxHarmonicIntertwinerSpectrum.harmonicKType_finite positiveParameter ℓ
  letI : Module.Free ℂ (HS ℓ) := Module.Free.of_divisionRing ℂ (HS ℓ)
  let B := Module.finBasis ℂ (HS ℓ)
  let d := Module.finrank ℂ (HS ℓ)
  choose n m v c p h eg e0 using (fun j : Fin d => harmonic_polynomial_word_family μ hhaar hprob ℓ (B j))
  let H (j : Fin d) (s : ℂ) : HS ℓ := ∑ r, (p j r).eval s • h j r
  have H0 (j : Fin d) : H j 0 = B j := e0 j
  let A (s : ℂ) : Matrix (Fin d) (Fin d) ℂ := fun i j => B.equivFun (H j s) i
  have Aentire : ∀ i j, AnalyticOnNhd ℂ (fun s => A s i j) Set.univ := by
    intro i j
    change AnalyticOnNhd ℂ (fun s => B.equivFun (∑ r, (p j r).eval s • h j r) i) Set.univ
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.analyticOnNhd_fun_sum
    intro r hr
    exact (AnalyticOnNhd.eval_polynomial (p j r)).mul analyticOnNhd_const
  have A0 : A 0 = 1 := by
    ext i j
    simp only [A,H0,Module.Basis.equivFun_apply,Module.Basis.repr_self,Matrix.one_apply]
    simp [Finsupp.single_apply,eq_comm]
  obtain ⟨q,b,hq,q0,hb,eb⟩ := normalized_adjugate_clearing A Aentire
    (by rw [A0,Matrix.det_one]; exact one_ne_zero) (B.equivFun f)
  have eH (s : ℂ) : ∑ j, b j s • H j s = q s • f := by
    apply B.equivFun.injective
    ext i
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have he := eb s i
    change (∑ j, b j s * A s i j) = q s * B.equivFun f i
    simpa only [mul_comm] using he
  let I := (j : Fin d) × Fin (n j)
  let ei : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun j => v (ei j).1 (ei j).2, q,
    fun j s => b (ei j).1 s * (c (ei j).1 (ei j).2).eval s, hq,q0,?_,?_⟩
  · intro j
    exact (hb (ei j).1).mul (AnalyticOnNhd.eval_polynomial (c (ei j).1 (ei j).2))
  · intro s g
    have ef := congrArg (fun h : HS ℓ => (h : PrincipalSeries positiveParameter) g) (eH s)
    simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at ef
    rw [ei.sum_comp (fun j : I => (b j.1 s * (c j.1 j.2).eval s) *
      KPContHolomorphicKGeneration.complexSphericalWord (v j.1 j.2) s g),Fintype.sum_sigma]
    calc
      q s * tw s g * (f : PrincipalSeries positiveParameter) g =
          tw s g * (q s * (f : PrincipalSeries positiveParameter) g) := by ring
      _ = tw s g * ∑ j, b j s * (H j s : PrincipalSeries positiveParameter) g := by rw [ef]
      _ = ∑ j, b j s * (tw s g * (H j s : PrincipalSeries positiveParameter) g) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring
      _ = ∑ j, b j s * ∑ r, (c j r).eval s * KPContHolomorphicKGeneration.complexSphericalWord (v j r) s g := by
        apply Finset.sum_congr rfl
        intro j hj
        have he := eg j s g
        change tw s g * (∑ r, (p j r).eval s • (h j r : PrincipalSeries positiveParameter)) g = _ at he
        have hh : (H j s : PrincipalSeries positiveParameter) = ∑ r, (p j r).eval s • (h j r : PrincipalSeries positiveParameter) := by
          simp only [H,Submodule.coe_sum,Submodule.coe_smul]
        rw [hh,he]
      _ = _ := by
        apply Finset.sum_congr rfl; intro j hj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r hr; ring

end HarmonicClearingAssembly

theorem local_harmonic_cleared_word_reconstruction
    (ℓ : ℕ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter)
    (hf : f ∈ KPCplxIntertwinerEigenvalues.harmonicKType KPCplxPrincipalSeriesCharts.positiveParameter ℓ) :
    ∃ (n : ℕ) (w : Fin n → KPContHolomorphicKGeneration.RealLieWord)
      (q : ℂ → ℂ) (b : Fin n → ℂ → ℂ),
      AnalyticOnNhd ℂ q Set.univ ∧ q 0 = 1 ∧
      (∀ j, AnalyticOnNhd ℂ (b j) Set.univ) ∧
      ∀ s : ℂ, ∀ a : KPCplxCharacterHaar.ComplexGL2,
        q s * Complex.exp (2 * s * (Real.log
          (‖((Matrix.GeneralLinearGroup.det a : ℂˣ) : ℂ)‖ /
            KPCplxPrincipalSeriesCharts.bottomRowNormSq a) : ℂ)) * f a =
          ∑ j, b j s * KPContHolomorphicKGeneration.complexSphericalWord (w j) s a := by
  exact harmonic_clearing_assembly ℓ ⟨f, hf⟩

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal

end

end
