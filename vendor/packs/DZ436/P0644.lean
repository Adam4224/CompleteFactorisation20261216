-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0637
public import DZ436.P0624
public import DZ436.P0599
public import DZ436.P0627
public import DZ436.P0635
public import DZ436.P0560
public import DZ436.P0571
public import DZ436.P0632
public import DZ436.P0386

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FirstRootNondegeneracy
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem diagonal_one (R : PrincipalMellin.ActualRecipe S η) :
    diagonal R (1 : R.A.G) = 1 := by
  unfold diagonal localIdele
  simp only [Prod.fst_one, Prod.snd_one, Pi.one_apply, KPRationalAdelicSplitting.localIdele,
    map_one, Finset.prod_const_one, one_mul]
  unfold KPRationalAdelicSplitting.pglA KPRationalAdelicSplitting.A KPRationalAdelicSplitting.ATuple
  have ht : KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 1 = 1 := by
    ext v
    simp [KPRationalAdelicSplitting.ATuple, KPRationalAdelicSplitting.ACoordinates, KPStandardLocalRootLifts.A,
      KPLocalCover.sectionMap, KubotaRankTwo.d]
    have hm : (Matrix.GeneralLinearGroup.mkOfDetNeZero
        (!![(1 : KPHilbert.Completion F v), 0; 0, 1]) (by simp)) =
        (1 : Matrix.GeneralLinearGroup (Fin 2) (KPHilbert.Completion F v)) := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk 1 1
    rw [hm]
  change KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12
      (KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 1)) = 1
  rw [ht, map_one, map_one]

theorem first_root_derivatives_nondegenerate (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R)
    (J : FirstRootProjected R N A B) :
    (∀ v, fourier R J.base.sources.dq
      (firstRootDerivatives R J.cutoffs (J.base.realization.theta v)) 1 ≠ 0) ∧
    (∀ v, firstRootDerivatives R J.cutoffs (J.base.realization.theta v) ≠ 0) ∧
    Nontrivial (Functions R) := by
  have hm : firstRootMultiplier R J.cutoffs (1 : R.A.G) = 1 := by
    simp [firstRootMultiplier, DHCubic.angular]
  have hp (v : R.A.UnitQuotient) : fourier R J.base.sources.dq
      (firstRootDerivatives R J.cutoffs (J.base.realization.theta v)) 1 ≠ 0 := by
    rw [← diagonal_one R,
      RootDerivatives.firstRootDerivatives_period R N A B J v 1, hm, one_mul, J.radial]
    exact FiniteWhittakerProjectors.radialProfile_one_ne_zero R J.cutoffs
  have hn (v : R.A.UnitQuotient) :
      firstRootDerivatives R J.cutoffs (J.base.realization.theta v) ≠ 0 := by
    intro hz
    apply hp v
    rw [hz]
    simp [MomentSources.fourier]
  exact ⟨hp, hn, inferInstance⟩

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ResidualTensorRootDifferentiation
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical TensorProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem first_root_fixed_stage_tensors_exists (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R)
    (J : FirstRootProjected R N A B)
    (hNative : RootDerivatives.SourceNativeLie R J.base.factorization) :
    Nontrivial (RestrictedTensorSimple.Core (actualLocal R J.base.factorization.finiteData)
      J.base.factorization.references J.base.factorization.bad) ∧
    ∀ v, ∃ (s : RestrictedTensorSimple.Level J.base.factorization.bad)
      (x : ∀ p : s.val, actualLocal R J.base.factorization.finiteData p),
      s.val = J.base.factorization.bad ∧
      RootDerivatives.tensorFunction R J.base.factorization s x =
        firstRootDerivatives R J.cutoffs (J.base.realization.theta v) ∧
      (∀ p : s.val, J.base.factorization.ell p (x p) ≠ 0) ∧
      (∀ p : s.val, x p ≠ 0) ∧
      fourier R J.base.sources.dq (RootDerivatives.tensorFunction R J.base.factorization s x) 1 ≠ 0 := by
  have he : ∀ v, ∃ (s : RestrictedTensorSimple.Level J.base.factorization.bad)
      (x : ∀ p : s.val, actualLocal R J.base.factorization.finiteData p),
      s.val = J.base.factorization.bad ∧
      RootDerivatives.tensorFunction R J.base.factorization s x =
        firstRootDerivatives R J.cutoffs (J.base.realization.theta v) := by
    intro v
    obtain ⟨s,x,hs,hx⟩ := J.base.factorization.selected_frozen_stage v
    have hxθ : RootDerivatives.tensorFunction R J.base.factorization s x =
        J.base.realization.theta v := by
      change J.base.factorization.coreMap _ = _
      rw [← hx]
      exact J.base.factorization.selected_eq v
    refine ⟨s,RootDerivatives.nativeRootTupleList R J.base.factorization s J.cutoffs
      (Finset.univ : Finset (InfinitePlace F)).toList x,hs,?_⟩
    rw [RootDerivatives.native_firstRoots_pure R J.base.factorization hNative,hxθ]
  have hn := first_root_derivatives_nondegenerate R N A B J
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := J.base.factorization.detected
    refine ⟨⟨J.base.factorization.selected v, 0, ?_⟩⟩
    intro hz
    apply hv
    rw [← J.base.factorization.selected_eq, hz, map_zero]
    simp [MomentSources.fourier]
  · intro v
    obtain ⟨s, x, hs, hx⟩ := he v
    have hp : fourier R J.base.sources.dq
        (RootDerivatives.tensorFunction R J.base.factorization s x) 1 ≠ 0 := by
      rw [hx]
      exact hn.1 v
    have hprod : (∏ p : s.val, J.base.factorization.ell p (x p)) ≠ 0 := by
      rw [← J.base.factorization.product_exact]
      exact hp
    have hell (p : s.val) : J.base.factorization.ell p (x p) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hprod) p (Finset.mem_univ p)
    refine ⟨s, x, hs, hx, hell, ?_, hp⟩
    intro p hz
    apply hell p
    rw [hz, map_zero]

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FirstRootFlatPreimageGerms
section








noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem first_root_flat_preimages_exists
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R)
    (J : FirstRootProjected R N A B) :
    ∃ Q : AdmissibleFlatSources R, Q.dq = J.base.sources.dq ∧
      Nontrivial (KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 Q.K) ∧
      ∀ v, ∃ C : RootDerivatives.FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 (Q.flat v),
        C.numerator 0 = firstRootDerivatives R J.cutoffs (J.base.realization.theta v) ∧
        (Q.flat v).val 0 ≠ 0 ∧ C.numerator 0 ≠ 0 ∧
        fourier R J.base.sources.dq (C.numerator 0) 1 ≠ 0 := by
  obtain ⟨Q, hdq, hC⟩ := RootDerivatives.firstRoot_sources R J.base.sources J.base.realization J.cutoffs
  have hn := first_root_derivatives_nondegenerate R N A B J
  have hnonzero (v : R.A.UnitQuotient)
      (C : RootDerivatives.FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 (Q.flat v))
      (hpin : C.numerator 0 = firstRootDerivatives R J.cutoffs (J.base.realization.theta v)) :
      C.numerator 0 ≠ 0 := by
    rw [hpin]
    exact hn.2.1 v
  have hnt : Nontrivial (KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 Q.K) := by
    obtain ⟨C, hpin⟩ := hC (1 : R.A.UnitQuotient)
    exact RootDerivatives.flat_nontrivial_of_residue Q.iwasawa C (hnonzero _ C hpin)
  refine ⟨Q, hdq, hnt, ?_⟩
  intro v
  obtain ⟨C, hpin⟩ := hC v
  have hCne := hnonzero v C hpin
  refine ⟨C, hpin, C.zero_section_ne_zero Q.iwasawa hCne, hCne, ?_⟩
  rw [hpin]
  exact hn.1 v

theorem first_root_realization_exists
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R)
    (J : FirstRootProjected R N A B) :
    ∃ (Q : AdmissibleFlatSources R) (T : Realization R Q),
      Q.dq = J.base.sources.dq ∧
      (∀ v, T.theta v = firstRootDerivatives R J.cutoffs (J.base.realization.theta v)) ∧
      (∀ v, (Q.flat v).val 0 ≠ 0) ∧ (∀ v, T.theta v ≠ 0) ∧
      (∀ v, fourier R Q.dq (T.theta v) 1 ≠ 0) ∧
      Nontrivial (KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 Q.K) := by
  obtain ⟨Q, hdq, hnt, hC⟩ := first_root_flat_preimages_exists  R hR N A B J
  let P : JointRootAlignedSources R N := ⟨hR, N, rfl, Q⟩
  obtain ⟨C₀, ⟨H⟩⟩ := selected_scalar_source_exists  R P
  have hg := fun v => selected_source_smooth_germ_of_scalar_germ  R P C₀ v (H v)
  choose G hG using hg
  let T : Realization R Q := EisensteinSmoothGerms.assemble C₀ G
  have hp (v) : T.theta v = firstRootDerivatives R J.cutoffs (J.base.realization.theta v) := by
    obtain ⟨C, hpin, _, _, _⟩ := hC v
    exact (funext (fun g => RootDerivatives.FlatScalarResidue.value_unique
      (RootDerivatives.realizationScalarResidue T v) C g)).trans hpin
  have hn := first_root_derivatives_nondegenerate R N A B J
  exact ⟨Q, T, hdq, hp, fun v => (hC v).choose_spec.2.1,
    fun v => by rw [hp]; exact hn.2.1 v,
    fun v => by rw [hdq, hp]; exact hn.1 v, hnt⟩

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.FirstRootHarishChandraHeckeRecovery
section







noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical TensorProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem first_root_hc_span_recovery (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R)
    (J : FirstRootProjected R N A B)
    (hNative : RootDerivatives.SourceNativeLie R J.base.factorization)
    {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (hdq : Q.dq = J.base.sources.dq)
    (hpin : ∀ v, T.theta v = firstRootDerivatives R J.cutoffs (J.base.realization.theta v))
    (hsource : ∀ v, (Q.flat v).val 0 ≠ 0)
    (hperiod : ∀ v, fourier R Q.dq (T.theta v) 1 ≠ 0)
    (hfrozen : ∀ v, ∃ (s : RestrictedTensorSimple.Level J.base.factorization.bad)
      (x : ∀ p : s.val, actualLocal R J.base.factorization.finiteData p),
      s.val = J.base.factorization.bad ∧
      RootDerivatives.tensorFunction R J.base.factorization s x =
        firstRootDerivatives R J.cutoffs (J.base.realization.theta v) ∧
      (∀ p : s.val, J.base.factorization.ell p (x p) ≠ 0) ∧
      (∀ p : s.val, x p ≠ 0) ∧
      fourier R J.base.sources.dq (RootDerivatives.tensorFunction R J.base.factorization s x) 1 ≠ 0) :
    hcHeckeSpan J.base.realization ≤ hcHeckeSpan T ∧
      (∀ v, T.theta v ≠ 0) ∧ Nontrivial (Functions R) := by
  have hn (v : R.A.UnitQuotient) : T.theta v ≠ 0 := by
    intro hz
    apply hperiod v
    rw [hz]
    simp [MomentSources.fourier]
  refine ⟨?_, hn, inferInstance⟩
  apply RootDerivatives.frozen_hc_recovery_of_differential_stability R J.base.factorization T
    KPGlobalResidualConstruction.NativeComplexHCOperators.operators
  · intro v hv
    exact RootDerivatives.complexHC_algebra_cyclic _
      KPGlobalResidualConstruction.NativeComplexHCAlgebraic.native_operators_simple v hv
  · intro s x w hw i hm
    have hh := hNative s w hw i (PiTensorProduct.tprod ℂ x)
    rw [FourierContinuation.HCGeneration.tensorSlot_tprod] at hh
    change RootDerivatives.tensorFunction R J.base.factorization s
      (Function.update x ⟨Sum.inl w,hw⟩
        (KPGlobalResidualConstruction.NativeComplexHCOperators.operators i
          (x ⟨Sum.inl w,hw⟩))) = _ at hh
    change RootDerivatives.tensorFunction R J.base.factorization s
      (Function.update x ⟨Sum.inl w,hw⟩
        (KPGlobalResidualConstruction.NativeComplexHCOperators.operators i
          (x ⟨Sum.inl w,hw⟩))) ∈ RootDerivatives.wordRecovery R T
    rw [hh]
    have hd := RootDerivatives.wordRecovery_word R T hm
      [(FourierContinuation.HCGeneration.actualLieIndexEquiv (F := F)).symm (w,i)]
    simpa only [KPContActualSphericalRightFieldIdentification.actualRightWord,
      RootDerivatives.tensorFunction, FiniteWhittakerProjectors.tensorFunction] using hd
  · intro v
    obtain ⟨s,x,hs,hx,hell,hne,hfour⟩ := hfrozen v
    exact ⟨s,x,hs,hx.trans (hpin v).symm,hne⟩

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FirstRootFlatLifts
section








noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical Topology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

end DedekindZetaZeroFree.ThetaExpansion

end

section

noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem first_root_flat_lift_exists
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R)
    (J : FirstRootProjected R N A B)
    (hNative : RootDerivatives.SourceNativeLie R J.base.factorization) : Nonempty (FirstRootLift R N A B J) := by
  classical
  obtain ⟨Q, T, hdq, hpin, hsource, htheta, hperiod, hflat⟩ :=
    first_root_realization_exists  R hR N A B J
  obtain ⟨hcore, hfrozen⟩ := first_root_fixed_stage_tensors_exists R N A B J hNative
  obtain ⟨hhc, _, _⟩ := first_root_hc_span_recovery R N A B J hNative T
    hdq hpin hsource hperiod hfrozen
  choose s x hs hx hell hnx hpx using hfrozen
  let D := J.base.factorization
  let D' : SourceFactorization R Q T := {
    finiteData := D.finiteData
    references := D.references
    bad := D.bad
    bad_exact := D.bad_exact
    ell := D.ell
    reference_value := D.reference_value
    scalarSlot := D.scalarSlot
    coreMap := D.coreMap
    selected := fun v => RestrictedTensorSimple.stageInclusion _ D.references D.bad (s v)
      (PiTensorProduct.tprod ℂ (x v))
    selected_eq := fun v => (hx v).trans (hpin v).symm
    selected_frozen_stage := fun v => ⟨s v, x v, hs v, rfl⟩
    core_injective := D.core_injective
    core_same_residue := fun z => ⟨hhc (D.core_same_residue z).1, (D.core_same_residue z).2⟩
    finite_intertwining := D.finite_intertwining
    complex_intertwining := D.complex_intertwining
    product_integrable := by rw [hdq]; exact D.product_integrable
    product_exact := by rw [hdq]; exact D.product_exact
    spherical_reference := D.spherical_reference
    detected_tensor := by rw [hdq]; exact D.detected_tensor
    period_integrable := fun v g => FourierContinuation.theta_period_integrable T v g
    detected := by obtain ⟨v, _⟩ := D.detected; exact ⟨v, hperiod v⟩ }
  let C : JointExteriorCoefficientSources R N := {
    aligned := hR
    transport := N
    transport_exact := rfl
    sources := Q
    realization := T
    factorization := D'
    localHaarTransport := fun q => by
      have hh := J.base.localHaarTransport q
      rw [J.base.transport_exact] at hh
      exact hh
    exterior := ⟨J.base.exterior.rational_exact, J.base.exterior.crt_product,
      J.base.exterior.local_exact⟩ }
  exact ⟨⟨C, hdq, hpin⟩⟩

end DedekindZetaZeroFree.ThetaExpansion

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.SphericalProductNonvanishing
section








noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.RootDerivatives
open NumberField MeasureTheory MomentSources FourierContinuation FourierContinuation.ComplexLines
open KPCplxActualImage KPCplxWhittakerUnique
open KPActualReflectionData.StandardLocalSource
open KPReferenceChange.StandardComplexImage
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem prepared_spherical_period_ne_zero {Q : AdmissibleFlatSources R}
    {T : Realization R Q} (D : SourceFactorization R Q T)
    (K : PreparedSphericalTensor R D)
    (L : ∀w:InfinitePlace F,Theta frequency →L[ℂ] ℂ)
    (hr : ∀w v,L w (coreInStandardImage v)=D.ell (Sum.inl w) v)
    (hn : ∀w,L w sphericalSeed≠0) :
    fourier R Q.dq K.value 1 ≠ 0 := by
  rw [K.product_at_one]
  apply Finset.prod_ne_zero_iff.mpr
  intro p h_all
  rcases p with ⟨p,hp⟩
  cases p with
  | inl w =>
    rw [K.spherical w hp,←hr,coreInStandardImage_spherical]
    exact hn w
  | inr q =>
    have hq : q∈R.A.Sf := by
      have h := (D.bad_exact (Sum.inr q)).mp (K.stage_exact ▸ hp)
      rcases h with ⟨w,h⟩ | ⟨q0,h,hq0⟩
      · cases h
      · cases h;exact hq0
    rw [K.finite_value ⟨q,hq⟩ hp]
    exact one_ne_zero

theorem factorization_source_detected {Q : AdmissibleFlatSources R}
    {T : Realization R Q} (D : SourceFactorization R Q T) :
    ∃v,(Q.flat v).val 0≠0 ∧ T.theta v≠0 ∧ fourier R Q.dq (T.theta v) 1≠0 := by
  obtain ⟨v,hv⟩ := D.detected
  have ht : T.theta v≠0 := by
    intro h
    apply hv
    rw [h]
    simp [MomentSources.fourier]
  refine ⟨v,?_,ht,hv⟩
  exact (realizationScalarResidue T v).zero_section_ne_zero Q.iwasawa ht

theorem prepared_spherical_period_product {Q : AdmissibleFlatSources R}
    {T : Realization R Q} (D : SourceFactorization R Q T)
    (K : PreparedSphericalTensor R D)
    (L : ∀w:InfinitePlace F,Theta frequency →L[ℂ] ℂ)
    (hr : ∀w v,L w (coreInStandardImage v)=D.ell (Sum.inl w) v) :
    fourier R Q.dq K.value 1 = ∏w,L w sphericalSeed := by
  rw [K.product_at_one]
  have hm (w:InfinitePlace F) : Sum.inl w∈K.stage.val := by
    rw [K.stage_exact]
    exact (D.bad_exact _).mpr (Or.inl ⟨w,rfl⟩)
  let e : InfinitePlace F → K.stage.val := fun w=>⟨Sum.inl w,hm w⟩
  symm
  apply Fintype.prod_of_injective e
  · intro a b h
    exact Sum.inl_injective (congrArg Subtype.val h)
  · rintro ⟨p,hp⟩ h
    cases p with
    | inl w => exact False.elim (h ⟨w,rfl⟩)
    | inr q =>
      have hq:q∈R.A.Sf := by
        rcases (D.bad_exact _).mp (K.stage_exact ▸ hp) with ⟨w,h⟩|⟨q0,h,hq0⟩
        · cases h
        · cases h;exact hq0
      exact K.finite_value ⟨q,hq⟩ hp
  · intro w
    change L w sphericalSeed = D.ell (Sum.inl w) (K.entries ⟨Sum.inl w,hm w⟩)
    rw [K.spherical,←hr,coreInStandardImage_spherical]

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.SphericalCoreGeneration
section








noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.RootDerivatives
open NumberField MeasureTheory MomentSources FourierContinuation FourierContinuation.ComplexLines
open KPCplxActualImage KPCplxWhittakerUnique
open KPActualReflectionData.StandardLocalSource
open KPReferenceChange.StandardComplexImage
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem actualRightWord_eq_adelic (R : PrincipalMellin.ActualRecipe S η)
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
    (f : Functions R) :
    KPContActualSphericalRightFieldIdentification.actualRightWord F R.A.zeta12 R.A.primitive_zeta12 w f =
      AdelicRightLieWords.actualRightWord F R.A.zeta12 R.A.primitive_zeta12 w f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [KPContActualSphericalRightFieldIdentification.actualRightWord, AdelicRightLieWords.actualRightWord]
    rw [ih]
    rfl

theorem prepared_spherical_entries_ne_zero {Q : AdmissibleFlatSources R}
    {T : Realization R Q} (D : SourceFactorization R Q T)
    (K : PreparedSphericalTensor R D) : ∀p,K.entries p≠0 := by
  rintro ⟨p,hp⟩
  cases p with
  | inl w =>
    rw [K.spherical w hp]
    exact sphericalCoreSeed_ne_zero
  | inr q =>
    have hq : q∈R.A.Sf := by
      have h := (D.bad_exact (Sum.inr q)).mp (K.stage_exact ▸ hp)
      rcases h with ⟨w,h⟩ | ⟨q0,h,hq0⟩
      · cases h
      · cases h;exact hq0
    intro hz
    have hh := K.finite_value ⟨q,hq⟩ hp
    rw [hz,map_zero] at hh
    exact zero_ne_one hh

theorem core_spherical_generated_of_realization {Q Q0 : AdmissibleFlatSources R}
    {T : Realization R Q} (D : SourceFactorization R Q T)
    (K : PreparedSphericalTensor R D) (hNative : SourceNativeLie R D)
    (T0 : Realization R Q0) (hT0 : ∀v,T0.theta v=K.value) :
    ∀x,D.coreMap x∈ThetaExpansion.sphericalHCSpan R K.value := by
  have hs : hcHeckeSpan T≤hcHeckeSpan T0 := by
    apply frozen_hc_recovery_of_differential_stability R D T0
      KPGlobalResidualConstruction.NativeComplexHCOperators.operators
    · intro v hv
      exact complexHC_algebra_cyclic _
        KPGlobalResidualConstruction.NativeComplexHCAlgebraic.native_operators_simple v hv
    · intro s x w hw i hm
      have hh := hNative s w hw i (PiTensorProduct.tprod ℂ x)
      rw [FourierContinuation.HCGeneration.tensorSlot_tprod] at hh
      change _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inl w,hw⟩
        (KPGlobalResidualConstruction.NativeComplexHCOperators.operators i (x ⟨Sum.inl w,hw⟩)))=_ at hh
      rw [hh]
      have hd := wordRecovery_word R T0 hm
        [(FourierContinuation.HCGeneration.actualLieIndexEquiv (F:=F)).symm (w,i)]
      simpa only [KPContActualSphericalRightFieldIdentification.actualRightWord,_root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction] using hd
    · intro v
      exact ⟨K.stage,K.entries,K.stage_exact,(hT0 v).symm,
        prepared_spherical_entries_ne_zero D K⟩
  have he : hcHeckeSpan T0≤ThetaExpansion.sphericalHCSpan R K.value := by
    apply Submodule.span_le.mpr
    rintro f ⟨v,a,w,rfl⟩
    rw [hT0]
    exact Submodule.subset_span ⟨a,w,by rw [actualRightWord_eq_adelic R]⟩
  intro x
  exact he (hs (D.core_same_residue x).1)
end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.ProjectedFactorization
section






noncomputable section
open scoped Classical NumberField Topology TensorProduct
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources ThetaExpansion NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
variable (I : R.A.Sf → Type) [∀ q, Fintype (I q)]
variable (c : ∀ q, I q → ℂ) (t : ∀ q, I q → q.val.adicCompletion F)
variable {Q' : AdmissibleFlatSources R} (T' : Realization R Q')
variable (hdq : Q'.dq = A.sources.dq)
variable (hpin : ∀ v, T'.theta v = rootProjectorWord R I c t
  (Finset.univ : Finset R.A.Sf).toList (A.realization.theta v))

include I c t hdq hpin

theorem projected_rows_recovery
    (hn : ∀ v, fourier R Q'.dq (T'.theta v) 1 ≠ 0) :
    ∀ v, A.realization.theta v ∈ finiteTranslateSpan R T' := by
  intro v
  let D := A.factorization
  let l := (Finset.univ : Finset R.A.Sf).toList
  obtain ⟨s,x,hs,hx⟩ := D.selected_frozen_stage v
  have hS (q : R.A.Sf) : Sum.inr q.val ∈ s.val := by
    rw [hs]
    exact (D.bad_exact _).mpr (Or.inr ⟨q.val,rfl,q.property⟩)
  let y := rootTensorWord R D I c t s hS l x
  have hx' : tensorFunction R D s x = A.realization.theta v := by
    change D.coreMap _ = _
    rw [← hx]
    exact D.selected_eq v
  have hy' : tensorFunction R D s y = T'.theta v := by
    rw [hpin, ← hx', ← rootTensorWord_function]
  have hp : (∏ p : s.val, D.ell p (y p)) ≠ 0 := by
    rw [← D.product_exact]
    change fourier R A.sources.dq (tensorFunction R D s y) 1 ≠ 0
    rw [hy', ← hdq]
    exact hn v
  have hny (p : s.val) : y p ≠ 0 := by
    have he : D.ell p (y p) ≠ 0 := (Finset.prod_ne_zero_iff.mp hp) p (Finset.mem_univ p)
    exact fun h => he (by rw [h,map_zero])
  let C : Finset s.val := Finset.univ.filter (fun p => ∃ q : KPFinitePlace F, p.val = Sum.inr q)
  have hC (p : s.val) (hp : p ∈ C) : ∃ q : KPFinitePlace F, p.val = Sum.inr q :=
    (Finset.mem_filter.mp hp).2
  have hm : tensorFunction R D s y ∈ finiteTranslateSpan R T' := by
    rw [hy']
    exact Submodule.subset_span ⟨v,1,by simp⟩
  have hr := tensor_slots_recovery R D T' s x y C hC (fun p _ => hny p) hm
  have he : (fun p : s.val => if p ∈ C then x p else y p) = x := by
    funext p
    obtain ⟨p,hp⟩ := p
    cases p with
    | inl w =>
      have hpc : (⟨Sum.inl w,hp⟩ : s.val) ∉ C := by simp [C]
      rw [if_neg hpc]
      exact rootTensorWord_arch R D I c t s hS l x w hp
    | inr q =>
      have hpc : (⟨Sum.inr q,hp⟩ : s.val) ∈ C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨q,rfl⟩⟩
      rw [if_pos hpc]
  rw [he,hx'] at hr
  exact hr

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.DifferentiatedTensorFactorization
section







noncomputable section
open scoped Classical NumberField Topology TensorProduct
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources ThetaExpansion NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
variable (I : R.A.Sf → Type) [∀ q, Fintype (I q)]
variable (c : ∀ q, I q → ℂ) (t : ∀ q, I q → q.val.adicCompletion F)
variable {Q' : AdmissibleFlatSources R} (T' : Realization R Q')
variable (hdq : Q'.dq = A.sources.dq)
variable (hpin : ∀ v, T'.theta v = _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.rootProjectorWord R I c t
  (Finset.univ : Finset R.A.Sf).toList (A.realization.theta v))

include I c t hdq hpin

theorem projected_factorization_native
    (hn : ∀ v, fourier R Q'.dq (T'.theta v) 1 ≠ 0)
    (hNative : SourceNativeLie R A.factorization) :
    ∃ D' : SourceFactorization R Q' T', SourceNativeLie R D' ∧
      (∀ q, D'.finiteData q = A.factorization.finiteData q) ∧
      (∀ q, (D'.finiteData q).haar = (A.factorization.finiteData q).haar) ∧
      ExteriorCoefficients R Q' T' D' := by
  let D := A.factorization
  have hf := fun v => FiniteWhittakerProjectors.selected_rootProjectorWord_frozen R D I c t
    (Finset.univ : Finset R.A.Sf).toList v
  choose s x hs hx using hf
  have hsp := FiniteWhittakerProjectors.projected_rows_recovery R A I c t T' hdq hpin hn
  have hhc := FiniteWhittakerProjectors.hcHeckeSpan_le_of_finite_recovery R A.realization T' hsp
  let D' : SourceFactorization R Q' T' := {
    finiteData := D.finiteData
    references := D.references
    bad := D.bad
    bad_exact := D.bad_exact
    ell := D.ell
    reference_value := D.reference_value
    scalarSlot := D.scalarSlot
    coreMap := D.coreMap
    selected := fun v => RestrictedTensorSimple.stageInclusion _ D.references D.bad (s v) (PiTensorProduct.tprod ℂ (x v))
    selected_eq := fun v => (hx v).trans (hpin v).symm
    selected_frozen_stage := fun v => ⟨s v,x v,hs v,rfl⟩
    core_injective := D.core_injective
    core_same_residue := fun z => ⟨hhc (D.core_same_residue z).1,(D.core_same_residue z).2⟩
    finite_intertwining := D.finite_intertwining
    complex_intertwining := D.complex_intertwining
    product_integrable := by rw [hdq]; exact D.product_integrable
    product_exact := by rw [hdq]; exact D.product_exact
    spherical_reference := D.spherical_reference
    detected_tensor := by rw [hdq]; exact D.detected_tensor
    period_integrable := fun v g => FourierContinuation.theta_period_integrable T' v g
    detected := by obtain ⟨v,_⟩ := D.detected; exact ⟨v,hn v⟩ }
  refine ⟨D',hNative,fun _ => rfl,fun _ => rfl,?_⟩
  exact ⟨A.exterior.rational_exact,A.exterior.crt_product,A.exterior.local_exact⟩
end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.NormalizedFiniteProjector
section







noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources ThetaExpansion NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem finite_projector_native
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R)
    (hNative : SourceNativeLie R A.base.factorization) :
    ∃ J : FirstRootProjected R N A B, SourceNativeLie R J.base.factorization := by
  obtain ⟨C,I,inst,c,t,he,hle,hsub,hcut⟩ := FiniteWhittakerProjectors.cutoff_word_exists R A B
  letI := inst
  obtain ⟨Q,T,hdq,hpin⟩ := projected_realization R  hR A.base I c t
    (Finset.univ : Finset R.A.Sf).toList
  have hrad (v : R.A.UnitQuotient) (y : R.A.G) :
      fourier R Q.dq (T.theta v) (diagonal R y) = firstRootRadialProfile R C y := by
    rw [hdq,hpin]
    exact hcut v y
  have hd1 : diagonal R (1 : R.A.G) = 1 := by
    unfold diagonal localIdele
    simp only [Prod.fst_one, Prod.snd_one, Pi.one_apply, KPRationalAdelicSplitting.localIdele,
      map_one, Finset.prod_const_one, one_mul]
    unfold KPRationalAdelicSplitting.pglA KPRationalAdelicSplitting.A KPRationalAdelicSplitting.ATuple
    have ht : KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 1 = 1 := by
      ext v
      simp [KPRationalAdelicSplitting.ATuple, KPRationalAdelicSplitting.ACoordinates, KPStandardLocalRootLifts.A,
        KPLocalCover.sectionMap, KubotaRankTwo.d]
      have hm : (Matrix.GeneralLinearGroup.mkOfDetNeZero
          (!![(1 : KPHilbert.Completion F v), 0; 0, 1]) (by simp)) =
          (1 : Matrix.GeneralLinearGroup (Fin 2) (KPHilbert.Completion F v)) := by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp
      change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk 1 1
      rw [hm]
    change KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 1)) = 1
    rw [ht,map_one,map_one]
  have hn (v : R.A.UnitQuotient) : fourier R Q.dq (T.theta v) 1 ≠ 0 := by
    rw [← hd1,hrad]
    exact FiniteWhittakerProjectors.radialProfile_one_ne_zero R C
  obtain ⟨D,hDN,hM,hH,E⟩ := projected_factorization_native R A.base I c t T hdq hpin hn hNative
  let base : JointExteriorCoefficientSources R N := {
    aligned := hR
    transport := N
    transport_exact := rfl
    sources := Q
    realization := T
    factorization := D
    localHaarTransport := fun q => by
      have hh := A.base.localHaarTransport q
      rw [A.base.transport_exact] at hh
      exact hh.trans (congrArg (fun μ => ENNReal.ofReal (PoissonS.integerVolume F q) • μ) (hH q).symm)
    exterior := E }
  exact ⟨⟨C,he,hle,hsub,base,hrad⟩,hDN⟩
end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.ExteriorDigitExtraction
section







noncomputable section
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}

def exteriorDigitValue (D : SourceFactorization R Q T)
    (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : ThetaBranch.ExteriorPrime R.A) : ℂ :=
  OrbitExpansion.exteriorSlotValue R D p.val
    (OrbitExpansion.reverseTuple R x 1 m d (Sum.inr p.val))

theorem reverseTuple_period (D : SourceFactorization R Q T)
    (v : R.A.UnitQuotient) (x : Fˣ) (y : R.A.G) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    Function.HasFiniteMulSupport (exteriorDigitValue R D m x d) ∧
    fourier R Q.dq (T.theta v) (OrbitExpansion.restrictedLift R (OrbitExpansion.reverseTuple R x y m d)) =
      (∏ᶠ p, exteriorDigitValue R D m x d p) *
      fourier R Q.dq (T.theta v)
        (diagonal R (R.A.diagonal x) *
          KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 * diagonal R y) := by
  let b := OrbitExpansion.reverseTuple R x y m d
  let a := OrbitExpansion.exteriorRestriction R b
  let g := OrbitExpansion.sRestriction R b
  obtain ⟨P, hP⟩ := OrbitExpansion.exterior_tuple_finite_exceptional R a
  have h := OrbitExpansion.fourier_exterior_tuple R D v a g
    (by intro p; simp [g, OrbitExpansion.sRestriction, p.property])
    (by intro w hw; exact ite_eq_right hw) P hP
  have he (p : ThetaBranch.ExteriorPrime R.A) :
      OrbitExpansion.exteriorSlotValue R D p.val (a (Sum.inr p.val)) = exteriorDigitValue R D m x d p := by
    have ha : a (Sum.inr p.val) = b (Sum.inr p.val) := by simp [a, p.property]
    rw [ha]
    dsimp only [b, exteriorDigitValue]
    rw [OrbitExpansion.reverseTuple_exterior, OrbitExpansion.reverseTuple_exterior]
  simp_rw [he] at h
  refine ⟨h.1, ?_⟩
  have hb := congrArg (OrbitExpansion.restrictedLift R) (OrbitExpansion.splitTuple R b)
  rw [map_mul] at hb
  rw [hb, h.2]
  congr 1
  exact OrbitExpansion.sReverseTuple_period R T v x y m d

theorem fourier_diagonal_mul_norm (v : R.A.UnitQuotient) (x y : R.A.G) (g : Group R) :
    ‖fourier R Q.dq (T.theta v) (diagonal R x * diagonal R y * g)‖ =
      ‖fourier R Q.dq (T.theta v) (diagonal R (x * y) * g)‖ := by
  have he := congrArg (OrbitExpansion.restrictedLift R) (OrbitExpansion.sDiagonalTuple_mul R x y)
  simp only [map_mul, OrbitExpansion.restrictedLift_centralTuple] at he
  change diagonal R x * diagonal R y =
    KPAdelicCoverRestrictedProduct.pglCentralInjection F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.centralProduct F (OrbitExpansion.sDiagonalDefect R x y)) *
        diagonal R (x * y) at he
  rw [he, mul_assoc, OrbitExpansion.fourier_left_central, norm_mul]
  have hc : ‖(KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.centralProduct F (OrbitExpansion.sDiagonalDefect R x y)) : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := 3) _ (by decide)
    let ε := KPAdelicCoverRestrictedProduct.centralProduct F (OrbitExpansion.sDiagonalDefect R x y)
    have h : ε ^ 3 = 1 := Subtype.ext ε.property
    have hp : KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12 ε ^ 3 = 1 := by
      rw [← map_pow, h, map_one]
    exact congrArg (fun z : ℂˣ => (z : ℂ)) hp
  rw [hc, one_mul]

theorem orbit_reverse_norm (D : SourceFactorization R Q T)
    (v : R.A.UnitQuotient)
    (i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A)
    (y : R.A.G) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    ‖orbitFrequencyValue R Q T v i (signedArgument R m false y d)‖ =
      ‖∏ᶠ p, exteriorDigitValue R D m (Quotient.out i.1 * i.2.val) d p‖ *
      ‖fourier R Q.dq (T.theta v)
        (diagonal R (R.A.diagonal (Quotient.out i.1 * i.2.val) / y) *
          KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)‖ := by
  rw [orbitFrequencyValue_eq_fourier]
  change ‖fourier R Q.dq (T.theta v)
    (OrbitExpansion.restrictedLift R (OrbitExpansion.reverseTuple R (Quotient.out i.1 * i.2.val) y m d))‖ = _
  rw [(reverseTuple_period R D v _ y m d).2, norm_mul,
    mul_assoc, OrbitExpansion.globalWeyl_diagonal, ← mul_assoc, fourier_diagonal_mul_norm]
  rfl

end DedekindZetaZeroFree.OrbitFrequencies
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.LocalBruhatNorms
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)
abbrev localRho (p : KPFinitePlace F) :=
  KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
    p (D.finiteData p).inducing (D.finiteData p).inducing.polarization
    (D.finiteData p).haar (D.finiteData p).haar_integer
private lemma norm_rep_left {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ell : V →ₗ[ℂ] ℂ) (n g : G) (φ : V) (c : ℂ)
    (h : ell (ρ n (ρ g φ)) = c * ell (ρ g φ)) (hc : ‖c‖ = 1) :
    ‖ell (ρ (n * g) φ)‖ = ‖ell (ρ g φ)‖ := by
  rw [map_mul, Module.End.mul_apply, h, norm_mul, hc, one_mul]
lemma local_ell_left_root_norm (p : KPFinitePlace F) (t : p.adicCompletion F)
    (g : KPPGLLocalCover.CubicPGL2 F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (φ : actualLocal R D.finiteData (Sum.inr p)) :
    ‖D.ell (Sum.inr p) (localRho R D p
      (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) t * g) φ)‖ =
    ‖D.ell (Sum.inr p) (localRho R D p g φ)‖ := by
  exact norm_rep_left (localRho R D p) (D.ell (Sum.inr p)) _ g φ _
    (ExteriorWhittakerValues.StoredWhittaker.ell_finite_root R D p t (localRho R D p g φ))
    (Circle.norm_coe _)
end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)

private lemma norm_rep_central {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ell : V →ₗ[ℂ] ℂ) (a b z c : G) (φ : V) (u : ℂ)
    (he : a * b = z * c) (hg : ρ z (ρ c φ) = u • ρ c φ) (hu : ‖u‖ = 1) :
    ‖ell (ρ (a * b) φ)‖ = ‖ell (ρ c φ)‖ := by
  rw [he, map_mul, Module.End.mul_apply, hg, map_smul, norm_smul, hu, one_mul]

lemma local_ell_torus_product_norm (p : KPFinitePlace F)
    (x y : (p.adicCompletion F)ˣ)
    (φ : actualLocal R D.finiteData (Sum.inr p)) :
    ‖D.ell (Sum.inr p) (localRho R D p
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) x *
       KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) y) φ)‖ =
    ‖D.ell (Sum.inr p) (localRho R D p
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) (x * y)) φ)‖ := by
  have hc : ‖(KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12
      (KPHilbert.B3 F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) x y ^ 2) : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := 3) _ (by decide)
    let ε := KPHilbert.B3 F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) x y ^ 2
    have he : ε ^ 3 = 1 := Subtype.ext ε.property
    have h := congrArg (KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12) he
    simpa only [ε, map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun z : ℂˣ => (z : ℂ)) h
  exact norm_rep_central (localRho R D p) (D.ell (Sum.inr p)) _ _ _ _ φ _
    (KPPGLLocalCover.A_mul F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) x y)
    (KPRankOneShellRepair.actualCanonicalImage_ordinary_genuine F R.A.zeta12
      R.A.primitive_zeta12 p (D.finiteData p).inducing (D.finiteData p).inducing.polarization
      (D.finiteData p).haar (D.finiteData p).haar_integer _ _) hc

private lemma norm_rep_bruhat {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ell : V →ₗ[ℂ] ℂ) (a w n n' b l c : G) (φ : V)
    (he : a * w * n = n' * (a * b * l))
    (hr : ‖ell (ρ (n' * (a * b * l)) φ)‖ = ‖ell (ρ (a * b * l) φ)‖)
    (ht : ‖ell (ρ (a * b) (ρ l φ))‖ = ‖ell (ρ c (ρ l φ))‖) :
    ‖ell (ρ (a * w * n) φ)‖ = ‖ell (ρ c (ρ l φ))‖ := by
  rw [he, hr, map_mul, Module.End.mul_apply, ht]

theorem local_ell_bruhat_norm (p : KPFinitePlace F) (x H : (p.adicCompletion F)ˣ)
    (φ : actualLocal R D.finiteData (Sum.inr p)) :
    ‖D.ell (Sum.inr p) (localRho R D p
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) x *
       KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) *
       KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) (H : p.adicCompletion F)) φ)‖ =
    ‖D.ell (Sum.inr p) (localRho R D p
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) (x * -(H⁻¹ ^ 2)))
      (localRho R D p
        (KPPGLLocalCover.LowerN F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)
          (H⁻¹ : (p.adicCompletion F)ˣ)) φ))‖ := by
  have hcomm := KPCorrectedBruhatLifts.quotient_upper_diagonal F R.A.zeta12
    R.A.primitive_zeta12 (Sum.inr p) ((H⁻¹ : p.adicCompletion F) * (x : p.adicCompletion F)) x
  have hx : (H⁻¹ : p.adicCompletion F) * (x : p.adicCompletion F) /
      (x : p.adicCompletion F) = (H⁻¹ : p.adicCompletion F) := by simp
  rw [hx] at hcomm
  have he :
      KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) x *
      KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) *
      KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) (H : p.adicCompletion F) =
      KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)
        ((H⁻¹ : p.adicCompletion F) * (x : p.adicCompletion F)) *
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) x *
       KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) (-(H⁻¹ ^ 2)) *
       KPPGLLocalCover.LowerN F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) (H⁻¹ : (p.adicCompletion F)ˣ)) := by
    rw [mul_assoc, KPCorrectedBruhatLifts.quotient_weyl_upper]
    simp only [← mul_assoc]
    rw [hcomm]
    simp only [mul_assoc, Units.val_inv_eq_inv_val]
  exact norm_rep_bruhat (localRho R D p) (D.ell (Sum.inr p)) _ _ _ _ _ _ _ φ he
    (local_ell_left_root_norm R D p _ _ φ)
    (local_ell_torus_product_norm R D p x (-(H⁻¹ ^ 2)) _)

private lemma norm_rep_map_three {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] (f : G →* H) (ρ : Representation ℂ H V)
    (ell : V →ₗ[ℂ] ℂ) (a b c d : G) (φ : V)
    (h : ‖ell (ρ (f a * f b * f c) φ)‖ = ‖ell (ρ (f d) φ)‖) :
    ‖ell (ρ (f (a * b * c)) φ)‖ = ‖ell (ρ (f d) φ)‖ := by
  simpa only [map_mul] using h

theorem local_ell_bruhat_norm_of_compact (p : ThetaBranch.ExteriorPrime R.A)
    (x H : (p.val.adicCompletion F)ˣ)
    (hc : KPStandardLocalRootLifts.LowerN F R.A.zeta12 R.A.primitive_zeta12
      (Sum.inr p.val) (H⁻¹ : (p.val.adicCompletion F)ˣ) ∈
      KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)) :
    ‖OrbitExpansion.exteriorSlotValue R D p.val
      (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) x *
       KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
       KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (H : p.val.adicCompletion F))‖ =
    ‖OrbitExpansion.exteriorSlotValue R D p.val
      (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (x * -(H⁻¹ ^ 2)))‖ := by
  have h := local_ell_bruhat_norm R D p.val x H (D.references (Sum.inr p.val))
  have hf := (D.spherical_reference p.val p.property).2 _ hc
  change localRho R D p.val
    (KPPGLLocalCover.LowerN F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
      (H⁻¹ : (p.val.adicCompletion F)ˣ)) (D.references (Sum.inr p.val)) = _ at hf
  rw [hf] at h
  exact norm_rep_map_three
    (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
    (localRho R D p.val) (D.ell (Sum.inr p.val)) _ _ _ _ (D.references (Sum.inr p.val)) h

end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)

lemma exterior_upper_mem (p : ThetaBranch.ExteriorPrime R.A) (t : KPTameCompact.O F p.val) :
    KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) t ∈
      KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) := by
  change _ ∈ KPAdelicCoverRestrictedProduct.finiteCompact F R.A.zeta12 R.A.primitive_zeta12 p.val
  rw [KPAdelicCoverRestrictedProduct.finiteCompact, dite_eq_right (ExteriorWhittakerValues.exterior_not_bad p)]
  refine ⟨KPStandardLocalRootLifts.integralN F p.val t, ?_⟩
  exact (KPStandardLocalRootLifts.N_eq_compact F R.A.zeta12 R.A.primitive_zeta12 p.val
    (fun h => ExteriorWhittakerValues.exterior_not_bad p (Or.inr h)) t).symm

lemma exterior_lower_mem (p : ThetaBranch.ExteriorPrime R.A) (t : KPTameCompact.O F p.val) :
    KPStandardLocalRootLifts.LowerN F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) t ∈
      KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) := by
  change _ ∈ KPAdelicCoverRestrictedProduct.finiteCompact F R.A.zeta12 R.A.primitive_zeta12 p.val
  rw [KPAdelicCoverRestrictedProduct.finiteCompact, dite_eq_right (ExteriorWhittakerValues.exterior_not_bad p)]
  refine ⟨KPStandardLocalRootLifts.integralLowerN F p.val t, ?_⟩
  exact (KPStandardLocalRootLifts.LowerN_eq_compact F R.A.zeta12 R.A.primitive_zeta12 p.val
    (fun h => ExteriorWhittakerValues.exterior_not_bad p (Or.inr h)) t).symm

lemma exterior_weyl_mem (p : ThetaBranch.ExteriorPrime R.A) :
    KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) ∈
      KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) := by
  change _ ∈ KPAdelicCoverRestrictedProduct.finiteCompact F R.A.zeta12 R.A.primitive_zeta12 p.val
  rw [KPAdelicCoverRestrictedProduct.finiteCompact, dite_eq_right (ExteriorWhittakerValues.exterior_not_bad p)]
  refine ⟨KPStandardLocalRootLifts.integralW F p.val, ?_⟩
  exact (KPStandardLocalRootLifts.W_eq_compact F R.A.zeta12 R.A.primitive_zeta12 p.val
    (fun h => ExteriorWhittakerValues.exterior_not_bad p (Or.inr h))).symm

private lemma slot_right_fixed {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] (f : G →* H) (ρ : Representation ℂ H V)
    (ell : V →ₗ[ℂ] ℂ) (a k : G) (v : V) (hk : ρ (f k) v = v) :
    ell (ρ (f (a * k)) v) = ell (ρ (f a) v) := by
  rw [map_mul, map_mul, Module.End.mul_apply, hk]

theorem exterior_integral_digit_value (p : ThetaBranch.ExteriorPrime R.A)
    (x : (p.val.adicCompletion F)ˣ) (t : KPTameCompact.O F p.val) :
    OrbitExpansion.exteriorSlotValue R D p.val
      (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) x *
       KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
       KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) t) =
    OrbitExpansion.exteriorSlotValue R D p.val
      (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) x) := by
  have hc := (KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)).mul_mem
    (exterior_weyl_mem R p) (exterior_upper_mem R p t)
  have hf := (D.spherical_reference p.val p.property).2 _ hc
  have h := slot_right_fixed
    (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
    (localRho R D p.val) (D.ell (Sum.inr p.val))
    (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) x)
    (KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
     KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) t)
    (D.references (Sum.inr p.val)) hf
  simpa only [mul_assoc] using h

theorem exterior_nonintegral_digit_norm (p : ThetaBranch.ExteriorPrime R.A)
    (x H : (p.val.adicCompletion F)ˣ)
    (hH : (H⁻¹ : p.val.adicCompletion F) ∈ KPTameCompact.O F p.val) :
    ‖OrbitExpansion.exteriorSlotValue R D p.val
      (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) x *
       KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
       KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (H : p.val.adicCompletion F))‖ =
    ‖OrbitExpansion.exteriorSlotValue R D p.val
      (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (x * -(H⁻¹ ^ 2)))‖ :=
  local_ell_bruhat_norm_of_compact R D p x H (by
    simpa only [Units.val_inv_eq_inv_val] using exterior_lower_mem R p ⟨_, hH⟩)
end DedekindZetaZeroFree.OrbitFrequencies
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.SphericalValueBounds
section






noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField IsDedekindDomain ValuativeRel
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma completion_integer_of_valuation_le_one (p : KPFinitePlace F) (a : F)
    (ha : p.valuation F a ≤ 1) :
    algebraMap F (p.adicCompletion F) a ∈ KPTameCompact.O F p := by
  letI : (Valued.v : Valuation (p.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  apply (ValuativeRel.isEquiv (ValuativeRel.valuation (p.adicCompletion F))
    (Valued.v : Valuation (p.adicCompletion F) (WithZero (Multiplicative ℤ)))).le_one_iff_le_one.mpr
  change Valued.v (a : p.adicCompletion F) ≤ 1
  rwa [HeightOneSpectrum.adicCompletion.valued_coe]

abbrev RowPrime (m : ThetaReflectionData.Row R.A) :=
  ThetaDigitAverage.rowPrimes R.A m.val m.property

def rowExterior (m : ThetaReflectionData.Row R.A) (p : RowPrime R m) :
    ThetaBranch.ExteriorPrime R.A :=
  ⟨p.val, ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1⟩

def digitLift (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : RowPrime R m) : 𝓞 F :=
  (ThetaDigitAverage.residueLifts (RowPrime R m)).lift p (d p)

def rationalDigit (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : RowPrime R m) : F :=
  -(digitLift R m d p : F) / (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A (rowExterior R m p)) : F)

lemma digitLift_residue (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : RowPrime R m) :
    Ideal.Quotient.mk p.val.asIdeal (digitLift R m d p) = d p :=
  ThetaDigitAverage.ResidueLifts.residue_lift _ _ _

lemma digitParameter_at_row (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : RowPrime R m) :
    KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p.val) (digitParameter R m d) =
      algebraMap F (p.val.adicCompletion F) (rationalDigit R m d p) := by
  simp only [digitParameter, map_sum]
  rw [Finset.sum_eq_single p]
  · rw [DedekindZetaZeroFree.KPRationalAdelicSplitting.eval_localAdele, Pi.single_eq_same]
    simp only [rationalDigit, digitLift, map_div₀, map_neg,
      IsScalarTower.algebraMap_apply (𝓞 F) F (p.val.adicCompletion F)]
    rfl
  · intro q hq hqp
    apply Pi.single_eq_of_ne
    exact fun he => hqp (Subtype.ext he.symm)
  · intro hp
    exact False.elim (hp (Finset.mem_univ p))

lemma digitParameter_off_row (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : KPFinitePlace F)
    (hp : p ∉ RowPrime R m) :
    KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p) (digitParameter R m d) = 0 := by
  simp only [digitParameter, map_sum]
  apply Finset.sum_eq_zero
  intro q hq
  apply Pi.single_eq_of_ne
  exact fun he => hp (he.symm ▸ q.property)

lemma zero_digit_integral (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : RowPrime R m) (hd : d p = 0) :
    algebraMap F (p.val.adicCompletion F) (rationalDigit R m d p) ∈ KPTameCompact.O F p.val := by
  apply completion_integer_of_valuation_le_one
  have hs : digitLift R m d p ∈ p.val.asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((digitLift_residue R m d p).trans hd)
  have hv := DigitMasks.valuation_le_exp_neg_one
    ((p.val.valuation_lt_one_iff_mem (K := F) _).mpr hs)
  change p.val.valuation F (-((digitLift R m d p : 𝓞 F) : F) /
    (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A (rowExterior R m p)) : F)) ≤ 1
  have hg := DigitMasks.generator_valuation R (rowExterior R m p)
  change p.val.valuation F _ = WithZero.exp (-1 : ℤ) at hg
  rw [map_div₀, Valuation.map_neg, hg]
  exact (div_le_one₀ (by simp)).mpr hv

lemma nonzero_digitLift (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : RowPrime R m) (hd : d p ≠ 0) :
    (digitLift R m d p : F) ≠ 0 := by
  have hs : digitLift R m d p ∉ p.val.asIdeal := by
    intro h
    exact hd ((digitLift_residue R m d p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  intro h
  have hz : digitLift R m d p = 0 := Subtype.ext h
  exact hs (hz ▸ p.val.asIdeal.zero_mem)

lemma nonzero_digit_valuation (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : RowPrime R m) (hd : d p ≠ 0) :
    p.val.valuation F (rationalDigit R m d p) = WithZero.exp (1 : ℤ) := by
  have hs : digitLift R m d p ∉ p.val.asIdeal := by
    intro h
    exact hd ((digitLift_residue R m d p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  have hg := DigitMasks.generator_valuation R (rowExterior R m p)
  change p.val.valuation F _ = WithZero.exp (-1 : ℤ) at hg
  simp only [rationalDigit, map_div₀, Valuation.map_neg,
    p.val.valuation_eq_one_iff_notMem.mpr hs, hg, one_div, ← WithZero.exp_neg, neg_neg]

lemma nonzero_digit_inverse_integral (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : RowPrime R m) (hd : d p ≠ 0) :
    algebraMap F (p.val.adicCompletion F) ((rationalDigit R m d p)⁻¹) ∈ KPTameCompact.O F p.val := by
  apply completion_integer_of_valuation_le_one
  rw [map_inv₀, nonzero_digit_valuation R m d p hd, ← WithZero.exp_neg,
    ← WithZero.exp_zero, WithZero.exp_le_exp]
  norm_num
end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField IsDedekindDomain
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)

lemma exteriorDigitValue_eq_slot (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : ThetaBranch.ExteriorPrime R.A) :
    exteriorDigitValue R D m x d p = OrbitExpansion.exteriorSlotValue R D p.val
      (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
        (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x) *
       KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
       KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
        (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p.val) (digitParameter R m d))) := by
  rw [exteriorDigitValue, OrbitExpansion.reverseTuple_exterior]
  have h := DedekindZetaZeroFree.KPRationalAdelicSplitting.eval_localIdele F (Sum.inr p.val) (Sum.inr p.val)
    (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)
  simp only [Pi.mulSingle_eq_same] at h
  change Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p.val)).toMonoidHom
    (KPRationalAdelicSplitting.localIdele F (Sum.inr p.val)
      (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)) = _ at h
  exact congrArg (fun z => OrbitExpansion.exteriorSlotValue R D p.val
    (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) z *
      KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
      KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
        (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p.val) (digitParameter R m d)))) h

lemma exterior_diagonal_slot (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ) :
    OrbitExpansion.exteriorSlotValue R D p.val
      (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
        (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)) = D.exteriorValue R p x := by
  unfold SourceFactorization.exteriorValue
  have h := DedekindZetaZeroFree.KPRationalAdelicSplitting.eval_localIdele F (Sum.inr p.val) (Sum.inr p.val)
    (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)
  simp only [Pi.mulSingle_eq_same] at h
  change Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p.val)).toMonoidHom
    (KPRationalAdelicSplitting.localIdele F (Sum.inr p.val)
      (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)) = _ at h
  exact congrArg (fun z => OrbitExpansion.exteriorSlotValue R D p.val
    (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) z)) h.symm

lemma exteriorDigitValue_off_row (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : ThetaBranch.ExteriorPrime R.A)
    (hp : p.val ∉ RowPrime R m) :
    exteriorDigitValue R D m x d p = D.exteriorValue R p x := by
  rw [exteriorDigitValue_eq_slot, digitParameter_off_row R m d p.val hp]
  have h := exterior_integral_digit_value R D p
    (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x) 0
  simpa only [ZeroMemClass.coe_zero] using h.trans (exterior_diagonal_slot R D p x)

lemma exteriorDigitValue_zero (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : RowPrime R m) (hp : d p = 0) :
    exteriorDigitValue R D m x d (rowExterior R m p) = D.exteriorValue R (rowExterior R m p) x := by
  rw [exteriorDigitValue_eq_slot]
  have he := digitParameter_at_row R m d p
  change KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr (rowExterior R m p).val)
    (digitParameter R m d) = _ at he
  rw [he]
  have h := exterior_integral_digit_value R D (rowExterior R m p)
    (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)
    ⟨_, zero_digit_integral R m d p hp⟩
  exact h.trans (exterior_diagonal_slot R D _ x)

def digitUnit (m : ThetaReflectionData.Row R.A) (d : ThetaDigitAverage.Dig (RowPrime R m))
    (p : RowPrime R m) (hp : d p ≠ 0) : Fˣ :=
  Units.mk0 (rationalDigit R m d p) (div_ne_zero (neg_ne_zero.mpr (nonzero_digitLift R m d p hp))
    (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A (rowExterior R m p))).ne_zero)

lemma exteriorDigitValue_nonzero_norm (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : RowPrime R m) (hp : d p ≠ 0) :
    ‖exteriorDigitValue R D m x d (rowExterior R m p)‖ =
      ‖D.exteriorValue R (rowExterior R m p) (x * -((digitUnit R m d p hp)⁻¹ ^ 2))‖ := by
  let H := Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom (digitUnit R m d p hp)
  have hi : (H⁻¹ : p.val.adicCompletion F) ∈ KPTameCompact.O F p.val := by
    simpa only [H, digitUnit, Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mk0,
      map_inv₀, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using nonzero_digit_inverse_integral R m d p hp
  have h := exterior_nonintegral_digit_norm R D (rowExterior R m p)
    (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x) H hi
  rw [exteriorDigitValue_eq_slot]
  have he := digitParameter_at_row R m d p
  change KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr (rowExterior R m p).val)
    (digitParameter R m d) = _ at he
  rw [he]
  have hr : Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom
      (x * -((digitUnit R m d p hp)⁻¹ ^ 2)) =
      Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x * -(H⁻¹ ^ 2) := by
    apply Units.ext
    simp only [Units.coe_map, Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      map_mul, map_neg, map_pow, map_inv₀, H]
  rw [← hr] at h
  have hs := exterior_diagonal_slot R D (rowExterior R m p) (x * -((digitUnit R m d p hp)⁻¹ ^ 2))
  dsimp only [rowExterior] at hs h ⊢
  rw [hs] at h
  simpa only [H, digitUnit, Units.coe_map, Units.val_mk0,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using h
end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField IsDedekindDomain
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)

lemma spherical_symbol_norm (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ) :
    ‖ThetaBranch.symbol R.A R.σ p (ThetaBranch.localUnit R.A R.probe.allowed p x)‖ = 1 := by
  unfold ThetaBranch.symbol
  let u := (isUnit_iff_ne_zero.mpr (ThetaBranch.unitResidue_ne_zero p.val _
    (ThetaBranch.localUnit_order R.A R.probe.allowed p x))).unit
  have h := Complex.norm_eq_one_of_mem_rootsOfUnity
    ((ThetaBranch.residueCharacter R.A R.σ p).apply_mem_rootsOfUnity u)
  simpa only [MulChar.coe_equivToUnitHom, u, IsUnit.unit_spec] using h

lemma spherical_norm_le_one (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ) :
    ‖ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p x‖ ≤ 1 := by
  rw [ThetaBranch.sphericalFactor, norm_mul, norm_zpow, spherical_symbol_norm R, one_zpow, mul_one]
  have hQ : (1 : ℝ) ≤ Fintype.card (DHCubic.Residue F p.val) := by
    exact_mod_cast Fintype.card_pos (α := DHCubic.Residue F p.val)
  have hg := DedekindZetaZeroFree.ThetaPhaseSeparation.norm_gaussTwo R.A R.σ (Characters.psi R) (Characters.primitive R) p
  unfold ThetaBranch.gaussTwo at hg
  unfold sexticSphericalCoefficient
  split_ifs with hn h0 h1
  · norm_num
  · rw [norm_zpow, Complex.norm_natCast]
    rw [← Real.rpow_intCast]
    apply Real.rpow_le_one_of_one_le_of_nonpos hQ
    exact_mod_cast neg_nonpos.mpr (Int.ediv_nonneg (by omega) (by norm_num : (0 : ℤ) ≤ 3))
  · rw [norm_mul, norm_mul, hg, mul_one, norm_zpow, Complex.norm_natCast,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_one₀
    · rw [← Real.rpow_intCast]
      apply Real.rpow_le_one_of_one_le_of_nonpos hQ
      exact_mod_cast neg_nonpos.mpr (Int.ediv_nonneg (by omega) (by norm_num : (0 : ℤ) ≤ 3))
    · positivity
    · exact (inv_le_one₀ (by positivity)).mpr ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hQ))
  · norm_num

include E in
lemma exteriorValue_norm_le_one (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ) :
    ‖D.exteriorValue R p x‖ ≤ 1 := by
  rw [E.rational_exact]
  exact spherical_norm_le_one R p x

include E in
lemma exteriorValue_zero_of_order_neg (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ)
    (hx : ThetaBranch.order p.val x < 0) : D.exteriorValue R p x = 0 := by
  rw [E.rational_exact]
  simp only [ThetaBranch.sphericalFactor, sexticSphericalCoefficient, ite_eq_left hx, zero_mul]

lemma digitUnit_order (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : RowPrime R m) (hp : d p ≠ 0) :
    ThetaBranch.order p.val (digitUnit R m d p hp) = -1 := by
  simp only [ThetaBranch.order, digitUnit, Units.val_mk0, nonzero_digit_valuation R m d p hp,
    WithZero.log_exp]

lemma digit_shift_order (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : RowPrime R m) (hp : d p ≠ 0) :
    ThetaBranch.order p.val (x * -((digitUnit R m d p hp)⁻¹ ^ 2)) = ThetaBranch.order p.val x + 2 := by
  rw [DedekindZetaZeroFree.ThetaBranch.ord_mul]
  have hn (z : Fˣ) : ThetaBranch.order p.val (-z) = ThetaBranch.order p.val z := by
    simp only [ThetaBranch.order, Units.val_neg, Valuation.map_neg]
  rw [hn, ← zpow_natCast, DedekindZetaZeroFree.ThetaBranch.ord_zpow, ← zpow_neg_one, DedekindZetaZeroFree.ThetaBranch.ord_zpow,
    digitUnit_order R m d p hp]
  ring

include E in
lemma exteriorDigitValue_norm_le_one (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : ThetaBranch.ExteriorPrime R.A) :
    ‖exteriorDigitValue R D m x d p‖ ≤ 1 := by
  by_cases hp : p.val ∈ RowPrime R m
  · let q : RowPrime R m := ⟨p.val, hp⟩
    have he : rowExterior R m q = p := Subtype.ext rfl
    rw [← he]
    by_cases hd : d q = 0
    · rw [exteriorDigitValue_zero R D m x d q hd]
      exact exteriorValue_norm_le_one R D E _ _
    · rw [exteriorDigitValue_nonzero_norm R D m x d q hd]
      exact exteriorValue_norm_le_one R D E _ _
  · rw [exteriorDigitValue_off_row R D m x d p hp]
    exact exteriorValue_norm_le_one R D E p x

include E in
lemma exteriorDigitValue_zero_below (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (p : ThetaBranch.ExteriorPrime R.A)
    (hx : ThetaBranch.order p.val x < if p.val ∈ RowPrime R m then -2 else 0) :
    exteriorDigitValue R D m x d p = 0 := by
  by_cases hp : p.val ∈ RowPrime R m
  · rw [ite_eq_left hp] at hx
    let q : RowPrime R m := ⟨p.val, hp⟩
    have he : rowExterior R m q = p := Subtype.ext rfl
    rw [← he]
    by_cases hd : d q = 0
    · rw [exteriorDigitValue_zero R D m x d q hd]
      exact exteriorValue_zero_of_order_neg R D E _ _ (by dsimp [rowExterior, q]; omega)
    · apply norm_eq_zero.mp
      rw [exteriorDigitValue_nonzero_norm R D m x d q hd,
        exteriorValue_zero_of_order_neg R D E, norm_zero]
      change ThetaBranch.order q.val _ < 0
      rw [digit_shift_order R]
      dsimp [q]
      omega
  · rw [ite_eq_right hp] at hx
    rw [exteriorDigitValue_off_row R D m x d p hp]
    exact exteriorValue_zero_of_order_neg R D E p x hx
end DedekindZetaZeroFree.OrbitFrequencies
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField IsDedekindDomain
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T) (E : ExteriorCoefficients R Q T D)

def digitExterior (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) : ℂ := ∏ᶠ p, exteriorDigitValue R D m x d p

lemma digitExterior_finite (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) :
    Function.HasFiniteMulSupport (exteriorDigitValue R D m x d) :=
  (reverseTuple_period R D 1 x 1 m d).1

include E in
lemma digitExterior_norm_le_one (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) : ‖digitExterior R D m x d‖ ≤ 1 := by
  have ht := finprod_eq_prod_of_mulSupport_subset (f := exteriorDigitValue R D m x d)
    (s := (digitExterior_finite R D m x d).toFinset)
    (by intro p hp; exact (digitExterior_finite R D m x d).mem_toFinset.mpr hp)
  rw [digitExterior, ht]
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => exteriorDigitValue_norm_le_one R D E m x d p)

include E in
lemma digitExterior_order_lower (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (hx : digitExterior R D m x d ≠ 0)
    (p : ThetaBranch.ExteriorPrime R.A) :
    (if p.val ∈ RowPrime R m then -2 else 0) ≤ ThetaBranch.order p.val x := by
  by_contra hn
  have hz := exteriorDigitValue_zero_below R D E m x d p (by omega)
  exact hx (finprod_eq_zero _ p hz (digitExterior_finite R D m x d))

lemma valuation_eq_exp_order (p : KPFinitePlace F) (x : Fˣ) :
    p.valuation F (x : F) = WithZero.exp (-ThetaBranch.order p x) := by
  simpa only [ThetaBranch.order, neg_neg] using
    (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr x.ne_zero)).symm

include E in
lemma digitExterior_row_square_integral (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (RowPrime R m)) (hx : digitExterior R D m x d ≠ 0) :
    ((ThetaReflectionData.rowUnit R.A m ^ 2 * x : Fˣ) : F) ∈ R.A.R := by
  intro p hp
  have he := digitExterior_order_lower R D E m x d hx ⟨p, hp⟩
  have hn : 0 ≤ ThetaBranch.order p (ThetaReflectionData.rowUnit R.A m) := by
    have hm := m.val.property p hp
    change p.valuation F (ThetaReflectionData.rowUnit R.A m : F) ≤ 1 at hm
    rw [valuation_eq_exp_order] at hm
    have := WithZero.exp_le_one_iff.mp hm
    omega
  have htotal : 0 ≤ 2 * ThetaBranch.order p (ThetaReflectionData.rowUnit R.A m) + ThetaBranch.order p x := by
    by_cases hr : p ∈ RowPrime R m
    · have hv := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp hr).2
      change p.valuation F (ThetaReflectionData.rowUnit R.A m : F) < 1 at hv
      rw [valuation_eq_exp_order] at hv
      have := WithZero.exp_lt_one_iff.mp hv
      rw [ite_eq_left hr] at he
      change -2 ≤ ThetaBranch.order p x at he
      omega
    · rw [ite_eq_right hr] at he
      change 0 ≤ ThetaBranch.order p x at he
      omega
  rw [valuation_eq_exp_order, DedekindZetaZeroFree.ThetaBranch.ord_mul, ← zpow_natCast, DedekindZetaZeroFree.ThetaBranch.ord_zpow]
  apply WithZero.exp_le_one_iff.mpr
  norm_num at *
  omega
end DedekindZetaZeroFree.OrbitFrequencies
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.IntegralFrequencyMajorant
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitFrequencies.IntegralFrequency
open NumberField
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]

 def rowUnit (A : SArithmeticData F) (r : ProbeOrbitNormSum.Nonzero A) : Fˣ :=
  Units.mk0 (r.val : F) (by intro h; exact r.property (Subtype.ext h))

 theorem unitEquiv_coe (A : SArithmeticData F) (u : A.U) :
    ((A.unitEquiv u : A.R) : F) = (u.val : F) := rfl

def orbitFrequency (A : SArithmeticData F) : ProbeOrbitNormSum.Orbit A → ThetaReflectionData.Frequency A :=
  Quotient.lift (fun r => QuotientGroup.mk (rowUnit A r)) (by
    intro r s hrs
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.mp hrs
    apply Quotient.sound
    change QuotientGroup.leftRel (ThetaReflectionData.rationalGamma A) _ _
    rw [QuotientGroup.leftRel_apply]
    have he : rowUnit A r = γ.val.val * rowUnit A s := by
      apply Units.ext
      have hh := congrArg (fun t : ProbeOrbitNormSum.Nonzero A => (t.val : F)) hγ
      change ((A.unitEquiv γ.val : A.R) : F) * (s.val : F) = (r.val : F) at hh
      rw [unitEquiv_coe] at hh
      exact hh.symm
    rw [he]
    have hmem : γ.val.val ∈ ThetaReflectionData.rationalGamma A := by
      obtain ⟨u, hu⟩ := γ.property
      refine ⟨u.val, u.property, ?_⟩
      exact congrArg Subtype.val hu
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (ThetaReflectionData.rationalGamma A).inv_mem hmem)

@[simp] theorem orbitFrequency_mk (A : SArithmeticData F) (r : ProbeOrbitNormSum.Nonzero A) :
    orbitFrequency A (ProbeOrbitNormSum.orbitMk A r) = QuotientGroup.mk (rowUnit A r) := rfl

end DedekindZetaZeroFree.OrbitFrequencies.IntegralFrequency
end

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitFrequencies
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
namespace IntegralFrequency
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

abbrev Support (m : ThetaReflectionData.Row R.A) :=
  {ξ : ThetaReflectionData.Frequency R.A // ((ThetaReflectionData.rowUnit R.A m ^ 2 * Quotient.out ξ : Fˣ) : F) ∈ R.A.R}

def cleared (m : ThetaReflectionData.Row R.A) (ξ : Support R m) : ProbeOrbitNormSum.Nonzero R.A :=
  ⟨⟨((ThetaReflectionData.rowUnit R.A m ^ 2 * Quotient.out ξ.val : Fˣ) : F), ξ.property⟩,
    by
      intro hz
      exact (ThetaReflectionData.rowUnit R.A m ^ 2 * Quotient.out ξ.val).ne_zero
        (congrArg (fun a : R.A.R => (a : F)) hz)⟩

def orbit (m : ThetaReflectionData.Row R.A) (ξ : Support R m) : ProbeOrbitNormSum.Orbit R.A :=
  ProbeOrbitNormSum.orbitMk R.A (cleared R m ξ)

lemma orbit_frequency (m : ThetaReflectionData.Row R.A) (ξ : Support R m) :
    orbitFrequency R.A (orbit R m ξ) =
      (QuotientGroup.mk (ThetaReflectionData.rowUnit R.A m ^ 2) : ThetaReflectionData.Frequency R.A) * ξ.val := by
  rw [orbit, orbitFrequency_mk]
  change QuotientGroup.mk (Units.mk0 _ _) = _
  have he : (Units.mk0 ((cleared R m ξ).val : F) (by
      intro h; exact (cleared R m ξ).property (Subtype.ext h))) =
      ThetaReflectionData.rowUnit R.A m ^ 2 * Quotient.out ξ.val := Units.ext rfl
  rw [he, QuotientGroup.mk_mul]
  exact congrArg (fun z : ThetaReflectionData.Frequency R.A =>
    (QuotientGroup.mk (ThetaReflectionData.rowUnit R.A m ^ 2) : ThetaReflectionData.Frequency R.A) * z)
    (Quotient.out_eq ξ.val)

lemma orbit_injective (m : ThetaReflectionData.Row R.A) : Function.Injective (orbit R m) := by
  letI : (ThetaReflectionData.rationalGamma R.A).Normal := inferInstance
  intro ξ ζ h
  apply Subtype.ext
  have he := congrArg (orbitFrequency R.A) h
  rw [orbit_frequency, orbit_frequency] at he
  exact mul_left_cancel he

lemma orbit_norm (m : ThetaReflectionData.Row R.A) (ξ : Support R m) :
    ProbeOrbitNormSum.orbitNorm R.A (orbit R m ξ) =
      (q R.A (ThetaReflectionData.rowUnit R.A m)).val ^ 2 * ThetaReflectionData.frequencyNorm R.A ξ.val := by
  rw [orbit, ProbeOrbitNormSum.orbitNorm_eq_snorm R.A (cleared R m ξ)
    (ThetaReflectionData.rowUnit R.A m ^ 2 * Quotient.out ξ.val) rfl,
    map_mul, map_pow, NormSheetsCoordinates.norm_mul]
  have hp : R.A.norm (R.A.diagonal (ThetaReflectionData.rowUnit R.A m) ^ 2) =
      R.A.norm (R.A.diagonal (ThetaReflectionData.rowUnit R.A m)) ^ 2 := by
    rw [pow_two, NormSheetsCoordinates.norm_mul, pow_two]
  rw [hp]
  have he := ThetaReflectionData.frequencyNorm_mk R.A (Quotient.out ξ.val)
  have ho : (QuotientGroup.mk (Quotient.out ξ.val) : ThetaReflectionData.Frequency R.A) = ξ.val := Quotient.out_eq ξ.val
  rw [ho] at he
  rw [← he]
  rfl

end IntegralFrequency
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def frequencyMajorant (m : ThetaReflectionData.Row R.A) (ξ : ThetaReflectionData.Frequency R.A) : ℝ :=
  if ((ThetaReflectionData.rowUnit R.A m ^ 2 * Quotient.out ξ : Fˣ) : F) ∈ R.A.R
  then (ThetaReflectionData.frequencyNorm R.A ξ) ^ (-2 : ℤ) else 0

lemma frequencyMajorant_summable (m : ThetaReflectionData.Row R.A) : Summable (frequencyMajorant R m) := by
  let C := (q R.A (ThetaReflectionData.rowUnit R.A m)).val ^ 4
  have hs := (ProbeOrbitNormSum.orbit_norm_rpow_summable R.A 2 (by norm_num)).mul_left C
  have ht : Summable (fun ξ : IntegralFrequency.Support R m =>
      (ThetaReflectionData.frequencyNorm R.A ξ.val) ^ (-2 : ℤ)) := by
    have he := hs.comp_injective (IntegralFrequency.orbit_injective R m)
    apply he.congr
    intro ξ
    change C * (ProbeOrbitNormSum.orbitNorm R.A (IntegralFrequency.orbit R m ξ)) ^ (-2 : ℝ) = _
    rw [IntegralFrequency.orbit_norm]
    rw [show (-2 : ℝ) = -(2 : ℝ) from rfl,
      Real.rpow_neg (mul_nonneg (sq_nonneg _) (ThetaReflectionData.frequencyNorm_pos R.A ξ.val).le), Real.rpow_two]
    simp only [C, mul_pow, mul_inv_rev, zpow_neg, zpow_ofNat]
    have hn := (q R.A (ThetaReflectionData.rowUnit R.A m)).property
    field_simp
  exact (summable_subtype_iff_indicator (s := {ξ : ThetaReflectionData.Frequency R.A |
    ((ThetaReflectionData.rowUnit R.A m ^ 2 * Quotient.out ξ : Fˣ) : F) ∈ R.A.R})).mp ht

end DedekindZetaZeroFree.OrbitFrequencies
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.ArchimedeanDiagonalInsertion
section






noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources KPAdelicCoverRestrictedProduct KPLiteralChamber
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_insertion → sectionTuple_insertion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def actualArchDiagonal (y : R.A.G) (w : InfinitePlace F) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).toRingHom
      (KubotaRankTwo.d _ (y.1 w) 1)

theorem diagonal_arch_insertion (y : R.A.G) :
    diagonal R (y.1,1) = KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12
      (fun w => Matrix.ProjGenLinGroup.mk (actualArchDiagonal R y w)) := by
  rw [←sectionTuple_insertion]
  unfold diagonal KPRationalAdelicSplitting.pglA KPRationalAdelicSplitting.A
  apply congrArg (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12)
  apply congrArg (amalgamation F R.A.zeta12 R.A.primitive_zeta12)
  apply RestrictedProduct.ext
  intro p
  cases p with
  | inl w =>
    change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
      (Units.map (adeleEval F (Sum.inl w)).toMonoidHom (MomentSources.localIdele R (y.1,1))) = _
    rw [selected_localIdele_arch]
    unfold KPStandardLocalRootLifts.A sectionTuple actualArchDiagonal
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    exact ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm_apply_apply _).symm
  | inr q =>
    change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
      (Units.map (adeleEval F (Sum.inr q)).toMonoidHom (MomentSources.localIdele R (y.1,1))) = 1
    by_cases hq:q∈R.A.Sf
    · rw [selected_localIdele_finite R (y.1,1) ⟨q,hq⟩]
      exact KPStandardLocalRootLifts.A_one _ _ _ _
    · rw [selected_localIdele_exterior R (y.1,1) q hq]
      exact KPStandardLocalRootLifts.A_one _ _ _ _

theorem diagonal_standard_action (y:R.A.G) (w:InfinitePlace F)
    (v:KPCplxActualImage.Theta KPReferenceChange.StandardComplexImage.frequency) :
    KPReferenceChange.StandardComplexImage.action R.A w
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) (y.1 w)) v =
      KPCplxActualImage.imageAction KPReferenceChange.StandardComplexImage.frequency
        (Matrix.ProjGenLinGroup.mk (actualArchDiagonal R y w)) v := by
  unfold KPReferenceChange.StandardComplexImage.action
  have hc : KPReferenceChange.StandardComplexImage.centralCharacter R.A w
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) (y.1 w))=1 := by
    change KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12 1=1
    exact map_one _
  rw [hc,Units.val_one,one_smul]
  rfl

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SphericalArchimedeanProduct
section







noncomputable section
open scoped Classical NumberField TensorProduct Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open LiteralSource MomentSources HCGeneration TensorActionSource KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "H" => actualImageData R P C μ hμ
local notation "W" => actualLocal R H
local notation "E" => bad R.A P C
local notation "e" => actualReference R P C μ hμ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CurrentOutputExtension KPCplxActualImage KPCplxWhittakerUnique
open RootDerivatives KPReferenceChange.StandardComplexImage

theorem actual_spherical_arch_product (N : TraceHaarTransport R)

    (s : RestrictedTensorSimple.Level E) (x : ∀j:s.val,W j.val)
    (hw : ∀w:InfinitePlace F,Sum.inl w∈s.val)
    (hx : ∀w,x ⟨Sum.inl w,hw w⟩=sphericalCoreSeed)
    (L : InfinitePlace F → Theta traceFrequency →L[ℂ] ℂ)
    (hL : ∀w,L w∈whittakerSpace traceFrequency traceCharacter)
    (hn : ∀w,L w sphericalSeed≠0)
    (h1 : actualStagePeriod R P C μ hμ N s x 1=∏w,L w sphericalSeed)
    (y : R.A.G) :
    actualStagePeriod R P C μ hμ N s x (MomentSources.diagonal R (y.1,1)) =
      ∏w,L w (KPReferenceChange.StandardComplexImage.action R.A w
        (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) (y.1 w)) sphericalSeed) := by
  have hv : ∀w,L w (harmonicInclusion (x ⟨Sum.inl w,hw w⟩))≠0 := by
    intro w
    rw [hx]
    exact hn w
  have he := actualStage_arch_product R P C μ hμ N  s x hw L hL hv
    (fun w=>Matrix.ProjGenLinGroup.mk (actualArchDiagonal R y w)) Finset.univ 1
    (by intro w; simp)
  simp only [archPartial_univ,one_mul,hx] at he
  rw [diagonal_arch_insertion]
  rw [he,h1,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  rw [diagonal_standard_action]
  change (L w (imageAction traceFrequency _ sphericalSeed)/L w sphericalSeed)*L w sphericalSeed=_
  exact div_mul_cancel₀ _ (hn w)
end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.CanonicalSphericalRealization
section









noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

variable
    (hR : RootAligned R) (N : TraceHaarTransport R) (hC : C.exceptional = R.A.Sf)
    (u : ∀ j : bad R.A P C, Plus R.A P C j.val)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _
        ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))) 1 ≠ 0)

local notation "DC" => canonicalCovariantNative R P C μ hμ  hR N hC u hspherical hx
set_option quotPrecheck false
local notation "HC" => (DC).toGenerated.tensorHC
local notation "H" => actualImageData R P C μ hμ

open RootDerivatives ComplexLines
local notation "DL" => canonicalTensorLocalLines R P C μ hμ  hR N hC u hspherical hx

def canonicalStage08 : JointExteriorCoefficientSources R N :=
  currentStage08 R hR (FourierContinuation.jointHaarFactorizedSources_of_factorization (DL).toJointRealizedFlatSources (DL).factorization)

set_option quotPrecheck false
local notation "A8" => canonicalStage08 R P C μ hμ  hR N hC u hspherical hx

theorem canonicalStage08_native : SourceNativeLie R (A8).factorization := by
  exact canonicalCovariantNative_native R P C μ hμ  hR N hC u hspherical hx

theorem canonical_spherical_transport : Nonempty (SphericalTransportData R (A8)) := by
  let D := (DL).factorization
  let K := Classical.choice (prepared_spherical_tensor_exists R D)
  obtain ⟨L,hr,hL,hn⟩ := factorization_trace_forms (DL)
    (canonicalTensorLocalLines_trace R P C μ hμ  hR N hC u hspherical hx)
  have hw (w:InfinitePlace F) : Sum.inl w∈K.stage.val := by
    rw [K.stage_exact]
    exact (D.bad_exact _).mpr (Or.inl ⟨w,rfl⟩)
  have hQ : ∃Q0:AdmissibleFlatSources R,∃T0:Realization R Q0,∀v,T0.theta v=K.value := by
    have hs : K.stage=⟨bad R.A P C,le_rfl⟩ := Subtype.ext K.stage_exact
    have H0 := actual_initial_repeated_realization R P C μ hμ N  hR hC
    have Hs : ∀ (s:RestrictedTensorSimple.Level (bad R.A P C))
        (x:∀j:s.val,actualLocal R (actualImageData R P C μ hμ) j.val),
        s.val=bad R.A P C → ∃Q0:AdmissibleFlatSources R,∃T0:Realization R Q0,∀v,
          T0.theta v=actualCoreResidue R P C μ hμ N
            (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ x)) := by
      intro s x hs
      have he:s=⟨bad R.A P C,le_rfl⟩ := Subtype.ext hs
      subst s
      exact H0 x
    exact Hs K.stage K.entries K.stage_exact
  obtain ⟨Q0,T0,hT0⟩ := hQ
  refine ⟨{ tensor := K
            localForm := L
            restriction := hr
            whittaker := fun w=>traceWhittaker_actual (R:=R) w (L w) (hL w)
            seed_nonzero := hn
            period_nonzero := prepared_spherical_period_ne_zero D K L hr hn
            source_detected := factorization_source_detected D
            arch_product := ?_
            core_generated := core_spherical_generated_of_realization D K
              (canonicalStage08_native R P C μ hμ  hR N hC u hspherical hx) T0 hT0 }⟩
  intro y
  exact actual_spherical_arch_product R P C μ hμ N  K.stage K.entries hw
    (fun w=>K.spherical w (hw w)) L hL hn (prepared_spherical_period_product D K L hr) y
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ResidueModelTransport
section






noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion RootDerivatives
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem current_native_transport_exists
    (R:PrincipalMellin.ActualRecipe S η) (hR:RootAligned R) (N:TraceHaarTransport R) :
    ∃A:JointExteriorCoefficientSources R N, SourceNativeLie R A.factorization ∧ Nonempty (SphericalTransportData R A) := by
  obtain ⟨P,C,hP,hC⟩ := EisensteinReferenceSections.FrozenFibers.exists_model_fibers R.A R.classKilled
  obtain ⟨u,hu⟩ := exists_initial_plus_fourier_ne_zero_normalized R P C N hC
  let μ := fun q:KPFinitePlace F=>Measure.addHaarMeasure (TensorSeedSource.integerCompacts q)
  letI : ∀q,(μ q).IsAddHaarMeasure := fun q=>inferInstance
  have hμ : ∀q,μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _)=1 :=
    fun _=>Measure.addHaarMeasure_self
  have hs := coreFlatInsertion_initial_exterior_spherical R P C hC (PiTensorProduct.tprod ℂ u)
  exact ⟨canonicalStage08 R P C μ hμ  hR N hC u hs hu,
    canonicalStage08_native R P C μ hμ  hR N hC u hs hu,
    canonical_spherical_transport R P C μ hμ  hR N hC u hs hu⟩
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.DetectedFirstRootFamily
section









noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def FirstRootLift.packet {R : PrincipalMellin.ActualRecipe S η}
    {N : TraceHaarTransport R} {A : FirstRootSphericalSeed R N} {B : FirstRootCutoffs R}
    {J : FirstRootProjected R N A B} (L : FirstRootLift R N A B J) : Packet R L.base.sources where
  seed := L.base.sources.flat
  seed_spherical := L.base.sources.exterior_spherical
  operations := fun v => FlatOperation.seed v
  v₀ := Classical.choice (inferInstance : Nonempty (InfinitePlace F))
  cutoff := J.cutoffs.cutoff
  cutoff_open := J.cutoffs.open_cutoff
  cutoff_compact := J.cutoffs.compact_cutoff
  cutoff_sixth := J.cutoffs.sixth
  exponents := fun _ => J.cutoffs.exponent
  first_root := fun _ => J.cutoffs.sign
  branch := firstRootBranch R
  branch_global := firstRootBranch_apply R
  branch_exact := J.cutoffs.branch_exact
  cutoff_kernel := J.cutoffs.kernel

theorem FirstRootLift.profile {R : PrincipalMellin.ActualRecipe S η}
    {N : TraceHaarTransport R} {A : FirstRootSphericalSeed R N} {B : FirstRootCutoffs R}
    {J : FirstRootProjected R N A B} (L : FirstRootLift R N A B J) (v : R.A.UnitQuotient) (y : R.A.G) :
    firstRootMultiplier R J.cutoffs y * firstRootRadialProfile R J.cutoffs y =
      L.packet.forwardProfile v y := by
  unfold firstRootMultiplier firstRootRadialProfile firstRootSphericalProduct Packet.forwardProfile
  change (∏ w : InfinitePlace F, _) * ((if ∀ p : R.A.Sf, y.2 p ∈ J.cutoffs.cutoff p then 1 else 0) *
    ∏ w : InfinitePlace F, _) =
    (if ∀ p : R.A.Sf, y.2 p ∈ J.cutoffs.cutoff p then 1 else 0) * ∏ w : InfinitePlace F, _
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro w _
  dsimp only [Packet.scale, FirstRootLift.packet]
  push_cast
  ring

def FirstRootLift.toJointForwardIdentitySources {R : PrincipalMellin.ActualRecipe S η}
    {N : TraceHaarTransport R} {A : FirstRootSphericalSeed R N} {B : FirstRootCutoffs R}
    {J : FirstRootProjected R N A B} (L : FirstRootLift R N A B J)
    (_hi : ∀ v g, Integrable (fun q => firstRootDerivatives R J.cutoffs (J.base.realization.theta v)
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) J.base.sources.dq)
    (hd : ∀ v y, fourier R J.base.sources.dq
      (firstRootDerivatives R J.cutoffs (J.base.realization.theta v)) (diagonal R y) =
        firstRootMultiplier R J.cutoffs y *
          fourier R J.base.sources.dq (J.base.realization.theta v) (diagonal R y)) : JointForwardIdentitySources R N :=
  { L.base with
    packet := L.packet
    forward := by
      intro v y
      unfold MomentSources.fourier
      rw [L.dq_exact, L.residue_exact]
      change fourier R J.base.sources.dq
        (firstRootDerivatives R J.cutoffs (J.base.realization.theta v)) (diagonal R y) = _
      rw [hd v y, J.radial v y]
      exact L.profile v y }

theorem first_root_packet
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R) (N : TraceHaarTransport R)
    (prior : Nonempty (JointExteriorCoefficientSources R N)) : Nonempty (JointForwardIdentitySources R N) := by
  obtain ⟨A, hNative, ⟨D⟩⟩ := FourierContinuation.LiteralSource.current_native_transport_exists R hR N
  obtain ⟨B⟩ := first_root_cutoffs_exist R
  obtain ⟨Anew, hAnew⟩ := spherical_seed_exists_of_transport R N A D hNative
  obtain ⟨J, hJ⟩ := RootDerivatives.finite_projector_native R hR N Anew B hAnew
  obtain ⟨L⟩ := first_root_flat_lift_exists R hR N Anew B J hJ
  obtain ⟨hi, hd⟩ := first_root_derivative_period R N Anew B J
  exact ⟨L.toJointForwardIdentitySources hi hd⟩

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.ResidualRadialCovariance
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

namespace ChamberPeriods
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.ResidueCovariance renaming cleared_limit_of_chamber_transformation → cleared_limit_of_chamber_transformation

theorem incoming_entire (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient) (g : Group R) :
    Differentiable ℂ (fun s => incoming C v s g) := by
  have he : (fun s => incoming C v s g) = (fun s =>
      KPLiteralChamber.compactExtension F R.A.zeta12 R.A.primitive_zeta12
        C.sources.K C.sources.iwasawa ((C.sources.flat v).val 0) s g) := by
    funext s
    exact (KPLiteralChamber.compactExtension_eq_flat F R.A.zeta12 R.A.primitive_zeta12
      C.sources.K C.sources.iwasawa (C.sources.flat v) s g).symm
  rw [he]
  unfold KPLiteralChamber.compactExtension KPGlobalExceptionalParameter.realLogPower
  fun_prop

theorem weylWeight_entire (w : InfinitePlace F) (z : w.Completionˣ) :
    Differentiable ℂ (weylWeight w z) := by
  unfold weylWeight KPGlobalExceptionalParameter.realLogPower
  fun_prop

theorem weylWeight_zero (w : InfinitePlace F) (z : w.Completionˣ) :
    weylWeight w z 0 =
      (Real.rpow (‖(z : w.Completion)‖ ^ 2) (1 / 3) : ℂ) := by
  unfold weylWeight KPGlobalExceptionalParameter.realLogPower
  rw [sub_zero, Real.rpow_eq_pow,
    Real.rpow_def_of_pos (pow_pos (norm_pos_iff.mpr z.ne_zero) 2), Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem chamber_transformation (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (w : InfinitePlace F)
    (z : w.Completionˣ) (g : Group R) :
    chamberPeriod C v s (archDiagonal w z * g) - incoming C v s (archDiagonal w z * g) =
      weylWeight w z s * (chamberPeriod C v s g - incoming C v s g) := by
  have hbase := selected_chamber_two_cells C v s hs g
  have hleft := selected_chamber_two_cells C v s hs (archDiagonal w z * g)
  rw [hbase.2.2.2, hleft.2.2.2,
    selected_outgoing_weyl_weight C v s hs w z g hbase.2.2.1 hleft.2.2.1]
  ring

theorem selected_residue_radial (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient)
    (w : InfinitePlace F) (z : w.Completionˣ) (g : Group R) :
    upper R C.sources.dq (C.realization.theta v) (archDiagonal w z * g) =
      (Real.rpow (‖(z : w.Completion)‖ ^ 2) (1 / 3) : ℂ) *
        upper R C.sources.dq (C.realization.theta v) g := by
  obtain ⟨U, r, I, hU, hc, _hdom, hchsub, hr, _hrr, hball, hmer, hIch, hclear⟩ :=
    selected_upper_period_continuation C
  have hcont := (selected_compact_period_germ C).2
  have hC : (fun s => clearedPeriod C v s (archDiagonal w z * g)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => s * I v s (archDiagonal w z * g)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)] with s hs0 hsball
    exact (hclear v s hsball hs0 (archDiagonal w z * g)).2
  have hD : (fun s => clearedPeriod C v s g) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => s * I v s g) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)] with s hs0 hsball
    exact (hclear v s hsball hs0 g).2
  have hp := incoming_entire C v (archDiagonal w z * g)
  have hq := incoming_entire C v g
  have hm := weylWeight_entire w z
  have he := cleared_limit_of_chamber_transformation
    (fun s => I v s (archDiagonal w z * g)) (fun s => I v s g)
    (fun s => clearedPeriod C v s (archDiagonal w z * g)) (fun s => clearedPeriod C v s g)
    (fun s => incoming C v s (archDiagonal w z * g)) (fun s => incoming C v s g)
    (weylWeight w z) U {s : ℂ | (1 / 3 : ℝ) < s.re}
    hU hc (hball (Metric.mem_ball_self hr))
    (isOpen_lt continuous_const Complex.continuous_re)
    (by refine ⟨1, ?_⟩; norm_num) hchsub (hmer _ _) (hmer _ _)
    (fun s _ => (hp.analyticAt s).meromorphicAt)
    (fun s _ => (hq.analyticAt s).meromorphicAt)
    (fun s _ => (hm.analyticAt s).meromorphicAt)
    (fun s hs => by
      rw [(hIch v s hs (archDiagonal w z * g)).2, (hIch v s hs g).2]
      exact chamber_transformation C v s hs w z g)
    (hcont _ _) (hcont _ _) hp.continuous.continuousAt hq.continuous.continuousAt
    hm.continuous.continuousAt hC hD
  rw [weylWeight_zero] at he
  exact he

theorem constantTerm_of_jointForwardIdentitySources (C : JointForwardIdentitySources R N) :
    ResidualConstantTerm R C.sources C.realization where
  integrable := residue_integrable C
  radial := selected_residue_radial C

end ChamberPeriods

theorem residual_constant_term (R : PrincipalMellin.ActualRecipe S η)
    (hR : RootAligned R) (N : TraceHaarTransport R)
    (prior : Nonempty (JointForwardIdentitySources R N)) : Nonempty (JointResidualConstantTermSources R N) := by
  obtain ⟨C⟩ := prior
  exact ⟨{ toJointForwardIdentitySources := C, constantTerm := ChamberPeriods.constantTerm_of_jointForwardIdentitySources C }⟩
end DedekindZetaZeroFree.ThetaExpansion

end

end
