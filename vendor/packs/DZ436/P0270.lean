-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0268
public import DZ436.P0260
public import DZ436.P0266
public import DZ436.P0269
public import Mathlib
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0252

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TameValuationBases
section









section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace DedekindZetaZeroFree.KPLocalTameValuationWhittakerBasis.RawSectionBridge

open scoped NumberField Valued
open NumberField IsDedekindDomain ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (v : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ v)
  (P : Polarization S.heisenberg)

def rawCoefficient : Sign → Representation ℂ (actualTorus F ζ hζ v) (InducedModule P)
  | .plus => tau P
  | .minus => weylConjugate P S.borel.weyl

abbrev rawInduced (ε : Sign) := sectionSpace S.borel P ε 0

private theorem coefficient_smooth_canonical (ε : Sign) :
    SmoothRepresentation (rawCoefficient F ζ hζ v S P ε) := by
  cases ε with
  | plus => exact tau_smooth S.heisenberg P
  | minus =>
    intro b
    obtain ⟨J, hJ⟩ := tau_smooth S.heisenberg P b
    refine ⟨J.comap S.borel.weyl.toMulEquiv.toMonoidHom S.borel.weyl.continuous, ?_⟩
    intro j hj
    exact hJ (S.borel.weyl j) hj

theorem coefficient_smooth_at_depth (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F v m) (ε : Sign) :
    letI := KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ v m
    SmoothRepresentation (rawCoefficient F ζ hζ v S P ε) := by
  have ht : KPRankOneOpenCellKernel.coverTopology F ζ hζ v =
      KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ v m :=
    KPPGLLocalCover.finiteTopology_independent F ζ hζ v _ m
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ v) hm
  change @SmoothRepresentation _ _ _
    (TopologicalSpace.induced Subtype.val
      (KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ v m)) _ _ _
  rw [← ht]
  exact coefficient_smooth_canonical F ζ hζ v S P ε

section Equivalence
open KPLocalSmoothRepresentation
open scoped NNReal
open MeasureTheory
variable (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F v m)

theorem localAbs_norm (y : (KPRankOneInduction.LocalField F v)ˣ) :
 localAbs (KPRankOneInduction.LocalField F v) y = ‖(y : KPRankOneInduction.LocalField F v)‖ := by
 let K := KPRankOneInduction.LocalField F v
 let μ : Measure K := Measure.addHaar
 letI : (Valued.v (R := K) (Γ₀ := WithZero (Multiplicative ℤ))).Compatible :=
  Valuation.Compatible.ofValuation _
 have h := (IntrinsicHaarScaling.map_mul K μ (y : K) y.ne_zero).symm.trans
  (CompletionHaarModule.map_mul F v μ y)
 have ha : IntrinsicHaarScaling.abs K (y : K) = localAbs K y := by
  simp only [IntrinsicHaarScaling.abs, if_neg y.ne_zero, IntrinsicHaarScaling.residueCard,
   localAbs, residueCardinality, Real.rpow_intCast]
 have hp := localAbs_pos K y
 rw [ha, ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr y.ne_zero)] at h
 have hh := congrArg (fun ν : Measure K => ν ((valuation K).integer : Set K)) h
 simp only [Measure.smul_apply, smul_eq_mul] at hh
 letI := IsTopologicalAddGroup.rightUniformSpace K
 haveI := isUniformAddGroup_of_addCommGroup (G := K)
 have h0 : μ ((valuation K).integer : Set K) ≠ 0 :=
  by
   have he : ((valuation K).integer : Set K) = ((Valued.v (R := K) (Γ₀ := WithZero (Multiplicative ℤ))).integer : Set K) := by
    ext x
    change valuation K x ≤ 1 ↔ Valued.v x ≤ 1
    exact (Valuation.vle_one_iff (valuation K)).symm.trans (Valuation.vle_one_iff Valued.v)
   rw [he]
   exact (Valued.isOpen_integer K).measure_ne_zero μ ⟨0, by simp⟩
 have ht : μ ((valuation K).integer : Set K) ≠ ⊤ :=
  (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_lt_top.ne
 have hi := (ENNReal.mul_right_inj h0 ht).mp (by simpa only [mul_comm] using hh)
 have hi' := congrArg ENNReal.toReal hi
 simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),
  ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _))] at hi'
 exact inv_injective hi'
private theorem projection_binding (g : FiniteCover F ζ hζ v) :
 S.borel.projection g = projection F ζ hζ v g := by
 obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (KPPGLLocalCover.splitScalarSubgroup F ζ hζ (Sum.inr v)) g
 exact (S.openCell S.polarization).projection_eq g

private theorem modulus_binding (h : Torus F ζ hζ v) :
 (((dB F ζ hζ v (KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ v m hm h) : ℝ≥0) : ℝ) : ℂ) = deltaHalf S.borel (S.borel.torus h) := by
 have hp : Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (KPRankOneInduction.LocalField F v) (S.borel.coordinate h) 1) = projection F ζ hζ v h.val := by
  rw [← S.torus_full h, ← projection_binding F ζ hζ v S]
  exact (S.borel.torus_projection h).symm
 have hd := KPRankOneInduction.deltaB_eq F v (projection F ζ hζ v)
   (KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ v m hm h)
   (KubotaRankTwo.d (KPRankOneInduction.LocalField F v) (S.borel.coordinate h) 1) hp (by simp [KubotaRankTwo.coe_d])
 simp only [KubotaRankTwo.coe_d, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
  Matrix.head_cons, Matrix.head_fin_const, div_one] at hd
 change (((KPRankOneInduction.halfModulus (deltaB F ζ hζ v)
  (KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ v m hm h) : ℝ≥0) : ℝ) : ℂ) = _
 rw [KPRankOneInduction.halfModulus_eq, hd]
 simp only [Units.val_one, div_one]
 unfold deltaHalf
 rw [S.borel.retract_torus]
 unfold normPower
 rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
  KPLocalPrincipalSeriesNormWeights.exp_mul_log_real (localAbs_pos _ _), localAbs_norm F v,
  Real.sqrt_eq_rpow]

 def borelBridge : S.borel.B ≃* Borel F ζ hζ v :=
  MulEquiv.subgroupCongr S.borel_eq

include hm in
 theorem retraction_binding (b : S.borel.B) :
    KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ v
      (borelBridge F ζ hζ v S b) = S.borel.retract b := by
  obtain ⟨x, hx⟩ := S.borel.borel_decomposition b
  have he : (borelBridge F ζ hζ v S b : FiniteCover F ζ hζ v) =
      (S.borel.retract b : FiniteCover F ζ hζ v) *
        upperRoot F ζ hζ v x := by
    have hv := congrArg Subtype.val hx
    simp only [Subgroup.coe_mul] at hv
    rw [S.torus_full] at hv
    have hn := (S.openCell S.polarization).upper_eq (Multiplicative.toAdd x)
    change (S.borel.upperRoot x : FiniteCover F ζ hζ v) = upperRoot F ζ hζ v x at hn
    rw [hn] at hv
    exact hv
  let q := KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ v
  have hb : borelBridge F ζ hζ v S b =
      KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ v m hm (S.borel.retract b) *
        ⟨upperRoot F ζ hζ v x,
          KPLocalInductionJacquetReciprocity.upperRoot_mem_borel F ζ hζ v x⟩ :=
    Subtype.ext he
  rw [hb, map_mul, KPLocalInductionJacquetReciprocity.borelRetraction_torus,
    KPLocalInductionJacquetReciprocity.borelRetraction_upperRoot, mul_one]

include hm in
 theorem full_modulus_binding (b : S.borel.B) :
    (((dB F ζ hζ v (borelBridge F ζ hζ v S b) : ℝ≥0) : ℝ) : ℂ) =
      inducingScalar S.borel 0 b := by
  rw [← KPLocalInductionJacquetReciprocity.dB_retraction F ζ hζ v m hm,
    retraction_binding F ζ hζ v S m hm, modulus_binding F ζ hζ v S m hm]
  simp [inducingScalar, deltaHalf, normPower, S.borel.retract_torus]

def equiv (ε : Sign) :
    PrincipalSeries F ζ hζ v m
      (KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ v)
      (rawCoefficient F ζ hζ v S P ε) ≃ₗ[ℂ] rawInduced F ζ hζ v S P ε := by
  let τ := rawCoefficient F ζ hζ v S P ε
  have ht : KPRankOneOpenCellKernel.coverTopology F ζ hζ v =
      finiteCoverTopology F ζ hζ v m :=
    KPPGLLocalCover.finiteTopology_independent F ζ hζ v _ m
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ v) hm
  let B := Borel F ζ hζ v
  let q := KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ v
  let σ := inflatedRepresentation F ζ hζ v q τ
  let EQ := letI := finiteCoverTopology F ζ hζ v m
    letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ v m hm).2.2.1
    EqSections B σ (dB F ζ hζ v)
  let IND := PrincipalSeries F ζ hζ v m q τ
  have ha (b : S.borel.B) (bvec : InducedModule P) :
      inducingAction S.borel P ε 0 b bvec =
        normalizedSectionRepresentation B σ (dB F ζ hζ v)
          (borelBridge F ζ hζ v S b) bvec := by
    change inducingScalar S.borel 0 b • borelAction S.borel P ε b bvec =
      (((dB F ζ hζ v (borelBridge F ζ hζ v S b) : ℝ≥0) : ℝ) : ℂ) •
        τ (q (borelBridge F ζ hζ v S b)) bvec
    rw [full_modulus_binding F ζ hζ v S m hm,
      retraction_binding F ζ hζ v S m hm]
    cases ε <;> rfl
  have hc (f : FiniteCover F ζ hζ v → InducedModule P) :
      (∀ (b : S.borel.B) (g : FiniteCover F ζ hζ v),
        f (b.val * g) = inducingAction S.borel P ε 0 b (f g)) ↔
      f ∈ EQ := by
    constructor
    · intro hf b g
      obtain ⟨b, rfl⟩ := (borelBridge F ζ hζ v S).surjective b
      exact (hf b g).trans (ha b (f g))
    · intro hf b g
      exact (hf (borelBridge F ζ hζ v S b) g).trans (ha b (f g)).symm
  have hs (f : EQ) :
      SmoothVector vectorRightTranslation f.val ↔ f ∈ IND := by
    let rightFixed (t : TopologicalSpace (FiniteCover F ζ hζ v)) :=
      @Exists (@OpenSubgroup (FiniteCover F ζ hζ v) _ t)
        (fun J => ∀ j ∈ J, ∀ x, f.val (x * j) = f.val x)
    have hsource : SmoothVector vectorRightTranslation f.val ↔
        rightFixed (KPRankOneOpenCellKernel.coverTopology F ζ hζ v) := by
      constructor
      · rintro ⟨J, hJ⟩
        exact ⟨J, fun j hj x => congrFun (hJ j hj) x⟩
      · rintro ⟨J, hJ⟩
        exact ⟨J, fun j hj => funext (hJ j hj)⟩
    rw [hsource]
    rw [show rightFixed (KPRankOneOpenCellKernel.coverTopology F ζ hζ v) =
      rightFixed (finiteCoverTopology F ζ hζ v m) from congrArg rightFixed ht]
    change rightFixed (finiteCoverTopology F ζ hζ v m) ↔ _
    letI := finiteCoverTopology F ζ hζ v m
    letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ v m hm).2.2.1
    change rightFixed (finiteCoverTopology F ζ hζ v m) ↔
      f ∈ smoothSubmodule (eqSectionsRepresentation B σ (dB F ζ hζ v))
    rw [mem_smoothSubmodule]
    constructor
    · rintro ⟨J, hJ⟩
      exact ⟨J, fun j hj => Subtype.ext (funext (hJ j hj))⟩
    · rintro ⟨J, hJ⟩
      exact ⟨J, fun j hj x => congrFun (congrArg Subtype.val (hJ j hj)) x⟩
  let e : sectionSpace S.borel P ε 0 ≃ₗ[ℂ] IND :=
    { toFun := fun f => ⟨⟨f.val, (hc f.val).mp f.property.1⟩,
        (hs ⟨f.val, (hc f.val).mp f.property.1⟩).mp f.property.2⟩
      invFun := fun f => ⟨f.val.val, (hc f.val.val).mpr f.val.property,
        (hs f.val).mpr f.property⟩
      left_inv := by intro f; rfl
      right_inv := by intro f; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact e.symm

theorem equiv_value (ε : Sign)
    (f : PrincipalSeries F ζ hζ v m
      (KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ v)
      (rawCoefficient F ζ hζ v S P ε)) (g : ActualCover F ζ hζ v) :
    (equiv F ζ hζ v S P m hm ε f).val g = f.val.val g := by
  rfl

end Equivalence

end DedekindZetaZeroFree.KPLocalTameValuationWhittakerBasis.RawSectionBridge

end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace DedekindZetaZeroFree.KPLocalTameValuationWhittakerBasis

open scoped NumberField Valued
open NumberField IsDedekindDomain ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (v : HeightOneSpectrum (𝓞 F))

 abbrev K := LocalField F v

abbrev IsTame : Prop :=
  ringChar (KPTameCompact.O F v ⧸ KPTameCompact.p F v) ≠ 3

def IsCanonicalTamePolarization (S : CanonicalFiniteInducingData F ζ hζ v)
    (P : Polarization S.heisenberg) : Prop :=
  P.L = (KPTameValuationCoordinates.unitCubeClasses (K F v)).comap
    S.cubeClassEquiv.toMonoidHom

def eta (π : (K F v)ˣ) (j : Fin 3) : actualTorus F ζ hζ v :=
  ⟨KPPGLLocalCover.A F ζ hζ (Sum.inr v) (π ^ (j.val : ℤ)), by
    refine ⟨KubotaRankTwo.d (K F v) (π ^ (j.val : ℤ)) 1, ?_, ?_, ?_⟩
    · rfl
    · simp [KubotaRankTwo.d]
    · simp [KubotaRankTwo.d]⟩

def coefficient (S : CanonicalFiniteInducingData F ζ hζ v)
    (P : Polarization S.heisenberg) : KPLocalPrincipalSeries.Sign →
      Representation ℂ (actualTorus F ζ hζ v) (InducedModule P)
  | .plus => tau P
  | .minus => weylConjugate P S.borel.weyl

abbrev induced (S : CanonicalFiniteInducingData F ζ hζ v)
    (P : Polarization S.heisenberg) (ε : KPLocalPrincipalSeries.Sign) :=
  sectionSpace S.borel P ε 0

abbrev Jacquet (S : CanonicalFiniteInducingData F ζ hζ v)
    (P : Polarization S.heisenberg) (ε : KPLocalPrincipalSeries.Sign)
    (ψ : Multiplicative (K F v) →* ℂˣ) :=
  KPCoinvariants.Coinvariants (V := induced F ζ hζ v S P ε)
    ((principalSeries S.borel P ε 0).comp
      (S.borel.B.subtype.comp S.borel.upperRoot)) ψ

def ConductorIntegers (π : (K F v)ˣ)
    (ψ : Multiplicative (K F v) →* ℂˣ) : Prop :=
  (∀ x : (valuation (K F v)).integer,
    ψ (Multiplicative.ofAdd (x : K F v)) = 1) ∧
  ∃ x : (valuation (K F v)).integer,
    ψ (Multiplicative.ofAdd ((x : K F v) / (π : K F v))) ≠ 1

private theorem tame_three_not_mem (ht : IsTame F v) :
    (3 : (valuation (K F v)).integer) ∉
      IsLocalRing.maximalIdeal (valuation (K F v)).integer := by
  letI : (KPTameCompact.p F v).IsMaximal := IsLocalRing.maximalIdeal.isMaximal _
  letI : Field (KPTameCompact.O F v ⧸ KPTameCompact.p F v) :=
    Ideal.Quotient.field _
  let q := Ideal.Quotient.mk (KPTameCompact.p F v)
  letI : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have hu : IsUnit (3 : KPTameCompact.O F v) := by
    apply isUnit_of_map_unit q
    apply isUnit_iff_ne_zero.mpr
    simpa only [q, map_ofNat, Nat.cast_ofNat] using
      CharP.cast_ne_zero_of_ne_of_prime
        (KPTameCompact.O F v ⧸ KPTameCompact.p F v) Nat.prime_three ht
  exact (IsLocalRing.notMem_maximalIdeal.mpr hu)

theorem exists_canonical_tame_polarization
    (S : CanonicalFiniteInducingData F ζ hζ v) (ht : IsTame F v) :
    ∃ P : Polarization S.heisenberg, IsCanonicalTamePolarization F ζ hζ v S P := by
  classical
  let L := (KPTameValuationCoordinates.unitCubeClasses (K F v)).comap
    S.cubeClassEquiv.toMonoidHom
  obtain ⟨p, hp⟩ := ValuativeRel.valuation_surjective
    ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (K F v)).symm
      (WithZero.exp (-1 : ℤ)))
  have hp' : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (K F v)
      (valuation (K F v) p) = WithZero.exp (-1 : ℤ) := by
    rw [hp]; exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (K F v)).apply_symm_apply _
  have hpne : p ≠ 0 := by
    intro h
    have h0 : (0 : WithZero (Multiplicative ℤ)) = WithZero.exp (-1 : ℤ) := by simpa [h] using hp'
    exact WithZero.exp_ne_zero h0.symm
  let π : (K F v)ˣ := Units.mk0 p hpne
  obtain ⟨e, he, hj⟩ := KPTameValuationCoordinates.valuation_quotient_coordinates
    (K F v) (algebraMap F (K F v) ζ)
    (hζ.map_of_injective (algebraMap F (K F v)).injective)
    (tame_three_not_mem F v ht) π hp'
  have hmap : L.map S.cubeClassEquiv.toMonoidHom =
      KPTameValuationCoordinates.unitCubeClasses (K F v) :=
    Subgroup.map_comap_eq_self_of_surjective S.cubeClassEquiv.surjective _
  let c := (QuotientGroup.congr L
    (KPTameValuationCoordinates.unitCubeClasses (K F v)) S.cubeClassEquiv hmap).trans e
  have hindex : L.index = 3 := by
    rw [Subgroup.index_eq_card, Nat.card_congr c.toEquiv]
    change Nat.card (ZMod 3) = 3
    simp
  have hcard : Nat.card S.D = 9 := by
    rw [Nat.card_congr S.cubeClassEquiv.toEquiv]
    exact KPLocalTorus.card_cubeClasses_tame (K F v)
      ((algebraMap F (K F v) ζ) ^ 4)
      ((hζ.map_of_injective (algebraMap F (K F v)).injective).pow (by decide) (by decide))
      (tame_three_not_mem F v ht)
  have hLcard : Nat.card L = 3 := by
    have h := L.card_mul_index
    rw [hindex, hcard] at h
    omega
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : IsCyclic L := isCyclic_of_prime_card hLcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := L)
  have hiso : FinitePolarization.IsIsotropic S.heisenberg.pairing L := by
    intro x hx y hy
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨x, hx⟩)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨y, hy⟩)
    have hn' : (g : S.D) ^ n = x := congrArg Subtype.val hn
    have hk' : (g : S.D) ^ k = y := congrArg Subtype.val hk
    rw [← hn', ← hk']
    simp [map_zpow, MonoidHom.zpow_apply, S.heisenberg.alternating]
  have hne : {M : Subgroup S.D | L ≤ M ∧
      FinitePolarization.IsIsotropic S.heisenberg.pairing M}.Nonempty :=
    ⟨L, le_rfl, hiso⟩
  obtain ⟨M, hM, hmax⟩ := Set.Finite.exists_maximal
    (Set.toFinite {M : Subgroup S.D | L ≤ M ∧
      FinitePolarization.IsIsotropic S.heisenberg.pairing M}) hne
  have hMmax : FinitePolarization.IsMaximalIsotropic S.heisenberg.pairing M :=
    ⟨hM.2, fun N hMN hN => le_antisymm (hmax ⟨hM.1.trans hMN, hN⟩ hMN) hMN⟩
  have hMi : M.index = 3 := by
    rw [KPLocalHeisenbergPolarization.maximal_isotropic_index S.heisenberg.pairing
      S.heisenberg.alternating S.heisenberg.perfect M hMmax, hcard]
    exact Nat.sqrt_eq 3
  have hMc : Nat.card M = 3 := by
    have h := M.card_mul_index
    rw [hMi, hcard] at h
    omega
  have hLM : L = M := Subgroup.eq_of_le_of_card_ge hM.1 (by omega)
  have hLmax : FinitePolarization.IsMaximalIsotropic S.heisenberg.pairing L :=
    hLM ▸ hMmax
  have hA := KPLocalPolarization.preimage_maximal_abelian S.heisenberg.π
    S.heisenberg.quotient_surjective S.heisenberg.pairing
    S.heisenberg.detects_commutation L hLmax
  have hCA : S.heisenberg.C ≤ L.comap S.heisenberg.π := by
    intro x hx
    change S.heisenberg.π x ∈ L
    have hxk : x ∈ S.heisenberg.π.ker := by rwa [S.heisenberg.quotient_kernel]
    rw [MonoidHom.mem_ker] at hxk
    rw [hxk]
    exact L.one_mem
  obtain ⟨ωL, hωL⟩ := KPLocalPolarization.continuous_character_extension
    S.heisenberg.C (L.comap S.heisenberg.π) hCA S.heisenberg.center_open
    hA.1 S.heisenberg.ω
  exact ⟨⟨L, hLmax, ωL, hωL⟩, rfl⟩

theorem actual_valuation_quotient
    (S : CanonicalFiniteInducingData F ζ hζ v)
    (P : Polarization S.heisenberg)
    (ht : IsTame F v) (hP : IsCanonicalTamePolarization F ζ hζ v S P)
    (π : (K F v)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (K F v)
      (valuation (K F v) (π : K F v)) = WithZero.exp (-1 : ℤ)) :
    ∃ e : (S.D ⧸ P.L) ≃* Multiplicative (ZMod 3),
      (∀ t : actualTorus F ζ hζ v,
        e (QuotientGroup.mk' P.L (S.heisenberg.π t)) =
          Multiplicative.ofAdd
            (KPCubicExpansion.valuationExponent (K F v) (S.borel.coordinate t) : ZMod 3)) ∧
      (∀ j : Fin 3,
        e (QuotientGroup.mk' P.L (S.heisenberg.π (eta F ζ hζ v π j))) =
          Multiplicative.ofAdd (j.val : ZMod 3)) := by
  obtain ⟨e, he, hj⟩ := KPTameValuationCoordinates.valuation_quotient_coordinates
    (K F v) (algebraMap F (K F v) ζ)
    (hζ.map_of_injective (algebraMap F (K F v)).injective)
    (tame_three_not_mem F v ht) π hπ
  have hmap : P.L.map S.cubeClassEquiv.toMonoidHom =
      KPTameValuationCoordinates.unitCubeClasses (K F v) := by
    rw [hP, Subgroup.map_comap_eq_self_of_surjective S.cubeClassEquiv.surjective]
  let c := QuotientGroup.congr P.L
    (KPTameValuationCoordinates.unitCubeClasses (K F v)) S.cubeClassEquiv hmap
  refine ⟨c.trans e, ?_, ?_⟩
  · intro t
    change e (c (QuotientGroup.mk' P.L (S.heisenberg.π t))) = _
    change e ((QuotientGroup.mk' (KPTameValuationCoordinates.unitCubeClasses (K F v)))
      (S.cubeClassEquiv (S.heisenberg.π _))) = _
    rw [S.cube_class]
    exact he (S.borel.coordinate t)
  · intro j
    change e (c (QuotientGroup.mk' P.L (S.heisenberg.π (eta F ζ hζ v π j)))) = _
    change e ((QuotientGroup.mk' (KPTameValuationCoordinates.unitCubeClasses (K F v)))
      (S.cubeClassEquiv (S.heisenberg.π _))) = _
    rw [S.cube_class,
      S.coordinate_lift (eta F ζ hζ v π j) (π ^ (j.val : ℤ)) rfl]
    exact hj j

section WhittakerCoordinates

variable (S : CanonicalFiniteInducingData F ζ hζ v)
  (P : Polarization S.heisenberg)
  (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F v m)

local instance : FiniteDimensional ℂ (InducedModule P) :=
  tau_moduleFinite S.heisenberg P

local instance (ε : KPLocalPrincipalSeries.Sign) :
    AddCommGroup (induced F ζ hζ v S P ε) := Submodule.addCommGroup _

local instance (ε : KPLocalPrincipalSeries.Sign) :
    Module ℂ (induced F ζ hζ v S P ε) := Submodule.module _

def actualSectionEquiv (hm : KPLocalChartTopology.MatrixChartDepth F v m)
    (ε : KPLocalPrincipalSeries.Sign) :
    KPLocalSmoothRepresentation.PrincipalSeries F ζ hζ v m
      (KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ v)
      (coefficient F ζ hζ v S P ε) ≃ₗ[ℂ] induced F ζ hζ v S P ε := by
  exact RawSectionBridge.equiv F ζ hζ v S P m hm ε

theorem actualSectionEquiv_value (ε : KPLocalPrincipalSeries.Sign)
    (f : KPLocalSmoothRepresentation.PrincipalSeries F ζ hζ v m
      (KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ v)
      (coefficient F ζ hζ v S P ε)) (g : ActualCover F ζ hζ v) :
    (actualSectionEquiv F ζ hζ v S P m hm ε f).val g = f.val.val g := by
  exact RawSectionBridge.equiv_value F ζ hζ v S P m hm ε f g

theorem coefficient_smooth (hm : KPLocalChartTopology.MatrixChartDepth F v m)
    (ε : KPLocalPrincipalSeries.Sign) :
    letI := KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ v m
    SmoothRepresentation (coefficient F ζ hζ v S P ε) := by
  exact RawSectionBridge.coefficient_smooth_at_depth F ζ hζ v S P m hm ε

def jacquetMk (ε : KPLocalPrincipalSeries.Sign)
    (ψ : Multiplicative (K F v) →* ℂˣ) :
    induced F ζ hζ v S P ε →ₗ[ℂ] Jacquet F ζ hζ v S P ε ψ := by
  exact Representation.Coinvariants.mk (k := ℂ) (G := Multiplicative (K F v))
    (V := induced F ζ hζ v S P ε)
    (KPCoinvariants.twistedRepresentation (V := induced F ζ hζ v S P ε)
      ((principalSeries S.borel P ε 0).comp
        (S.borel.B.subtype.comp S.borel.upperRoot)) ψ)

theorem actualSectionEquiv_upperRoot (ε : KPLocalPrincipalSeries.Sign)
    (x : Multiplicative (K F v))
    (f : KPLocalSmoothRepresentation.PrincipalSeries F ζ hζ v m
      (KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ v)
      (coefficient F ζ hζ v S P ε)) :
    actualSectionEquiv F ζ hζ v S P m hm ε
      (KPJacquetClosedCellBump.inducedRepresentation F ζ hζ v m hm
        (KPJacquetTwistedCell.coefficientRepresentation F ζ hζ v
          (coefficient F ζ hζ v S P ε))
        (KPLocalSmoothRepresentation.upperRoot F ζ hζ v x) f) =
      principalSeries S.borel P ε 0 (S.borel.upperRoot x)
        (actualSectionEquiv F ζ hζ v S P m hm ε f) := by
  apply Subtype.ext
  funext g
  rw [actualSectionEquiv_value]
  change f.val.val (g * KPLocalSmoothRepresentation.upperRoot F ζ hζ v x) =
    (actualSectionEquiv F ζ hζ v S P m hm ε f).val
      (g * (S.borel.upperRoot x : ActualCover F ζ hζ v))
  rw [actualSectionEquiv_value]
  have hn : (S.borel.upperRoot x : ActualCover F ζ hζ v) =
      KPLocalSmoothRepresentation.upperRoot F ζ hζ v x :=
    (S.openCell P).upper_eq x.toAdd
  rw [hn]

def openCellClass (ε : KPLocalPrincipalSeries.Sign)
    (ψ : Multiplicative (K F v) →* ℂˣ)
    (φ : KPJacquetOpenCell.TestFunctions F v (E := InducedModule P)) :
    Jacquet F ζ hζ v S P ε ψ :=
  jacquetMk F ζ hζ v S P ε ψ
    (actualSectionEquiv F ζ hζ v S P m hm ε
      (KPJacquetOpenCell.ext_w F ζ hζ v m hm
        (KPJacquetTwistedCell.coefficientRepresentation F ζ hζ v
          (coefficient F ζ hζ v S P ε))
        (KPJacquetTwistedCell.coefficient_smooth F ζ hζ v m hm
          (coefficient F ζ hζ v S P ε)
          (coefficient_smooth F ζ hζ v S P m hm ε)) φ))

theorem inducing_evaluation_coordinates
    (ht : IsTame F v) (hP : IsCanonicalTamePolarization F ζ hζ v S P)
    (π : (K F v)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (K F v)
      (valuation (K F v) (π : K F v)) = WithZero.exp (-1 : ℤ)) :
    ∃ e : InducedModule P ≃ₗ[ℂ] (Fin 3 → ℂ),
      ∀ b : InducedModule P, ∀ j : Fin 3,
        e b j = b.val (eta F ζ hζ v π j) := by
  classical
  obtain ⟨e, he, hj⟩ := actual_valuation_quotient F ζ hζ v S P ht hP π hπ
  let q : actualTorus F ζ hζ v →* Multiplicative (ZMod 3) :=
    e.toMonoidHom.comp ((QuotientGroup.mk' P.L).comp S.heisenberg.π)
  let r (d : Multiplicative (ZMod 3)) : actualTorus F ζ hζ v :=
    eta F ζ hζ v π d.toAdd
  have hr (d : Multiplicative (ZMod 3)) : q (r d) = d := by
    change e ((QuotientGroup.mk' P.L) (S.heisenberg.π
      (eta F ζ hζ v π d.toAdd))) = d
    erw [hj]
    change Multiplicative.ofAdd ((d.toAdd.val : ℕ) : ZMod 3) = d
    apply congrArg Multiplicative.ofAdd
    change ((d.toAdd.val : ℕ) : ZMod 3) = d.toAdd
    exact ZMod.natCast_zmod_val d.toAdd
  let a (x : actualTorus F ζ hζ v) : P.L.comap S.heisenberg.π :=
    ⟨x * (r (q x))⁻¹, by
      change S.heisenberg.π (x * (r (q x))⁻¹) ∈ P.L
      apply (QuotientGroup.eq_one_iff _).mp
      apply e.injective
      change q (x * (r (q x))⁻¹) = e 1
      erw [map_mul, map_inv, hr, mul_inv_cancel, map_one]⟩
  have hq (b : P.L.comap S.heisenberg.π) : q b = 1 := by
    change e ((QuotientGroup.mk' P.L) (S.heisenberg.π b)) = 1
    have hb : (QuotientGroup.mk' P.L) (S.heisenberg.π b) = 1 :=
      (QuotientGroup.eq_one_iff (S.heisenberg.π b)).mpr b.property
    exact (congrArg e hb).trans e.map_one
  have ha (b : P.L.comap S.heisenberg.π) (x : actualTorus F ζ hζ v) :
      a ((b : actualTorus F ζ hζ v) * x) = b * a x := by
    apply Subtype.ext
    simp [a, map_mul, hq, mul_assoc]
  have har (d : Multiplicative (ZMod 3)) : a (r d) = 1 := by
    apply Subtype.ext
    simp [a, hr]
  refine ⟨{
    toFun := fun f j => f.val (r (Multiplicative.ofAdd j))
    invFun := fun f => ⟨fun x => (P.ωL (a x) : ℂ) * f (q x).toAdd, ?_⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    left_inv := ?_
    right_inv := ?_ }, fun b j => rfl⟩
  · intro b x
    simp [ha, map_mul, hq, mul_assoc]
  · intro f
    apply Subtype.ext
    funext x
    have hax : (a x : actualTorus F ζ hζ v) * r (q x) = x := by
      dsimp [a]; simp
    exact (f.property (a x) (r (q x))).symm.trans (by rw [hax])
  · intro f
    funext j
    simp only [har, hr, map_one, Units.val_one, one_mul]
    rfl

 def coinvariantsEquivOfIntertwiner
    {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : V ≃ₗ[ℂ] W) (he : ∀ g x, e (ρ g x) = σ g (e x)) :
    Representation.Coinvariants ρ ≃ₗ[ℂ] Representation.Coinvariants σ := by
  let f : ρ.IntertwiningMap σ :=
    { toLinearMap := e.toLinearMap
      isIntertwining' := fun g => LinearMap.ext (he g) }
  let r : σ.IntertwiningMap ρ :=
    { toLinearMap := e.symm.toLinearMap
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro y
        apply e.injective
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply]
        rw [he, e.apply_symm_apply] }
  exact
    { toLinearMap := Representation.Coinvariants.map ρ σ f
      invFun := Representation.Coinvariants.map σ ρ r
      left_inv := by
        intro x
        induction x using Representation.Coinvariants.induction_on with
        | h x =>
          change Representation.Coinvariants.mk _ (e.symm (e _)) = _
          rw [e.symm_apply_apply]

      right_inv := by
        intro y
        induction y using Representation.Coinvariants.induction_on with
        | h y =>
          change Representation.Coinvariants.mk σ (e (e.symm y)) = _
          rw [e.apply_symm_apply] }

set_option maxHeartbeats 4000000 in

theorem actual_whittaker_dual_bases
    (ht : IsTame F v) (hP : IsCanonicalTamePolarization F ζ hζ v S P)
    (π : (K F v)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (K F v)
      (valuation (K F v) (π : K F v)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (K F v) →* ℂˣ) (hψ : Continuous ψ) (hψne : ψ ≠ 1)
    (hcond : ConductorIntegers F v π ψ)
    (μ : MeasureTheory.Measure (K F v)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (K F v)).integer : Set (K F v)) = 1)
    (ε : KPLocalPrincipalSeries.Sign) :
    ∃ (b : Module.Basis (Fin 3) ℂ (Jacquet F ζ hζ v S P ε ψ))
      (ell : Module.Basis (Fin 3) ℂ (Module.Dual ℂ (Jacquet F ζ hζ v S P ε ψ))),
      (∀ i j : Fin 3, ell i (b j) = if i = j then 1 else 0) ∧
      (∀ (φ : KPJacquetOpenCell.TestFunctions F v (E := InducedModule P))
        (j : Fin 3),
        ell j (openCellClass F ζ hζ v S P m hm ε ψ φ) =
          ∫ x, ((ψ (Multiplicative.ofAdd x) : ℂ)⁻¹) *
            (KPJacquetStepFunction.value φ x).val (eta F ζ hζ v π j) ∂μ) := by
  classical
  obtain ⟨c, hc⟩ := inducing_evaluation_coordinates F ζ hζ v S P ht hP π hπ
  letI : NormedAddCommGroup (InducedModule P) :=
    NormedAddCommGroup.induced _ (Fin 3 → ℂ) c.toAddEquiv c.injective
  letI : NormedSpace ℂ (InducedModule P) :=
    NormedSpace.induced ℂ _ (Fin 3 → ℂ) c.toLinearMap
  letI : TopologicalSpace (InducedModule P) :=
    (inferInstance : MetricSpace (InducedModule P)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI : AddCommGroup (KPLocalSmoothRepresentation.PrincipalSeries F ζ hζ v m
      (KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ v)
      (coefficient F ζ hζ v S P ε)) := Submodule.addCommGroup _
  letI : Module ℂ (KPLocalSmoothRepresentation.PrincipalSeries F ζ hζ v m
      (KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ v)
      (coefficient F ζ hζ v S P ε)) := Submodule.module _
  let t := actualSectionEquiv F ζ hζ v S P m hm ε
  let ρ := rootTwistedRepresentation
    (KPJacquetClosedCellBump.inducedRepresentation F ζ hζ v m hm
      (KPJacquetTwistedCell.coefficientRepresentation F ζ hζ v
        (coefficient F ζ hζ v S P ε)))
    (KPLocalSmoothRepresentation.upperRoot F ζ hζ v) ψ
  let σ := KPCoinvariants.twistedRepresentation
    ((principalSeries S.borel P ε 0).comp
      (S.borel.B.subtype.comp S.borel.upperRoot)) ψ
  have ht : ∀ x f, t (ρ x f) = σ x (t f) := by
    intro x f
    change t ((↑(ψ x)⁻¹ : ℂ) • _) = (ψ x : ℂ)⁻¹ • _
    rw [map_smul, Units.val_inv_eq_inv_val]
    congr 1
    exact actualSectionEquiv_upperRoot F ζ hζ v S P m hm ε x f
  let q := coinvariantsEquivOfIntertwiner t ht
  let a := KPJacquetTwistedCell.coefficientEquiv F ζ hζ v m hm
    (coefficient F ζ hζ v S P ε) (coefficient_smooth F ζ hζ v S P m hm ε)
    ψ hψ hψne μ
  let e : Jacquet F ζ hζ v S P ε ψ ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    q.symm.trans (a.trans c)
  let b := Module.Basis.ofEquivFun e
  refine ⟨b, b.dualBasis, ?_, ?_⟩
  · intro i j
    simp [Module.Basis.dualBasis_apply, Finsupp.single_apply, eq_comm]
  · intro φ j
    rw [Module.Basis.dualBasis_apply, Module.Basis.ofEquivFun_repr_apply]
    change c (a (q.symm (openCellClass F ζ hζ v S P m hm ε ψ φ))) j = _
    have hq : q.symm (openCellClass F ζ hζ v S P m hm ε ψ φ) =
        KPJacquetTwistedCell.openCellMap F ζ hζ v m hm
          (coefficient F ζ hζ v S P ε) (coefficient_smooth F ζ hζ v S P m hm ε) ψ
          (KPJacquetOpenTestFunction.coinvariantsMk ψ φ) := by
      apply q.injective
      rw [q.apply_symm_apply, KPJacquetTwistedCell.openCellMap_mk]
      rfl
    rw [hq]
    rw [KPJacquetTwistedCell.coefficientEquiv_openCell_mk]
    let L : InducedModule P →ₗ[ℂ] ℂ :=
      (LinearMap.proj j).comp c.toLinearMap
    have hL := (L.toContinuousLinearMap).integral_comp_comm
      (KPJacquetStepFunction.integrable_inverse_character_smul φ ψ hψ μ)
    change L (∫ x, (ψ (Multiplicative.ofAdd x) : ℂ)⁻¹ •
      KPJacquetStepFunction.value φ x ∂μ) = _
    change (∫ x, L ((ψ (Multiplicative.ofAdd x) : ℂ)⁻¹ •
      KPJacquetStepFunction.value φ x) ∂μ) =
      L (∫ x, (ψ (Multiplicative.ofAdd x) : ℂ)⁻¹ •
        KPJacquetStepFunction.value φ x ∂μ) at hL
    rw [← hL]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with x
    change L ((ψ (Multiplicative.ofAdd x) : ℂ)⁻¹ •
      KPJacquetStepFunction.value φ x) = _
    rw [map_smul]
    change (ψ (Multiplicative.ofAdd x) : ℂ)⁻¹ *
      c (KPJacquetStepFunction.value φ x) j = _
    rw [hc]

end WhittakerCoordinates

end DedekindZetaZeroFree.KPLocalTameValuationWhittakerBasis

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ScalarSectionLiftsAndWhittakerDimension
section







section

noncomputable section
namespace DedekindZetaZeroFree.KPTameJacquetTestDualityScalarization

open scoped NumberField Classical
open NumberField IsDedekindDomain
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetBruhatTests.Raw

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

theorem identity_evaluation_mem
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (f : sectionSpace S.borel P ε 0) :
    (fun g : ActualCover F ζ hζ q => (f.val g).val 1) ∈
      scalarSections F ζ hζ q S P hP ε := by
  change (∀ (b : BL F ζ hζ q S P) (g : ActualCover F ζ hζ q), (f.val ((b : ActualCover F ζ hζ q) * g)).val 1 =
    chi F ζ hζ q S P hP ε b * (f.val g).val 1) ∧ _
  constructor
  · intro b g
    have hc := congrArg (fun v : InducedModule P => v.val 1)
      (f.property.1 (inBorel F ζ hζ q S P b) g)
    change (f.val ((b : ActualCover F ζ hζ q) * g)).val 1 = _ at hc
    rw [hc]
    cases ε
    · change (inducingScalar S.borel 0 (inBorel F ζ hζ q S P b)) *
        (f.val g).val (1 * S.borel.retract (inBorel F ζ hζ q S P b)) = _
      rw [one_mul]
      have hv := (f.val g).property (retractL F ζ hζ q S P b) 1
      simp only [mul_one, retractL, weylHL, MonoidHom.coe_mk, OneHom.coe_mk] at hv
      rw [hv]
      simp [chi, chiH, inducingScalar, deltaHalf, normPower, retractL, weylHL]
      ring
    · change (inducingScalar S.borel 0 (inBorel F ζ hζ q S P b)) *
        (f.val g).val (1 * S.borel.weyl (S.borel.retract
          (inBorel F ζ hζ q S P b))) = _
      rw [one_mul]
      have hv := (f.val g).property
        (weylHL F ζ hζ q S P hP (retractL F ζ hζ q S P b)) 1
      simp only [mul_one, retractL, weylHL, MonoidHom.coe_mk, OneHom.coe_mk] at hv
      rw [hv]
      simp [chi, chiH, inducingScalar, deltaHalf, normPower, retractL, weylHL]
      ring
  · obtain ⟨J, hJ⟩ := f.property.2
    refine ⟨J, ?_⟩
    intro j hj
    funext g
    exact congrArg (fun v : InducedModule P => v.val 1)
      (congrFun (hJ j hj) g)

end DedekindZetaZeroFree.KPTameJacquetTestDualityScalarization

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPTameJacquetTestDualityScalarization

open scoped NumberField Classical
open NumberField IsDedekindDomain
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetBruhatTests.Raw

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

private theorem pgl_diagonal_injective (K : Type*) [Field K] (u v : Kˣ)
    (huv : Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d K u 1) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d K v 1)) : u = v := by
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp huv
  have h11 := congrArg (fun g : GL (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 1 1) hc
  have h00 := congrArg (fun g : GL (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 0 0) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar, Matrix.diagonal_apply] at h11 h00
  apply Units.ext
  calc
    (u : K) = (u : K) * (c : K) := by simp [h11]
    _ = (v : K) := h00

private theorem pgl_weyl_diagonal (K : Type*) [Field K] (u : Kˣ) :
    Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w K) *
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d K u⁻¹ 1) =
    Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d K u 1) *
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w K) := by
  rw [← map_mul, ← map_mul]
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨u, ?_⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar, Matrix.diagonal_apply]

private theorem weyl_coordinate (h : actualTorus F ζ hζ q) :
    S.borel.coordinate (S.borel.weyl h) = (S.borel.coordinate h)⁻¹ := by
  apply pgl_diagonal_injective
  rw [← S.borel.torus_projection]
  rw [S.borel.weyl_from_lift, map_mul, map_mul, map_inv, S.borel.liftedW_projection,
    S.borel.torus_projection]
  apply mul_left_cancel (a := Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w (LocalField F q)))
  simp only [← mul_assoc, mul_inv_cancel, one_mul]
  exact (pgl_weyl_diagonal (LocalField F q) (S.borel.coordinate h)).symm

private theorem inv_weyl_preserves (hP : IsTamePolarization F ζ hζ q S P)
    (a : HL F ζ hζ q S P) :
    S.borel.weyl.symm (a : actualTorus F ζ hζ q) ∈ HL F ζ hζ q S P := by
  have hw : S.borel.coordinate (S.borel.weyl.symm (a : actualTorus F ζ hζ q)) =
      (S.borel.coordinate a)⁻¹ := by
    have hh := weyl_coordinate F ζ hζ q S (S.borel.weyl.symm (a : actualTorus F ζ hζ q))
    simpa using congrArg Inv.inv hh.symm
  have hm : S.cubeClassEquiv (S.heisenberg.π (a : actualTorus F ζ hζ q)) ∈
      KPTameValuationCoordinates.unitCubeClasses (LocalField F q) := by
    rw [← hP]
    exact ⟨S.heisenberg.π a, a.property, rfl⟩
  have he : S.cubeClassEquiv (S.heisenberg.π (S.borel.weyl.symm (a : actualTorus F ζ hζ q))) =
      (S.cubeClassEquiv (S.heisenberg.π (a : actualTorus F ζ hζ q)))⁻¹ := by
    rw [S.cube_class, S.cube_class, hw]
    exact map_inv (QuotientGroup.mk' _) _
  have hi := (KPTameValuationCoordinates.unitCubeClasses (LocalField F q)).inv_mem hm
  rw [← he, ← hP] at hi
  obtain ⟨d, hd, he⟩ := hi
  change S.heisenberg.π (S.borel.weyl.symm (a : actualTorus F ζ hζ q)) ∈ P.L
  exact S.cubeClassEquiv.injective he ▸ hd

 def twist (ε : Sign) : actualTorus F ζ hζ q ≃* actualTorus F ζ hζ q :=
  match ε with
  | .plus => MulEquiv.refl _
  | .minus => S.borel.weyl.symm.toMulEquiv

 def half (h : actualTorus F ζ hζ q) : ℂ :=
  normPower (LocalField F q) (S.borel.coordinate h) (1 / 2)

private theorem half_one : half F ζ hζ q S 1 = 1 := by
  simp [half, normPower, localAbs_one]

private theorem half_ne (h : actualTorus F ζ hζ q) : half F ζ hζ q S h ≠ 0 :=
  Complex.exp_ne_zero _

private theorem half_mul (x y : actualTorus F ζ hζ q) :
    half F ζ hζ q S (x * y) = half F ζ hζ q S x * half F ζ hζ q S y := by
  simp [half, normPower, map_mul, localAbs_mul,
    Real.log_mul (ne_of_gt (localAbs_pos (LocalField F q) _))
      (ne_of_gt (localAbs_pos (LocalField F q) _)), mul_add, Complex.exp_add]

 def torusBL (h : HL F ζ hζ q S P) : BL F ζ hζ q S P :=
  ⟨(S.borel.torus h : ActualCover F ζ hζ q),
    ⟨S.borel.torus h, by
      change S.borel.retract (S.borel.torus h) ∈ HL F ζ hζ q S P
      rw [S.borel.retract_torus]
      exact h.property, rfl⟩⟩

private theorem torusBL_retract (h : HL F ζ hζ q S P) :
    retractL F ζ hζ q S P (torusBL F ζ hζ q S P h) = h := by
  apply Subtype.ext
  change S.borel.retract (inBorel F ζ hζ q S P _) = _
  have he : inBorel F ζ hζ q S P (torusBL F ζ hζ q S P h) = S.borel.torus h :=
    Subtype.ext rfl
  rw [he, S.borel.retract_torus]

private theorem torus_cov (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (φ : scalarSections F ζ hζ q S P hP ε) (a : HL F ζ hζ q S P)
    (x : actualTorus F ζ hζ q) (g : ActualCover F ζ hζ q) :
    φ.val ((S.borel.torus (twist F ζ hζ q S ε (a * x)) : ActualCover F ζ hζ q) * g) =
    (P.ωL a : ℂ) * half F ζ hζ q S (twist F ζ hζ q S ε a) *
      φ.val ((S.borel.torus (twist F ζ hζ q S ε x) : ActualCover F ζ hζ q) * g) := by
  have hm : twist F ζ hζ q S ε (a : actualTorus F ζ hζ q) ∈ HL F ζ hζ q S P := by
    cases ε
    · exact a.property
    · exact inv_weyl_preserves F ζ hζ q S P hP a
  let a' : HL F ζ hζ q S P := ⟨twist F ζ hζ q S ε a, hm⟩
  have hh := φ.property.1 (torusBL F ζ hζ q S P a')
    ((S.borel.torus (twist F ζ hζ q S ε x) : ActualCover F ζ hζ q) * g)
  rw [chi, torusBL_retract] at hh
  have hc : chiH F ζ hζ q S P hP ε a' =
      (P.ωL a : ℂ) * half F ζ hζ q S (twist F ζ hζ q S ε a) := by
    cases ε
    · rfl
    · simp only [chiH]
      congr 1
      congr 1
      congr 1
      apply Subtype.ext
      exact S.borel.weyl.apply_symm_apply _
  rw [hc] at hh
  simpa only [map_mul, torusBL, a', Subgroup.coe_mul, mul_assoc] using hh

private theorem chiH_one (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign) :
    chiH F ζ hζ q S P hP ε 1 = 1 := by
  cases ε <;> simp [chiH, normPower, localAbs_one]

private theorem borel_reduce (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (φ : scalarSections F ζ hζ q S P hP ε) (b : S.borel.B)
    (g : ActualCover F ζ hζ q) :
    φ.val ((b : ActualCover F ζ hζ q) * g) =
      φ.val ((S.borel.torus (S.borel.retract b) : ActualCover F ζ hζ q) * g) := by
  let d : S.borel.B := b * (S.borel.torus (S.borel.retract b))⁻¹
  have hd : S.borel.retract d = 1 := by
    simp [d, S.borel.retract_torus]
  let d' : BL F ζ hζ q S P := ⟨d, ⟨d, by
    change S.borel.retract d ∈ HL F ζ hζ q S P
    rw [hd]
    exact Subgroup.one_mem _, rfl⟩⟩
  have hre : retractL F ζ hζ q S P d' = 1 := by
    apply Subtype.ext
    exact hd
  have hh := φ.property.1 d'
    ((S.borel.torus (S.borel.retract b) : ActualCover F ζ hζ q) * g)
  rw [chi, hre, chiH_one, one_mul] at hh
  simpa only [d', d, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc,
    inv_mul_cancel_right] using hh

 def liftValue (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (φ : scalarSections F ζ hζ q S P hP ε) (g : ActualCover F ζ hζ q)
    (x : actualTorus F ζ hζ q) : ℂ :=
  (half F ζ hζ q S (twist F ζ hζ q S ε x))⁻¹ *
    φ.val ((S.borel.torus (twist F ζ hζ q S ε x) : ActualCover F ζ hζ q) * g)

 theorem liftValue_mem (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (φ : scalarSections F ζ hζ q S P hP ε) (g : ActualCover F ζ hζ q) :
    liftValue F ζ hζ q S P hP ε φ g ∈ InducedModule P := by
  intro a x
  change liftValue F ζ hζ q S P hP ε φ g (a * x) =
    (P.ωL a : ℂ) * liftValue F ζ hζ q S P hP ε φ g x
  unfold liftValue
  rw [torus_cov, map_mul, half_mul]
  have ha := half_ne F ζ hζ q S (twist F ζ hζ q S ε a)
  field_simp

 def liftFiber (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (φ : scalarSections F ζ hζ q S P hP ε) (g : ActualCover F ζ hζ q) :
    InducedModule P :=
  ⟨liftValue F ζ hζ q S P hP ε φ g, liftValue_mem F ζ hζ q S P hP ε φ g⟩

private theorem liftFiber_cov (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (φ : scalarSections F ζ hζ q S P hP ε) (b : S.borel.B)
    (g : ActualCover F ζ hζ q) :
    liftFiber F ζ hζ q S P hP ε φ ((b : ActualCover F ζ hζ q) * g) =
      inducingAction S.borel P ε 0 b (liftFiber F ζ hζ q S P hP ε φ g) := by
  apply Subtype.ext
  funext x
  have hh := borel_reduce F ζ hζ q S P hP ε φ
    (S.borel.torus (twist F ζ hζ q S ε x) * b) g
  simp only [Subgroup.coe_mul, mul_assoc, map_mul, S.borel.retract_torus] at hh
  cases ε <;>
    change (half F ζ hζ q S _)⁻¹ * φ.val (_ * (b * g)) =
      (inducingScalar S.borel 0 b) * liftValue F ζ hζ q S P hP _ φ g _
  all_goals
    rw [hh]
    simp only [inducingScalar, deltaHalf, normPower, zero_mul, Complex.exp_zero, mul_one]
    change (half F ζ hζ q S _)⁻¹ * φ.val _ =
      half F ζ hζ q S (S.borel.retract b) * liftValue F ζ hζ q S P hP _ φ g _
    unfold liftValue
    simp only [twist, MulEquiv.refl_apply, map_mul,
      S.borel.weyl.symm_apply_apply, half_mul]
    have hw : S.borel.weyl.symm.toMulEquiv
        (S.borel.weyl.toMonoidHom (S.borel.retract b)) = S.borel.retract b :=
      S.borel.weyl.symm_apply_apply _
    try rw [hw]
    simp only [Subgroup.coe_mul, mul_assoc]
    field_simp [half_ne]

theorem scalar_section_lift
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (φ : scalarSections F ζ hζ q S P hP ε) :
    ∃ f : sectionSpace S.borel P ε 0,
      ∀ g : ActualCover F ζ hζ q, (f.val g).val 1 = φ.val g := by
  let f : ActualCover F ζ hζ q → InducedModule P :=
    liftFiber F ζ hζ q S P hP ε φ
  have hf : f ∈ sectionSpace S.borel P ε 0 := by
    refine ⟨liftFiber_cov F ζ hζ q S P hP ε φ, ?_⟩
    obtain ⟨J, hJ⟩ := φ.property.2
    refine ⟨J, ?_⟩
    intro j hj
    funext g
    apply Subtype.ext
    funext x
    have hh := congrFun (hJ j hj)
      ((S.borel.torus (twist F ζ hζ q S ε x) : ActualCover F ζ hζ q) * g)
    change φ.val (_ * j) = φ.val _ at hh
    change liftValue F ζ hζ q S P hP ε φ (g * j) x =
      liftValue F ζ hζ q S P hP ε φ g x
    unfold liftValue
    rw [← mul_assoc, hh]
  refine ⟨⟨f, hf⟩, ?_⟩
  intro g
  change liftValue F ζ hζ q S P hP ε φ g 1 = φ.val g
  simp [liftValue, half_one]

end DedekindZetaZeroFree.KPTameJacquetTestDualityScalarization

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPTameJacquetTestDualityScalarization

open scoped NumberField Classical
open NumberField IsDedekindDomain
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

theorem identity_evaluation_ext (ε : Sign)
    (f k : sectionSpace S.borel P ε 0)
    (h : ∀ g : ActualCover F ζ hζ q, (f.val g).val 1 = (k.val g).val 1) :
    f = k := by
  apply Subtype.ext
  funext g
  apply Subtype.ext
  funext x
  cases ε with
  | plus =>
    have he := h ((S.borel.torus x : ActualCover F ζ hζ q) * g)
    rw [f.property.1, k.property.1] at he
    change inducingScalar S.borel 0 (S.borel.torus x) *
        (f.val g).val (1 * S.borel.retract (S.borel.torus x)) =
      inducingScalar S.borel 0 (S.borel.torus x) *
        (k.val g).val (1 * S.borel.retract (S.borel.torus x)) at he
    simp only [S.borel.retract_torus, one_mul] at he
    apply mul_left_cancel₀ (a := inducingScalar S.borel 0 (S.borel.torus x)) _ he
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  | minus =>
    have he := h ((S.borel.torus (S.borel.weyl.symm x) : ActualCover F ζ hζ q) * g)
    rw [f.property.1, k.property.1] at he
    change inducingScalar S.borel 0 (S.borel.torus (S.borel.weyl.symm x)) *
        (f.val g).val (1 * S.borel.weyl (S.borel.retract (S.borel.torus (S.borel.weyl.symm x)))) =
      inducingScalar S.borel 0 (S.borel.torus (S.borel.weyl.symm x)) *
        (k.val g).val (1 * S.borel.weyl (S.borel.retract (S.borel.torus (S.borel.weyl.symm x)))) at he
    simp only [S.borel.retract_torus, S.borel.weyl.apply_symm_apply, one_mul] at he
    apply mul_left_cancel₀ (a := inducingScalar S.borel 0 (S.borel.torus (S.borel.weyl.symm x))) _ he
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

end DedekindZetaZeroFree.KPTameJacquetTestDualityScalarization

end

end

section
noncomputable section
namespace DedekindZetaZeroFree.KPTameJacquetBruhatTests

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open Raw

 def whittakerDualEquiv {K G V : Type*} [AddCommGroup K] [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (n : Multiplicative K →* G) (ψ : Multiplicative K →* ℂˣ) :
    Module.Dual ℂ (RootCoinvariants ρ n ψ) ≃ₗ[ℂ] algebraicWhittaker ρ n ψ := by
  let e : RootEquivariantMaps ρ n ψ ℂ ≃ₗ[ℂ] algebraicWhittaker ρ n ψ :=
    { toFun := fun L => ⟨L.val, by
        intro t f
        simpa only [smul_eq_mul] using L.property t f⟩
      invFun := fun L => ⟨L.val, by
        intro t f
        simpa only [smul_eq_mul] using L.property t f⟩
      left_inv := by intro L; rfl
      right_inv := by intro L; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact (rootCoinvariantsUniversalEquiv ρ n ψ ℂ).trans e

private theorem whittaker_bound_of_jacquet_bound {K G V : Type*} [AddCommGroup K]
    [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (n : Multiplicative K →* G) (ψ : Multiplicative K →* ℂˣ)
    (hfinite : FiniteDimensional ℂ (RootCoinvariants ρ n ψ))
    (hbound : Module.finrank ℂ (RootCoinvariants ρ n ψ) ≤ 3) :
    FiniteDimensional ℂ (algebraicWhittaker ρ n ψ) ∧
      Module.finrank ℂ (algebraicWhittaker ρ n ψ) ≤ 3 := by
  letI := hfinite
  let e := whittakerDualEquiv ρ n ψ
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, Subspace.dual_finrank_eq]
  exact hbound

 def whittakerPullback {K G V W : Type*} [AddCommGroup K] [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (n : Multiplicative K →* G) (ψ : Multiplicative K →* ℂˣ)
    (f : V →ₗ[ℂ] W) (hf : ∀ t v, f (ρ (n t) v) = σ (n t) (f v)) :
    algebraicWhittaker σ n ψ →ₗ[ℂ] algebraicWhittaker ρ n ψ where
  toFun L := ⟨L.val.comp f, by
    intro t v
    change L.val (f (ρ (n t) v)) = _
    rw [hf, L.property]
    rfl⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem whittakerPullback_injective {K G V W : Type*} [AddCommGroup K] [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (n : Multiplicative K →* G) (ψ : Multiplicative K →* ℂˣ)
    (f : V →ₗ[ℂ] W) (hf : ∀ t v, f (ρ (n t) v) = σ (n t) (f v))
    (hsurj : Function.Surjective f) : Function.Injective (whittakerPullback ρ σ n ψ f hf) := by
  intro L M h
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := hsurj w
  exact congrArg (fun J : algebraicWhittaker ρ n ψ => J.val v) h

private theorem whittaker_bound_of_surjective {K G V W : Type*} [AddCommGroup K]
    [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (n : Multiplicative K →* G) (ψ : Multiplicative K →* ℂˣ)
    (f : V →ₗ[ℂ] W) (hf : ∀ t v, f (ρ (n t) v) = σ (n t) (f v))
    (hsurj : Function.Surjective f)
    (hfinite : FiniteDimensional ℂ (algebraicWhittaker ρ n ψ))
    (hbound : Module.finrank ℂ (algebraicWhittaker ρ n ψ) ≤ 3) :
    FiniteDimensional ℂ (algebraicWhittaker σ n ψ) ∧
      Module.finrank ℂ (algebraicWhittaker σ n ψ) ≤ 3 := by
  letI := hfinite
  let a := whittakerPullback ρ σ n ψ f hf
  have ha := whittakerPullback_injective ρ σ n ψ f hf hsurj
  exact ⟨Module.Finite.of_injective a ha,
    (LinearMap.finrank_le_finrank_of_injective ha).trans hbound⟩

private theorem uniformizer_exists (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : ∃ π : Kˣ,
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (π : K)) = WithZero.exp (-1 : ℤ) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (e.symm (WithZero.exp (-1 : ℤ)))
  have hx0 : x ≠ 0 := by
    intro h
    have hh := congrArg e hx
    apply WithZero.exp_ne_zero (a := (-1 : ℤ))
    simpa [h, e] using hh.symm
  refine ⟨Units.mk0 x hx0, ?_⟩
  change e (valuation K x) = _
  rw [hx, e.apply_symm_apply]

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

private theorem canonicalPolarization (hP : IsTamePolarization F ζ hζ q S P) :
    KPLocalTameValuationWhittakerBasis.IsCanonicalTamePolarization F ζ hζ q S P := by
  change P.L = _
  apply le_antisymm
  · intro d hd
    change S.cubeClassEquiv d ∈ KPTameValuationCoordinates.unitCubeClasses (LocalField F q)
    rw [← hP]
    exact ⟨d, hd, rfl⟩
  · intro d hd
    change S.cubeClassEquiv d ∈ KPTameValuationCoordinates.unitCubeClasses (LocalField F q) at hd
    rw [← hP] at hd
    obtain ⟨d', hd', he⟩ := hd
    exact S.cubeClassEquiv.injective he ▸ hd'

omit ζ hζ S P in
private theorem conductor_data
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (hconductor : HasConductorIntegers F q ψ) :
    ψ ≠ 1 ∧ KPLocalTameValuationWhittakerBasis.ConductorIntegers F q π ψ := by
  have hn : (π : LocalField F q)⁻¹ ∉ (valuation (LocalField F q)).integer := by
    rw [Valuation.mem_integer_iff]
    intro h
    have he := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).toOrderIso.monotone h
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)⁻¹) ≤
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) 1 at he
    rw [map_one, map_inv₀, map_inv₀, hπ] at he
    norm_num at he
  have hnψ : ∃ x : 𝒪[LocalField F q],
      ψ (Multiplicative.ofAdd ((x : LocalField F q) * (π : LocalField F q)⁻¹)) ≠ 1 := by
    by_contra h
    push Not at h
    exact hn ((hconductor _).mp h)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := hnψ
    simp [h] at hx
  · intro x
    have ht := (hconductor 1).mpr (by simp)
    simpa using ht x
  · obtain ⟨x, hx⟩ := hnψ
    exact ⟨x, by simpa [div_eq_mul_inv] using hx⟩

omit ζ hζ S P in
 def integerCompacts : TopologicalSpace.PositiveCompacts (LocalField F q) where
  carrier := (valuation (LocalField F q)).integer
  isCompact' := by
    change IsCompact {x | valuation (LocalField F q) x ≤ 1}
    exact IsNonarchimedeanLocalField.isCompact_closedBall (LocalField F q) 1
  interior_nonempty' := by
    have ho : IsOpen ((valuation (LocalField F q)).integer : Set (LocalField F q)) := by
      exact (valuation (LocalField F q)).isOpen_integer
    rw [ho.interior_eq]
    exact ⟨0, by simp⟩

private theorem whittaker_dimension_bound_of_scalarization
    (hP : IsTamePolarization F ζ hζ q S P)
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (hψ : Continuous ψ) (hconductor : HasConductorIntegers F q ψ) (ε : Sign)
    (e : sectionSpace S.borel P ε 0 ≃ₗ[ℂ] scalarSections F ζ hζ q S P hP ε)
    (he : ∀ (f : sectionSpace S.borel P ε 0) (g : ActualCover F ζ hζ q),
      (e f).val g = (f.val g).val 1) :
    FiniteDimensional ℂ (whittakerSpace F ζ hζ q S P hP ε ψ) ∧
      Module.finrank ℂ (whittakerSpace F ζ hζ q S P hP ε ψ) ≤ 3 := by
  letI : AddCommGroup (sectionSpace S.borel P ε 0) := Submodule.addCommGroup _
  letI : Module ℂ (sectionSpace S.borel P ε 0) := Submodule.module _
  obtain ⟨π, hπ⟩ := uniformizer_exists (LocalField F q)
  obtain ⟨hψne, hcond⟩ := conductor_data F q π hπ ψ hconductor
  let μ := Measure.addHaarMeasure (integerCompacts F q)
  have hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1 :=
    Measure.addHaarMeasure_self (K₀ := integerCompacts F q)
  obtain ⟨b, ell, hb⟩ := KPLocalTameValuationWhittakerBasis.actual_whittaker_dual_bases
    F ζ hζ q S P (KPAdelicCoverRestrictedProduct.depth F ζ hζ q)
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)
    htame (canonicalPolarization F ζ hζ q S P hP) π hπ ψ hψ hψne hcond μ hμ ε
  have hroot : S.borel.B.subtype.comp S.borel.upperRoot =
      KPLocalSmoothRepresentation.upperRoot F ζ hζ q := by
    ext t
    exact (S.openCell P).upper_eq t
  have hr : rootTwistedRepresentation (principalSeries S.borel P ε 0)
      (S.borel.B.subtype.comp S.borel.upperRoot) ψ =
      KPCoinvariants.twistedRepresentation ((principalSeries S.borel P ε 0).comp
        (S.borel.B.subtype.comp S.borel.upperRoot)) ψ := by
    apply DFunLike.ext
    intro t
    apply LinearMap.ext
    intro v
    change (↑(ψ t)⁻¹ : ℂ) • (principalSeries S.borel P ε 0
      ((S.borel.B.subtype.comp S.borel.upperRoot) t) v) =
        (ψ t : ℂ)⁻¹ • (principalSeries S.borel P ε 0
      ((S.borel.B.subtype.comp S.borel.upperRoot) t) v)
    rw [Units.val_inv_eq_inv_val]
  have hfin : FiniteDimensional ℂ (RootCoinvariants (principalSeries S.borel P ε 0)
      (S.borel.B.subtype.comp S.borel.upperRoot) ψ) := by
    change FiniteDimensional ℂ (Representation.Coinvariants
      (rootTwistedRepresentation (principalSeries S.borel P ε 0)
        (S.borel.B.subtype.comp S.borel.upperRoot) ψ))
    rw [hr]
    exact Module.Finite.of_basis b
  have hbound : Module.finrank ℂ (RootCoinvariants (principalSeries S.borel P ε 0)
      (S.borel.B.subtype.comp S.borel.upperRoot) ψ) ≤ 3 := by
    change Module.finrank ℂ (Representation.Coinvariants
      (rootTwistedRepresentation (principalSeries S.borel P ε 0)
        (S.borel.B.subtype.comp S.borel.upperRoot) ψ)) ≤ 3
    rw [hr, Module.finrank_eq_card_basis b]
    simp
  obtain ⟨hwfin, hwbound⟩ := whittaker_bound_of_jacquet_bound
    (principalSeries S.borel P ε 0) (S.borel.B.subtype.comp S.borel.upperRoot) ψ hfin hbound
  rw [hroot] at hwfin hwbound
  apply whittaker_bound_of_surjective (principalSeries S.borel P ε 0)
    (scalarAction F ζ hζ q S P hP ε) (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)
    ψ e.toLinearMap _ e.surjective hwfin hwbound
  intro t f
  apply Subtype.ext
  funext x
  change (e (principalSeries S.borel P ε 0
    (KPLocalSmoothRepresentation.upperRoot F ζ hζ q t) f)).val x = _
  rw [he]
  change (f.val (x * KPLocalSmoothRepresentation.upperRoot F ζ hζ q t)).val 1 =
    (e f).val (x * KPLocalSmoothRepresentation.upperRoot F ζ hζ q t)
  exact (he f _).symm

theorem whittaker_dimension_bound
    (hP : IsTamePolarization F ζ hζ q S P)
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (hψ : Continuous ψ) (hunitary : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (hconductor : HasConductorIntegers F q ψ) (ε : Sign) :
    FiniteDimensional ℂ (whittakerSpace F ζ hζ q S P hP ε ψ) ∧
      Module.finrank ℂ (whittakerSpace F ζ hζ q S P hP ε ψ) ≤ 3 := by
  let a : sectionSpace S.borel P ε 0 →ₗ[ℂ] scalarSections F ζ hζ q S P hP ε :=
    { toFun := fun f => ⟨fun g => (f.val g).val 1,
        KPTameJacquetTestDualityScalarization.identity_evaluation_mem
          F ζ hζ q S P hP ε f⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have ha : Function.Injective a := by
    intro f k h
    apply KPTameJacquetTestDualityScalarization.identity_evaluation_ext
      F ζ hζ q S P ε f k
    intro g
    exact congrArg (fun φ : scalarSections F ζ hζ q S P hP ε => φ.val g) h
  have hs : Function.Surjective a := by
    intro φ
    obtain ⟨f, hf⟩ := KPTameJacquetTestDualityScalarization.scalar_section_lift
      F ζ hζ q S P hP ε φ
    refine ⟨f, ?_⟩
    apply Subtype.ext
    funext g
    exact hf g
  let e := LinearEquiv.ofBijective a ⟨ha, hs⟩
  exact whittaker_dimension_bound_of_scalarization F ζ hζ q S P hP htame
    ψ hψ hconductor ε e (by intros; rfl)

end DedekindZetaZeroFree.KPTameJacquetBruhatTests

end

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ThirdBesselSchlafliIntegral
section






namespace DedekindZetaZeroFree

open MeasureTheory Asymptotics Filter

noncomputable section

def thirdBesselSchlafliIntegrand (z u : ℝ) : ℝ :=
  Real.exp (-z * Real.cosh u) * Real.cosh (u / 3)

def KThird (z : ℝ) : ℝ :=
  if 0 < z then ∫ u in Set.Ioi (0 : ℝ), thirdBesselSchlafliIntegrand z u else 0

private lemma thirdBesselSchlafliIntegrand_le (z : ℝ) (hz : 0 < z) (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-z * Real.cosh u) * Real.cosh (u / 3)
      ≤ (Real.exp (-1) / (z / 2)) * Real.exp (-(2 / 3) * u) := by
  have hcosh_ge : (z / 2) * Real.exp u ≤ z * Real.cosh u := by
    have h2 : Real.exp u ≤ 2 * Real.cosh u := by
      rw [Real.cosh_eq]
      linarith [Real.exp_nonneg (-u)]
    nlinarith [hz]
  have hstep1 : Real.exp (-z * Real.cosh u) ≤ Real.exp (-((z / 2) * Real.exp u)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hstep2 : Real.cosh (u / 3) ≤ Real.exp (u / 3) := by
    rw [Real.cosh_eq]
    have : Real.exp (-(u / 3)) ≤ Real.exp (u / 3) := by
      apply Real.exp_le_exp.mpr
      linarith
    linarith
  have hmul : Real.exp (-z * Real.cosh u) * Real.cosh (u / 3)
      ≤ Real.exp (-((z / 2) * Real.exp u)) * Real.exp (u / 3) :=
    mul_le_mul hstep1 hstep2 (Real.cosh_pos _).le (Real.exp_nonneg _)
  have hkey : Real.exp (-((z / 2) * Real.exp u)) * Real.exp (u / 3)
      ≤ (Real.exp (-1) / (z / 2)) * Real.exp (-(2 / 3) * u) := by
    have hypos : 0 < (z / 2) * Real.exp u := by positivity
    have hb := Real.mul_exp_neg_le_exp_neg_one ((z / 2) * Real.exp u)
    have hdiv : Real.exp (-((z / 2) * Real.exp u))
        ≤ Real.exp (-1) / ((z / 2) * Real.exp u) := by
      rw [le_div_iff₀ hypos]
      simpa [mul_comm] using hb
    have h2 : Real.exp (-((z / 2) * Real.exp u)) * Real.exp (u / 3)
        ≤ (Real.exp (-1) / ((z / 2) * Real.exp u)) * Real.exp (u / 3) := by
      gcongr
    refine h2.trans (le_of_eq ?_)
    field_simp
    rw [← Real.exp_add]
    congr 1
    ring
  exact hmul.trans hkey

theorem thirdBesselSchlafliIntegrand_integrable (z : ℝ) (hz : 0 < z) :
    IntegrableOn (thirdBesselSchlafliIntegrand z) (Set.Ioi (0 : ℝ)) := by
  refine integrable_of_isBigO_exp_neg (a := 0) (b := 2 / 3) (by norm_num) ?_ ?_
  · apply Continuous.continuousOn
    unfold thirdBesselSchlafliIntegrand
    fun_prop
  · refine IsBigO.of_bound (Real.exp (-1) / (z / 2)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have h := thirdBesselSchlafliIntegrand_le z hz u hu
    have hFnn : 0 ≤ thirdBesselSchlafliIntegrand z u := by
      unfold thirdBesselSchlafliIntegrand; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hFnn, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa only [thirdBesselSchlafliIntegrand] using h

theorem KThird_eq_integral (z : ℝ) (hz : 0 < z) :
    KThird z = ∫ u in Set.Ioi (0 : ℝ), thirdBesselSchlafliIntegrand z u := by
  simp [KThird, hz]

theorem KThird_pos (z : ℝ) (hz : 0 < z) : 0 < KThird z := by
  rw [KThird_eq_integral z hz]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (thirdBesselSchlafliIntegrand_integrable z hz)).2 ?_
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u _
    exact mul_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le
  · have hsupp : Function.support (thirdBesselSchlafliIntegrand z) ∩ Set.Ioi 0 = Set.Ioi 0 := by
      rw [Set.inter_eq_right]
      intro u _
      simp only [Function.mem_support, ne_eq]
      exact mul_ne_zero (Real.exp_ne_zero _) (Real.cosh_pos _).ne'
    rw [hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

theorem KThird_continuousOn : ContinuousOn KThird (Set.Ioi (0 : ℝ)) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro z₀ hz₀
  have hz₀' : 0 < z₀ := hz₀
  have hmain : ContinuousAt
      (fun z => ∫ u, thirdBesselSchlafliIntegrand z u
        ∂(volume.restrict (Set.Ioi (0 : ℝ)))) z₀ := by
    refine continuousAt_of_dominated
      (bound := fun u => (Real.exp (-1) / (z₀ / 4)) * Real.exp (-(2 / 3) * u)) ?_ ?_ ?_ ?_
    · filter_upwards with z
      apply Continuous.aestronglyMeasurable
      unfold thirdBesselSchlafliIntegrand
      fun_prop
    · filter_upwards [eventually_gt_nhds (show z₀ / 2 < z₀ by linarith)] with z hz
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      have h := thirdBesselSchlafliIntegrand_le z (by linarith) u hu.le
      have hFnn : 0 ≤ thirdBesselSchlafliIntegrand z u := by
        unfold thirdBesselSchlafliIntegrand; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hFnn]
      refine h.trans ?_
      have hz2 : z₀ / 4 ≤ z / 2 := by linarith
      have hle : Real.exp (-1) / (z / 2) ≤ Real.exp (-1) / (z₀ / 4) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hz2
      exact mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    · exact (exp_neg_integrableOn_Ioi 0 (show (0 : ℝ) < 2 / 3 by norm_num)).const_mul
        (Real.exp (-1) / (z₀ / 4))
    · filter_upwards with u
      unfold thirdBesselSchlafliIntegrand
      fun_prop
  exact hmain.congr
    (eventually_of_mem (Ioi_mem_nhds hz₀') (fun z hz => (KThird_eq_integral z hz).symm))

end

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Analysis.ModifiedBesselKOneThird
section






namespace DedekindZetaZeroFree.KPCplxBessel

open MeasureTheory Set

noncomputable def modifiedBesselK (ν z : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh (ν * t)

noncomputable def schlafliKernel (a z t : ℝ) : ℝ :=
  Real.rpow t a * Real.exp (-t - z ^ 2 / (4 * t))

noncomputable def besselKThird (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.rpow (z / 2) (-(1 / 3 : ℝ)) *
    ∫ t in Ioi (0 : ℝ), schlafliKernel (-(2 / 3 : ℝ)) z t

theorem schlafliKernel_neg_two_thirds_integrable (z : ℝ) (hz : 0 < z) :
    IntegrableOn (schlafliKernel (-(2 / 3 : ℝ)) z) (Ioi 0) := by
  have hmajor := Real.GammaIntegral_convergent (s := (1 / 3 : ℝ)) (by norm_num)
  refine hmajor.mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    unfold schlafliKernel
    apply (continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt ht))).mul
    apply ContinuousOn.rexp
    apply continuousOn_id.neg.sub
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun t ht => mul_ne_zero (by norm_num) (ne_of_gt ht))
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hp : 0 < schlafliKernel (-(2 / 3 : ℝ)) z t :=
      mul_pos (Real.rpow_pos_of_pos ht' _) (Real.exp_pos _)
    rw [Real.norm_eq_abs, abs_of_pos hp, schlafliKernel]
    change t ^ (-(2 / 3 : ℝ)) * Real.exp (-t - z ^ 2 / (4 * t)) ≤
      Real.exp (-t) * t ^ ((1 / 3 : ℝ) - 1)
    norm_num
    rw [mul_comm (Real.exp (-t))]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht'.le _)
    apply Real.exp_le_exp.mpr
    have : 0 ≤ z ^ 2 / (4 * t) := by positivity
    linarith

private lemma schlafli_exponential (z u : ℝ) (hz : 0 < z) :
    Real.exp u * schlafliKernel (-(2 / 3 : ℝ)) z ((z / 2) * Real.exp u) =
      (z / 2) ^ (-(2 / 3 : ℝ)) *
        (Real.exp (-z * Real.cosh u) * Real.exp (u / 3)) := by
  have hc : 0 < z / 2 := by linarith
  unfold schlafliKernel
  change Real.exp u * (((z / 2) * Real.exp u) ^ (-(2 / 3 : ℝ)) * _) = _
  rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul]
  have he : -(z / 2 * Real.exp u) - z ^ 2 / (4 * (z / 2 * Real.exp u)) =
      -z * Real.cosh u := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  rw [he]
  have hp : Real.exp u * Real.exp (u * (-(2 / 3 : ℝ))) = Real.exp (u / 3) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linear_combination (z / 2) ^ (-(2 / 3 : ℝ)) * Real.exp (-z * Real.cosh u) * hp

theorem besselKThird_eq_modifiedBesselK (z : ℝ) (hz : 0 < z) :
    besselKThird z = modifiedBesselK (1 / 3 : ℝ) z := by
  let c : ℝ := z / 2
  let F : ℝ → ℝ := fun u => Real.exp (-z * Real.cosh u) * Real.exp (u / 3)
  let H : ℝ → ℝ := fun u => Real.exp (-z * Real.cosh u) * Real.cosh ((1 / 3 : ℝ) * u)
  have hc : 0 < c := by dsimp [c]; linarith
  have hs : IntegrableOn (fun t => schlafliKernel (-(2 / 3 : ℝ)) z (c * t)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff _ 0 hc).mpr
    simpa only [mul_zero] using schlafliKernel_neg_two_thirds_integrable z hz
  have hexp := (integrable_comp_exp _).mpr hs
  have hCF : Integrable (fun u => c ^ (-(2 / 3 : ℝ)) * F u) := by
    apply hexp.congr
    exact Filter.Eventually.of_forall (fun u => by
      simpa only [smul_eq_mul, c, F] using schlafli_exponential z u hz)
  have hF : Integrable F :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hc _).ne') F).mp hCF
  have hsum : (fun u => F u + F (-u)) = fun u => 2 * H u := by
    funext u
    dsimp [F, H]
    rw [Real.cosh_neg, Real.cosh_eq ((1 / 3 : ℝ) * u)]
    have he : (1 / 3 : ℝ) * u = u / 3 := by ring
    rw [he]
    have hn : -u / 3 = -(u / 3) := by ring
    rw [hn]
    ring
  have hIF : (∫ u, F u) = ∫ u, H u := by
    have h := integral_add hF hF.comp_neg
    rw [show (fun u => F u + F (-u)) = (fun u => 2 * H u) from hsum,
      integral_const_mul, integral_neg_eq_self F volume] at h
    linarith
  have hHabs : (fun u => H |u|) = H := by
    funext u
    dsimp [H]
    rw [Real.cosh_abs]
    have he : (1 / 3 : ℝ) * |u| = |(1 / 3 : ℝ) * u| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    rw [he, Real.cosh_abs]
  have hIH : (∫ u, H u) = 2 * modifiedBesselK (1 / 3 : ℝ) z := by
    rw [← hHabs]
    exact integral_comp_abs
  have hI : (∫ t in Ioi (0 : ℝ), schlafliKernel (-(2 / 3 : ℝ)) z t) =
      c * (c ^ (-(2 / 3 : ℝ)) * (∫ u, F u)) := by
    have hscale := integral_comp_mul_left_Ioi (schlafliKernel (-(2 / 3 : ℝ)) z) 0 hc
    have hsub := integral_comp_exp (fun t => schlafliKernel (-(2 / 3 : ℝ)) z (c * t))
    have hp : (∫ u, Real.exp u • schlafliKernel (-(2 / 3 : ℝ)) z (c * Real.exp u)) =
        c ^ (-(2 / 3 : ℝ)) * (∫ u, F u) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun u => by
        simpa only [smul_eq_mul, c, F] using schlafli_exponential z u hz)
    rw [hp] at hsub
    rw [← hsub] at hscale
    simp only [mul_zero, smul_eq_mul] at hscale
    rw [hscale]
    field_simp
  have hconst : c ^ (-(1 / 3 : ℝ)) * c * c ^ (-(2 / 3 : ℝ)) = 1 := by
    calc
      _ = c ^ (-(1 / 3 : ℝ)) * c ^ (1 : ℝ) * c ^ (-(2 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = 1 := by rw [← Real.rpow_add hc, ← Real.rpow_add hc]; norm_num
  unfold besselKThird
  change (1 / 2 : ℝ) * c ^ (-(1 / 3 : ℝ)) * _ = _
  rw [hI, hIF, hIH]
  linear_combination modifiedBesselK (1 / 3 : ℝ) z * hconst

theorem besselKThird_pos (z : ℝ) (hz : 0 < z) : 0 < besselKThird z := by
  unfold besselKThird
  apply mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _))
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (schlafliKernel_neg_two_thirds_integrable z hz)).2 ?_
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _)
  · have hsupp : Function.support (schlafliKernel (-(2 / 3 : ℝ)) z) ∩ Ioi 0 = Ioi 0 := by
      rw [Set.inter_eq_right]
      intro t ht
      exact (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).ne'
    rw [hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

end DedekindZetaZeroFree.KPCplxBessel

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ThirdBesselMellinTransform
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/Eisenstein/CuspAverage.lean.
Source: BesselMellinTransform.lean.
-/

namespace DedekindZetaZeroFree

open MeasureTheory

noncomputable section

def thirdBesselRadialProfile (c t : ℝ) : ℝ :=
  t * KThird (c * Real.sqrt t)

open Filter
open scoped Topology

def thirdSchlafliIntegral (x : ℝ) : ℂ :=
  ∫ t : ℝ in Set.Ioi 0, (t : ℂ)^((1/3:ℂ)-1) *
    Complex.exp (-(t:ℂ)-(x:ℂ)^2/(4*t))

def thirdSchlafliBesselK (x : ℝ) : ℂ :=
  (1/2:ℂ) * (x/2:ℂ)^(-(1/3:ℂ)) * thirdSchlafliIntegral x

private lemma complex_gaussian_power_integrable (s : ℂ) (r : ℝ)
    (hs : 0<s.re) (hr : 0<r) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(s-1)*Complex.exp (-(r:ℂ)*(x:ℂ)^2))
      (Set.Ioi 0) volume := by
  have hs2 : 0<(s/(2:ℂ)).re := by simpa using half_pos hs
  have hbase : MellinConvergent (fun t : ℝ => Complex.exp (-(t:ℂ))) (s/2) := by
    simpa only [MellinConvergent,smul_eq_mul,Complex.ofReal_exp,Complex.ofReal_neg,mul_comm]
      using Complex.GammaIntegral_convergent hs2
  have hlinear := (MellinConvergent.comp_mul_left
    (f := fun t : ℝ => Complex.exp (-(t:ℂ))) (s := s/2) hr).mpr hbase
  have hgaussian := (MellinConvergent.comp_rpow
    (f := fun t : ℝ => Complex.exp (-((r*t:ℝ):ℂ))) (s := s) (a := 2)
      (by norm_num)).mpr hlinear
  simpa only [MellinConvergent,smul_eq_mul,Real.rpow_two,
    Complex.ofReal_mul,Complex.ofReal_pow,neg_mul] using hgaussian

private lemma complex_gaussian_power_integral (s : ℂ) (r : ℝ)
    (hs : 0<s.re) (hr : 0<r) :
    (∫x : ℝ in Set.Ioi 0,(x:ℂ)^(s-1)*Complex.exp (-(r:ℂ)*(x:ℂ)^2)) =
      (1/2:ℂ)*((1/(r:ℂ))^(s/2)*Complex.Gamma (s/2)) := by
  have hs2 : 0<(s/(2:ℂ)).re := by simpa using half_pos hs
  have he := mellin_comp_rpow (fun t : ℝ => Complex.exp (-((r*t:ℝ):ℂ))) s 2
  simp only [mellin,smul_eq_mul,Real.rpow_two,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.real_smul] at he
  norm_num only [Complex.ofReal_ofNat] at he
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs2 hr] at he
  simpa [neg_mul] using he

open Filter MeasureTheory
open scoped BigOperators Classical Topology

def cubicMellinMixture (s : ℂ) (t x : ℝ) : ℂ :=
  (t:ℂ)^(-(2:ℂ)/3)*Complex.exp (-(t:ℂ))*
    ((x:ℂ)^((s-1/3)-1)*Complex.exp (-((1/(4*t):ℝ):ℂ)*(x:ℂ)^2))

private lemma cubicMellinMixture_slice_integrable (s : ℂ) (hs : 1/3<s.re)
    (t : ℝ) (ht : 0<t) :
    IntegrableOn (cubicMellinMixture s t) (Set.Ioi 0) volume := by
  apply (complex_gaussian_power_integrable (s-1/3) (1/(4*t))
    (by norm_num; linarith) (by positivity)).const_mul

private lemma cubicMellinMixture_integral_x (s : ℂ) (hs : 1/3<s.re)
    (t : ℝ) (ht : 0<t) :
    (∫x : ℝ in Set.Ioi 0,cubicMellinMixture s t x) =
      ((1/2:ℂ)*(4:ℂ)^((s-1/3)/2)*Complex.Gamma ((s-1/3)/2))*
        ((t:ℂ)^((s+1/3)/2-1)*Complex.exp (-(t:ℂ))) := by
  simp only [cubicMellinMixture,integral_const_mul]
  rw [complex_gaussian_power_integral (s-1/3) (1/(4*t))
    (by norm_num; linarith) (by positivity)]
  have hb : (1/(((1/(4*t):ℝ):ℂ)))=(4:ℂ)*(t:ℂ) := by
    push_cast
    field_simp
  have hm : ((4:ℂ)*(t:ℂ))^((s-1/3)/2)=
      (4:ℂ)^((s-1/3)/2)*(t:ℂ)^((s-1/3)/2) := by
    simpa only [Complex.ofReal_ofNat] using
      Complex.mul_cpow_ofReal_nonneg (by norm_num : 0≤(4:ℝ)) ht.le ((s-1/3)/2)
  rw [hb,hm]
  have hp : (t:ℂ)^(-(2:ℂ)/3)*(t:ℂ)^((s-1/3)/2)=
      (t:ℂ)^((s+1/3)/2-1) := by
    rw [←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
    congr 1
    ring
  calc
    _ = ((1/2:ℂ)*(4:ℂ)^((s-1/3)/2)*Complex.Gamma ((s-1/3)/2))*
        (((t:ℂ)^(-(2:ℂ)/3)*(t:ℂ)^((s-1/3)/2))*Complex.exp (-(t:ℂ))) := by ring
    _ = _ := by rw [hp]

private lemma cubicMellinMixture_norm (s : ℂ) (t x : ℝ) (ht : 0<t) (hx : 0<x) :
    ‖cubicMellinMixture s t x‖ =
      (t^(-(2:ℝ)/3)*Real.exp (-t))*
        (x^((s.re-1/3)-1)*Real.exp (-(1/(4*t))*x^2)) := by
  have he : -((1/(4*t):ℝ):ℂ)*(x:ℂ)^2=(-(1/(4*t))*x^2:ℝ) := by
    push_cast
    rfl
  simp only [cubicMellinMixture,norm_mul,he,
    Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.norm_exp,Complex.ofReal_re,Complex.neg_re]
  norm_num

private lemma real_gaussian_power_integral (sigma r : ℝ) (hs : 0<sigma) (hr : 0<r) :
    (∫x : ℝ in Set.Ioi 0,x^(sigma-1)*Real.exp (-r*x^2)) =
      r^(-sigma/2)*(1/2)*Real.Gamma (sigma/2) := by
  simpa only [Real.rpow_two,sub_add_cancel] using
    (_root_.integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=sigma-1) (b:=r)
      (by norm_num) (by linarith) hr)

private lemma cubicMellinMixture_integral_norm (s : ℂ) (hs : 1/3<s.re)
    (t : ℝ) (ht : 0<t) :
    (∫x : ℝ in Set.Ioi 0,‖cubicMellinMixture s t x‖) =
      ((1/2:ℝ)*(4:ℝ)^((s.re-1/3)/2)*Real.Gamma ((s.re-1/3)/2))*
        (t^((s.re+1/3)/2-1)*Real.exp (-t)) := by
  calc
    _ = ∫x : ℝ in Set.Ioi 0,(t^(-(2:ℝ)/3)*Real.exp (-t))*
        (x^((s.re-1/3)-1)*Real.exp (-(1/(4*t))*x^2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact cubicMellinMixture_norm s t x ht hx
    _ = _ := by
      rw [integral_const_mul,real_gaussian_power_integral (s.re-1/3) (1/(4*t))
        (by linarith) (by positivity)]
      have hpow : (1/(4*t):ℝ)^(-(s.re-1/3)/2)=(4:ℝ)^((s.re-1/3)/2)*t^((s.re-1/3)/2) := by
        rw [show -(s.re-1/3)/2=-((s.re-1/3)/2) by ring,
          Real.rpow_neg_eq_inv_rpow,one_div,inv_inv,
          Real.mul_rpow (by norm_num : 0≤(4:ℝ)) ht.le]
      rw [hpow]
      have hp : t^(-(2:ℝ)/3)*t^((s.re-1/3)/2)=t^((s.re+1/3)/2-1) := by
        rw [←Real.rpow_add ht]
        congr 1
        ring
      calc
        _ = ((1/2:ℝ)*(4:ℝ)^((s.re-1/3)/2)*Real.Gamma ((s.re-1/3)/2))*
            ((t^(-(2:ℝ)/3)*t^((s.re-1/3)/2))*Real.exp (-t)) := by ring
        _ = _ := by rw [hp]

private lemma cubicMellinMixture_integrable (s : ℂ) (hs : 1/3<s.re) :
    Integrable (fun p : ℝ × ℝ => cubicMellinMixture s p.1 p.2)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => cubicMellinMixture s p.1 p.2)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
    unfold cubicMellinMixture
    fun_prop
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact cubicMellinMixture_slice_integrable s hs t ht
  · have hg := (Real.GammaIntegral_convergent
        (show 0<(s.re+1/3)/2 by linarith)).const_mul
        ((1/2:ℝ)*(4:ℝ)^((s.re-1/3)/2)*Real.Gamma ((s.re-1/3)/2))
    apply hg.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [cubicMellinMixture_integral_norm s hs t ht]
    ring

private lemma cubicMellinMixture_integral_t (s : ℂ) (x : ℝ) :
    (∫t : ℝ in Set.Ioi 0,cubicMellinMixture s t x) =
      (x:ℂ)^((s-1/3)-1)*thirdSchlafliIntegral x := by
  rw [thirdSchlafliIntegral,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  have ht0 : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have he : Complex.exp (-(t:ℂ))*Complex.exp (-((1/(4*t):ℝ):ℂ)*(x:ℂ)^2)=
      Complex.exp (-(t:ℂ)-(x:ℂ)^2/(4*t)) := by
    rw [←Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [show (1/3:ℂ)-1=-(2:ℂ)/3 by ring]
  unfold cubicMellinMixture
  linear_combination (t:ℂ)^(-(2:ℂ)/3)*(x:ℂ)^((s-1/3)-1)*he

open Filter MeasureTheory
open scoped BigOperators Classical Topology

private lemma schlafliBesselK_cubic_mellin_mixture (s : ℂ) (x : ℝ) (hx : 0<x) :
    (x:ℂ)^(s-1)*thirdSchlafliBesselK x =
      ((1/2:ℂ)*(2:ℂ)^(1/3:ℂ))*(∫t : ℝ in Set.Ioi 0,cubicMellinMixture s t x) := by
  rw [thirdSchlafliBesselK,cubicMellinMixture_integral_t]
  have hdiv : (x/2:ℂ)^(-(1/3:ℂ))=(x:ℂ)^(-(1/3:ℂ))/(2:ℂ)^(-(1/3:ℂ)) := by
    simpa only [Complex.ofReal_ofNat] using
      Complex.div_cpow_ofReal_nonneg hx.le (by norm_num : 0≤(2:ℝ)) (-(1/3:ℂ))
  rw [hdiv,Complex.cpow_neg (2:ℂ) (1/3),div_inv_eq_mul]
  have hp : (x:ℂ)^(s-1)*(x:ℂ)^(-(1/3:ℂ))=(x:ℂ)^((s-1/3)-1) := by
    rw [←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
    congr 1
    ring
  linear_combination (1/2:ℂ)*(2:ℂ)^(1/3:ℂ)*thirdSchlafliIntegral x*hp

private lemma schlafliBesselK_cubic_mellin_integrable (s : ℂ) (hs : 1/3<s.re) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(s-1)*thirdSchlafliBesselK x)
      (Set.Ioi 0) volume := by
  apply ((cubicMellinMixture_integrable s hs).integral_prod_right.const_mul
    ((1/2:ℂ)*(2:ℂ)^(1/3:ℂ))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (schlafliBesselK_cubic_mellin_mixture s x hx).symm

private lemma cubicMellinMixture_double_integral (s : ℂ) (hs : 1/3<s.re) :
    (∫t : ℝ in Set.Ioi 0,∫x : ℝ in Set.Ioi 0,cubicMellinMixture s t x) =
      ((1/2:ℂ)*(4:ℂ)^((s-1/3)/2)*Complex.Gamma ((s-1/3)/2))*
        Complex.Gamma ((s+1/3)/2) := by
  have hB : 0<((s+1/3)/2).re := by norm_num; linarith
  calc
    _ = ∫t : ℝ in Set.Ioi 0,
        ((1/2:ℂ)*(4:ℂ)^((s-1/3)/2)*Complex.Gamma ((s-1/3)/2))*
          ((t:ℂ)^((s+1/3)/2-1)*Complex.exp (-(t:ℂ))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact cubicMellinMixture_integral_x s hs t ht
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      simpa only [Complex.GammaIntegral,Complex.ofReal_exp,Complex.ofReal_neg,mul_comm] using
        (Complex.Gamma_eq_integral hB).symm

private theorem schlafliBesselK_cubic_mellin (s : ℂ) (hs : 1/3<s.re) :
    (∫x : ℝ in Set.Ioi 0,(x:ℂ)^(s-1)*thirdSchlafliBesselK x) =
      (2:ℂ)^(s-2)*Complex.Gamma ((s-1/3)/2)*Complex.Gamma ((s+1/3)/2) := by
  have hmix : Integrable (Function.uncurry (cubicMellinMixture s))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
    convert cubicMellinMixture_integrable s hs using 1
    funext p
    rcases p with ⟨t,x⟩
    rfl
  have hswap := (integral_integral_swap hmix).symm
  have h4 : (4:ℂ)^((s-1/3)/2)=(2:ℂ)^(2*((s-1/3)/2)) := by
    have hh := (Complex.natCast_cpow_natCast_mul 2 2 ((s-1/3)/2)).symm
    norm_num at hh
    exact hh
  have hprod : (2:ℂ)^(1/3:ℂ)*(4:ℂ)^((s-1/3)/2)=(2:ℂ)^s := by
    rw [h4,←Complex.cpow_add _ _ (by norm_num : (2:ℂ)≠0)]
    congr 1
    ring
  have hscale : (1/4:ℂ)*(2:ℂ)^s=(2:ℂ)^(s-2) := by
    rw [Complex.cpow_sub _ _ (by norm_num : (2:ℂ)≠0)]
    norm_num
    ring
  calc
    _ = ((1/2:ℂ)*(2:ℂ)^(1/3:ℂ))*
        (∫x : ℝ in Set.Ioi 0,∫t : ℝ in Set.Ioi 0,cubicMellinMixture s t x) := by
      rw [←integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact schlafliBesselK_cubic_mellin_mixture s x hx
    _ = ((1/2:ℂ)*(2:ℂ)^(1/3:ℂ))*
        (((1/2:ℂ)*(4:ℂ)^((s-1/3)/2)*Complex.Gamma ((s-1/3)/2))*
          Complex.Gamma ((s+1/3)/2)) := by
      rw [hswap,cubicMellinMixture_double_integral s hs]
    _ = ((1/4:ℂ)*((2:ℂ)^(1/3:ℂ)*(4:ℂ)^((s-1/3)/2)))*
        Complex.Gamma ((s-1/3)/2)*Complex.Gamma ((s+1/3)/2) := by ring
    _ = _ := by rw [hprod,hscale]

private lemma thirdSchlafliBesselK_eq_KThird (x : ℝ) (hx : 0 < x) :
    thirdSchlafliBesselK x = (KThird x : ℂ) := by
  have hK : KThird x = KPCplxBessel.modifiedBesselK (1/3) x := by
    rw [KThird_eq_integral x hx]
    unfold KPCplxBessel.modifiedBesselK thirdBesselSchlafliIntegrand
    congr 1
    funext t
    congr 2
    ring
  rw [hK, ← KPCplxBessel.besselKThird_eq_modifiedBesselK x hx]
  unfold thirdSchlafliBesselK thirdSchlafliIntegral KPCplxBessel.besselKThird
  push_cast
  have hp := Complex.ofReal_cpow (by positivity : 0 ≤ x / 2) (-(1/3:ℝ))
  push_cast at hp
  rw [← hp]
  congr 2
  calc
    _ = (∫ t : ℝ in Set.Ioi 0,
        (KPCplxBessel.schlafliKernel (-(2/3:ℝ)) x t : ℂ)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          unfold KPCplxBessel.schlafliKernel
          push_cast
          have hp2 := Complex.ofReal_cpow ht.le (-(2/3:ℝ))
          norm_num at hp2 ⊢
          rw [← hp2]
    _ = _ := integral_ofReal

private lemma scaled_mellin_convergent (q : ℂ) (c : ℝ)
    (hq : 1/3 < q.re) (hc : 0 < c) :
    MellinConvergent (fun x => thirdSchlafliBesselK (c*x)) q := by
  apply (MellinConvergent.comp_mul_left hc).mpr
  simpa only [MellinConvergent, smul_eq_mul] using
    schlafliBesselK_cubic_mellin_integrable q hq

private lemma scaled_mellin (q : ℂ) (c : ℝ)
    (hq : 1/3 < q.re) (hc : 0 < c) :
    mellin (fun x => thirdSchlafliBesselK (c*x)) q =
      (c:ℂ)^(-q) * ((2:ℂ)^(q-2)*Complex.Gamma ((q-1/3)/2)*
        Complex.Gamma ((q+1/3)/2)) := by
  rw [mellin_comp_mul_left _ _ hc]
  congr 1
  exact schlafliBesselK_cubic_mellin q hq

private lemma radial_integrand_eq (c t : ℝ) (s : ℂ) (hc : 0 < c) (ht : 0 < t) :
    (thirdBesselRadialProfile c t : ℂ) * (t : ℂ)^s / (t : ℂ) =
      (t : ℂ)^s * thirdSchlafliBesselK (c * t^(1/2:ℝ)) := by
  rw [show t^(1/2:ℝ) = Real.sqrt t from (Real.sqrt_eq_rpow t).symm,
    thirdSchlafliBesselK_eq_KThird _ (by positivity)]
  unfold thirdBesselRadialProfile
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']

private lemma radial_convergent (c : ℝ) (hc : 0 < c) (s : ℂ)
    (hs : -(5/6:ℝ) < s.re) :
    MellinConvergent (fun t => thirdSchlafliBesselK (c * t^(1/2:ℝ))) (s+1) := by
  apply (MellinConvergent.comp_rpow (f := fun x => thirdSchlafliBesselK (c*x))
    (s := s+1) (by norm_num : (1/2:ℝ) ≠ 0)).mpr
  convert scaled_mellin_convergent (2*s+2) c (by norm_num; linarith) hc using 1
  congr 1
  push_cast
  ring

lemma radial_integrable (c : ℝ) (hc : 0 < c) (s : ℂ)
    (hs : -(5/6:ℝ) < s.re) :
    IntegrableOn (fun t : ℝ =>
      (thirdBesselRadialProfile c t : ℂ) * (t:ℂ)^s / (t:ℂ)) (Set.Ioi 0) := by
  have h := radial_convergent c hc s hs
  simp only [MellinConvergent, smul_eq_mul, add_sub_cancel_right] at h
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (radial_integrand_eq c t s hc ht).symm

theorem thirdBesselRadialProfile_mellin
    (c : ℝ) (hc : 0 < c) (s : ℂ) (hs : -(5 / 6 : ℝ) < s.re) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
      (thirdBesselRadialProfile c t : ℂ) * (t : ℂ) ^ s / (t : ℂ)) =
        (↑(2 / c ^ 2 : ℝ) : ℂ) * (↑(4 / c ^ 2 : ℝ) : ℂ) ^ s *
          Complex.Gamma (s + 5 / 6) * Complex.Gamma (s + 7 / 6) := by
  have hq : 1/3 < (2*s+2).re := by norm_num; linarith
  have hM := mellin_comp_rpow (fun x => thirdSchlafliBesselK (c*x)) (s+1) (1/2)
  have harg : (s+1:ℂ) / ((1/2:ℝ):ℂ) = 2*s+2 := by push_cast; ring
  rw [harg, scaled_mellin (2*s+2) c hq hc] at hM
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 1/2), inv_div, one_div,
    Complex.real_smul, Complex.ofReal_ofNat] at hM
  rw [show (2*s+2:ℂ)-2 = 2*s by ring,
    show ((2*s+2:ℂ)-1/3)/2 = s+5/6 by ring,
    show ((2*s+2:ℂ)+1/3)/2 = s+7/6 by ring] at hM
  have hI : (∫ t : ℝ in Set.Ioi 0,
      (thirdBesselRadialProfile c t : ℂ)*(t:ℂ)^s/(t:ℂ)) =
      mellin (fun t => thirdSchlafliBesselK (c*t^(1/2:ℝ))) (s+1) := by
    simp only [mellin, smul_eq_mul, add_sub_cancel_right]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact radial_integrand_eq c t s hc ht
  rw [hI, hM]
  have hscale : (2:ℂ) * (c:ℂ)^(-(2*s+2)) * (2:ℂ)^(2*s) =
      (↑(2/c^2:ℝ):ℂ) * (↑(4/c^2:ℝ):ℂ)^s := by
    have hc0 : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hp : ((c:ℂ)^2)^s = (c:ℂ)^(2*s) := by
      simpa only [Real.rpow_two, Complex.ofReal_pow, Complex.ofReal_ofNat] using
        (Complex.cpow_mul_ofReal_nonneg hc.le 2 s).symm
    have h2 : (2:ℂ)^(2*s) = (4:ℂ)^s := by
      have h := Complex.natCast_cpow_natCast_mul 2 2 s
      norm_num at h
      exact h
    have hdiv := Complex.div_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 4)
      (sq_nonneg c) s
    push_cast at hdiv
    push_cast
    rw [hdiv, hp, ← h2, show -(2*s+2:ℂ) = -(2*s)-2 by ring,
      Complex.cpow_sub _ _ hc0, Complex.cpow_neg, Complex.cpow_ofNat]
    ring
  linear_combination hscale * Complex.Gamma (s+5/6) * Complex.Gamma (s+7/6)

end

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.NormalizedFiniteTensorProducts
section






namespace DedekindZetaZeroFree

open scoped Classical

universe u w t r

def localWhittakerSpace (N : Type r) [Group N]
    (V : Type w) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (ρ : Representation ℂ N V) (ψ : N →* ℂ) : Submodule ℂ (V →L[ℂ] ℂ) where
  carrier := {ℓ | ∀ n x, ℓ (ρ n x) = ψ n * ℓ x}
  zero_mem' := by simp
  add_mem' := by
    intro ℓ m hℓ hm n x
    simp only [ContinuousLinearMap.add_apply, hℓ n x, hm n x, mul_add]
  smul_mem' := by
    intro c ℓ hℓ n x
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hℓ n x]
    ring

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.AdditiveQuotient
section







namespace DedekindZetaZeroFree

abbrev KPAdeles (F : Type*) [Field F] [NumberField F] :=
  NumberField.AdeleRing (NumberField.RingOfIntegers F) F

abbrev KPAdditiveQuotient (F : Type*) [Field F] [NumberField F] :=
  KPAdeles F ⧸
    NumberField.AdeleRing.principalSubgroup (NumberField.RingOfIntegers F) F

structure ContinuousAddChar (A : Type*) [AddMonoid A] [TopologicalSpace A]
    extends AddChar A ℂ where
  continuous_toFun : Continuous toFun
  unitary : ∀ a, ‖toFun a‖ = 1

namespace KPReflectionSpec

def NontrivialCharacter {A : Type*} [AddMonoid A] [TopologicalSpace A]
    (ψ : ContinuousAddChar A) : Prop :=
  ∃ a, ψ.toAddChar a ≠ 1

end KPReflectionSpec
end DedekindZetaZeroFree

section

namespace DedekindZetaZeroFree

namespace KPReflectionSpec

def LocalWhittakerLine {N V : Type*} [Group N] [AddCommGroup V]
    [Module ℂ V] [TopologicalSpace V]
    (ρ : Representation ℂ N V) (ψ : N →* ℂ) : Prop :=
  Module.finrank ℂ (localWhittakerSpace N V ρ ψ) = 1

end KPReflectionSpec
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.PlacesAndCompletions
section







noncomputable section

namespace DedekindZetaZeroFree

open NumberField IsDedekindDomain
open scoped Matrix.Norms.L2Operator

universe u

abbrev KPFinitePlace (F : Type u) [Field F] [NumberField F] :=
  HeightOneSpectrum (RingOfIntegers F)

abbrev KPPlace (F : Type u) [Field F] [NumberField F] :=
  KPFinitePlace F ⊕ InfinitePlace F

def KPCompletion (F : Type u) [Field F] [NumberField F] : KPPlace F → Type u
  | .inl v => v.adicCompletion F
  | .inr v => v.Completion

instance (F : Type u) [Field F] [NumberField F] (v : KPPlace F) :
    Field (KPCompletion F v) := by
  cases v <;> dsimp [KPCompletion] <;> infer_instance

instance (F : Type u) [Field F] [NumberField F] (v : KPPlace F) :
    TopologicalSpace (KPCompletion F v) := by
  cases v <;> dsimp [KPCompletion] <;> infer_instance

instance (F : Type u) [Field F] [NumberField F] (v : KPPlace F) :
    Algebra F (KPCompletion F v) := by
  cases v <;> dsimp [KPCompletion] <;> infer_instance

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.LocalRestrictionsAndWhittakerForms
section







noncomputable section
namespace DedekindZetaZeroFree.KPInterface.ResidueConstruction.Raw
open NumberField IsDedekindDomain
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable (F : Type) [Field F] [NumberField F]

def actualLocalAdditive (v : KPHilbert.Place F) :
    KPHilbert.Completion F v →+ KPAdeles F where
  toFun := KPRationalAdelicSplitting.localAdele F v
  map_zero' := by
    cases v <;> apply Prod.ext <;> simp [KPRationalAdelicSplitting.localAdele]
  map_add' := by
    intro x y
    cases v with
    | inl w =>
      apply Prod.ext
      · change (Pi.single w (x + y) : InfiniteAdeleRing F) = Pi.single w x + Pi.single w y
        exact Pi.single_add _ _ _
      · change (0 : FiniteAdeleRing (𝓞 F) F) = 0 + 0
        simp
    | inr q =>
      apply Prod.ext
      · change (0 : InfiniteAdeleRing F) = 0 + 0
        simp
      · exact RestrictedProduct.single_add _ _ _ _

theorem actualLocalAdditive_continuous (v : KPHilbert.Place F) :
    Continuous (actualLocalAdditive F v) := by
  cases v with
  | inl w =>
    change Continuous (fun x : w.Completion => (Pi.single w x, (0 : FiniteAdeleRing (𝓞 F) F)))
    exact (continuous_single w).prodMk continuous_const
  | inr q =>
    let s : Set (HeightOneSpectrum (𝓞 F)) := {q}ᶜ
    have hs : Filter.cofinite ≤ Filter.principal s :=
      Filter.le_principal_iff.mpr (Set.finite_singleton q).compl_mem_cofinite
    let f : q.adicCompletion F → RestrictedProduct (fun w => w.adicCompletion F)
        (fun w => (w.adicCompletionIntegers F : Set _)) (Filter.principal s) := fun x =>
      ⟨Pi.single q x, by
        intro w hw
        have hwq : w ≠ q := hw
        simpa [Pi.single_eq_of_ne hwq] using (w.adicCompletionIntegers F).zero_mem⟩
    have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
      (continuous_single q)
    exact continuous_const.prodMk ((RestrictedProduct.continuous_inclusion hs).comp hf)

def actualLocalPsi (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (v : KPHilbert.Place F) : ContinuousAddChar (KPHilbert.Completion F v) where
  toAddChar := ψ.toAddChar.compAddMonoidHom
    ((QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)).comp
      (actualLocalAdditive F v))
  continuous_toFun := ψ.continuous_toFun.comp
    (QuotientAddGroup.continuous_mk.comp (actualLocalAdditive_continuous F v))
  unitary := fun x => ψ.unitary _

def actualLocalPsiUnits (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (v : KPHilbert.Place F) : Multiplicative (KPHilbert.Completion F v) →ₜ* ℂˣ where
  toFun x := Units.mk0 ((actualLocalPsi F ψ v).toAddChar x.toAdd) (by
    intro hz
    have h := (actualLocalPsi F ψ v).unitary x.toAdd
    change ‖(actualLocalPsi F ψ v).toAddChar x.toAdd‖ = 1 at h
    rw [hz, norm_zero] at h
    exact zero_ne_one h)
  map_one' := by apply Units.ext; exact (actualLocalPsi F ψ v).toAddChar.map_zero_eq_one
  map_mul' := by
    intro x y
    apply Units.ext
    exact (actualLocalPsi F ψ v).toAddChar.map_add_eq_mul _ _
  continuous_toFun := by
    apply Units.continuous_iff.mpr
    constructor
    · exact (actualLocalPsi F ψ v).continuous_toFun.comp continuous_id
    · change Continuous (fun x : Multiplicative (KPHilbert.Completion F v) =>
        ((actualLocalPsi F ψ v).toAddChar x.toAdd)⁻¹)
      apply Continuous.inv₀ ((actualLocalPsi F ψ v).continuous_toFun.comp continuous_id)
      intro x hz
      have h := (actualLocalPsi F ψ v).unitary x
      change (actualLocalPsi F ψ v).toAddChar x = 0 at hz
      change ‖(actualLocalPsi F ψ v).toAddChar x‖ = 1 at h
      rw [hz, norm_zero] at h
      exact zero_ne_one h

@[simp] theorem actualLocalPsiUnits_formula (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (v : KPHilbert.Place F) (x : Multiplicative (KPHilbert.Completion F v)) :
    (actualLocalPsiUnits F ψ v x : ℂ) = (actualLocalPsi F ψ v).toAddChar x.toAdd := rfl

def actualLocalRoot (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : KPHilbert.Place F) :
    AddChar (KPHilbert.Completion F v) (KPPGLLocalCover.CubicPGL2 F ζ hζ v) where
  toFun := KPPGLLocalCover.N F ζ hζ v
  map_zero_eq_one' := by
    simp [KPPGLLocalCover.N, KPStandardLocalRootLifts.N_zero]
  map_add_eq_mul' := KPPGLLocalCover.N_add F ζ hζ v

end DedekindZetaZeroFree.KPInterface.ResidueConstruction.Raw

end

end
