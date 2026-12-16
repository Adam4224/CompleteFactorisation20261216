-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0534
public import DZ436.P0535
public import DZ436.P0501
public import DZ436.P0571
public import DZ436.P0560
public import DZ436.P0583
public import DZ436.P0572
public import DZ436.P0484
public import DZ436.P0567
public import DZ436.P0595
public import DZ436.P0597
public import DZ436.P0586
public import DZ436.P0600
public import DZ436.P0460
public import DZ436.P0388
public import DZ436.P0468
public import DZ436.P0251
public import DZ436.P0249
public import DZ436.P0326

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteLocalProjectors
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources
open _root_.DedekindZetaZeroFree.SArithmeticData renaming localTraceCharacter_exists_ne_one → localTraceCharacter_exists_ne_one
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def actualFiniteRoot (q : KPFinitePlace F) :
    Multiplicative (q.adicCompletion F) →*
      KPPGLLocalCover.CubicPGL2 F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) where
  toFun t := KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t.toAdd
  map_one' := by simp [KPPGLLocalCover.N, KPStandardLocalRootLifts.N_zero]
  map_mul' t u := KPPGLLocalCover.N_add F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) _ _

def actualFiniteCharacter (q : KPFinitePlace F) : ContinuousAddChar (q.adicCompletion F) where
  toAddChar := {
    toFun t := (ResidueTrace.localTraceCharacter q t : ℂ)
    map_zero_eq_one' := by simp
    map_add_eq_mul' t u := by rw [AddChar.map_add_eq_mul, Circle.coe_mul] }
  continuous_toFun := continuous_subtype_val.comp (ResidueTrace.continuous_localTraceCharacter q)
  unitary t := Circle.norm_coe _

theorem character_nontrivial (q : KPFinitePlace F) :
    ∃ t, (actualFiniteCharacter (F := F) q).toAddChar t ≠ 1 := by
  obtain ⟨t, ht⟩ := localTraceCharacter_exists_ne_one (F := F) q
  exact ⟨t, fun h => ht (Circle.coe_injective (by simpa [actualFiniteCharacter] using h))⟩

variable {Q : AdmissibleFlatSources R} {T : Realization R Q}

abbrev actualFiniteAction (D : SourceFactorization R Q T) (q : KPFinitePlace F) :=
  KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
    q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
    (D.finiteData q).haar (D.finiteData q).haar_integer

theorem stabilizer_open (D : SourceFactorization R Q T)
    (q : KPFinitePlace F) (b : actualLocal R D.finiteData (Sum.inr q)) :
    IsOpen {g | actualFiniteAction R D q g b = b} := by
  obtain ⟨J, hJ⟩ := KPRankOneShellRepair.actualCanonicalImage_smooth F R.A.zeta12
    R.A.primitive_zeta12 q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
    (D.finiteData q).haar (D.finiteData q).haar_integer b
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have hgn : ∀ᶠ h in nhds g, g⁻¹ * h ∈ J :=
    (J.isOpen.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [hgn] with h hh
  have he := hJ (g⁻¹ * h) hh
  have hk := congrArg (actualFiniteAction R D q g) he
  have hk' : actualFiniteAction R D q h b = actualFiniteAction R D q g b := by
    simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] using hk
  exact hk'.trans hg

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.NormalizedResidualFunctionals
section






noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory ValuativeRel
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

abbrev exteriorImageAction (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N) (p : ThetaBranch.ExteriorPrime R.A) :=
  KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
    p.val (C.factorization.finiteData p.val).inducing
    (C.factorization.finiteData p.val).inducing.polarization
    (C.factorization.finiteData p.val).haar (C.factorization.finiteData p.val).haar_integer

abbrev exteriorDiagonal (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) (y : (p.val.adicCompletion F)ˣ) :=
  KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
    (KPRationalAdelicSplitting.ACoordinates F R.A.zeta12 R.A.primitive_zeta12
      (KPRationalAdelicSplitting.localIdele F (Sum.inr p.val) y) (Sum.inr p.val))

theorem exterior_diagonal_eq_standard_lift (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) (y : (p.val.adicCompletion F)ˣ) :
    exteriorDiagonal R p y = KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) y := by
  unfold exteriorDiagonal KPRationalAdelicSplitting.ACoordinates KPPGLLocalCover.A
  congr 2
  apply Units.ext
  change Pi.mulSingle p.val (y : p.val.adicCompletion F) p.val = (y : p.val.adicCompletion F)
  simp

def exteriorWhittakerValue (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N)
    (p : ThetaBranch.ExteriorPrime R.A) (y : (p.val.adicCompletion F)ˣ) : ℂ :=
  C.factorization.ell (Sum.inr p.val)
    (exteriorImageAction R C p (exteriorDiagonal R p y) (C.factorization.references (Sum.inr p.val)))

abbrev exteriorCompletionGenerator (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) : (p.val.adicCompletion F)ˣ :=
  Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom
    (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p))

theorem exterior_prime_not_mem_factorization_bad (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N) (p : ThetaBranch.ExteriorPrime R.A) :
    Sum.inr p.val ∉ C.factorization.bad := by
  intro hp
  rcases (C.factorization.bad_exact _).mp hp with ⟨w, hw⟩ | ⟨q, hq, hqS⟩
  · cases hw
  · have he : p.val = q := Sum.inr.inj hq
    exact p.property (he ▸ hqS)

theorem exterior_reference_value_eq_one (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N) (p : ThetaBranch.ExteriorPrime R.A) :
    C.factorization.ell (Sum.inr p.val) (C.factorization.references (Sum.inr p.val)) = 1 :=
  C.factorization.reference_value _ (exterior_prime_not_mem_factorization_bad R C p)

def ExteriorWhittakerEquivariance (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N) : Prop :=
  ∀ (p : ThetaBranch.ExteriorPrime R.A) (z : p.val.adicCompletion F)
    (b : actualLocal R C.factorization.finiteData (Sum.inr p.val)),
    C.factorization.ell (Sum.inr p.val)
      (exteriorImageAction R C p (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) z) b) =
    (ResidueTrace.localTraceCharacter p.val z : ℂ) * C.factorization.ell (Sum.inr p.val) b

theorem exterior_whittaker_equivariance (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N) : ExteriorWhittakerEquivariance R C := by
  intro p z b
  exact ExteriorWhittakerValues.StoredWhittaker.ell_finite_root R C.factorization p.val z b

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SphericalNegativeSupport
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField ValuativeRel IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency true
local notation "ℤᵐ⁰" => WithZero (Multiplicative ℤ)
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem exterior_completion_generator_valuation (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) :
    Valued.v (exteriorCompletionGenerator R p : p.val.adicCompletion F) =
      WithZero.exp (-1 : ℤ) := by
  obtain ⟨r, hr, he⟩ := R.probe.allowed.generates (ThetaBranch.primeIdeal R.A p)
  have hv := SIntegerLocalization.generator_completion_valuation R.A.Sf
    (ThetaBranch.primeIdeal R.A p).val (ThetaBranch.primeIdeal R.A p).property.1
    r hr.1 hr.2 _ he p.val p.property
  simpa [ThetaBranch.primeIdeal, idealPrimeExponent,
    UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible] using hv

theorem exterior_trace_detects_nonintegral_diagonal (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) (y : (p.val.adicCompletion F)ˣ)
    (hy : (y : p.val.adicCompletion F) ∉ p.val.adicCompletionIntegers F) :
    ∃ o : p.val.adicCompletionIntegers F,
      ResidueTrace.localTraceCharacter p.val ((y : p.val.adicCompletion F) * o.val) ≠ 1 := by
  by_contra h
  push Not at h
  exact hy ((R.traceBad p.val p.property _).mp h)

private theorem residueChar_mem (q : KPFinitePlace F) (n : ℕ)
    (hn : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) = n) :
    (n : 𝓞 F) ∈ q.asIdeal := by
  let ν : Valuation (KPTameCompact.K F q) ℤᵐ⁰ := Valued.v
  letI : ν.Compatible := Valuation.Compatible.ofValuation ν
  have hz : (n : KPTameCompact.O F q ⧸ KPTameCompact.p F q) = 0 := by
    rw [← hn]
    exact CharP.cast_eq_zero _ (ringChar _)
  have hp : (n : KPTameCompact.O F q) ∈ KPTameCompact.p F q :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hz)
  have hnu : ¬ IsUnit (n : KPTameCompact.O F q) :=
    (IsLocalRing.mem_maximalIdeal _).mp hp
  have hlt := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hnu
  have ht : ν (n : KPTameCompact.K F q) < 1 := by
    rw [← Valuation.vlt_one_iff, Valuation.vlt_one_iff (ValuativeRel.valuation _)]
    exact hlt
  have he : ν (n : KPTameCompact.K F q) =
      q.valuation F (algebraMap (𝓞 F) F (n : 𝓞 F)) := by
    simpa only [map_natCast] using q.valuedAdicCompletion_eq_valuation (K := F) (n : 𝓞 F)
  rw [he, q.valuation_lt_one_iff_mem] at ht
  exact ht

theorem exterior_prime_not_bad (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) : ¬ KPAdelicCoverRestrictedProduct.Bad F p.val := by
  intro h
  apply p.property
  apply R.A.above_six
  rcases h with h | h
  · have hm := residueChar_mem p.val 2 h
    have hh := p.val.asIdeal.mul_mem_right (3 : 𝓞 F) hm
    norm_num at hh ⊢
    exact hh
  · have hm := residueChar_mem p.val 3 h
    have hh := p.val.asIdeal.mul_mem_left (2 : 𝓞 F) hm
    norm_num at hh ⊢
    exact hh

theorem exterior_integral_root_mem_compact (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) (o : p.val.adicCompletionIntegers F) :
    KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) o.val ∈
      KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) := by
  letI : (Valued.v : Valuation (p.val.adicCompletion F) ℤᵐ⁰).Compatible :=
    Valuation.Compatible.ofValuation _
  have hint : o.val ∈ KPTameCompact.O F p.val :=
    (ValuativeRel.isEquiv (ValuativeRel.valuation (p.val.adicCompletion F))
      (Valued.v : Valuation (p.val.adicCompletion F) ℤᵐ⁰)).le_one_iff_le_one.mpr o.property
  let t : KPTameCompact.O F p.val := ⟨o.val, hint⟩
  have hg := exterior_prime_not_bad R p
  have ht : ringChar (KPTameCompact.O F p.val ⧸ KPTameCompact.p F p.val) ≠ 3 :=
    fun h => hg (Or.inr h)
  change _ ∈ KPAdelicCoverRestrictedProduct.finiteCompact F R.A.zeta12 R.A.primitive_zeta12 p.val
  rw [KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hg]
  refine ⟨KPStandardLocalRootLifts.integralN F p.val t, ?_⟩
  exact (KPStandardLocalRootLifts.N_eq_compact F R.A.zeta12 R.A.primitive_zeta12 p.val ht t).symm

theorem exterior_whittaker_value_eq_zero_of_neg (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N) (hW : ExteriorWhittakerEquivariance R C)
    (p : ThetaBranch.ExteriorPrime R.A) (e : ℤ) (he : e < 0) :
    exteriorWhittakerValue R C p (exteriorCompletionGenerator R p ^ e) = 0 := by
  let y := exteriorCompletionGenerator R p ^ e
  have hyval : Valued.v (y : p.val.adicCompletion F) = WithZero.exp (-e) := by
    have hz : Valued.v (y : p.val.adicCompletion F) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr y.ne_zero
    rw [← WithZero.exp_log hz]
    congr 1
    dsimp [y]
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, WithZero.log_zpow,
      exterior_completion_generator_valuation, WithZero.log_exp]
    simp
  have hy : (y : p.val.adicCompletion F) ∉ p.val.adicCompletionIntegers F := by
    intro hi
    have hh : Valued.v (y : p.val.adicCompletion F) ≤ 1 := hi
    rw [hyval, ← WithZero.exp_zero, WithZero.exp_le_exp] at hh
    omega
  obtain ⟨o, ho⟩ := exterior_trace_detects_nonintegral_diagonal R p y hy
  let z : p.val.adicCompletion F := y.val * o.val
  have hzdiv : z / y.val = o.val := by
    dsimp [z]
    exact mul_div_cancel_left₀ o.val y.ne_zero
  let ρ := exteriorImageAction R C p
  let b := C.factorization.references (Sum.inr p.val)
  let a := KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) y
  let n := KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) z
  let n₀ := KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) o.val
  have hconj : n * a = a * n₀ := by
    dsimp [n, a, n₀]
    rw [KPCorrectedBruhatLifts.quotient_upper_diagonal, hzdiv]
  have hs : ρ n₀ b = b := (C.factorization.spherical_reference p.val p.property).2
    (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) o.val)
    (exterior_integral_root_mem_compact R p o)
  have hfix : ρ n (ρ a b) = ρ a b := by
    calc
      ρ n (ρ a b) = ρ (n * a) b := (LinearMap.congr_fun (ρ.map_mul n a) b).symm
      _ = ρ (a * n₀) b := congrArg (fun g => ρ g b) hconj
      _ = ρ a (ρ n₀ b) := LinearMap.congr_fun (ρ.map_mul a n₀) b
      _ = ρ a b := congrArg (ρ a) hs
  have hphase : (ResidueTrace.localTraceCharacter p.val z : ℂ) ≠ 1 := by
    intro hh
    apply ho
    exact Circle.coe_injective (by simpa using hh)
  have hw := hW p z (ρ a b)
  change C.factorization.ell (Sum.inr p.val) (ρ n (ρ a b)) =
    (ResidueTrace.localTraceCharacter p.val z : ℂ) *
      C.factorization.ell (Sum.inr p.val) (ρ a b) at hw
  rw [hfix] at hw
  have hv : C.factorization.ell (Sum.inr p.val) (ρ a b) = exteriorWhittakerValue R C p y := by
    unfold exteriorWhittakerValue
    rw [exterior_diagonal_eq_standard_lift]
  rw [hv] at hw
  have hzval : ((ResidueTrace.localTraceCharacter p.val z : ℂ) - 1) *
      exteriorWhittakerValue R C p y = 0 := by
    rw [sub_mul, one_mul, ← hw, sub_self]
  exact (mul_eq_zero.mp hzval).resolve_left (sub_ne_zero.mpr hphase)

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.SexticUnitPhasesAndValuations
section






noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical ValuativeRel
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ExteriorWhittakerValues.UnitCovarianceCompletion
open LocalFiniteSums LocalFiniteSumCompatibility
variable {F : Type} [Field F] [NumberField F] {A : SArithmeticData F} {σ : F →+* ℂ}
local instance (p : ExteriorPrime A) : ValuativeRel (LocalField p) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F p.val
local instance (p : ExteriorPrime A) : IsNonarchimedeanLocalField (LocalField p) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F p.val

theorem chi_eq_residueSixCharacter_of_residue (p : ExteriorPrime A) (x : A.R)
    (u : KPHilbert.LocalIntegerUnits F p.val)
    (hu : IsLocalRing.residue _ u.val =
      cftResidueEquiv p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) x)) :
    chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) x) =
      σ (((KPHilbert.residueSixCharacter F p.val A.zeta12
        A.primitive_zeta12 (exterior_tame p) u : rootsOfUnity 6 F) : Fˣ) : F) := by
  let e := cftResidueEquiv p
  let r := Units.map (IsLocalRing.residue (ValuativeRel.valuation (LocalField p)).integer).toMonoidHom u
  let q := Units.map e.symm.toMonoidHom r
  have hq : (q : A.R ⧸ A.extendIdeal (primeIdeal p)) = Ideal.Quotient.mk _ x := by
    apply e.injective
    change e (e.symm r.val) = e (Ideal.Quotient.mk _ x)
    rw [e.apply_symm_apply]
    exact hu
  obtain ⟨j, hj, he, hr⟩ := A.sexticResidueFamily_normalized.2.1 (primeIdeal p) p.val rfl q
  let a : rootsOfUnity 6 F := ⟨A.sexticResidueFamily (primeIdeal p) q,
    A.sexticResidueFamily_normalized.1 (primeIdeal p) q⟩
  let z := (KummerTheory.nthRootsSubgroupEquivRootsOfUnity (LocalField p) 6).symm
    (KPHilbert.finiteRootsSix F A.zeta12 A.primitive_zeta12 p.val a)
  let w := integerRingEquiv p (integerMap p
    (algebraMap (𝓞 F) A.R (A.primitive_zeta12.toInteger ^ (2 * j))))
  have hw : (w : LocalField p) = (z.val : LocalField p) := by
    change algebraMap F (LocalField p) (((algebraMap (𝓞 F) A.R (A.primitive_zeta12.toInteger ^ (2 * j))) : A.R) : F) =
      algebraMap F (LocalField p) (A.sexticResidueFamily (primeIdeal p) q : F)
    rw [he]
    congr 1
  have hcard : Nat.card (A.R ⧸ A.extendIdeal (primeIdeal p)) =
      Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation (LocalField p)).integer) := Nat.card_congr e.toEquiv
  have hred := congrArg e hr
  rw [map_pow e] at hred
  have heq : e q.val = r.val := e.apply_symm_apply r.val
  rw [heq] at hred
  rw [cftResidueEquiv_mk, hcard] at hred
  let : Fintype (IsLocalRing.ResidueField (ValuativeRel.valuation (LocalField p)).integer) := Fintype.ofFinite _
  have hz : z = LocalClassFieldTheory.Kummer.localTamePowerResidueSymbol (LocalField p) 6
      (exterior_tame p) (KPHilbert.localRootsSix F p.val A.zeta12 A.primitive_zeta12) u := by
    apply (LocalClassFieldTheory.Kummer.localNthRootsReductionEquiv (LocalField p) 6
      (exterior_tame p) (KPHilbert.localRootsSix F p.val A.zeta12 A.primitive_zeta12)).injective
    rw [LocalClassFieldTheory.Kummer.localNthRootsReductionEquiv_localTamePowerResidueSymbol
      (LocalField p) 6 (exterior_tame p) (KPHilbert.localRootsSix F p.val A.zeta12 A.primitive_zeta12) u]
    apply Subtype.ext
    apply Units.ext
    rw [rootReduction p (exterior_tame p) (KPHilbert.localRootsSix F p.val A.zeta12 A.primitive_zeta12) z w hw]
    apply hred.trans
    change r.val ^ ((Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation (LocalField p)).integer) - 1) / 6) = r.val ^ ((Fintype.card (IsLocalRing.ResidueField (ValuativeRel.valuation (LocalField p)).integer) - 1) / 6)
    rw [Nat.card_eq_fintype_card]
  have ha : a = KPHilbert.residueSixCharacter F p.val A.zeta12 A.primitive_zeta12 (exterior_tame p) u := by
    apply (KPHilbert.finiteRootsSix F A.zeta12 A.primitive_zeta12 p.val).injective
    change (KummerTheory.nthRootsSubgroupEquivRootsOfUnity (LocalField p) 6) z = _
    rw [hz]
    exact ((KPHilbert.finiteRootsSix F A.zeta12 A.primitive_zeta12 p.val).apply_symm_apply _).symm
  rw [← hq]
  simp only [chi, SArithmeticData.sexticResiduePowerChar, SArithmeticData.sexticExponent]
  norm_num only [Int.toNat_one, pow_one]
  change MulChar.ofUnitHom ((Units.map σ.toMonoidHom).comp (A.sexticResidueFamily (primeIdeal p))) q.val = _
  rw [MulChar.ofUnitHom_coe]
  exact congrArg σ (congrArg (fun b : rootsOfUnity 6 F => (b.val : F)) ha)

theorem residue_eq_of_norm_sub_lt_one (p : ExteriorPrime A)
    (u : KPHilbert.LocalIntegerUnits F p.val) (t : 𝓞 F)
    (ht : ‖((u.val : (ValuativeRel.valuation (LocalField p)).integer) : LocalField p) -
      algebraMap (𝓞 F) (LocalField p) t‖ < 1) :
    IsLocalRing.residue _ u.val =
      cftResidueEquiv p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p))
        (algebraMap (𝓞 F) A.R t)) := by
  rw [cftResidueEquiv_mk]
  apply sub_eq_zero.mp
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff]
  change ¬ IsUnit _
  apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
  let : (Valued.v : Valuation (LocalField p) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  rw [← (ValuativeRel.isEquiv
    (Valued.v : Valuation (LocalField p) (WithZero (Multiplicative ℤ)))
    (ValuativeRel.valuation (LocalField p))).lt_one_iff_lt_one]
  apply Valued.toNormedField.norm_lt_one_iff.mp
  exact ht

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

abbrev localPrime (p : ThetaBranch.ExteriorPrime A) : LocalFiniteSums.ExteriorPrime A :=
  ⟨p.val, (ThetaBranch.primeIdeal A p).property.2⟩

theorem unit_phase_of_norm_sub_lt_one (R : PrincipalMellin.ActualRecipe S η)
    (hR : MomentSources.RootAligned R) (p : ThetaBranch.ExteriorPrime R.A)
    (u : KPHilbert.LocalIntegerUnits F p.val) (t : 𝓞 F)
    (ht : ‖((u.val : (ValuativeRel.valuation (p.val.adicCompletion F)).integer) : p.val.adicCompletion F) -
      algebraMap (𝓞 F) (p.val.adicCompletion F) t‖ < 1) :
    (KPLocalCover.coefficientEmbedding F R.A.zeta12 R.A.primitive_zeta12
      (KPHilbert.residueSixCharacter F p.val R.A.zeta12 R.A.primitive_zeta12
        (exterior_tame (localPrime p)) u) : ℂ) =
      ThetaBranch.residueCharacter R.A R.σ p (Ideal.Quotient.mk p.val.asIdeal t) := by
  rw [NormalizedProbe.principal_prime_residueCharacter_transport]
  erw [ArithGaussCRT.exteriorQuotientEquiv_mk R.A (ThetaBranch.primeIdeal R.A p) t]
  have h := chi_eq_residueSixCharacter_of_residue (σ := R.σ) (localPrime p)
    (algebraMap (𝓞 F) R.A.R t) u (residue_eq_of_norm_sub_lt_one (localPrime p) u t ht)
  have hr := hR (KPHilbert.residueSixCharacter F p.val R.A.zeta12 R.A.primitive_zeta12 (exterior_tame (localPrime p)) u)
  have he : KPLocalCover.coefficientEmbedding F S.zeta12 S.primitive_zeta12 =
      KPLocalCover.coefficientEmbedding F R.A.zeta12 R.A.primitive_zeta12 := by
    congr 1
    exact R.sameRoot.symm
  rw [he] at hr
  exact (h.trans hr).symm

section Valuation
open ValuativeRel LocalFieldTheory.IsNonarchimedeanLocalField
variable (q : HeightOneSpectrum (𝓞 F))
local instance : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
local instance : IsNonarchimedeanLocalField (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
private theorem iso_unique (e : WithZero (Multiplicative ℤ) ≃*o WithZero (Multiplicative ℤ)) : e = OrderMonoidIso.refl _ := by
  have hf : OrderMonoidIso.withZero.symm e = OrderMonoidIso.refl (Multiplicative ℤ) := Subsingleton.elim _ _
  have := congrArg OrderMonoidIso.withZero hf
  have hh : e = OrderMonoidIso.withZero (OrderMonoidIso.refl (Multiplicative ℤ)) := by simpa using this
  exact hh.trans (by ext x; cases x <;> rfl)
private theorem val_eq (x : q.adicCompletion F) :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (q.adicCompletion F) (valuation (q.adicCompletion F) x) = Valued.v x := by
  let ν : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  let : ν.Compatible := Valuation.Compatible.ofValuation _
  let e := (ValuativeRel.ValueGroupWithZero.orderMonoidIso ν).trans
    (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt ν)
  have he : e = IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (q.adicCompletion F) := by
    have hh := iso_unique (e.symm.trans (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (q.adicCompletion F)))
    ext a
    have h := congrArg (fun f => f (e a)) hh
    simpa using h.symm
  rw [← he]
  change Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt ν
    (ValuativeRel.ValueGroupWithZero.orderMonoidIso ν (valuation (q.adicCompletion F) x)) = _
  rw [ValuativeRel.ValueGroupWithZero.orderMonoidIso_valuation_eq_restrict₀]
  exact Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
    (q.valuedAdicCompletion_surjective F) x
theorem ordinaryValuation_eq_order (x : Fˣ) :
    KPHilbert.ordinaryValuation F q (Units.map (algebraMap F (q.adicCompletion F)).toMonoidHom x) = ThetaBranch.order q x := by
  unfold KPHilbert.ordinaryValuation
  rw [valuationMap_apply, v_apply, WithZero.toAdd_unzero_eq_log]
  change -WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (q.adicCompletion F)
    (valuation (q.adicCompletion F) (algebraMap F (q.adicCompletion F) (x : F)))) = _
  rw [val_eq]
  exact congrArg (fun a : WithZero (Multiplicative ℤ) => -WithZero.log a)
    (q.valuedAdicCompletion_eq_valuation' (K := F) (x : F))

end Valuation

theorem exterior_completion_generator_ordinary_valuation (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) :
    KPHilbert.ordinaryValuation F p.val (ThetaExpansion.exteriorCompletionGenerator R p) = 1 := by
  rw [ordinaryValuation_eq_order, ThetaBranch.generator_order]
  simp [ThetaBranch.primeIdeal, idealPrimeExponent,
    UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible]

theorem exists_integerUnit_of_valuation_one (p : ThetaBranch.ExteriorPrime A)
    (u : (p.val.adicCompletion F)ˣ)
    (hu : ValuativeRel.valuation (p.val.adicCompletion F) (u : p.val.adicCompletion F) = 1) :
    ∃ ui : KPHilbert.LocalIntegerUnits F p.val,
      KPHilbert.integerUnitInclusion F p.val ui = u := by
  let a : (ValuativeRel.valuation (p.val.adicCompletion F)).integer := ⟨u, le_of_eq hu⟩
  have ha : IsUnit a :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (ValuativeRel.valuation (p.val.adicCompletion F)))).mpr hu
  refine ⟨ha.unit, ?_⟩
  apply Units.ext
  change ((ha.unit.val : (ValuativeRel.valuation (p.val.adicCompletion F)).integer) :
    p.val.adicCompletion F) = (u : p.val.adicCompletion F)
  rw [ha.unit_spec]

end DedekindZetaZeroFree.ExteriorWhittakerValues.UnitCovarianceCompletion

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.RationalCompletionDecomposition
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField ValuativeRel IsDedekindDomain
open scoped NumberField Classical Valued
local notation "ℤᵐ⁰" => WithZero (Multiplicative ℤ)
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem exterior_rational_completion_decomposition (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ) :
    ∃ (u : (p.val.adicCompletion F)ˣ) (t : 𝓞 F),
      Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x =
        exteriorCompletionGenerator R p ^ ThetaBranch.order p.val x * u ∧
      ‖(u : p.val.adicCompletion F) - algebraMap (𝓞 F) (p.val.adicCompletion F) t‖ < 1 ∧
      valuation (p.val.adicCompletion F) (u : p.val.adicCompletion F) = 1 ∧
      Ideal.Quotient.mk p.val.asIdeal t =
        ThetaBranch.unitResidue p.val (ThetaBranch.localUnit R.A R.probe.allowed p x) := by
  let y := ThetaBranch.localUnit R.A R.probe.allowed p x
  let u := Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom y
  have hy : ThetaBranch.order p.val y = 0 := ThetaBranch.localUnit_order R.A R.probe.allowed p x
  have hv : p.val.valuation F (y : F) = 1 := by
    have hz : p.val.valuation F (y : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr y.ne_zero
    have hl : WithZero.log (p.val.valuation F (y : F)) = 0 := by
      simpa only [ThetaBranch.order, neg_eq_zero] using hy
    rw [← WithZero.exp_log hz, hl, WithZero.exp_zero]
  have huv : Valued.v (u : p.val.adicCompletion F) = 1 := by
    change Valued.v (algebraMap F (p.val.adicCompletion F) (y : F)) = 1
    exact (p.val.valuedAdicCompletion_eq_valuation' (y : F)).trans hv
  have hu : valuation (p.val.adicCompletion F) (u : p.val.adicCompletion F) = 1 := by
    letI : (Valued.v : Valuation (p.val.adicCompletion F) ℤᵐ⁰).Compatible :=
      Valuation.Compatible.ofValuation _
    exact ((ValuativeRel.isEquiv (Valued.v : Valuation (p.val.adicCompletion F) ℤᵐ⁰)
      (valuation (p.val.adicCompletion F))).eq_one_iff_eq_one).mp huv
  let ui : p.val.adicCompletionIntegers F := ⟨u.val, huv.le⟩
  let red := PrincipalMellinSource.ProfileCore.FixedSupport.standardReduction p.val
  let eqv := PrincipalMellinSource.ProfileCore.FixedSupport.standardResidueFieldEquiv p.val
  have hred (a : 𝓞 F) : eqv (red ⟨algebraMap (𝓞 F) (p.val.adicCompletion F) a,
      p.val.coe_mem_adicCompletionIntegers (K := F) a⟩) = Ideal.Quotient.mk p.val.asIdeal a := by
    apply eqv.symm.injective
    rw [RingEquiv.symm_apply_apply]
    rfl
  have hres : eqv (red ui) = ThetaBranch.unitResidue p.val y := by
    have hs : ThetaBranch.IsUnitResidue p.val y (ThetaBranch.unitResidue p.val y) := by
      simpa only [ThetaBranch.unitResidue, dif_pos hy] using
        (ThetaBranch.existsUnique_unitResidue p.val y hy).exists.choose_spec
    obtain ⟨a, b, ha, hb, he, hr⟩ := hs
    let ai : p.val.adicCompletionIntegers F :=
      ⟨algebraMap (𝓞 F) (p.val.adicCompletion F) a, p.val.coe_mem_adicCompletionIntegers (K := F) a⟩
    let bi : p.val.adicCompletionIntegers F :=
      ⟨algebraMap (𝓞 F) (p.val.adicCompletion F) b, p.val.coe_mem_adicCompletionIntegers (K := F) b⟩
    have hmul : ui * bi = ai := by
      apply Subtype.ext
      change algebraMap F (p.val.adicCompletion F) (y : F) * algebraMap F _ (b : F) = algebraMap F _ (a : F)
      rw [← map_mul, he, div_mul_cancel₀]
      intro hh
      have hb0 : b = 0 := by exact_mod_cast hh
      exact hb (hb0 ▸ p.val.asIdeal.zero_mem)
    have hh := congrArg (fun z : p.val.adicCompletionIntegers F => eqv (red z)) hmul
    simp only [map_mul] at hh
    rw [hred a, hred b] at hh
    rw [hr]
    exact (eq_div_iff (fun hz => hb (Ideal.Quotient.eq_zero_iff_mem.mp hz))).mpr hh
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (ThetaBranch.unitResidue p.val y)
  let ti : p.val.adicCompletionIntegers F :=
    ⟨algebraMap (𝓞 F) (p.val.adicCompletion F) t, p.val.coe_mem_adicCompletionIntegers (K := F) t⟩
  have hr : red ui = red ti := eqv.injective (hres.trans ((hred t).trans ht).symm)
  have hm : ui - ti ∈ IsLocalRing.maximalIdeal (p.val.adicCompletionIntegers F) := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    change red (ui - ti) = 0
    rw [map_sub, hr, sub_self]
  have hlt : ‖(u : p.val.adicCompletion F) - algebraMap (𝓞 F) (p.val.adicCompletion F) t‖ < 1 := by
    apply Valued.toNormedField.norm_lt_one_iff.mpr
    exact (Valuation.mem_maximalIdeal_iff (p.val.adicCompletion F)
      (Valued.v : Valuation (p.val.adicCompletion F) ℤᵐ⁰) (a := ui - ti)).mp hm
  refine ⟨u, t, ?_, hlt, hu, ht⟩
  change Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x =
    Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom
      (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p)) ^ ThetaBranch.order p.val x *
    Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom y
  rw [← map_zpow, ← map_mul]
  congr 1
  dsimp [y, ThetaBranch.localUnit]
  exact (mul_div_cancel _ _).symm

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.DiagonalProjector
section






noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma diagonal_upper_projector (y : R.A.G) (x : KPAdeles F) :
    diagonal R y * KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x =
      KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        ((localIdele R y : KPAdeles F) * x) * diagonal R y := by
  have h := KPRationalAdelicSplitting.quotient_upper_diagonal F R.A.zeta12 R.A.primitive_zeta12
    ((localIdele R y : KPAdeles F) * x) (localIdele R y)
  have hc : ((localIdele R y : KPAdeles F) * x) *
      (↑((localIdele R y)⁻¹) : KPAdeles F) = x := by
    rw [mul_right_comm, Units.mul_inv, one_mul]
  rw [hc] at h
  exact h.symm

theorem stage08_fourier_root_translate {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
    (v : R.A.UnitQuotient) (y : R.A.G) (x : KPAdeles F) :
    MomentSources.fourier R A.sources.dq
      (KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x)
        (A.realization.theta v)) (diagonal R y) =
      (adelicTraceQuotientCharacter F
        (QuotientAddGroup.mk ((localIdele R y : KPAdeles F) * x)) : ℂ) *
        MomentSources.fourier R A.sources.dq (A.realization.theta v) (diagonal R y) := by
  rw [fourier_rightAction, diagonal_upper_projector, stage08_fourier_upper]

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.GlobalFiniteProjector
section









noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def finiteRoot (q : KPFinitePlace F) (t : q.adicCompletion F) : Group R :=
  KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
    (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t)

theorem selected_root_fixed_near_zero {Q : AdmissibleFlatSources R}
    {T : Realization R Q} (D : SourceFactorization R Q T) (q : R.A.Sf)
    (v : R.A.UnitQuotient) :
    ∀ᶠ t in nhds (0 : q.val.adicCompletion F), ∀ g : Group R,
      T.theta v (g * finiteRoot R q.val t) = T.theta v g := by
  obtain ⟨s, x, hs, hx⟩ := D.selected_frozen_stage v
  have hq : Sum.inr q.val ∈ s.val := by
    rw [hs]
    exact (D.bad_exact _).mpr (Or.inr ⟨q.val, rfl, q.property⟩)
  have hn : Continuous (fun t : q.val.adicCompletion F =>
      KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) t) :=
    (KPPGLLocalCover.finite_lifts_continuous F R.A.zeta12 R.A.primitive_zeta12 q.val _
      (KPAdelicCoverRestrictedProduct.depth_admissible F R.A.zeta12 R.A.primitive_zeta12 q.val)).1
  have he : ∀ᶠ t in nhds (0 : q.val.adicCompletion F),
      actualFiniteAction R D q.val
        (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) t)
          (x ⟨Sum.inr q.val, hq⟩) = x ⟨Sum.inr q.val, hq⟩ := by
    apply ((stabilizer_open R D q.val _).preimage hn).mem_nhds
    simp [KPPGLLocalCover.N, KPStandardLocalRootLifts.N_zero]
  filter_upwards [he] with t ht g
  rw [← D.selected_eq v, hx]
  have hi := D.finite_intertwining q.val
    (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) t)
      s hq x g
  change D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
    (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q.val, hq⟩
      (actualFiniteAction R D q.val
        (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) t)
          (x ⟨Sum.inr q.val, hq⟩))))) g = _ at hi
  rw [ht, Function.update_eq_self, ExteriorWhittakerValues.StoredWhittaker.finite_root_injection R] at hi
  exact hi.symm

theorem common_root_sublevel {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (D : SourceFactorization R Q T) (q : R.A.Sf)
    (L : AddSubgroup (q.val.adicCompletion F)) (hLo : IsOpen (L : Set (q.val.adicCompletion F))) :
    ∃ J : AddSubgroup (q.val.adicCompletion F), J ≤ L ∧ IsOpen (J : Set (q.val.adicCompletion F)) ∧
      (∀ j ∈ J, (actualFiniteCharacter q.val).toAddChar j = 1) ∧
      ∀ j ∈ J, ∀ v g, T.theta v (g * finiteRoot R q.val j) = T.theta v g := by
  letI := Q.finite_companions
  have hfix : ∀ᶠ t in nhds (0 : q.val.adicCompletion F), ∀ v g,
      T.theta v (g * finiteRoot R q.val t) = T.theta v g :=
    Filter.eventually_all.mpr (selected_root_fixed_near_zero R D q)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hfix
  let B : AddSubgroup (q.val.adicCompletion F) := {
    carrier := {t | ‖t‖ < r}
    zero_mem' := by simpa using hr
    add_mem' := by intro x y hx hy; exact (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
    neg_mem' := by intro x hx; simpa using hx }
  have hBo : IsOpen (B : Set (q.val.adicCompletion F)) := by
    change IsOpen {t : q.val.adicCompletion F | ‖t‖ < r}
    simpa only [Metric.ball, dist_zero_right] using (Metric.isOpen_ball (x := (0 : q.val.adicCompletion F)) (ε := r))
  obtain ⟨J, hJL, hJo, hphase⟩ := ThetaFiniteCutoff.PhaseSublevels.exists_uniform_phase_sublevel
    F q.val (actualFiniteCharacter q.val) (L ⊓ B) (hLo.inter hBo) 1
  refine ⟨J, hJL.trans inf_le_left, hJo, ?_, ?_⟩
  · intro j hj
    simpa using hphase 1 (by simp) j hj
  · intro j hj v g
    have hb : ‖j‖ < r := (hJL hj).2
    exact hball (show dist j 0 < r by simpa using hb) v g

theorem trace_finite_diagonal (y : R.A.G) (q : R.A.Sf) (t : q.val.adicCompletion F) :
    (adelicTraceQuotientCharacter F (QuotientAddGroup.mk
      ((localIdele R y : KPAdeles F) * KPRationalAdelicSplitting.localAdele F (Sum.inr q.val) t)) : ℂ) =
      (actualFiniteCharacter q.val).toAddChar ((y.2 q : q.val.adicCompletion F) * t) := by
  have he : (localIdele R y : KPAdeles F) *
      KPRationalAdelicSplitting.localAdele F (Sum.inr q.val) t =
      KPRationalAdelicSplitting.localAdele F (Sum.inr q.val) ((y.2 q : q.val.adicCompletion F) * t) := by
    apply Prod.ext
    · funext w
      change (localIdele R y : KPAdeles F).1 w * 0 = 0
      exact mul_zero _
    · apply RestrictedProduct.ext
      intro p
      change (localIdele R y : KPAdeles F).2 p *
        RestrictedProduct.single (fun p => p.adicCompletionIntegers F) q.val t p =
        RestrictedProduct.single (fun p => p.adicCompletionIntegers F) q.val
          ((y.2 q : q.val.adicCompletion F) * t) p
      by_cases hp : p = q.val
      · subst p
        have hy := congrArg Units.val (selected_localIdele_finite R y q)
        change (localIdele R y : KPAdeles F).2 q.val = _ at hy
        simp only [RestrictedProduct.single_eq_same, hy]
      · simp [RestrictedProduct.single, Pi.single_eq_of_ne hp]
  rw [he]
  change (adelicTraceCharacter F (KPRationalAdelicSplitting.localAdele F
    (Sum.inr q.val) ((y.2 q : q.val.adicCompletion F) * t)) : ℂ) = _
  have ht := adelicTraceCharacter_finite_single F q.val ((y.2 q : q.val.adicCompletion F) * t)
  have hh := CodifferentResidueSieve.localTraceCharacter_eq_localFiniteCharacter (F := F) q.val
  change (adelicTraceCharacter F _ : ℂ) = (ResidueTrace.localTraceCharacter q.val _ : ℂ)
  rw [hh]
  exact congrArg (fun z : Circle => (z : ℂ)) ht

theorem selected_phase_on_support {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
    (q : R.A.Sf) (J : AddSubgroup (q.val.adicCompletion F))
    (hχ : ∀ j ∈ J, (actualFiniteCharacter q.val).toAddChar j = 1)
    (hfix : ∀ j ∈ J, ∀ v g,
      A.realization.theta v (g * finiteRoot R q.val j) = A.realization.theta v g)
    (v : R.A.UnitQuotient) (y : R.A.G)
    (hy : fourier R A.sources.dq (A.realization.theta v) (diagonal R y) ≠ 0) :
    ∀ j ∈ J, (actualFiniteCharacter q.val).toAddChar (((y.2 q : q.val.adicCompletion F) - 1) * j) = 1 := by
  intro j hj
  have ht := stage08_fourier_root_translate R A v y
    (KPRationalAdelicSplitting.localAdele F (Sum.inr q.val) j)
  have he : KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
      (finiteRoot R q.val j) (A.realization.theta v) = A.realization.theta v := by
    funext g
    exact hfix j hj v g
  change fourier R A.sources.dq
    (KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 (finiteRoot R q.val j)
      (A.realization.theta v)) (diagonal R y) = _ at ht
  rw [he, trace_finite_diagonal] at ht
  have hp : (actualFiniteCharacter q.val).toAddChar ((y.2 q : q.val.adicCompletion F) * j) = 1 := by
    exact (mul_right_cancel₀ hy (ht.symm.trans (one_mul _).symm))
  have hs : ((y.2 q : q.val.adicCompletion F) - 1) * j + j = (y.2 q : q.val.adicCompletion F) * j := by ring
  have h := congrArg (actualFiniteCharacter q.val).toAddChar hs
  rw [AddChar.map_add_eq_mul, hχ j hj, mul_one, hp] at h
  exact h

theorem selected_cutoff_weights {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
    (q : R.A.Sf) (U : Subgroup (q.val.adicCompletion F)ˣ)
    (H : AddSubgroup (q.val.adicCompletion F))
    (hHc : IsCompact (H : Set (q.val.adicCompletion F)))
    (hHo : IsOpen (H : Set (q.val.adicCompletion F)))
    (hU : ∀ y : (q.val.adicCompletion F)ˣ, y ∈ U ↔ (y : q.val.adicCompletion F) - 1 ∈ H) :
    ∃ (I : Type) (_ : Fintype I) (c : I → ℂ) (t : I → q.val.adicCompletion F),
      ∀ v y, fourier R A.sources.dq (A.realization.theta v) (diagonal R y) ≠ 0 →
        (∑ i, c i * (actualFiniteCharacter q.val).toAddChar ((y.2 q : q.val.adicCompletion F) * t i)) =
          if y.2 q ∈ U then 1 else 0 := by
  obtain ⟨L, hLc, hLo, hdual⟩ := ThetaFiniteCutoff.PhaseSublevels.exists_additive_dual_level
    F q.val (actualFiniteCharacter q.val) (character_nontrivial q.val) H hHc hHo
  obtain ⟨J, hJL, hJo, hχ, hfix⟩ := common_root_sublevel R A.factorization q L hLo
  letI := KPRootAverage.finite_levelQuotient L J hJL hLc hJo
  letI := Fintype.ofFinite (KPRootAverage.LevelQuotient L J)
  refine ⟨KPRootAverage.LevelQuotient L J, inferInstance,
    (fun i => (Fintype.card (KPRootAverage.LevelQuotient L J) : ℂ)⁻¹ *
      (actualFiniteCharacter q.val).toAddChar (-(KPRootAverage.representative L J i : q.val.adicCompletion F))),
    (fun i => (KPRootAverage.representative L J i : q.val.adicCompletion F)), ?_⟩
  intro v y hy
  have he (i : KPRootAverage.LevelQuotient L J) :
      ((Fintype.card (KPRootAverage.LevelQuotient L J) : ℂ)⁻¹ *
        (actualFiniteCharacter q.val).toAddChar (-(KPRootAverage.representative L J i : q.val.adicCompletion F))) *
        (actualFiniteCharacter q.val).toAddChar ((y.2 q : q.val.adicCompletion F) *
          (KPRootAverage.representative L J i : q.val.adicCompletion F)) =
      (Fintype.card (KPRootAverage.LevelQuotient L J) : ℂ)⁻¹ *
        (actualFiniteCharacter q.val).toAddChar (((y.2 q : q.val.adicCompletion F) - 1) *
          (KPRootAverage.representative L J i : q.val.adicCompletion F)) := by
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, ThetaFiniteCutoff.additive_quotient_character_sum
    (actualFiniteCharacter q.val).toAddChar L J hJL hLc hJo
    ((y.2 q : q.val.adicCompletion F) - 1)
    (selected_phase_on_support R A q J hχ hfix v y hy)]
  rw [hdual, ← hU]

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.FrozenTensorProjector
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)

def rootSlotSum (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (q : R.A.Sf) (hq : Sum.inr q.val ∈ s.val)
    {I : Type} [Fintype I] (c : I → ℂ) (t : I → q.val.adicCompletion F) :
    ∀ p : s.val, actualLocal R D.finiteData p :=
  Function.update x ⟨Sum.inr q.val, hq⟩
    (translateSum (actualFiniteAction R D q.val) (actualFiniteRoot R q.val)
      Finset.univ c t (x ⟨Sum.inr q.val, hq⟩))

theorem tensor_rootSlotSum (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (q : R.A.Sf) (hq : Sum.inr q.val ∈ s.val)
    {I : Type} [Fintype I] (c : I → ℂ) (t : I → q.val.adicCompletion F) :
    tensorFunction R D s (rootSlotSum R D s x q hq c t) =
      rightTranslateSum R Finset.univ c (fun i => finiteRoot R q.val (t i))
        (tensorFunction R D s x) := by
  let m := (D.coreMap.comp (RestrictedTensorSimple.stageInclusion _ D.references D.bad s)).compMultilinearMap
    (PiTensorProduct.tprod ℂ)
  let j : s.val := ⟨Sum.inr q.val, hq⟩
  change m (Function.update x j _) = _
  rw [← MultilinearMap.toLinearMap_apply, translateSum_apply, map_sum]
  simp only [map_smul]
  funext g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rightTranslateSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change tensorFunction R D s (Function.update x j
    (actualFiniteAction R D q.val
      (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) (t i)) (x j))) g = _
  have hi := D.finite_intertwining q.val
    (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) (t i)) s hq x g
  rw [ExteriorWhittakerValues.StoredWhittaker.finite_root_injection R] at hi
  exact hi

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.FrozenProjectorFamily
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)
variable (I : R.A.Sf → Type) [∀ q, Fintype (I q)]
variable (c : ∀ q, I q → ℂ) (t : ∀ q, I q → q.val.adicCompletion F)

def rootProjectorWord (l : List R.A.Sf) : Functions R →ₗ[ℂ] Functions R :=
  l.foldr (fun q a => (rightTranslateSum R Finset.univ (c q)
    (fun i => finiteRoot R q.val (t q i))).comp a) LinearMap.id

def rootTensorWord (s : RestrictedTensorSimple.Level D.bad)
    (hS : ∀ q : R.A.Sf, Sum.inr q.val ∈ s.val)
    (l : List R.A.Sf) (x : ∀ p : s.val, actualLocal R D.finiteData p) :
    ∀ p : s.val, actualLocal R D.finiteData p :=
  l.foldr (fun q x => rootSlotSum R D s x q (hS q) (c q) (t q)) x

theorem rootTensorWord_function (s : RestrictedTensorSimple.Level D.bad)
    (hS : ∀ q : R.A.Sf, Sum.inr q.val ∈ s.val)
    (l : List R.A.Sf) (x : ∀ p : s.val, actualLocal R D.finiteData p) :
    tensorFunction R D s (rootTensorWord R D I c t s hS l x) =
      rootProjectorWord R I c t l (tensorFunction R D s x) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    change tensorFunction R D s (rootSlotSum R D s _ q (hS q) (c q) (t q)) = _
    rw [tensor_rootSlotSum]
    change (rightTranslateSum R Finset.univ (c q) (fun i => finiteRoot R q.val (t q i)))
      (tensorFunction R D s (rootTensorWord R D I c t s hS l x)) = _
    rw [ih]
    rfl

theorem rootTensorWord_arch (s : RestrictedTensorSimple.Level D.bad)
    (hS : ∀ q : R.A.Sf, Sum.inr q.val ∈ s.val)
    (l : List R.A.Sf) (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) :
    rootTensorWord R D I c t s hS l x ⟨Sum.inl w, hw⟩ = x ⟨Sum.inl w, hw⟩ := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [rootTensorWord, List.foldr_cons, rootSlotSum,
      Function.update_of_ne (show (⟨Sum.inl w, hw⟩ : s.val) ≠ ⟨Sum.inr q.val, hS q⟩ by
        intro h; have := congrArg Subtype.val h; cases this)]
    exact ih

theorem rootTensorWord_integrable (s : RestrictedTensorSimple.Level D.bad)
    (hS : ∀ q : R.A.Sf, Sum.inr q.val ∈ s.val)
    (l : List R.A.Sf) (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (g : Group R) :
    PeriodIntegrable R Q.dq (rootProjectorWord R I c t l (tensorFunction R D s x)) g := by
  rw [← rootTensorWord_function R D I c t s hS l x]
  exact core_period_integrable R D _ g

theorem selected_rootProjectorWord_frozen (l : List R.A.Sf) (v : R.A.UnitQuotient) :
    ∃ (s : RestrictedTensorSimple.Level D.bad)
      (x : ∀ p : s.val, actualLocal R D.finiteData p), s.val = D.bad ∧
      tensorFunction R D s x = rootProjectorWord R I c t l (T.theta v) := by
  obtain ⟨s,x,hs,hx⟩ := D.selected_frozen_stage v
  have hS (q : R.A.Sf) : Sum.inr q.val ∈ s.val := by
    rw [hs]
    exact (D.bad_exact _).mpr (Or.inr ⟨q.val, rfl, q.property⟩)
  refine ⟨s,rootTensorWord R D I c t s hS l x,hs,?_⟩
  rw [rootTensorWord_function]
  congr 1
  change D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
    (PiTensorProduct.tprod ℂ x)) = T.theta v
  rw [← hx]
  exact D.selected_eq v

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.FlatRootWord
section







noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (I : R.A.Sf → Type) [∀ q, Fintype (I q)]
variable (c : ∀ q, I q → ℂ) (t : ∀ q, I q → q.val.adicCompletion F)

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

section

noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (I : R.A.Sf → Type) [∀ q, Fintype (I q)]
variable (c : ∀ q, I q → ℂ) (t : ∀ q, I q → q.val.adicCompletion F)

theorem flat_root_word_lift {K : Subgroup (Group R)}
    (hK : KPLiteralRaw.IwasawaCompact F R.A.zeta12 R.A.primitive_zeta12 K)
    (f : KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 K)
    (A : _root_.DedekindZetaZeroFree.RootDerivatives.FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 f) (l : List R.A.Sf) :
    ∃ (v : KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 K)
      (B : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 v),
      (v.val 0 = FiniteWhittakerProjectors.rootProjectorWord R I c t l (f.val 0)) ∧
      B.numerator 0 = FiniteWhittakerProjectors.rootProjectorWord R I c t l (A.numerator 0) := by
  induction l with
  | nil => exact ⟨f,A,rfl,rfl⟩
  | cons q l ih =>
    obtain ⟨v,B,hv,hB⟩ := ih
    obtain ⟨w,C,hw,hC⟩ := flat_local_sum_residue hK B q.val Finset.univ (c q)
      (fun i => KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) (t q i))
    refine ⟨w,C,?_,?_⟩
    · funext g
      rw [hw]
      simp_rw [ExteriorWhittakerValues.StoredWhittaker.finite_root_injection R]
      change (∑ i, c q i * v.val 0 (g * FiniteWhittakerProjectors.finiteRoot R q.val (t q i))) = _
      rw [hv]
      simp only [FiniteWhittakerProjectors.rootProjectorWord, List.foldr_cons, LinearMap.comp_apply,
        FiniteWhittakerProjectors.rightTranslateSum_apply]
    · funext g
      rw [hC]
      simp_rw [ExteriorWhittakerValues.StoredWhittaker.finite_root_injection R]
      change (∑ i, c q i * B.numerator 0 (g * FiniteWhittakerProjectors.finiteRoot R q.val (t q i))) = _
      rw [hB]
      simp only [FiniteWhittakerProjectors.rootProjectorWord, List.foldr_cons, LinearMap.comp_apply,
        FiniteWhittakerProjectors.rightTranslateSum_apply]

theorem selected_root_word_flat_lifts {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
    (l : List R.A.Sf) :
    ∃ (f : R.A.UnitQuotient → KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 A.sources.K)
      (B : ∀ v, FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 (f v)),
      (∀ v, (f v).val 0 = FiniteWhittakerProjectors.rootProjectorWord R I c t l ((A.sources.flat v).val 0)) ∧
      ∀ v, (B v).numerator 0 = FiniteWhittakerProjectors.rootProjectorWord R I c t l (A.realization.theta v) := by
  have he := fun v => flat_root_word_lift R I c t A.sources.iwasawa
    (A.sources.flat v) (realizationScalarResidue A.realization v) l
  choose f B hf hB using he
  exact ⟨f,B,hf,hB⟩

end DedekindZetaZeroFree.RootDerivatives

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.FiniteCyclicity
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors

theorem irreducible_orbit_span {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) (v : V) (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range (fun g : G => ρ g v)) = ⊤ := by
  letI := hρ
  let W : Subrepresentation ρ := {
    toSubmodule := Submodule.span ℂ (Set.range (fun g : G => ρ g v))
    apply_mem_toSubmodule := by
      intro g x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k,rfl⟩ := hx
        exact Submodule.subset_span ⟨g*k,by simp [map_mul]⟩
      | zero => simp
      | add x y hx hy ihx ihy => simpa using Submodule.add_mem _ ihx ihy
      | smul a x hx ih => simpa using Submodule.smul_mem _ a ih }
  have hvW : v ∈ W := Submodule.subset_span ⟨1,by simp⟩
  have hW : W = ⊤ := (eq_bot_or_eq_top W).resolve_left (by
    intro h
    apply hv
    have hm : v ∈ (⊥ : Subrepresentation ρ) := h ▸ hvW
    exact hm)
  exact congrArg Subrepresentation.toSubmodule hW

open MomentSources NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}

theorem actualFinite_irreducible (D : SourceFactorization R Q T) (q : KPFinitePlace F) :
    (actualFiniteAction R D q).IsIrreducible :=
  (KPRankOneShellRepair.ActualSourcePredicates.actual_images_irreducible_of_length
    F R.A.zeta12 R.A.primitive_zeta12 q (D.finiteData q).inducing
    (D.finiteData q).inducing.polarization (D.finiteData q).haar (D.finiteData q).haar_integer).1.2

theorem actualFinite_orbit_span (D : SourceFactorization R Q T) (q : KPFinitePlace F)
    (v : actualLocal R D.finiteData (Sum.inr q)) (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range (fun a => actualFiniteAction R D q a v)) = ⊤ :=
  irreducible_orbit_span _ (actualFinite_irreducible R D q) v hv
end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.FiniteSourceGeometry
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources KPAdelicCoverRestrictedProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def finiteInjection (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) : Group R :=
  scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)

theorem finiteInjection_commute (q p : KPFinitePlace F) (hpq : p ≠ q)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) :
    Commute (finiteInjection R q a) (finiteInjection R p b) := by
  have hc : Commute (localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
      (localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) b) := by
    change _ * _ = _ * _
    ext v
    by_cases hv : v = Sum.inr q
    · subst v
      simp [localToRestricted, Sum.inr_injective.ne hpq.symm]
    · by_cases hvp : v = Sum.inr p
      · subst v
        simp [localToRestricted, Sum.inr_injective.ne hpq]
      · simp [localToRestricted, hv, hvp]
  exact (hc.map (amalgamation F R.A.zeta12 R.A.primitive_zeta12)).map
    (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12)

theorem finiteInjection_compact_mem (p : KPFinitePlace F)
    (b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (hb : b ∈ compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) :
    finiteInjection R p b ∈ (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K := by
  apply Subgroup.mem_map.mpr
  refine ⟨localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) b, ?_, rfl⟩
  intro v
  by_cases hv : v = Sum.inr p
  · subst v
    simp only [localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
      RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_same]
    exact PrincipalOfKP.localCompactFactor_le_max F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) hb
  · have he : localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) b v = 1 := by
      simp [localToRestricted, hv]
    rw [he]
    exact (PrincipalOfKP.localCompactFactorMax F R.A.zeta12 R.A.primitive_zeta12 v).one_mem

theorem rootProjectorWord_right_fixed
    (I : R.A.Sf → Type) [∀ q, Fintype (I q)]
    (c : ∀ q, I q → ℂ) (t : ∀ q, I q → q.val.adicCompletion F)
    (l : List R.A.Sf) (f : Functions R) (b : Group R)
    (hb : ∀ g, f (g * b) = f g)
    (hcomm : ∀ q i, Commute b (finiteRoot R q.val (t q i))) :
    ∀ g, rootProjectorWord R I c t l f (g * b) = rootProjectorWord R I c t l f g := by
  induction l with
  | nil => exact hb
  | cons q l ih =>
    intro g
    simp only [rootProjectorWord, List.foldr_cons, LinearMap.comp_apply,
      rightTranslateSum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    rw [mul_assoc, (hcomm q i).eq, ← mul_assoc]
    exact ih _

theorem rootProjectorWord_exterior {Q : AdmissibleFlatSources R}
    (I : R.A.Sf → Type) [∀ q, Fintype (I q)]
    (c : ∀ q, I q → ℂ) (t : ∀ q, I q → q.val.adicCompletion F)
    (l : List R.A.Sf) (v : R.A.UnitQuotient) (p : KPFinitePlace F) (hp : p ∉ R.A.Sf)
    (b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (hb : b ∈ compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) :
    ∀ g, rootProjectorWord R I c t l ((Q.flat v).val 0) (g * finiteInjection R p b) =
      rootProjectorWord R I c t l ((Q.flat v).val 0) g := by
  apply rootProjectorWord_right_fixed
  · exact Q.exterior_spherical v 0 p hp b hb
  · intro q i
    unfold finiteRoot
    rw [← ExteriorWhittakerValues.StoredWhittaker.finite_root_injection R]
    exact finiteInjection_commute R q.val p (fun h => hp (h ▸ q.property)) _ b |>.symm

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.TensorFiniteRecovery
section








noncomputable section
open scoped Classical NumberField Topology TensorProduct
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
local notation "ρ" => KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
local notation "FinG" => KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12

theorem finiteInjection_mem_finitePart (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    finiteInjection R q a ∈ KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12 := by
  refine Subgroup.mem_map.mpr ⟨KPAdelicCoverRestrictedProduct.localToRestricted
    F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a, ?_, rfl⟩
  apply Subgroup.mem_iInf.mpr
  intro w
  change KPAdelicCoverRestrictedProduct.localToRestricted F R.A.zeta12
    R.A.primitive_zeta12 (Sum.inr q) a (Sum.inl w) = 1
  simp [KPAdelicCoverRestrictedProduct.localToRestricted]

theorem finiteTranslateSpan_stable {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (a : FinG) {f : Functions R} (hf : f ∈ finiteTranslateSpan R T) :
    ρ a.val f ∈ finiteTranslateSpan R T := by
  change f ∈ Submodule.span ℂ _ at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v,b,rfl⟩ := hf
    rw [← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span ⟨v,a*b,rfl⟩
  | zero => simpa using (Submodule.zero_mem (finiteTranslateSpan R T))
  | add f g hf hg ihf ihg => simpa only [map_add] using Submodule.add_mem _ ihf ihg
  | smul c f hf ih => simpa only [map_smul] using Submodule.smul_mem _ c ih

variable {Q Q' : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T) (T' : Realization R Q')

theorem tensor_slot_recovery (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (hx : x ⟨Sum.inr q,hq⟩ ≠ 0)
    (hm : tensorFunction R D s x ∈ finiteTranslateSpan R T')
    (z : actualLocal R D.finiteData (Sum.inr q)) :
    tensorFunction R D s (Function.update x ⟨Sum.inr q,hq⟩ z) ∈ finiteTranslateSpan R T' := by
  let m := (D.coreMap.comp (RestrictedTensorSimple.stageInclusion _ D.references D.bad s)).compMultilinearMap
    (PiTensorProduct.tprod ℂ)
  let j : s.val := ⟨Sum.inr q,hq⟩
  let L := m.toLinearMap x j
  have hz : z ∈ Submodule.span ℂ (Set.range (fun a => actualFiniteAction R D q a (x j))) := by
    rw [actualFinite_orbit_span R D q (x j) hx]
    trivial
  change L z ∈ finiteTranslateSpan R T'
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,rfl⟩ := hz
    obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective
      (KPPGLLocalCover.splitScalarSubgroup F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) a
    change KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) b = a at hb
    rw [← hb]
    change tensorFunction R D s (Function.update x j _) ∈ _
    have hi := fun g => D.finite_intertwining q b s hq x g
    have he : tensorFunction R D s (Function.update x j _) =
        ρ (finiteInjection R q b) (tensorFunction R D s x) := funext hi
    rw [he]
    exact finiteTranslateSpan_stable R T' ⟨_,finiteInjection_mem_finitePart R q b⟩ hm
  | zero => simpa using (Submodule.zero_mem (finiteTranslateSpan R T'))
  | add z w hz hw ihz ihw => simpa only [map_add] using Submodule.add_mem _ ihz ihw
  | smul c z hz ih => simpa only [map_smul] using Submodule.smul_mem _ c ih

theorem tensor_slots_recovery (s : RestrictedTensorSimple.Level D.bad)
    (x y : ∀ p : s.val, actualLocal R D.finiteData p)
    (C : Finset s.val) (hC : ∀ p ∈ C, ∃ q : KPFinitePlace F, p.val = Sum.inr q)
    (hy : ∀ p ∈ C, y p ≠ 0)
    (hm : tensorFunction R D s y ∈ finiteTranslateSpan R T') :
    tensorFunction R D s (fun p => if p ∈ C then x p else y p) ∈ finiteTranslateSpan R T' := by
  induction C using Finset.induction_on with
  | empty => simpa using hm
  | @insert j C hj ih =>
    obtain ⟨q,hq⟩ := hC j (Finset.mem_insert_self _ _)
    have hqmem : Sum.inr q ∈ s.val := hq ▸ j.property
    have hjq : j = ⟨Sum.inr q,hqmem⟩ := Subtype.ext hq
    let u := fun p : s.val => if p ∈ C then x p else y p
    have hu := ih (fun p hp => hC p (Finset.mem_insert_of_mem hp))
      (fun p hp => hy p (Finset.mem_insert_of_mem hp))
    subst j
    have hj0 : u ⟨Sum.inr q,hqmem⟩ ≠ 0 := by
      simpa [u,hj] using hy ⟨Sum.inr q,hqmem⟩ (Finset.mem_insert_self _ _)
    have he : (fun p : s.val => if p ∈ insert ⟨Sum.inr q,hqmem⟩ C then x p else y p) =
        Function.update u ⟨Sum.inr q,hqmem⟩ (x ⟨Sum.inr q,hqmem⟩) := by
      funext p
      by_cases hp : p = ⟨Sum.inr q,hqmem⟩
      · subst p; simp
      · simp [u,hp,Function.update_of_ne hp]
    rw [he]
    exact tensor_slot_recovery R D T' s u q hqmem hj0 hu _
end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.FiniteInsertions
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources KPAdelicCoverRestrictedProduct
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

 def finiteInjection (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) : Group R :=
  scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)

 theorem finiteInjection_commute (q p : KPFinitePlace F) (hpq : p ≠ q)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) :
    Commute (finiteInjection R q a) (finiteInjection R p b) := by
  have hc : Commute (localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
      (localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) b) := by
    change _ * _ = _ * _
    ext v
    by_cases hv : v = Sum.inr q
    · subst v
      simp [localToRestricted, Sum.inr_injective.ne hpq.symm]
    · by_cases hvp : v = Sum.inr p
      · subst v
        simp [localToRestricted, Sum.inr_injective.ne hpq]
      · simp [localToRestricted, hv, hvp]
  exact (hc.map (amalgamation F R.A.zeta12 R.A.primitive_zeta12)).map
    (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12)

 theorem finiteInjection_compact_mem (p : KPFinitePlace F)
    (b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (hb : b ∈ compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) :
    finiteInjection R p b ∈ (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K := by
  apply Subgroup.mem_map.mpr
  refine ⟨localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) b, ?_, rfl⟩
  intro v
  by_cases hv : v = Sum.inr p
  · subst v
    simp only [localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
      RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_same]
    exact PrincipalOfKP.localCompactFactor_le_max F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) hb
  · have he : localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) b v = 1 := by
      simp [localToRestricted, hv]
    rw [he]
    exact (PrincipalOfKP.localCompactFactorMax F R.A.zeta12 R.A.primitive_zeta12 v).one_mem

 theorem finiteInjection_mem_finitePart (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    finiteInjection R q a ∈ KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12 := by
  refine Subgroup.mem_map.mpr ⟨localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a, ?_, rfl⟩
  apply Subgroup.mem_iInf.mpr
  intro w
  change localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a (Sum.inl w) = 1
  simp [localToRestricted]

 def ExteriorFixed (f : Functions R) : Prop :=
  ∀ (p : KPFinitePlace F), p ∉ R.A.Sf →
    ∀ (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)),
    a ∈ compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
    ∀ g, f (g * finiteInjection R p a) = f g

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactSmoothRealization
section








noncomputable section
open scoped Topology
open Filter
namespace DedekindZetaZeroFree.EisensteinSmoothGerms
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

theorem cleared_covariance (C : ScalarContinuation R Q) (v : R.A.UnitQuotient)
    (G : IndividualSmoothGerm C v) (g h : Group R) (c : ℂ)
    (hc : ∀ z : ℂ, (1 / 3 : ℝ) < z.re →
      KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) z h =
        c * KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) z g)
    (s : ℂ) (hs : s ∈ Metric.ball 0 G.radius) :
    G.cleared s h = c * G.cleared s g := by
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
  have heN : (fun z => G.cleared z h) =ᶠ[𝓝[≠] 0]
      (fun z => c * G.cleared z g) := by
    filter_upwards [he, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) G.radius_pos),
      self_mem_nhdsWithin] with z he hz hn
    have hh := congrFun (G.clears z hz hn) h
    have hg := congrFun (G.clears z hz hn) g
    change G.cleared z h = z * C.E v z h at hh
    change G.cleared z g = z * C.E v z g at hg
    rw [hh, hg, he, mul_left_comm]
  exact (G.analytic h).eqOn_of_preconnected_of_frequently_eq
    ((analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => c) _).mul (G.analytic g))
    (convex_ball (0 : ℂ) G.radius).isPreconnected
    (Metric.mem_ball_self G.radius_pos) heN.frequently hs

theorem cleared_level (C : ScalarContinuation R Q) (v : R.A.UnitQuotient)
    (G : IndividualSmoothGerm C v) (s : ℂ) (hs : s ∈ Metric.ball 0 G.radius)
    (g u : Group R)
    (hu : u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 Q.level) :
    G.cleared s (g * u) = G.cleared s g := by
  simpa only [one_mul] using cleared_covariance C v G g (g * u) 1 (by
    intro z _
    unfold KPLiteralRaw.eisenstein
    rw [one_mul]
    apply tsum_congr
    intro a
    rw [← mul_assoc]
    exact Q.common_level v z _ u hu) s hs

theorem cleared_rational (C : ScalarContinuation R Q) (v : R.A.UnitQuotient)
    (G : IndividualSmoothGerm C v) (s : ℂ) (hs : s ∈ Metric.ball 0 G.radius)
    (a : Matrix.ProjGenLinGroup (Fin 2) F) (g : Group R) :
    G.cleared s (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 a * g) =
      G.cleared s g := by
  simpa only [one_mul] using cleared_covariance C v G g _ 1 (by
    intro z _
    simpa only [one_mul] using literal_rational_invariant (Q.flat v) z a g) s hs

theorem cleared_genuine (C : ScalarContinuation R Q) (v : R.A.UnitQuotient)
    (G : IndividualSmoothGerm C v) (s : ℂ) (hs : s ∈ Metric.ball 0 G.radius)
    (ε : rootsOfUnity 3 F) (g : Group R) :
    G.cleared s (KPAdelicCoverRestrictedProduct.pglCentralInjection
      F R.A.zeta12 R.A.primitive_zeta12 ε * g) =
      (KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12 ε : ℂ) * G.cleared s g := by
  apply cleared_covariance C v G g _ _ ?_ s hs
  intro z hz
  exact KPLiteralExceptionalResidue.ResidueAutomorphy.eisenstein_genuine
    F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) z hz ε g

def assemble (C : ScalarContinuation R Q) (G : ∀ v, IndividualSmoothGerm C v) :
    Realization R Q := by
  let ρ := Classical.choose (common_radius G)
  have hρ := (Classical.choose_spec (common_radius G)).1
  have hdom := (Classical.choose_spec (common_radius G)).2.1
  have hb := (Classical.choose_spec (common_radius G)).2.2
  have hsub (v : R.A.UnitQuotient) : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball 0 (G v).radius :=
    Metric.ball_subset_ball (hb v)
  exact {
    E := C.E
    meromorphic := C.meromorphic
    chamber := C.chamber
    radius := ρ
    radius_pos := hρ
    disc_domain := hdom
    cleared := fun v => (G v).cleared
    clears := fun v s hs hn => (G v).clears s (hsub v hs) hn
    smooth := fun v s hs => (G v).smooth s (hsub v hs)
    common_cleared_level := fun v s hs g u hu => cleared_level C v (G v) s (hsub v hs) g u hu
    analytic := fun v g => ((G v).analytic g).mono (hsub v)
    coefficients := fun v => (G v).coefficients
    coefficients_smooth := fun v => (G v).coefficients_smooth
    compact_smooth_taylor := fun v g m K hK hKd r hr hrρ =>
      (G v).compact_smooth_taylor g m K hK hKd r hr (hrρ.trans_le (hb v))
    automorphic := fun v => ⟨(G v).smooth 0 (Metric.mem_ball_self (G v).radius_pos),
      cleared_rational C v (G v) 0 (Metric.mem_ball_self (G v).radius_pos),
      cleared_genuine C v (G v) 0 (Metric.mem_ball_self (G v).radius_pos)⟩ }
end DedekindZetaZeroFree.EisensteinSmoothGerms

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.HolomorphicLaurentFamilies
section








namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem common_smooth_laurent_germ_exists
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (prior : Nonempty (JointRootAlignedSources R N)) :
    Nonempty (JointRealizedFlatSources R N) := by
  classical
  obtain ⟨B⟩ := prior
  obtain ⟨C, ⟨H⟩⟩ := selected_scalar_source_exists R B
  have hg : ∀ v : R.A.UnitQuotient, ∃ G : EisensteinSmoothGerms.IndividualSmoothGerm C v,
      G.radius ≤ (H v).radius ∧ ∀ s, s ∈ Metric.ball (0 : ℂ) G.radius →
        G.cleared s = ((H v).cleared s : Functions R) :=
    fun v => selected_source_smooth_germ_of_scalar_germ R B C v (H v)
  choose G hG using hg
  exact ⟨{ toJointRootAlignedSources := B, realization := EisensteinSmoothGerms.assemble C G }⟩
end DedekindZetaZeroFree.ThetaExpansion

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.ProjectedSources
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming level_exists → level_exists
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem finite_common_level {J : Type} [Finite J] (U : J → KPGlobalTorusFunctionData.FiniteLevel
    F R.A.zeta12 R.A.primitive_zeta12) :
    ∃ V : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12,
      ∀ j, KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 V ≤
        KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 (U j) := by
  letI := Fintype.ofFinite J
  have h (s : Finset J) : ∃ V : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12,
      ∀ j ∈ s, KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 V ≤
        KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 (U j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.choice (level_exists F R.A.zeta12 R.A.primitive_zeta12), by simp⟩
    | @insert j s hj ih =>
      obtain ⟨V,hV⟩ := ih
      let W : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12 :=
        ⟨V.toOpenSubgroup ⊓ (U j).toOpenSubgroup, V.isCompact.inter_right (U j).toOpenSubgroup.isClosed⟩
      refine ⟨W, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Subgroup.map_mono inf_le_right
      · exact (Subgroup.map_mono inf_le_left).trans (hV k hk)
  obtain ⟨V,hV⟩ := h Finset.univ
  exact ⟨V,fun j => hV j (Finset.mem_univ j)⟩

theorem canonical_family_level {J : Type} [Finite J]
    (f : J → KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K)
    (hf : ∀ j z g, (f j).val z g =
      Complex.exp (z * (KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12 g : ℂ)) * (f j).val 0 g) :
    ∃ V : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12,
      ∀ j z g u, u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 V →
        (f j).val z (g*u) = (f j).val z g := by
  have h (j : J) (b : Bool) := ((f j).property.1 (if b then 1 else 0)).1.2.2
  choose U hU using h
  obtain ⟨V,hV⟩ := finite_common_level R (fun p : J × Bool => U p.1 p.2)
  refine ⟨V, ?_⟩
  intro j z g u hu
  have h0 := hU j false g u (hV (j,false) hu)
  have h1 := hU j true g u (hV (j,true) hu)
  simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
  rw [hf j 1, hf j 1, h0] at h1
  rw [hf j z (g*u), hf j z g, h0]
  by_cases hz : (f j).val 0 g = 0
  · simp [hz]
  · have he := mul_right_cancel₀ hz h1
    simp only [one_mul] at he
    have ha : KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12 (g*u) =
        KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12 g := by
      apply Real.exp_injective
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_exp] using he
    rw [ha]

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

section

noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem projected_sources {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
    (I : R.A.Sf → Type) [∀ q, Fintype (I q)]
    (c : ∀ q, I q → ℂ) (t : ∀ q, I q → q.val.adicCompletion F) (l : List R.A.Sf) :
    ∃ Q : AdmissibleFlatSources R,
      Q.dq = A.sources.dq ∧
      ∀ v, ∃ B : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 (Q.flat v),
        B.numerator 0 = FiniteWhittakerProjectors.rootProjectorWord R I c t l (A.realization.theta v) := by
  obtain ⟨f,B,hf,hB⟩ := selected_root_word_flat_lifts R I c t A l
  have hc := fun v => canonical_flat_residue F R.A.zeta12 R.A.primitive_zeta12 A.sources.iwasawa (f v) (B v)
  choose w C hw hC using hc
  have hw0 (v) : (w v).val 0 = (f v).val 0 := by
    funext g
    simp [hw]
  have hflat (v z g) : (w v).val z g = Complex.exp
      (z * (KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12 g : ℂ)) * (w v).val 0 g := by
    rw [hw, hw0]
  letI := A.sources.finite_companions
  obtain ⟨V,hV⟩ := FiniteWhittakerProjectors.canonical_family_level R w hflat
  let Q : AdmissibleFlatSources R := {
    K := (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K
    iwasawa := PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12
    flat := w
    finite_companions := A.sources.finite_companions
    level := V
    common_level := hV
    ordinary := ?_
    exterior_spherical := ?_
    dq := A.sources.dq
    quotientHaar := A.sources.quotientHaar
    probability := A.sources.probability }
  · refine ⟨Q,rfl,?_⟩
    intro v
    refine ⟨C v, ?_⟩
    exact (funext (hC v)).trans (hB v)
  · intro v z ε g
    exact ThetaExpansion.induced_ordinary_central_covariance R z _ ((w v).property.1 z) ε g
  · intro v z p hp b hb g
    rw [hw, hw, hf v]
    have hα := KPContFlatFullProductIwasawa.alpha_mul_compact F R.A.zeta12 R.A.primitive_zeta12 g
      ⟨FiniteWhittakerProjectors.finiteInjection R p b, FiniteWhittakerProjectors.finiteInjection_compact_mem R p b hb⟩
    change KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12 (g * FiniteWhittakerProjectors.finiteInjection R p b) = _ at hα
    change Complex.exp (z * (KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12
      (g * FiniteWhittakerProjectors.finiteInjection R p b) : ℂ)) * FiniteWhittakerProjectors.rootProjectorWord R I c t l ((A.sources.flat v).val 0)
      (g * FiniteWhittakerProjectors.finiteInjection R p b) = _
    rw [hα, FiniteWhittakerProjectors.rootProjectorWord_exterior R I c t l v p hp b hb]

end DedekindZetaZeroFree.RootDerivatives

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.ScalarReflattening
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw hiding G
open KPGlobalResidualConstruction
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem alpha_right_chart_smooth (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => KPContFlatSourceRecipe.alpha F ζ hζ
      (g * archChart F ζ hζ x)) (archDomain F) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨O,q,hO,hxO,hq,hqD,he⟩ :=
    KPLiteralChamber.literal_right_to_left_chart_local_transition F ζ hζ g x hx
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => KPContFlatFullProductIwasawa.alpha F ζ hζ
      (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * (g * archChart F ζ hζ x)))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :=
    (KPContFlatLogNormSmooth.alpha_groupArchChart_mul_contDiffOn F ζ hζ
      (g * archChart F ζ hζ x)).of_le (by simp)
  refine ⟨O,hO,hxO,?_⟩
  exact ((hs.comp hq hqD).congr (fun y hy => congrArg
    (KPContFlatSourceRecipe.alpha F ζ hζ) (he y hy))).mono Set.inter_subset_right

 theorem alpha_uniform_level :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ, ∀ g u,
      u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
      KPContFlatSourceRecipe.alpha F ζ hζ (g*u) = KPContFlatSourceRecipe.alpha F ζ hζ g := by
  obtain ⟨U,hU⟩ :=
    KPGlobalResidualKernel.ResidualChamberConstruction.RegularSymmetrySteps.exists_iwasawaNorm_right_level
      (KPContFlatSourceRecipe.D F ζ hζ)
  refine ⟨U,?_⟩
  intro g u hu
  exact congrArg (fun n : NNRealˣ => Real.log (n.val : ℝ)) (hU g ⟨u,hu⟩)

 def scalarWeight (s : ℂ) (f : Functions F ζ hζ) : Functions F ζ hζ :=
   fun g => Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)) * f g

 theorem scalarWeight_smooth (s : ℂ) (f : Functions F ζ hζ) (hf : Smooth F ζ hζ f) :
    Smooth F ζ hζ (scalarWeight F ζ hζ s f) := by
  obtain ⟨U,hU⟩ := hf.2.2
  obtain ⟨V,hV⟩ := alpha_uniform_level F ζ hζ
  let W : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
    ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup, U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩
  refine ⟨?_,?_,W,?_⟩
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (KPContFlatLogNormSmooth.alpha_continuous F ζ hζ))).cexp.mul hf.1
  · intro g
    exact ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.contDiffOn.comp
      (alpha_right_chart_smooth F ζ hζ g) (fun _ _ => Set.mem_univ _))).cexp).mul (hf.2.1 g)
  · intro g u hu
    obtain ⟨a,ha,he⟩ := hu
    have huU : u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U := ⟨a,ha.1,he⟩
    have huV : u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ V := ⟨a,ha.2,he⟩
    simp only [scalarWeight, hV g u huV, hU g u huU]

 theorem scalarWeight_kFinite (s : ℂ) (f : Functions F ζ hζ)
    (hf : KFinite F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K f) :
    KFinite F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K (scalarWeight F ζ hζ s f) := by
  let L : Functions F ζ hζ →ₗ[ℂ] Functions F ζ hζ := {
    toFun := scalarWeight F ζ hζ s
    map_add' := by intro f h; ext g; exact mul_add _ _ _
    map_smul' := by intro c f; ext g; change _ * (c * _) = c * (_ * _); ring }
  obtain ⟨T,hT,hfT,ht⟩ := hf
  letI := hT
  refine ⟨T.map L,inferInstance,⟨f,hfT,rfl⟩,?_⟩
  intro k v hv
  obtain ⟨u,hu,rfl⟩ := hv
  refine ⟨rightAction F ζ hζ k.val u,ht k u hu,?_⟩
  funext g
  change Complex.exp _ * u (g*k.val) = Complex.exp _ * u (g*k.val)
  dsimp only [KPContFlatSourceRecipe.alpha]
  rw [KPContFlatFullProductIwasawa.alpha_mul_compact F ζ hζ g k]

 theorem scalar_reflatten (f : Functions F ζ hζ) (hf : Induced F ζ hζ 0 f)
    (hk : KFinite F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K f) :
    ∃ v : Flat F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K,
      ∀ s g, v.val s g = scalarWeight F ζ hζ s f g := by
  refine ⟨⟨fun s => scalarWeight F ζ hζ s f,?_,?_,?_⟩,fun _ _ => rfl⟩
  · intro s
    refine ⟨scalarWeight_smooth F ζ hζ s f hf.1,?_⟩
    intro r x g
    change Complex.exp _ * f _ = _
    dsimp only [KPContFlatSourceRecipe.alpha]
    rw [KPContFlatFullProductIwasawa.alpha_borel_mul, hf.2]
    unfold scalarWeight KPGlobalExceptionalParameter.realLogPower
    push_cast
    simp only [add_mul, mul_add, Complex.exp_add, add_zero]
    ring
  · intro s t k
    have hn := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_formula F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ) t 0 k
    have hN : KPGlobalTorusFunctionData.N F ζ hζ (0 : KPAdeles F) = 1 :=
      (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
    rw [hN,mul_one] at hn
    change Complex.exp _ * f _ = _ * (Complex.exp _ * f _)
    simp only [zero_mul,Complex.exp_zero,one_mul]
    unfold KPContFlatSourceRecipe.alpha KPContFlatFullProductIwasawa.alpha
    rw [hn]
    rfl
  · change KFinite F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K (scalarWeight F ζ hζ 0 f)
    have he : scalarWeight F ζ hζ 0 f = f := by ext g; simp [scalarWeight]
    rw [he]
    exact hk

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.ProjectedRealization
section






noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

section

noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem projected_realization  (hR : RootAligned R)
    {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
    (I : R.A.Sf → Type) [∀ q, Fintype (I q)]
    (c : ∀ q, I q → ℂ) (t : ∀ q, I q → q.val.adicCompletion F) (l : List R.A.Sf) :
    ∃ (Q : AdmissibleFlatSources R) (T : Realization R Q), Q.dq = A.sources.dq ∧
      ∀ v, T.theta v = FiniteWhittakerProjectors.rootProjectorWord R I c t l (A.realization.theta v) := by
  obtain ⟨Q,hq,hB⟩ := projected_sources R A I c t l
  let P : JointRootAlignedSources R N := ⟨hR,N,rfl,Q⟩
  obtain ⟨C,⟨H⟩⟩ := selected_scalar_source_exists  R P
  have hg := fun v => selected_source_smooth_germ_of_scalar_germ  R P C v (H v)
  choose G hG using hg
  let T := EisensteinSmoothGerms.assemble C G
  refine ⟨Q,T,hq,?_⟩
  intro v
  obtain ⟨B,hb⟩ := hB v
  exact (funext (fun g => FlatScalarResidue.value_unique (realizationScalarResidue T v) B g)).trans hb
end DedekindZetaZeroFree.RootDerivatives

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.UpperRootDifferentiation
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw hiding G
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming smooth_smul → smooth_smul
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem upperLieDerivative_induced (w : InfinitePlace F) (b : Bool) (s : ℂ)
    (f : MomentSources.Functions R) (hf : Induced F R.A.zeta12 R.A.primitive_zeta12 s f) :
    Induced F R.A.zeta12 R.A.primitive_zeta12 s (MomentSources.upperLieDerivative R w b f) := by
  refine ⟨upperLieDerivative_smooth R w b f hf.1, ?_⟩
  intro r x g
  change deriv (fun t => f (((r.val.val * KPGlobalTorusFunctionData.N F R.A.zeta12
    R.A.primitive_zeta12 x) * g) * upperCurve R w b t)) 0 = _
  have he : (fun t => f (((r.val.val * KPGlobalTorusFunctionData.N F R.A.zeta12
      R.A.primitive_zeta12 x) * g) * upperCurve R w b t)) =
      (fun t => KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F R.A.zeta12 R.A.primitive_zeta12 r.val : NNReal) : ℝ)) (1/2+s) *
        (KPGlobalCenterRationalCharacter.lambdaR F R.A.zeta12 R.A.primitive_zeta12 r : ℂ) *
        f (g * upperCurve R w b t)) := by
    funext t
    rw [mul_assoc (r.val.val * _) g _, hf.2]
  rw [he]
  exact (deriv_const_mul _ (upperCurve_hasDeriv R w b f hf.1 g).differentiableAt)

def upperAlpha (w : InfinitePlace F) (b : Bool) (g : MomentSources.Group R) : ℝ :=
  deriv (fun t => KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12
    (g * upperCurve R w b t)) 0

theorem upperAlpha_hasDeriv (w : InfinitePlace F) (b : Bool) (g : MomentSources.Group R) :
    HasDerivAt (fun t => KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12
      (g * upperCurve R w b t)) (upperAlpha R w b g) 0 := by
  have hb : archBase F ∈ archDomain F := by intro v; simp [archBase]
  have hd := ((alpha_right_chart_smooth F R.A.zeta12 R.A.primitive_zeta12 g).contDiffAt
    ((KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F).mem_nhds hb)).differentiableAt (by simp)
  have ht := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (upperTransport_hasDeriv w b (archBase F)) (upperTransport_zero w b (archBase F)).symm
  have he : (fun t => KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12
      (g * upperCurve R w b t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12
        (g * archChart F R.A.zeta12 R.A.primitive_zeta12 (upperCoordinates w b t))) :=
    Filter.Eventually.of_forall (fun t => by dsimp only; rw [upperCoordinates_chart])
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (show HasDerivAt (upperCoordinates w b)
      (upperField w b (archBase F)) 0 from by
      convert upperTransport_hasDeriv w b (archBase F) using 1
      funext t v i
      fin_cases i <;> simp [upperTransport, chartProduct, upperCoordinates, archBase])
    (upperCoordinates_zero w b).symm
  have hh := hc.congr_of_eventuallyEq he
  change HasDerivAt _ (deriv _ 0) 0
  rw [hh.deriv]
  exact hh

theorem upperLieDerivative_scalarWeight (w : InfinitePlace F) (b : Bool) (s : ℂ)
    (f : MomentSources.Functions R) (hf : Smooth F R.A.zeta12 R.A.primitive_zeta12 f)
    (g : MomentSources.Group R) :
    MomentSources.upperLieDerivative R w b
      (scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s f) g =
      Complex.exp (s * (KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12 g : ℂ)) *
        (MomentSources.upperLieDerivative R w b f g + s * (upperAlpha R w b g : ℂ) * f g) := by
  have ha := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    (upperAlpha_hasDeriv R w b g)
  have h := ((ha.const_mul s).cexp).mul (upperCurve_hasDeriv R w b f hf g)
  have hh := h.deriv
  dsimp only [Function.comp_def, Pi.mul_apply, Complex.ofRealCLM_apply] at hh
  change deriv (fun t => Complex.exp
    (s * (KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12
      (g * upperCurve R w b t) : ℂ)) * f (g * upperCurve R w b t)) 0 = _
  calc
    _ = _ := hh
    _ = _ := by rw [upperCurve_zero, mul_one]; ring

 theorem induced_add (s : ℂ) (f h : MomentSources.Functions R)
    (hf : Induced F R.A.zeta12 R.A.primitive_zeta12 s f)
    (hh : Induced F R.A.zeta12 R.A.primitive_zeta12 s h) :
    Induced F R.A.zeta12 R.A.primitive_zeta12 s (f+h) := by
  refine ⟨smooth_add _ _ _ _ _ hf.1 hh.1, ?_⟩
  intro r x g
  simp only [Pi.add_apply, hf.2, hh.2, mul_add]

 theorem induced_smul (s c : ℂ) (f : MomentSources.Functions R)
    (hf : Induced F R.A.zeta12 R.A.primitive_zeta12 s f) :
    Induced F R.A.zeta12 R.A.primitive_zeta12 s (c • f) := by
  refine ⟨smooth_smul _ _ _ c _ hf.1, ?_⟩
  intro r x g
  simp only [Pi.smul_apply, smul_eq_mul, hf.2]
  ring

theorem scalarWeight_induced (s t : ℂ) (f : MomentSources.Functions R)
    (hf : Induced F R.A.zeta12 R.A.primitive_zeta12 t f) :
    Induced F R.A.zeta12 R.A.primitive_zeta12 (s+t)
      (scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s f) := by
  refine ⟨scalarWeight_smooth _ _ _ s f hf.1, ?_⟩
  intro r x g
  change Complex.exp _ * f _ = _
  dsimp only [KPContFlatSourceRecipe.alpha]
  rw [KPContFlatFullProductIwasawa.alpha_borel_mul, hf.2]
  unfold scalarWeight KPGlobalExceptionalParameter.realLogPower
  push_cast
  simp only [add_mul, mul_add, Complex.exp_add]
  ring

def upperDisplacement (w : InfinitePlace F) (b : Bool) (f : MomentSources.Functions R) : MomentSources.Functions R :=
  scalarWeight F R.A.zeta12 R.A.primitive_zeta12 (-1)
    (MomentSources.upperLieDerivative R w b (scalarWeight F R.A.zeta12 R.A.primitive_zeta12 1 f)) +
      (-1 : ℂ) • MomentSources.upperLieDerivative R w b f

theorem upperDisplacement_value (w : InfinitePlace F) (b : Bool)
    (f : MomentSources.Functions R) (hf : Smooth F R.A.zeta12 R.A.primitive_zeta12 f)
    (g : MomentSources.Group R) : upperDisplacement R w b f g = (upperAlpha R w b g : ℂ) * f g := by
  simp only [upperDisplacement, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scalarWeight]
  rw [upperLieDerivative_scalarWeight R w b 1 f hf g]
  simp only [one_mul, ← mul_assoc, ← Complex.exp_add, neg_one_mul, neg_add_cancel,
    Complex.exp_zero, one_mul]
  ring

theorem upperDisplacement_induced (w : InfinitePlace F) (b : Bool)
    (f : MomentSources.Functions R) (hf : Induced F R.A.zeta12 R.A.primitive_zeta12 0 f) :
    Induced F R.A.zeta12 R.A.primitive_zeta12 0 (upperDisplacement R w b f) := by
  have h1 := upperLieDerivative_induced R w b (1+0) _ (scalarWeight_induced R 1 0 f hf)
  have h0 := scalarWeight_induced R (-1) (1+0) _ h1
  norm_num at h0
  exact induced_add R 0 _ _ h0
    (induced_smul R 0 (-1) _ (upperLieDerivative_induced R w b 0 f hf))

open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming kfinite_add → kfinite_add
private theorem kfinite_smul (K : Subgroup (MomentSources.Group R)) (c : ℂ)
    (f : MomentSources.Functions R) (hf : KFinite F R.A.zeta12 R.A.primitive_zeta12 K f) :
    KFinite F R.A.zeta12 R.A.primitive_zeta12 K (c • f) := by
  obtain ⟨T,hT,hfT,hstable⟩ := hf
  exact ⟨T,hT,T.smul_mem c hfT,hstable⟩

theorem upperDisplacement_kFinite (w : InfinitePlace F) (b : Bool)
    (f : MomentSources.Functions R) (hf : Smooth F R.A.zeta12 R.A.primitive_zeta12 f)
    (hk : KFinite F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K f) :
    KFinite F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K (upperDisplacement R w b f) := by
  exact kfinite_add _ _ _ _ _ _
    (scalarWeight_kFinite _ _ _ (-1) _ (upperLieDerivative_kFinite R _ w b _
      (scalarWeight_smooth _ _ _ 1 f hf) (scalarWeight_kFinite _ _ _ 1 f hk)))
    (kfinite_smul R _ (-1) _ (upperLieDerivative_kFinite R _ w b f hf hk))

theorem upper_flat_affine (w : InfinitePlace F) (b : Bool)
    (f : Flat F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K)
    (hflat : ∀ s g, f.val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (f.val 0) g) :
    ∃ v u : Flat F R.A.zeta12 R.A.primitive_zeta12
        (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K,
      (v.val 0 = MomentSources.upperLieDerivative R w b (f.val 0)) ∧
      (∀ s g, v.val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (v.val 0) g) ∧
      (∀ s g, u.val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (u.val 0) g) ∧
      ∀ s g, MomentSources.upperLieDerivative R w b (f.val s) g = v.val s g + s * u.val s g := by
  have hf := (f.property.1 0)
  obtain ⟨v,hv⟩ := scalar_reflatten F R.A.zeta12 R.A.primitive_zeta12 _
    (upperLieDerivative_induced R w b 0 _ hf)
    (upperLieDerivative_kFinite R _ w b _ hf.1 f.property.2.2)
  obtain ⟨u,hu⟩ := scalar_reflatten F R.A.zeta12 R.A.primitive_zeta12 _
    (upperDisplacement_induced R w b _ hf)
    (upperDisplacement_kFinite R w b _ hf.1 f.property.2.2)
  have hv0 : v.val 0 = MomentSources.upperLieDerivative R w b (f.val 0) := by
    ext g; simp [hv, scalarWeight]
  have hu0 : u.val 0 = upperDisplacement R w b (f.val 0) := by
    ext g; simp [hu, scalarWeight]
  refine ⟨v,u,hv0,(by simpa only [hv0] using hv),(by simpa only [hu0] using hu),?_⟩
  intro s g
  rw [show f.val s = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (f.val 0) from funext (hflat s)]
  rw [upperLieDerivative_scalarWeight R w b s _ hf.1 g, hv, hu]
  simp only [scalarWeight, upperDisplacement_value R w b _ hf.1]
  ring

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chambers.UpperRootDifferentiation
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw hiding G
open KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

 theorem chamber_value_majorant {K : Subgroup (MomentSources.Group R)}
    (hK : IwasawaCompact F R.A.zeta12 R.A.primitive_zeta12 K)
    (f : Flat F R.A.zeta12 R.A.primitive_zeta12 K) (s : ℂ) (hs : (1/3 : ℝ) < s.re)
    (T : Set (MomentSources.Group R)) (hT : IsCompact T) :
    ∃ B : KPChamberBruhatTwoCells.RationalQuotient F → ℝ, Summable B ∧
      ∀ c g, g ∈ T → ‖f.val s (rationalLift F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out c) * g)‖ ≤ B c := by
  obtain ⟨B,hB,hbound⟩ := KPLiteralChamber.chamber_jet_majorants F R.A.zeta12 R.A.primitive_zeta12
    K hK f {s} isCompact_singleton (by intro z hz; subst z; exact hs) T hT ⟨0,fun i => Fin.elim0 i⟩
  refine ⟨B,hB,?_⟩
  intro c g hg
  have h := hbound c s rfl g hg
  rw [KPLiteralChamber.rightJet_compactExtension_rational_eq] at h
  simpa only [KPLiteralChamber.rightJet, iteratedFDeriv_zero_apply,
    KPInterface.ResidueConstruction.Raw.archChart_base, mul_one] using h

theorem upper_chamber_affine {K : Subgroup (MomentSources.Group R)}
    (hK : IwasawaCompact F R.A.zeta12 R.A.primitive_zeta12 K)
    (f v u : Flat F R.A.zeta12 R.A.primitive_zeta12 K)
    (w : InfinitePlace F) (b : Bool)
    (hsource : ∀ s g, MomentSources.upperLieDerivative R w b (f.val s) g = v.val s g + s * u.val s g)
    (s : ℂ) (hs : (1/3 : ℝ) < s.re) (g : MomentSources.Group R) :
    HasDerivAt (fun t => eisenstein F R.A.zeta12 R.A.primitive_zeta12 K f s (g * upperCurve R w b t))
      (eisenstein F R.A.zeta12 R.A.primitive_zeta12 K v s g +
        s * eisenstein F R.A.zeta12 R.A.primitive_zeta12 K u s g) 0 := by
  letI : IsTopologicalGroup (MomentSources.Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  have hc : Continuous (upperCurve R w b) := by
    rw [show upperCurve R w b = fun t => archChart F R.A.zeta12 R.A.primitive_zeta12 (upperCoordinates w b t) from
      funext (fun t => (upperCoordinates_chart R w b t).symm)]
    apply continuousOn_univ.mp
    exact (ActualMovingCompact.archChart_continuousOn F R.A.zeta12 R.A.primitive_zeta12).comp
      (upperCoordinates_smooth w b).continuous.continuousOn
      (fun t _ v => by simp [upperCoordinates])
  let T := (fun t => g * upperCurve R w b t) '' Metric.closedBall (0 : ℝ) 1
  have hT : IsCompact T := (isCompact_closedBall (0 : ℝ) 1).image (continuous_const.mul hc)
  obtain ⟨V,hV,hVbound⟩ := chamber_value_majorant R hK v s hs T hT
  obtain ⟨U,hU,hUbound⟩ := chamber_value_majorant R hK u s hs T hT
  let term := fun (c : KPChamberBruhatTwoCells.RationalQuotient F) t => f.val s
    (rationalLift F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out c) * (g * upperCurve R w b t))
  let dterm := fun (c : KPChamberBruhatTwoCells.RationalQuotient F) t => v.val s
    (rationalLift F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out c) * (g * upperCurve R w b t)) +
    s * u.val s (rationalLift F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out c) * (g * upperCurve R w b t))
  have hd (c) (t : ℝ) (_ : t ∈ Metric.ball (0 : ℝ) 1) : HasDerivAt (term c) (dterm c t) t := by
    have hh := upperCurve_hasDerivAt R w b (f.val s) (f.property.1 s).1
      (rationalLift F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out c) * g) t
    simp only [mul_assoc, hsource] at hh
    exact hh
  have hbound (c) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) : ‖dterm c t‖ ≤ V c + ‖s‖ * U c := by
    have htT : g * upperCurve R w b t ∈ T := ⟨t,Metric.ball_subset_closedBall ht,rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hVbound c _ htT)
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hUbound c _ htT) (norm_nonneg _)))
  have hsum : Summable (fun c => ‖term c 0‖) := by
    simpa only [term, upperCurve_zero, mul_one] using
      (KPLiteralExceptionalResidue.chamberConvergence F R.A.zeta12 R.A.primitive_zeta12 K hK f s hs g).norm
  have hh := hasDerivAt_tsum_of_isPreconnected (hV.add (hU.mul_left ‖s‖)) Metric.isOpen_ball
    (convex_ball (0 : ℝ) 1).isPreconnected hd hbound (Metric.mem_ball_self (by norm_num))
    hsum.of_norm (Metric.mem_ball_self (by norm_num))
  dsimp [term,dterm] at hh
  simp only [upperCurve_zero, mul_one] at hh
  rw [Summable.tsum_add (KPLiteralExceptionalResidue.chamberConvergence F R.A.zeta12 R.A.primitive_zeta12 K hK v s hs g)
    ((KPLiteralExceptionalResidue.chamberConvergence F R.A.zeta12 R.A.primitive_zeta12 K hK u s hs g).mul_left s), tsum_mul_left] at hh
  exact hh

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.UpperRootPreimages
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw hiding G
open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification SharedSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

 theorem chamber_germ_unique (f h : ℂ → ℂ)
    (hf : MeromorphicOn f KPContinuation.spectralDomain)
    (hh : MeromorphicOn h KPContinuation.spectralDomain)
    (he : ∀ s, (1/3 : ℝ) < s.re → f s = h s) : f =ᶠ[𝓝[≠] (0 : ℂ)] h := by
  apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique hf hh
    KPContinuation.spectralDomain_isConnected.isPreconnected
    (isOpen_lt continuous_const Complex.continuous_re)
    KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1,by norm_num⟩ he
    (by norm_num [KPContinuation.spectralDomain])

theorem upper_flat_residue (w : InfinitePlace F) (b : Bool)
    (f : Flat F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K)
    (Cf : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 f)
    (hflat : ∀ s g, f.val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (f.val 0) g) :
    ∃ (v : Flat F R.A.zeta12 R.A.primitive_zeta12
        (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K)
      (Cv : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 v),
      v.val 0 = MomentSources.upperLieDerivative R w b (f.val 0) ∧
      (∀ s g, v.val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (v.val 0) g) ∧
      Cv.numerator 0 = MomentSources.upperLieDerivative R w b (Cf.numerator 0) := by
  let K := (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K
  have hK : IwasawaCompact F R.A.zeta12 R.A.primitive_zeta12 K :=
    PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12
  obtain ⟨v,u,hv0,hv,hu,haff⟩ := upper_flat_affine R w b f hflat
  let Cv := Classical.choice (flatScalarResidue_nonempty F R.A.zeta12 R.A.primitive_zeta12 K hK v)
  let Cu := Classical.choice (flatScalarResidue_nonempty F R.A.zeta12 R.A.primitive_zeta12 K hK u)
  letI : T2Space (MomentSources.Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).1
  letI : LocallyCompactSpace (MomentSources.Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.1
  letI : IsTopologicalGroup (MomentSources.Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F R.A.zeta12 R.A.primitive_zeta12
  obtain ⟨M,_⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F R.A.zeta12 R.A.primitive_zeta12 L
  obtain ⟨μ,_,_,P,⟨H⟩⟩ := kp_ms_fixed_haar_disintegration F R.A.zeta12 R.A.primitive_zeta12
    (Measure.haar : Measure (MomentSources.Group R)) inferInstance
  obtain ⟨q,A,N,r,hq,hq0,hAs,hAm,hAc,hr,hball,hNs,hNa,hclear⟩ :=
    literal_allWord_numerator F R.A.zeta12 R.A.primitive_zeta12 M μ P H K hK f
  have hzero : (0 : ℂ) ∈ KPContinuation.spectralDomain := by norm_num [KPContinuation.spectralDomain]
  have hpin : N 0 = Cf.numerator 0 := by
    funext g
    have he := chamber_germ_unique (fun s => A s g) (fun s => q s * Cf.E s g)
      (by simpa only [actualRightWord] using hAm [] g)
      (hq.meromorphicOn.mul (Cf.meromorphic g))
      (fun s hs => by rw [hAc s hs g,Cf.chamber s hs g])
    have hn : (fun s => N s g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => q s * Cf.numerator s g) := by
      filter_upwards [he,Cf.clears g,nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
        self_mem_nhdsWithin] with s he hc hs hn
      rw [hclear s hs hn]
      change s * A s g = _
      rw [he,hc]; ring
    have hNc : ContinuousAt (fun s => N s g) 0 :=
      (by simpa only [actualRightWord] using (hNa [] g 0 (Metric.mem_ball_self hr)).continuousAt)
    have hCc := (hq 0 hzero).continuousAt.mul
      ((Cf.analytic g 0 (Metric.mem_ball_self Cf.radius_pos)).continuousAt)
    simpa only [Pi.mul_apply,hq0,one_mul] using
      ((hNc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hCc).mp hn).eq_of_nhds
  have hDAm (g) : MeromorphicOn (fun s => MomentSources.upperLieDerivative R w b (A s) g)
      KPContinuation.spectralDomain := by
    simpa only [upperLieDerivative_actualRight,actualRightWord] using hAm [upperIndex w b] g
  have hDNa (g) : AnalyticOnNhd ℂ (fun s => MomentSources.upperLieDerivative R w b (N s) g)
      (Metric.ball (0 : ℂ) r) := by
    simpa only [upperLieDerivative_actualRight,actualRightWord] using hNa [upperIndex w b] g
  have hDAc (s : ℂ) (hs : (1/3 : ℝ) < s.re) (g) :
      MomentSources.upperLieDerivative R w b (A s) g = q s * (Cv.E s g + s * Cu.E s g) := by
    have he : (fun t => A s (g * upperCurve R w b t)) =
        (fun t => q s * eisenstein F R.A.zeta12 R.A.primitive_zeta12 K f s (g * upperCurve R w b t)) :=
      funext (fun t => hAc s hs _)
    have hd := (upper_chamber_affine R hK f v u w b haff s hs g).const_mul (q s)
    change deriv (fun t => A s (g * upperCurve R w b t)) 0 = _
    rw [he,hd.deriv,Cv.chamber s hs g,Cu.chamber s hs g]
  refine ⟨v,Cv,hv0,hv,?_⟩
  funext g
  have he := chamber_germ_unique _ _ (hDAm g)
    (hq.meromorphicOn.mul ((Cv.meromorphic g).add (analyticOnNhd_id.meromorphicOn.mul (Cu.meromorphic g))))
    (fun s hs => hDAc s hs g)
  have hn : (fun s => MomentSources.upperLieDerivative R w b (N s) g) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => q s * (Cv.numerator s g + s * Cu.numerator s g)) := by
    filter_upwards [he,Cv.clears g,Cu.clears g,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),self_mem_nhdsWithin] with s he hcv hcu hs hn
    rw [hclear s hs hn,upperLieDerivative_actualRight]
    have hw := actualRightWord_smul s (A s) (hAs s) [upperIndex w b]
    simp only [actualRightWord] at hw
    rw [hw]
    change s * actualRight F R.A.zeta12 R.A.primitive_zeta12 (upperIndex w b) (A s) g = _
    rw [← upperLieDerivative_actualRight,he,hcv,hcu]
    simp only [Pi.mul_apply,Pi.add_apply]
    ring
  have hNc := (hDNa g 0 (Metric.mem_ball_self hr)).continuousAt
  have hCc := (hq 0 hzero).continuousAt.mul
    (((Cv.analytic g 0 (Metric.mem_ball_self Cv.radius_pos)).continuousAt).add
      (continuousAt_id.mul ((Cu.analytic g 0 (Metric.mem_ball_self Cu.radius_pos)).continuousAt)))
  have hp := ((hNc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hCc).mp hn).eq_of_nhds
  simpa only [Pi.mul_apply,Pi.add_apply,id_eq,hpin,hq0,zero_mul,add_zero,one_mul] using hp.symm

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FirstRootFlatPreimages
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources
open KPLiteralRaw hiding G Functions
open KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem finiteInjection_mem_finite (p : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) :
    finiteInjection R p a ∈ PGLComplex.AdelicSlicesRaw.finiteSubgroup F R.A.zeta12 R.A.primitive_zeta12 := by
  apply Subgroup.mem_map.mpr
  refine ⟨KPAdelicCoverRestrictedProduct.localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) a,?_,rfl⟩
  intro w
  simp [KPAdelicCoverRestrictedProduct.localToRestricted]

theorem upperCurve_commute_finite (w : InfinitePlace F) (b : Bool) (t : ℝ)
    (p : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) :
    Commute (upperCurve R w b t) (finiteInjection R p a) := by
  rw [upper_native_curve]
  exact RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F R.A.zeta12 R.A.primitive_zeta12 _
    ⟨_,finiteInjection_mem_finite R p a⟩

theorem upperLieDerivative_finite_fixed (w : InfinitePlace F) (b : Bool) (f : Functions R)
    (p : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (hf : ∀ g, f (g * finiteInjection R p a) = f g) :
    ∀ g, upperLieDerivative R w b f (g * finiteInjection R p a) = upperLieDerivative R w b f g := by
  intro g
  change deriv _ 0 = deriv _ 0
  congr 1
  funext t
  change f ((g * finiteInjection R p a) * upperCurve R w b t) = f (g * upperCurve R w b t)
  rw [mul_assoc,(upperCurve_commute_finite R w b t p a).eq.symm,← mul_assoc,hf]

theorem firstRoot_local_flat (w : InfinitePlace F) (e : ℤ)
    (f : Flat F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K)
    (Cf : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 f)
    (hflat : ∀ s g, f.val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (f.val 0) g)
    (hext : ExteriorFixed R (f.val 0)) :
    ∃ (v : Flat F R.A.zeta12 R.A.primitive_zeta12
        (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K)
      (Cv : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 v),
      v.val 0 = ThetaExpansion.firstRootLocalDerivative R w e (f.val 0) ∧
      (∀ s g, v.val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (v.val 0) g) ∧
      ExteriorFixed R (v.val 0) ∧
      Cv.numerator 0 = ThetaExpansion.firstRootLocalDerivative R w e (Cf.numerator 0) := by
  have h := fun b => upper_flat_residue R w b f Cf hflat
  choose v C hv0 hv hC using h
  let c : Bool → ℂ := fun b => (Complex.I * (4 * Real.pi : ℂ))⁻¹ *
    (if b then (if e = 1 then -Complex.I else Complex.I) else 1)
  let z := FiniteWhittakerProjectors.FlatFiniteSum.sum F R.A.zeta12 R.A.primitive_zeta12 Finset.univ c v
  have hK := PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12
  let Cz := Classical.choice (flatScalarResidue_nonempty F R.A.zeta12 R.A.primitive_zeta12 _ hK z)
  have hval (s) (g) : z.val s g = ∑ b, c b * (v b).val s g := FiniteWhittakerProjectors.FlatFiniteSum.sum_val _ _ _ _ _ _ _ _
  have hzero : z.val 0 = ThetaExpansion.firstRootLocalDerivative R w e (f.val 0) := by
    funext g
    simp only [hval,hv0,Fintype.sum_bool,c,ThetaExpansion.firstRootLocalDerivative,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul,Bool.false_eq_true,if_false,if_true,mul_one]
    ring
  refine ⟨z,Cz,hzero,?_,?_,?_⟩
  · intro s g
    rw [hval]
    simp_rw [hv]
    simp only [scalarWeight]
    rw [hval]
    simp only [scalarWeight,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · intro p hp a ha g
    rw [hval,hval]
    apply Finset.sum_congr rfl
    intro b _
    rw [hv0,upperLieDerivative_finite_fixed R w b _ p a (hext p hp a ha)]
  · funext g
    rw [flat_sum_residue hK Finset.univ c v Cz C]
    simp only [hC,Fintype.sum_bool,c,ThetaExpansion.firstRootLocalDerivative,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul,Bool.false_eq_true,if_false,if_true,mul_one]
    ring

theorem firstRoot_word_flat (l : List (InfinitePlace F)) (e : InfinitePlace F → ℤ)
    (f : Flat F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K)
    (Cf : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 f)
    (hflat : ∀ s g, f.val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (f.val 0) g)
    (hext : ExteriorFixed R (f.val 0)) :
    ∃ (v : Flat F R.A.zeta12 R.A.primitive_zeta12
        (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K)
      (Cv : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 v),
      v.val 0 = l.foldr (fun w h => ThetaExpansion.firstRootLocalDerivative R w (e w) h) (f.val 0) ∧
      (∀ s g, v.val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (v.val 0) g) ∧
      ExteriorFixed R (v.val 0) ∧
      Cv.numerator 0 = l.foldr (fun w h => ThetaExpansion.firstRootLocalDerivative R w (e w) h) (Cf.numerator 0) := by
  induction l with
  | nil => exact ⟨f,Cf,rfl,hflat,hext,rfl⟩
  | cons w l ih =>
    obtain ⟨v,Cv,hv0,hv,hextv,hC⟩ := ih
    obtain ⟨z,Cz,hz0,hz,hextz,hCz⟩ := firstRoot_local_flat R w (e w) v Cv hv hextv
    exact ⟨z,Cz,by simpa only [List.foldr_cons,hv0] using hz0,hz,hextz,
      by simpa only [List.foldr_cons,hC] using hCz⟩

theorem firstRoot_sources (Q₀ : AdmissibleFlatSources R) (T : Realization R Q₀)
    (B : ThetaExpansion.FirstRootCutoffs R) :
    ∃ Q : AdmissibleFlatSources R, Q.dq = Q₀.dq ∧
      ∀ v, ∃ C : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 (Q.flat v),
        C.numerator 0 = ThetaExpansion.firstRootDerivatives R B (T.theta v) := by
  have hcan := fun v => canonical_flat_residue F R.A.zeta12 R.A.primitive_zeta12 Q₀.iwasawa
    (Q₀.flat v) (realizationScalarResidue T v)
  choose f Cf hf hCf using hcan
  have hf0 (v) : (f v).val 0 = (Q₀.flat v).val 0 := by
    funext g
    simp [hf]
  have hflat (v s g) : (f v).val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s ((f v).val 0) g := by
    rw [hf0,hf]
    rfl
  have hext (v) : ExteriorFixed R ((f v).val 0) := by
    rw [hf0]
    exact Q₀.exterior_spherical v 0
  have hword := fun v => firstRoot_word_flat R (Finset.univ : Finset (InfinitePlace F)).toList
    B.exponent (f v) (Cf v) (hflat v) (hext v)
  choose z Cz hz0 hz hextz hCz using hword
  letI := Q₀.finite_companions
  obtain ⟨V,hV⟩ := FiniteWhittakerProjectors.canonical_family_level R z hz
  let Q : AdmissibleFlatSources R := {
    K := (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K
    iwasawa := PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12
    flat := z
    finite_companions := Q₀.finite_companions
    level := V
    common_level := hV
    ordinary := ?_
    exterior_spherical := ?_
    dq := Q₀.dq
    quotientHaar := Q₀.quotientHaar
    probability := Q₀.probability }
  · refine ⟨Q,rfl,?_⟩
    intro v
    refine ⟨Cz v,?_⟩
    change (Cz v).numerator 0 = _
    have hp : (Cf v).numerator 0 = T.theta v := funext (hCf v)
    simpa only [hp,ThetaExpansion.firstRootDerivatives] using hCz v
  · intro v s ε g
    exact ThetaExpansion.induced_ordinary_central_covariance R s _ ((z v).property.1 s) ε g
  · intro v s p hp a ha g
    rw [hz,hz]
    change Complex.exp _ * (z v).val 0 (g * finiteInjection R p a) =
      Complex.exp _ * (z v).val 0 g
    rw [hextz v p hp a ha]
    have hα := KPContFlatFullProductIwasawa.alpha_mul_compact F R.A.zeta12 R.A.primitive_zeta12 g
      ⟨finiteInjection R p a,finiteInjection_compact_mem R p a ha⟩
    change KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12 (g * finiteInjection R p a) =
      KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12 g at hα
    change Complex.exp (s * (KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12
      (g * finiteInjection R p a) : ℂ)) * (z v).val 0 g =
      Complex.exp (s * (KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12 g : ℂ)) * (z v).val 0 g
    rw [hα]

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.LieDerivatives.MatrixFlows
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw hiding G
open KPGlobalResidualConstruction SharedSource
open KPContActualSphericalRightFieldIdentification
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming theta → theta
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming theta_zero → theta_zero
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming theta_smooth → theta_smooth
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming theta_chart → theta_chart
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming word → word
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming rightWord_hasDerivAt_of_chart_smooth → rightWord_hasDerivAt_of_chart_smooth
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction renaming actual_eq_word → actual_eq_word
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

abbrev nativeBasis (b : Fin (groupDimension F)) : KPSmoothActualFlowData.B F :=
  KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource.actualBasisReindex F
    (lieEnumeration F b)

def nativeCurve (b : Fin (groupDimension F)) (t : ℝ) : G F ζ hζ :=
  KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPSmoothActualFlowData.flow F (nativeBasis F b) t)

theorem actualRight_nativeCurve (b : Fin (groupDimension F)) (f : Functions F ζ hζ) :
    actualRight F ζ hζ b f = fun g => deriv (fun t => f (g * nativeCurve F ζ hζ b t)) 0 := by
  funext g
  unfold actualRight nativeCurve nativeBasis
  simp_rw [KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource.actual_frame_ray_eq_flow]

def nativeDirection (b : Fin (groupDimension F)) : ArchCoordinates F :=
  deriv (theta F (nativeBasis F b)) 0

theorem nativeCurve_chart (b : Fin (groupDimension F)) :
    (fun t => archChart F ζ hζ (theta F (nativeBasis F b) t)) =ᶠ[𝓝 (0 : ℝ)]
      nativeCurve F ζ hζ b := theta_chart F ζ hζ _

theorem actualRight_chartDerivative (b : Fin (groupDimension F)) (f : Functions F ζ hζ)
    (hf : Smooth F ζ hζ f) :
    actualRight F ζ hζ b f = chartDerivative F ζ hζ (nativeDirection F b) f := by
  funext g
  have hb : archBase F ∈ archDomain F := by intro w; simp [archBase]
  have hd := smooth_chart_differentiable F ζ hζ f hf g
  have ht : HasDerivAt (theta F (nativeBasis F b)) (nativeDirection F b) 0 :=
    (theta_smooth F _).differentiableAt (by simp) |>.hasDerivAt
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (theta_zero F _).symm
  have he : (fun t => f (g * nativeCurve F ζ hζ b t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => f (g * archChart F ζ hζ (theta F (nativeBasis F b) t))) := by
    filter_upwards [nativeCurve_chart F ζ hζ b] with t ht
    rw [ht]
  rw [actualRight_nativeCurve]
  change deriv _ 0 = _
  rw [he.deriv_eq]
  exact hh.deriv

theorem actualRight_kFinite (K : Subgroup (G F ζ hζ))
    (b : Fin (groupDimension F)) (f : Functions F ζ hζ)
    (hf : Smooth F ζ hζ f) (hk : KFinite F ζ hζ K f) :
    KFinite F ζ hζ K (actualRight F ζ hζ b f) := by
  rw [actualRight_chartDerivative F ζ hζ b f hf]
  exact chartDerivative_kFinite F ζ hζ K f hf hk _

theorem nativeCurve_zero (b : Fin (groupDimension F)) : nativeCurve F ζ hζ b 0 = 1 := by
  unfold nativeCurve
  rw [(KPSmoothActualFlowData.flow_properties F _).1,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1]

theorem nativeCurve_add (b : Fin (groupDimension F)) (s t : ℝ) :
    nativeCurve F ζ hζ b (s+t) = nativeCurve F ζ hζ b s * nativeCurve F ζ hζ b t := by
  unfold nativeCurve
  rw [(KPSmoothActualFlowData.flow_properties F _).2.1,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]

theorem nativeCurve_continuous (b : Fin (groupDimension F)) :
    Continuous (nativeCurve F ζ hζ b) :=
  (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
    (KPSmoothActualFlowData.flow_properties F _).2.2

theorem nativeCurve_hasDeriv (b : Fin (groupDimension F)) (f : Functions F ζ hζ)
    (hf : Smooth F ζ hζ f) (g : G F ζ hζ) :
    HasDerivAt (fun t => f (g * nativeCurve F ζ hζ b t)) (actualRight F ζ hζ b f g) 0 := by
  have hh := rightWord_hasDerivAt_of_chart_smooth F ζ hζ f hf.2.1 [] (nativeBasis F b) g
  rw [actualRight_nativeCurve]
  exact hh

theorem nativeCurve_hasDerivAt (b : Fin (groupDimension F)) (f : Functions F ζ hζ)
    (hf : Smooth F ζ hζ f) (g : G F ζ hζ) (t : ℝ) :
    HasDerivAt (fun u => f (g * nativeCurve F ζ hζ b u))
      (actualRight F ζ hζ b f (g * nativeCurve F ζ hζ b t)) t := by
  have h0 := nativeCurve_hasDeriv F ζ hζ b f hf (g * nativeCurve F ζ hζ b t)
  have h0' : HasDerivAt (fun u => f ((g * nativeCurve F ζ hζ b t) * nativeCurve F ζ hζ b u))
      (actualRight F ζ hζ b f (g * nativeCurve F ζ hζ b t)) (t-t) := by simpa using h0
  have ht : HasDerivAt (fun u : ℝ => u-t) 1 t := by simpa using (hasDerivAt_id t).sub_const t
  have hh := h0.scomp_of_eq t ht (by simp)
  have he : (fun u => f ((g * nativeCurve F ζ hζ b t) * nativeCurve F ζ hζ b (u-t))) =
      (fun u => f (g * nativeCurve F ζ hζ b u)) := by
    funext u
    rw [mul_assoc, ← nativeCurve_add, add_sub_cancel]
  simpa only [Function.comp_def, he, one_smul] using hh

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.AffineLieDifferentiation
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw hiding G
open KPGlobalResidualConstruction SharedSource KPContActualSphericalRightFieldIdentification
open _root_.DedekindZetaZeroFree.RootDerivatives renaming induced_add → induced_add
open _root_.DedekindZetaZeroFree.RootDerivatives renaming induced_smul → induced_smul
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming theta → theta
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming theta_zero → theta_zero
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming theta_smooth → theta_smooth
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion renaming kfinite_add → kfinite_add
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion renaming kfinite_smul → kfinite_smul
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem actualRight_smooth (b : Fin (groupDimension F)) (f : Functions F ζ hζ)
    (hf : Smooth F ζ hζ f) : Smooth F ζ hζ (actualRight F ζ hζ b f) := by
  simpa only [actualRightWord] using actualRightWord_smooth f hf [b]

theorem actualRight_induced (b : Fin (groupDimension F)) (s : ℂ)
    (f : Functions F ζ hζ) (hf : Induced F ζ hζ s f) :
    Induced F ζ hζ s (actualRight F ζ hζ b f) := by
  refine ⟨actualRight_smooth F ζ hζ b f hf.1, ?_⟩
  intro r x g
  simp_rw [actualRight_nativeCurve]
  have he : (fun t => f (((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) *
      nativeCurve F ζ hζ b t)) = fun t =>
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1/2+s) *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) * f (g * nativeCurve F ζ hζ b t) := by
    funext t
    rw [mul_assoc, hf.2]
  rw [he]
  exact deriv_const_mul _ (nativeCurve_hasDeriv F ζ hζ b f hf.1 g).differentiableAt

def nativeAlpha (b : Fin (groupDimension F)) (g : G F ζ hζ) : ℝ :=
  deriv (fun t => KPContFlatSourceRecipe.alpha F ζ hζ (g * nativeCurve F ζ hζ b t)) 0

theorem nativeAlpha_hasDeriv (b : Fin (groupDimension F)) (g : G F ζ hζ) :
    HasDerivAt (fun t => KPContFlatSourceRecipe.alpha F ζ hζ (g * nativeCurve F ζ hζ b t))
      (nativeAlpha F ζ hζ b g) 0 := by
  have hb : archBase F ∈ archDomain F := by intro w; simp [archBase]
  have hd := ((alpha_right_chart_smooth F ζ hζ g).contDiffAt
    ((KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F).mem_nhds hb)).differentiableAt (by simp)
  have ht : HasDerivAt (theta F (nativeBasis F b)) (nativeDirection F b) 0 :=
    (theta_smooth F _).differentiableAt (by simp) |>.hasDerivAt
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (theta_zero F _).symm
  have he : (fun t => KPContFlatSourceRecipe.alpha F ζ hζ (g * archChart F ζ hζ (theta F (nativeBasis F b) t)))
      =ᶠ[𝓝 (0 : ℝ)] (fun t => KPContFlatSourceRecipe.alpha F ζ hζ (g * nativeCurve F ζ hζ b t)) := by
    filter_upwards [nativeCurve_chart F ζ hζ b] with t ht
    rw [ht]
  have h := hh.congr_of_eventuallyEq he.symm
  change HasDerivAt _ (deriv _ 0) 0
  rw [h.deriv]
  exact h

theorem actualRight_scalarWeight (b : Fin (groupDimension F)) (s : ℂ)
    (f : Functions F ζ hζ) (hf : Smooth F ζ hζ f) (g : G F ζ hζ) :
    actualRight F ζ hζ b (scalarWeight F ζ hζ s f) g =
      Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)) *
        (actualRight F ζ hζ b f g + s * (nativeAlpha F ζ hζ b g : ℂ) * f g) := by
  have ha := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (nativeAlpha_hasDeriv F ζ hζ b g)
  have h := ((ha.const_mul s).cexp).mul (nativeCurve_hasDeriv F ζ hζ b f hf g)
  rw [actualRight_nativeCurve]
  change deriv (fun t => Complex.exp
    (s * (KPContFlatSourceRecipe.alpha F ζ hζ (g * nativeCurve F ζ hζ b t) : ℂ)) *
      f (g * nativeCurve F ζ hζ b t)) 0 = _
  have hh := h.deriv
  dsimp only [Function.comp_def, Pi.mul_apply, Complex.ofRealCLM_apply, Pi.mul_def] at hh
  rw [hh]
  rw [nativeCurve_zero, mul_one]
  ring

def nativeDisplacement (b : Fin (groupDimension F)) (f : Functions F ζ hζ) : Functions F ζ hζ :=
  scalarWeight F ζ hζ (-1) (actualRight F ζ hζ b (scalarWeight F ζ hζ 1 f)) +
    (-1 : ℂ) • actualRight F ζ hζ b f

theorem nativeDisplacement_value (b : Fin (groupDimension F))
    (f : Functions F ζ hζ) (hf : Smooth F ζ hζ f) (g : G F ζ hζ) :
    nativeDisplacement F ζ hζ b f g = (nativeAlpha F ζ hζ b g : ℂ) * f g := by
  simp only [nativeDisplacement, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scalarWeight]
  rw [actualRight_scalarWeight F ζ hζ b 1 f hf g]
  simp only [one_mul, ← mul_assoc, ← Complex.exp_add, neg_one_mul, neg_add_cancel,
    Complex.exp_zero, one_mul]
  ring

open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming theta → theta
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming theta_zero → theta_zero
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming theta_smooth → theta_smooth

private theorem generic_weight_induced (s t : ℂ) (f : Functions F ζ hζ)
    (hf : Induced F ζ hζ t f) : Induced F ζ hζ (s+t) (scalarWeight F ζ hζ s f) := by
  refine ⟨scalarWeight_smooth F ζ hζ s f hf.1, ?_⟩
  intro r x g
  change Complex.exp _ * f _ = _
  dsimp only [KPContFlatSourceRecipe.alpha]
  rw [KPContFlatFullProductIwasawa.alpha_borel_mul, hf.2]
  unfold scalarWeight KPGlobalExceptionalParameter.realLogPower
  push_cast
  simp only [add_mul, mul_add, Complex.exp_add]
  ring

private theorem generic_induced_add (s : ℂ) (f h : Functions F ζ hζ)
    (hf : Induced F ζ hζ s f) (hh : Induced F ζ hζ s h) : Induced F ζ hζ s (f+h) := by
  refine ⟨(nativeSmoothSpace F ζ hζ).add_mem hf.1 hh.1, ?_⟩
  intro r x g
  simp only [Pi.add_apply, hf.2, hh.2, mul_add]

private theorem generic_induced_smul (s c : ℂ) (f : Functions F ζ hζ)
    (hf : Induced F ζ hζ s f) : Induced F ζ hζ s (c • f) := by
  refine ⟨(nativeSmoothSpace F ζ hζ).smul_mem c hf.1, ?_⟩
  intro r x g
  simp only [Pi.smul_apply, smul_eq_mul, hf.2]
  ring

theorem native_flat_affine (b : Fin (groupDimension F))
    (f : Flat F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K)
    (hflat : ∀ s g, f.val s g = scalarWeight F ζ hζ s (f.val 0) g) :
    ∃ v u : Flat F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K,
      v.val 0 = actualRight F ζ hζ b (f.val 0) ∧
      (∀ s g, v.val s g = scalarWeight F ζ hζ s (v.val 0) g) ∧
      (∀ s g, u.val s g = scalarWeight F ζ hζ s (u.val 0) g) ∧
      ∀ s g, actualRight F ζ hζ b (f.val s) g = v.val s g + s * u.val s g := by
  have hf := f.property.1 0
  obtain ⟨v,hv⟩ := scalar_reflatten F ζ hζ _ (actualRight_induced F ζ hζ b 0 _ hf)
    (actualRight_kFinite F ζ hζ _ b _ hf.1 f.property.2.2)
  have h1 := actualRight_induced F ζ hζ b (1+0) _ (generic_weight_induced F ζ hζ 1 0 (f.val 0) hf)
  have h0 := generic_weight_induced F ζ hζ (-1) (1+0) _ h1
  norm_num at h0
  have hD : Induced F ζ hζ 0 (nativeDisplacement F ζ hζ b (f.val 0)) :=
    generic_induced_add F ζ hζ 0 _ _ h0
      (generic_induced_smul F ζ hζ 0 (-1) _ (actualRight_induced F ζ hζ b 0 _ hf))
  have hk : KFinite F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K
      (nativeDisplacement F ζ hζ b (f.val 0)) :=
    kfinite_add F ζ hζ _ _ _
      (scalarWeight_kFinite F ζ hζ (-1) _ (actualRight_kFinite F ζ hζ _ b _
        (scalarWeight_smooth F ζ hζ 1 _ hf.1) (scalarWeight_kFinite F ζ hζ 1 _ f.property.2.2)))
      (_root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion.kfinite_smul F ζ hζ _ _ (actualRight_kFinite F ζ hζ _ b _ hf.1 f.property.2.2) (-1))
  obtain ⟨u,hu⟩ := scalar_reflatten F ζ hζ _ hD hk
  have hv0 : v.val 0 = actualRight F ζ hζ b (f.val 0) := by ext g; simp [hv, scalarWeight]
  have hu0 : u.val 0 = nativeDisplacement F ζ hζ b (f.val 0) := by ext g; simp [hu, scalarWeight]
  refine ⟨v,u,hv0, ?_, ?_, ?_⟩
  · intro s g; rw [hv,hv0]
  · intro s g; rw [hu,hu0]
  · intro s g
    have he : f.val s = scalarWeight F ζ hζ s (f.val 0) := funext (hflat s)
    rw [he,actualRight_scalarWeight F ζ hζ b s _ hf.1 g,hv,hu]
    simp only [scalarWeight,nativeDisplacement_value F ζ hζ b _ hf.1]
    ring

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chambers.LieDerivativeConvergence
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw hiding G
open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
open _root_.DedekindZetaZeroFree.RootDerivatives renaming chamber_value_majorant → chamber_value_majorant
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem generic_chamber_majorant {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (s : ℂ) (hs : (1/3 : ℝ) < s.re) (T : Set (G F ζ hζ)) (hT : IsCompact T) :
    ∃ B : KPChamberBruhatTwoCells.RationalQuotient F → ℝ, Summable B ∧
      ∀ c g, g ∈ T → ‖f.val s (rationalLift F ζ hζ (Quotient.out c) * g)‖ ≤ B c := by
  obtain ⟨B,hB,hbound⟩ := KPLiteralChamber.chamber_jet_majorants F ζ hζ
    K hK f {s} isCompact_singleton (by intro z hz; subst z; exact hs) T hT ⟨0,fun i => Fin.elim0 i⟩
  refine ⟨B,hB,?_⟩
  intro c g hg
  have h := hbound c s rfl g hg
  rw [KPLiteralChamber.rightJet_compactExtension_rational_eq] at h
  simpa only [KPLiteralChamber.rightJet, iteratedFDeriv_zero_apply,
    KPInterface.ResidueConstruction.Raw.archChart_base, mul_one] using h

theorem native_chamber_affine {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) (f v u : Flat F ζ hζ K)
    (b : Fin (groupDimension F))
    (hsource : ∀ s g, actualRight F ζ hζ b (f.val s) g = v.val s g + s * u.val s g)
    (s : ℂ) (hs : (1/3 : ℝ) < s.re) (g : G F ζ hζ) :
    HasDerivAt (fun t => eisenstein F ζ hζ K f s (g * nativeCurve F ζ hζ b t))
      (eisenstein F ζ hζ K v s g + s * eisenstein F ζ hζ K u s g) 0 := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let T := (fun t => g * nativeCurve F ζ hζ b t) '' Metric.closedBall (0 : ℝ) 1
  have hT : IsCompact T := (isCompact_closedBall (0 : ℝ) 1).image
    (continuous_const.mul (nativeCurve_continuous F ζ hζ b))
  obtain ⟨V,hV,hVbound⟩ := generic_chamber_majorant F ζ hζ hK v s hs T hT
  obtain ⟨U,hU,hUbound⟩ := generic_chamber_majorant F ζ hζ hK u s hs T hT
  let term := fun (c : KPChamberBruhatTwoCells.RationalQuotient F) t => f.val s
    (rationalLift F ζ hζ (Quotient.out c) * (g * nativeCurve F ζ hζ b t))
  let dterm := fun (c : KPChamberBruhatTwoCells.RationalQuotient F) t => v.val s
    (rationalLift F ζ hζ (Quotient.out c) * (g * nativeCurve F ζ hζ b t)) +
    s * u.val s (rationalLift F ζ hζ (Quotient.out c) * (g * nativeCurve F ζ hζ b t))
  have hd (c) (t : ℝ) (_ : t ∈ Metric.ball (0 : ℝ) 1) : HasDerivAt (term c) (dterm c t) t := by
    have hh := nativeCurve_hasDerivAt F ζ hζ b (f.val s) (f.property.1 s).1
      (rationalLift F ζ hζ (Quotient.out c) * g) t
    simp only [mul_assoc, hsource] at hh
    exact hh
  have hbound (c) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) : ‖dterm c t‖ ≤ V c + ‖s‖ * U c := by
    have htT : g * nativeCurve F ζ hζ b t ∈ T := ⟨t,Metric.ball_subset_closedBall ht,rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hVbound c _ htT)
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hUbound c _ htT) (norm_nonneg _)))
  have hsum : Summable (fun c => ‖term c 0‖) := by
    simpa only [term, nativeCurve_zero, mul_one] using
      (KPLiteralExceptionalResidue.chamberConvergence F ζ hζ K hK f s hs g).norm
  have hh := hasDerivAt_tsum_of_isPreconnected (hV.add (hU.mul_left ‖s‖)) Metric.isOpen_ball
    (convex_ball (0 : ℝ) 1).isPreconnected hd hbound (Metric.mem_ball_self (by norm_num))
    hsum.of_norm (Metric.mem_ball_self (by norm_num))
  dsimp [term,dterm] at hh
  simp only [nativeCurve_zero, mul_one] at hh
  rw [Summable.tsum_add (KPLiteralExceptionalResidue.chamberConvergence F ζ hζ K hK v s hs g)
    ((KPLiteralExceptionalResidue.chamberConvergence F ζ hζ K hK u s hs g).mul_left s), tsum_mul_left] at hh
  exact hh
end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.LieDerivativePreimages
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw hiding G
open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification SharedSource
open _root_.DedekindZetaZeroFree.RootDerivatives renaming chamber_germ_unique → chamber_germ_unique
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem native_flat_residue (b : Fin (groupDimension F))
    (f : Flat F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K)
    (Cf : FlatScalarResidue F ζ hζ f)
    (hflat : ∀ s g, f.val s g = scalarWeight F ζ hζ s (f.val 0) g) :
    ∃ (v : Flat F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K)
      (Cv : FlatScalarResidue F ζ hζ v),
      v.val 0 = actualRight F ζ hζ b (f.val 0) ∧
      (∀ s g, v.val s g = scalarWeight F ζ hζ s (v.val 0) g) ∧
      Cv.numerator 0 = actualRight F ζ hζ b (Cf.numerator 0) := by
  let K := (KPContFlatSourceRecipe.D F ζ hζ).K
  have hK : IwasawaCompact F ζ hζ K := PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F ζ hζ
  obtain ⟨v,u,hv0,hv,hu,haff⟩ := native_flat_affine F ζ hζ b f hflat
  let Cv := Classical.choice (flatScalarResidue_nonempty F ζ hζ K hK v)
  let Cu := Classical.choice (flatScalarResidue_nonempty F ζ hζ K hK u)
  letI : T2Space (G F ζ hζ) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (G F ζ hζ) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  letI : IsTopologicalGroup (G F ζ hζ) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨M,_⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  obtain ⟨μ,_,_,P,⟨H⟩⟩ := kp_ms_fixed_haar_disintegration F ζ hζ
    (Measure.haar : Measure (G F ζ hζ)) inferInstance
  obtain ⟨q,A,N,r,hq,hq0,hAs,hAm,hAc,hr,hball,hNs,hNa,hclear⟩ :=
    literal_allWord_numerator F ζ hζ M μ P H K hK f
  have hzero : (0 : ℂ) ∈ KPContinuation.spectralDomain := by norm_num [KPContinuation.spectralDomain]
  have hpin : N 0 = Cf.numerator 0 := by
    funext g
    have he := chamber_germ_unique (fun s => A s g) (fun s => q s * Cf.E s g)
      (by simpa only [actualRightWord] using hAm [] g)
      (hq.meromorphicOn.mul (Cf.meromorphic g))
      (fun s hs => by rw [hAc s hs g,Cf.chamber s hs g])
    have hn : (fun s => N s g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => q s * Cf.numerator s g) := by
      filter_upwards [he,Cf.clears g,nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
        self_mem_nhdsWithin] with s he hc hs hn
      rw [hclear s hs hn]
      change s * A s g = _
      rw [he,hc]; ring
    have hNc : ContinuousAt (fun s => N s g) 0 :=
      (by simpa only [actualRightWord] using (hNa [] g 0 (Metric.mem_ball_self hr)).continuousAt)
    have hCc := (hq 0 hzero).continuousAt.mul
      ((Cf.analytic g 0 (Metric.mem_ball_self Cf.radius_pos)).continuousAt)
    simpa only [Pi.mul_apply,hq0,one_mul] using
      ((hNc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hCc).mp hn).eq_of_nhds
  have hDAm (g) : MeromorphicOn (fun s => actualRight F ζ hζ b (A s) g)
      KPContinuation.spectralDomain := by simpa only [actualRightWord] using hAm [b] g
  have hDNa (g) : AnalyticOnNhd ℂ (fun s => actualRight F ζ hζ b (N s) g)
      (Metric.ball (0 : ℂ) r) := by simpa only [actualRightWord] using hNa [b] g
  have hDAc (s : ℂ) (hs : (1/3 : ℝ) < s.re) (g) :
      actualRight F ζ hζ b (A s) g = q s * (Cv.E s g + s * Cu.E s g) := by
    have he : (fun t => A s (g * nativeCurve F ζ hζ b t)) =
        (fun t => q s * eisenstein F ζ hζ K f s (g * nativeCurve F ζ hζ b t)) :=
      funext (fun t => hAc s hs _)
    have hd := (native_chamber_affine F ζ hζ hK f v u b haff s hs g).const_mul (q s)
    rw [actualRight_nativeCurve]
    change deriv (fun t => A s (g * nativeCurve F ζ hζ b t)) 0 = _
    rw [he,hd.deriv,Cv.chamber s hs g,Cu.chamber s hs g]
  refine ⟨v,Cv,hv0,hv,?_⟩
  funext g
  have he := chamber_germ_unique _ _ (hDAm g)
    (hq.meromorphicOn.mul ((Cv.meromorphic g).add (analyticOnNhd_id.meromorphicOn.mul (Cu.meromorphic g))))
    (fun s hs => hDAc s hs g)
  have hn : (fun s => actualRight F ζ hζ b (N s) g) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => q s * (Cv.numerator s g + s * Cu.numerator s g)) := by
    filter_upwards [he,Cv.clears g,Cu.clears g,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),self_mem_nhdsWithin] with s he hcv hcu hs hn
    rw [hclear s hs hn]
    have hw := actualRightWord_smul s (A s) (hAs s) [b]
    simp only [actualRightWord] at hw
    rw [hw]
    change s * actualRight F ζ hζ b (A s) g = _
    rw [he,hcv,hcu]
    simp only [Pi.mul_apply,Pi.add_apply]
    ring
  have hNc := (hDNa g 0 (Metric.mem_ball_self hr)).continuousAt
  have hCc := (hq 0 hzero).continuousAt.mul
    (((Cv.analytic g 0 (Metric.mem_ball_self Cv.radius_pos)).continuousAt).add
      (continuousAt_id.mul ((Cu.analytic g 0 (Metric.mem_ball_self Cu.radius_pos)).continuousAt)))
  have hp := ((hNc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hCc).mp hn).eq_of_nhds
  simpa only [Pi.mul_apply,Pi.add_apply,id_eq,hpin,hq0,zero_mul,add_zero,one_mul] using hp.symm

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.IteratedLiePreimages
section






noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw hiding G
open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem native_word_flat_residue {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (Cf : FlatScalarResidue F ζ hζ f) (w : List (Fin (groupDimension F))) :
    ∃ (v : Flat F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K)
      (Cv : FlatScalarResidue F ζ hζ v),
      v.val 0 = actualRightWord F ζ hζ w (f.val 0) ∧
      (∀ s g, v.val s g = scalarWeight F ζ hζ s (v.val 0) g) ∧
      Cv.numerator 0 = actualRightWord F ζ hζ w (Cf.numerator 0) := by
  induction w with
  | nil =>
    obtain ⟨v,Cv,hv,hC⟩ := canonical_flat_residue F ζ hζ hK f Cf
    have hv0 : v.val 0 = f.val 0 := by ext g; simp [hv]
    refine ⟨v,Cv,hv0,?_,funext hC⟩
    intro s g
    rw [hv,hv0]
    rfl
  | cons b w ih =>
    obtain ⟨v,Cv,hv0,hv,hC⟩ := ih
    obtain ⟨u,Cu,hu0,hu,hCu⟩ := native_flat_residue F ζ hζ b v Cv hv
    exact ⟨u,Cu,by rw [hu0,hv0]; rfl,hu,by rw [hCu,hC]; rfl⟩

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.ResidualRepresentations.GenuineCentralCharacter
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open ResidualSphericalGeometry ResidualWeakEnergy KPGlobalResidualConstruction
open KPMsClearedTruncationL2.NativeWordBridge
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable {n : ℕ} (U : Fin n → KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (m : Fin n → ℕ)
variable (w : ∀ i, Fin (m i) → List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
variable (a : ∀ i, Fin (m i) → ℂ)
variable (Z : ∀ i, Fin (m i) → KPContActualAllCuspSource.SmoothSections F ζ hζ M R P H (U i))
 abbrev genuineWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

def originalGenuineSpace : Submodule ℂ (KPSmoothActualFlowData.X F ζ hζ → ℂ) where
  carrier := {f | ∀ g (ε : rootsOfUnity 3 F),
    f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε)) =
    (KPSmoothLocalQuotientCharts.ordinaryGenuine F ζ hζ ε : ℂ) *
      f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x ε
    change f _ + g _ = _ * (f _ + g _)
    rw [hf x ε, hg x ε, mul_add]
  smul_mem' := by
    intro c f hf x ε
    change c * f _ = _ * (c * f _)
    rw [hf x ε]
    ring

theorem finiteCenterSum_genuine :
    finiteCenterSum F ζ hζ M R P H U m w a Z ∈ originalGenuineSpace F ζ hζ := by
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  let f : KPMsClearedTruncationL2.smoothSpace F ζ hζ
      (ActualSectionLift.nativeLevel F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ M R P H (U i))) :=
    ⟨originalScalar F ζ hζ _ R P H (Z i j), originalScalar_mem_smoothSpace F ζ hζ _ R P H (Z i j)⟩
  exact (KPMsClearedTruncationL2.ActualSmoothWordAction.word_mem F ζ hζ _
    ((w i j).map (wordIndexEquiv F)) f).2.2

open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.ActualSmoothWordAction renaming word_right_covariant → word_right_covariant

theorem original_word_genuine
    (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (hf : KPSmoothActualFlowData.SmoothAutomorphic F ζ hζ f)
    (hc : f ∈ originalGenuineSpace F ζ hζ)
    (v : List (KPSmoothActualFlowData.B F)) :
    genuineWordDerivative F ζ hζ v f ∈ originalGenuineSpace F ζ hζ := by
  intro g ε
  apply word_right_covariant F ζ hζ f hf _ _ _ (fun g => hc g ε) v g
  intro aa
  exact Subgroup.mem_center_iff.mp
    ((KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ)
      (MonoidHom.mem_range.mpr ⟨ε, rfl⟩)) _

theorem original_word_genuine_left
    (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (hf : KPSmoothActualFlowData.SmoothAutomorphic F ζ hζ f)
    (hc : f ∈ originalGenuineSpace F ζ hζ)
    (v : List (KPSmoothActualFlowData.B F)) (ε : rootsOfUnity 3 F)
    (g : KPSmoothActualFlowData.G F ζ hζ) :
    genuineWordDerivative F ζ hζ v f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * g)) =
    (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      genuineWordDerivative F ζ hζ v f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  have hcentral := Subgroup.mem_center_iff.mp
    ((KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ)
      (MonoidHom.mem_range.mpr ⟨ε, rfl⟩)) g
  rw [← hcentral]
  exact original_word_genuine F ζ hζ f hf hc v g ε

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Regularity.CoreResidue
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem coreResidue_regular (x : V) :
    coreResidue R P C x ∈ MomentSources.regularResidualFunctions R := by
  obtain ⟨M, HR, HP, HH, n, U, m, w, B, Z, z, hz, heig, horth, hnative, hcus, he⟩ :=
    core_residue_hilbert_orthogonal_centers R P C x
  let a := fun i j => B i j 0
  let f := ResidualHilbertCenters.finiteCenterSum F ζ hζ M HR HP HH U m w a Z
  have hpin : coreResidue R P C x = fun g ↦
      f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
    funext g
    exact (he g).trans (ResidualHilbertCenters.finiteCenterSum_lift
      F ζ hζ M HR HP HH U m w a Z g).symm
  have hsm := ResidualHilbertCenters.finiteCenterSum_raw_smooth
    F ζ hζ M HR HP HH U m w a Z
  have hm := ResidualHilbertCenters.finiteCenterSum_mem
    F ζ hζ M HR HP HH U m w a Z z hz
    (KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0) hnative
  rw [hpin]
  refine ⟨hsm.1, ?_, ?_⟩
  · intro γ g
    have hq : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPLiteralRaw.rationalLift F ζ hζ γ * g) =
        KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g :=
      Quotient.sound ⟨⟨_, ⟨KPRationalAdelicSplitting.rationalPGLQuotient F (Quotient.out γ),
        KPRationalAdelicSplitting.rationalPGLHom_mk F ζ hζ (Quotient.out γ)⟩⟩, rfl⟩
    exact congrArg f hq
  · intro ε g
    exact ResidualHilbertCenters.original_word_genuine_left F ζ hζ f
      (hm [] ).1 (ResidualHilbertCenters.finiteCenterSum_genuine
        F ζ hζ M HR HP HH U m w a Z) [] ε g

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ResidualRepresentations.AutomorphyAndEigenvalue
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem coreResidue_native_eigen (x : V) (g : MomentSources.Group R) :
    KPMsGreenFlux.casimir F ζ hζ (coreResidue R P C x) g =
      KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0 *
        coreResidue R P C x g := by
  obtain ⟨M, HR, HP, HH, n, U, m, w, B, Z, z, hz, heig, horth, hnative, hcus, he⟩ :=
    core_residue_hilbert_orthogonal_centers R P C x
  let a := fun i j => B i j 0
  have hpin : coreResidue R P C x = fun g ↦
      ResidualHilbertCenters.finiteCenterSum F ζ hζ M HR HP HH U m w a Z
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
    funext g
    exact (he g).trans (ResidualHilbertCenters.finiteCenterSum_lift
      F ζ hζ M HR HP HH U m w a Z g).symm
  rw [hpin]
  exact ResidualHilbertCenters.finiteCenterSum_native_eigen F ζ hζ M HR HP HH U m w a Z
    _ hnative g

theorem coreResidue_raw_automorphic (x : V) :
    KPLiteralRaw.Automorphic F ζ hζ (coreResidue R P C x) := by
  have hr := coreResidue_regular R P C x
  refine ⟨?_, hr.2⟩
  obtain ⟨M, HR, HP, HH, n, U, m, w, B, Z, z, hz, heig, horth, hnative, hcus, he⟩ :=
    core_residue_hilbert_orthogonal_centers R P C x
  let a := fun i j => B i j 0
  have hpin : coreResidue R P C x = fun g ↦
      ResidualHilbertCenters.finiteCenterSum F ζ hζ M HR HP HH U m w a Z
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
    funext g
    exact (he g).trans (ResidualHilbertCenters.finiteCenterSum_lift
      F ζ hζ M HR HP HH U m w a Z g).symm
  rw [hpin]
  exact ResidualHilbertCenters.finiteCenterSum_raw_smooth F ζ hζ M HR HP HH U m w a Z

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residues.AverageArchimedeanCovariance
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalResidualConstruction KPMsGreenFlux
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "G" => KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
theorem coreResidue_rational_subgroup (x : V)
    (γ : KPSmoothLocalQuotientCharts.rationalSubgroup F R.A.zeta12 R.A.primitive_zeta12)
    (g : G) : coreResidue R P C x (γ.val*g) = coreResidue R P C x g := by
  obtain ⟨M,HR,HP,HH,n,U,m,w,B,Z,z,hz,heig,horth,hnative,hcus,he⟩ :=
    core_residue_hilbert_orthogonal_centers R P C x
  let a := fun i j => B i j 0
  let f := ResidualHilbertCenters.finiteCenterSum F R.A.zeta12 R.A.primitive_zeta12 M HR HP HH U m w a Z
  have hp (g : G) : coreResidue R P C x g =
      f (KPSmoothLocalQuotientCharts.quotientMap F R.A.zeta12 R.A.primitive_zeta12 g) :=
    (he g).trans (ResidualHilbertCenters.finiteCenterSum_lift
      F R.A.zeta12 R.A.primitive_zeta12 M HR HP HH U m w a Z g).symm
  rw [hp,hp]
  exact congrArg f (Quotient.sound ⟨γ,rfl⟩)
local instance (K : Subgroup G) : MeasurableSpace K := borel K
local instance (K : Subgroup G) : BorelSpace K := ⟨rfl⟩
theorem coreResidue_average_upper_arch_covariance
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : KPMsFixedHaarDisintegration.Level F R.A.zeta12 R.A.primitive_zeta12}
    (A : KPFiniteCuspAtlas.Atlas F R.A.zeta12 R.A.primitive_zeta12 hF U)
    (j : Cusps A) (K : Subgroup G) (hK : IsCompact (K : Set G))
    (ν : Measure K) [IsFiniteMeasure ν] (x : V)
    (u : InfinitePlace F → ℝ) (g : G) :
    upperConstantTerm F R.A.zeta12 R.A.primitive_zeta12 (KPWildKernelUpperBound.quotientHaar F)
      (ResidualRawAverage.average F R.A.zeta12 R.A.primitive_zeta12 K ν (coreResidue R P C x))
      ((KPContFlatArchDiagonalMultiplier.aInfinity F R.A.zeta12 R.A.primitive_zeta12 u).val*g) =
    Complex.exp (((2:ℂ)/3)*((∑w,u w:ℝ):ℂ)) *
      upperConstantTerm F R.A.zeta12 R.A.primitive_zeta12 (KPWildKernelUpperBound.quotientHaar F)
      (ResidualRawAverage.average F R.A.zeta12 R.A.primitive_zeta12 K ν (coreResidue R P C x)) g := by
  have hc := (coreResidue_raw_automorphic R P C x).1.1
  have hr := coreResidue_rational_subgroup R P C x
  rw [ResidualAverageCusp.original_upper_average A j K hK ν _ hc hr,
    ResidualAverageCusp.original_upper_average A j K hK ν _ hc hr, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  rw [mul_assoc]
  exact coreResidue_upper_arch_covariance R P C x u (g*k.val)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Residues.UpperAndSL2Invariance
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open KPLiteralPeriod
open _root_.DedekindZetaZeroFree.KPLiteralPeriod renaming complexSL2_upper → complexSL2_upper
open _root_.DedekindZetaZeroFree.KPLiteralPeriod renaming complexSL2_lower → complexSL2_lower
open _root_.DedekindZetaZeroFree.KPLiteralPeriod renaming literal_rationalLift_mk → literal_rationalLift_mk

theorem coreResidue_upper_invariant_of_period_zero (x : V)
    (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ)
    (μ : Measure (KPAdditiveQuotient F)) (hμ : μ.IsAddHaarMeasure)
    (hp : ∀ g, KPLiteralRaw.period F ζ hζ ψ μ
      (KPLiteralRaw.rightAction F ζ hζ g (coreResidue R P C x)) = 0) :
    ∀ u g, coreResidue R P C x (KPGlobalTorusFunctionData.N F ζ hζ u * g) =
      coreResidue R P C x g :=
  ((haar_fourier_vanishing_forces_root_invariance F ζ hζ ψ hψ μ hμ
    (coreResidue R P C x) (coreResidue_raw_automorphic R P C x)).2.2.2 hp).1

theorem coreResidue_sl2_invariant_of_upper_invariant (x : V)
    (hu : ∀ u g, coreResidue R P C x (KPGlobalTorusFunctionData.N F ζ hζ u * g) =
      coreResidue R P C x g) (w : InfinitePlace F) :
    ∀ a g, coreResidue R P C x (complexSL2 F ζ hζ w a * g) = coreResidue R P C x g := by
  let θ := coreResidue R P C x
  have hr := coreResidue_regular R P C x
  have hw : ∀ g, θ (KPRationalAdelicSplitting.pglW F ζ hζ * g) = θ g := by
    intro g
    have h := hr.2.1 (Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap F)) g
    rw [literal_rationalLift_mk] at h
    change θ (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ (KPStandardLocalRootLifts.weylSwap F)) * g) = θ g at h
    simpa only [KPRationalAdelicSplitting.pglW, KPRationalAdelicSplitting.W_rational] using h
  have hl := KPWildIndependentGenericity.NonzeroPeriod.lower_invariance_of_upper
    F ζ hζ θ hu hw
  exact KPGlobalGenericity.split_root_invariance (complexSL2 F ζ hζ w) θ
    (fun z g => by rw [complexSL2_upper]; exact hu _ g)
    (fun z g => by rw [complexSL2_lower]; exact hl _ g)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residues.CuspHeight
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPContFlatCuspIncomingEvaluation KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (Haar : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (Transport : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (H : KPMsFixedHaarDisintegration.AllLevels F R.A.zeta12 R.A.primitive_zeta12 Haar Transport)
variable (U : KPMsRationalCompactCrossPairing.Level F R.A.zeta12 R.A.primitive_zeta12)
local instance (K : Subgroup (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12)) :
    MeasurableSpace K := borel K
local instance (K : Subgroup (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12)) :
    BorelSpace K := ⟨rfl⟩
include D Haar Transport H U in
theorem coreResidue_upper_cusp_height
    (x : RestrictedTensorSimple.Core (Plus R.A P C)
      (plusReference R.A P C) (bad R.A P C))
    (j : Cusps F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U) (t : ℝ) (b : KPCuspCharts.Shape F) :
    upperConstantTerm F R.A.zeta12 R.A.primitive_zeta12 (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C x) (localGroup F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U j t 0 b 1) =
    Complex.exp (((Module.finrank ℚ F / 2 : ℕ) : ℂ) * (2/3) * (t : ℂ)) *
      upperConstantTerm F R.A.zeta12 R.A.primitive_zeta12 (KPWildKernelUpperBound.quotientHaar F)
        (coreResidue R P C x) (finiteRepresentative F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U j 1).val := by
  have hhorizontal : KPContinuation.ChamberFlatCasimir.horizontalAdele F R.A.zeta12 R.A.primitive_zeta12
      (KPCuspCharts.toArch F (((0 : KPCuspCharts.Horizontal F), b), t)) = 0 := by
    funext w
    change _ = (0 : InfinitePlace.Completion w)
    simp [KPContinuation.ChamberFlatCasimir.horizontalAdele, KPCuspCharts.toArch]
  have hheights : KPContinuation.ChamberFlatCasimir.heights F R.A.zeta12 R.A.primitive_zeta12
      (KPCuspCharts.toArch F (((0 : KPCuspCharts.Horizontal F), b), t)) =
      (fun w => t + (b.val : Fin (KPCuspLogShape.dimension F) → ℝ)
        (KPContSectorArchSphericalFibers.infinitePlaceEquiv F R.A.zeta12 R.A.primitive_zeta12 w)) := by
    funext w
    simp [KPContinuation.ChamberFlatCasimir.heights, KPCuspCharts.toArch]
  have hb : (∑ w : InfinitePlace F, (b.val : Fin (KPCuspLogShape.dimension F) → ℝ)
      (KPContSectorArchSphericalFibers.infinitePlaceEquiv F R.A.zeta12 R.A.primitive_zeta12 w)) = 0 := by
    rw [Equiv.sum_comp (KPContSectorArchSphericalFibers.infinitePlaceEquiv F R.A.zeta12 R.A.primitive_zeta12)]
    exact b.property
  have hN : KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F R.A.zeta12 R.A.primitive_zeta12).map_one
  rw [localGroup, KPContinuation.ChamberFlatCasimir.iwasawa_insertion, hhorizontal, hheights]
  simp only [show ((0,0) : KPGlobalTorusFunctionData.Adeles F) = 0 from rfl,
    hN, one_mul]
  exact coreResidue_upper_mean_height R P C x t _ hb _
theorem coreResidue_average_upper_cusp_height
    (K : Subgroup (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12))
    (hK : IsCompact (K : Set (KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12))) (ν : Measure K) [IsFiniteMeasure ν]
    (x : RestrictedTensorSimple.Core (Plus R.A P C)
      (plusReference R.A P C) (bad R.A P C))
    (j : Cusps F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U) (t : ℝ) (b : KPCuspCharts.Shape F) :
    upperConstantTerm F R.A.zeta12 R.A.primitive_zeta12 (KPWildKernelUpperBound.quotientHaar F)
      (ResidualRawAverage.average F R.A.zeta12 R.A.primitive_zeta12 K ν (coreResidue R P C x)) (localGroup F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U j t 0 b 1) =
    Complex.exp (((Module.finrank ℚ F / 2 : ℕ) : ℂ) * (2/3) * (t : ℂ)) *
      upperConstantTerm F R.A.zeta12 R.A.primitive_zeta12 (KPWildKernelUpperBound.quotientHaar F)
        (ResidualRawAverage.average F R.A.zeta12 R.A.primitive_zeta12 K ν (coreResidue R P C x)) (finiteRepresentative F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U j 1).val := by
  have hhorizontal : KPContinuation.ChamberFlatCasimir.horizontalAdele F R.A.zeta12 R.A.primitive_zeta12
      (KPCuspCharts.toArch F (((0 : KPCuspCharts.Horizontal F), b), t)) = 0 := by
    funext w
    change _ = (0 : InfinitePlace.Completion w)
    simp [KPContinuation.ChamberFlatCasimir.horizontalAdele, KPCuspCharts.toArch]
  have hheights : KPContinuation.ChamberFlatCasimir.heights F R.A.zeta12 R.A.primitive_zeta12
      (KPCuspCharts.toArch F (((0 : KPCuspCharts.Horizontal F), b), t)) =
      (fun w => t + (b.val : Fin (KPCuspLogShape.dimension F) → ℝ)
        (KPContSectorArchSphericalFibers.infinitePlaceEquiv F R.A.zeta12 R.A.primitive_zeta12 w)) := by
    funext w
    simp [KPContinuation.ChamberFlatCasimir.heights, KPCuspCharts.toArch]
  have hb : (∑ w : InfinitePlace F, (b.val : Fin (KPCuspLogShape.dimension F) → ℝ)
      (KPContSectorArchSphericalFibers.infinitePlaceEquiv F R.A.zeta12 R.A.primitive_zeta12 w)) = 0 := by
    rw [Equiv.sum_comp (KPContSectorArchSphericalFibers.infinitePlaceEquiv F R.A.zeta12 R.A.primitive_zeta12)]
    exact b.property
  have hN : KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F R.A.zeta12 R.A.primitive_zeta12).map_one
  rw [localGroup, KPContinuation.ChamberFlatCasimir.iwasawa_insertion, hhorizontal, hheights]
  simp only [show ((0,0) : KPGlobalTorusFunctionData.Adeles F) = 0 from rfl,
    hN, one_mul]
  rw [coreResidue_average_upper_arch_covariance R P C
    (H.atlas (KPContActualAllCuspSource.level F R.A.zeta12 R.A.primitive_zeta12 D Haar Transport H U))
    j K hK ν x]
  congr 2
  rw [Finset.sum_add_distrib,hb,add_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [KPContFlatArchDiagonalMultiplier.complexDimension_eq_card F R.A.zeta12 R.A.primitive_zeta12]
  push_cast
  ring

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.UpperConstantTerm.UnipotentDescent
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualBoundaryInvariance
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ
open KPGlobalResidualConstruction KPMsGreenFlux
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabActualMean renaming root_mem_rational → root_mem_rational

theorem upper_integrand_descends (f : G → ℂ)
    (hr : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀g, f (γ.val*g)=f g)
    (g : G) (b c : KPGlobalTorusFunctionData.Adeles F)
    (hbc : (QuotientAddGroup.mk b : KPAdditiveQuotient F)=QuotientAddGroup.mk c) :
    f (KPGlobalTorusFunctionData.N F ζ hζ b*g)=f (KPGlobalTorusFunctionData.N F ζ hζ c*g) := by
  obtain ⟨t,ht⟩ := QuotientAddGroup.eq.mp hbc
  have he : c = algebraMap F (KPGlobalTorusFunctionData.Adeles F) t + b := by
    change c = algebraMap F (NumberField.AdeleRing (𝓞 F) F) t + b
    rw [ht]
    abel
  rw [he,KPGlobalTorusFunctionData.N_add,mul_assoc]
  exact (hr ⟨_,root_mem_rational t⟩ _).symm

theorem upper_integrand_continuous (f : G → ℂ) (hc : Continuous f)
    (hr : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀g, f (γ.val*g)=f g) :
    Continuous (fun p : KPAdditiveQuotient F × G =>
      f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out p.1)*p.2)) := by
  let : IsTopologicalGroup G :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  apply (QuotientAddGroup.isOpenQuotientMap_mk.prodMap (IsOpenQuotientMap.id (X:=G))).continuous_comp_iff.mp
  change Continuous (fun z : KPGlobalTorusFunctionData.Adeles F × G =>
    f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out (QuotientAddGroup.mk z.1))*z.2))
  have he (z : KPGlobalTorusFunctionData.Adeles F × G) :
      f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out (QuotientAddGroup.mk z.1))*z.2) =
      f (KPGlobalTorusFunctionData.N F ζ hζ z.1*z.2) :=
    upper_integrand_descends f hr z.2 _ _ (Quotient.out_eq _)
  simp_rw [he]
  exact hc.comp (((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
    F ζ hζ).comp continuous_fst).mul continuous_snd)

theorem upper_continuous (f : G → ℂ) (hc : Continuous f)
    (hr : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀g, f (γ.val*g)=f g) :
    Continuous (upperConstantTerm F ζ hζ (KPWildKernelUpperBound.quotientHaar F) f) := by
  have hj := upper_integrand_continuous f hc hr
  change Continuous (fun g => ∫q : KPAdditiveQuotient F,
    f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*g) ∂KPWildKernelUpperBound.quotientHaar F)
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k:=Set.univ) isCompact_univ
  · exact (hj.comp continuous_swap).continuousOn
  · intro p x hp hx
    exact False.elim (hx (Set.mem_univ x))

theorem upper_unipotent (f : G → ℂ)
    (hr : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀g, f (γ.val*g)=f g)
    (a : KPGlobalTorusFunctionData.Adeles F) (g : G) :
    upperConstantTerm F ζ hζ (KPWildKernelUpperBound.quotientHaar F) f
      (KPGlobalTorusFunctionData.N F ζ hζ a*g) =
    upperConstantTerm F ζ hζ (KPWildKernelUpperBound.quotientHaar F) f g := by
  let φ : KPAdditiveQuotient F → ℂ := fun q => f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*g)
  have he (q : KPAdditiveQuotient F) :
      f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*(KPGlobalTorusFunctionData.N F ζ hζ a*g)) =
      φ (q+QuotientAddGroup.mk a) := by
    have hq : (QuotientAddGroup.mk (Quotient.out (q+QuotientAddGroup.mk a)) : KPAdditiveQuotient F) =
        QuotientAddGroup.mk (Quotient.out q+a) := by
      rw [QuotientAddGroup.mk_add]
      exact (Quotient.out_eq (q+QuotientAddGroup.mk a)).trans
        (congrArg (fun x : KPAdditiveQuotient F => x+QuotientAddGroup.mk a) (Quotient.out_eq q).symm)
    have hd := upper_integrand_descends f hr g _ _ hq
    dsimp [φ]
    rw [hd,KPGlobalTorusFunctionData.N_add,mul_assoc]
  change (∫q, f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*(KPGlobalTorusFunctionData.N F ζ hζ a*g)) ∂KPWildKernelUpperBound.quotientHaar F) = ∫q,φ q ∂KPWildKernelUpperBound.quotientHaar F
  simp_rw [he]
  exact integral_add_right_eq_self φ (QuotientAddGroup.mk a)

theorem source_central (s : ℂ) (f : KPMsRationalCompactCrossPairing.Source F ζ hζ s)
    (ε : rootsOfUnity 3 F) (g : G) :
    f.val (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) * f.val g := by
  let z := KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε
  let t : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H :=
    ⟨z.val, (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).contains_center z.property⟩
  have hp : KPGlobalTorusFunctionData.p F ζ hζ z.val = 1 := by
    unfold KPGlobalTorusFunctionData.p
    have hproj : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ z.val.val = 1 := by
      rw [KPGlobalCenterRationalCharacter.centralRoot_formula]
      apply MonoidHom.mem_ker.mp
      rw [← KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ]
      exact ⟨ε, rfl⟩
    change KPGlobalTorusFunctionData.torusRatio F
      ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ z.val.val, z.val.property⟩ = 1
    have he : (⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ z.val.val, z.val.property⟩ :
        KPGlobalTorusFunctionData.ordinaryTorus F) = 1 := Subtype.ext hproj
    rw [he, map_one]
  have hd : KPGlobalTorusFunctionData.delta F ζ hζ t.val = 1 := by
    simp only [KPGlobalTorusFunctionData.delta, MonoidHom.comp_apply, t, hp, map_one]
  have hhalf : KPGlobalTorusFunctionData.deltaHalf F ζ hζ t.val = 1 := by
    simp only [KPGlobalTorusFunctionData.deltaHalf, hd, Units.val_one, NNReal.coe_one,
      Real.sqrt_one, Complex.ofReal_one]
  have hn : (KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s t.val : ℂ) = 1 := by
    change KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s t.val = 1
    simp only [KPGlobalTorusBorelTwistCompatibility.normPower, hd, Units.val_one,
      NNReal.coe_one, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hl : (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character t =
      KPGlobalTorusFunctionData.iota F ζ hζ ε :=
    KPGlobalCenterRationalCharacter.lambdaR_genuine F ζ hζ ε t rfl
  have hc : ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character t : ℂ) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) := by
    change ((KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character t : ℂ) *
      (KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s t.val : ℂ) = _
    rw [hl, hn, mul_one]
    rfl
  have htv : t.val.val = KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε :=
    KPGlobalCenterRationalCharacter.centralRoot_formula F ζ hζ ε
  have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  simpa only [htv, hN, mul_one, hhalf, hc, one_mul] using f.property t 0 g

theorem source_unipotent (s : ℂ) (f : KPMsRationalCompactCrossPairing.Source F ζ hζ s)
    (a : KPGlobalTorusFunctionData.Adeles F) (g : G) :
    f.val (KPGlobalTorusFunctionData.N F ζ hζ a*g)=f.val g := by
  have h := f.property 1 a g
  simpa [KPGlobalTorusFunctionData.deltaHalf] using h
end DedekindZetaZeroFree.FourierContinuation.ResidualBoundaryInvariance

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Boundary.ContinuityAndInvariance
section






noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open ResidualBoundaryInvariance
open _root_.DedekindZetaZeroFree.KPMsRationalCompactCrossPairing renaming compact_core_scalar_continuous → compact_core_scalar_continuous
open _root_.DedekindZetaZeroFree.KPMsRationalCompactCrossPairing renaming compact_source_core_smooth → compact_source_core_smooth
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
local notation "Source" => KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)

theorem boundaryProduct_continuous (f : Source) (x : V) :
    Continuous (boundaryProduct R P C f x) := by
  have hf : Continuous f.val.val := compact_core_scalar_continuous _ f.val
    (compact_source_core_smooth f.property)
  have hx := upper_continuous (coreResidue R P C x)
    (coreResidue_raw_automorphic R P C x).1.1 (coreResidue_rational_subgroup R P C x)
  unfold boundaryProduct
  rw [KPContFlatSourceRecipe.flatR_zero]
  exact hf.mul hx.star

theorem boundaryProduct_unipotent (f : Source) (x : V)
    (a : KPGlobalTorusFunctionData.Adeles F) (g : G) :
    boundaryProduct R P C f x (KPGlobalTorusFunctionData.N F ζ hζ a*g) =
      boundaryProduct R P C f x g := by
  unfold boundaryProduct
  rw [source_unipotent]
  change _ * star (KPGlobalResidualConstruction.upperConstantTerm F ζ hζ
    (KPWildKernelUpperBound.quotientHaar F) (coreResidue R P C x) (_*g)) = _
  rw [upper_unipotent _ (coreResidue_rational_subgroup R P C x)]
  rfl

theorem coreResidue_upper_central (x : V) (ε : rootsOfUnity 3 F) (g : G) :
    KPGlobalResidualConstruction.upperConstantTerm F ζ hζ
      (KPWildKernelUpperBound.quotientHaar F) (coreResidue R P C x)
      (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε*g) =
    (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
    KPGlobalResidualConstruction.upperConstantTerm F ζ hζ
      (KPWildKernelUpperBound.quotientHaar F) (coreResidue R P C x) g := by
  unfold KPGlobalResidualConstruction.upperConstantTerm
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  have hz (a : G) : a * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε =
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * a :=
    Subgroup.mem_center_iff.mp
      (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε,rfl⟩) a
  rw [← mul_assoc,hz,mul_assoc]
  exact (coreResidue_raw_automorphic R P C x).2.2 ε _

theorem boundaryProduct_central (f : Source) (x : V)
    (ε : rootsOfUnity 3 F) (g : G) :
    boundaryProduct R P C f x (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε*g) =
      boundaryProduct R P C f x g := by
  unfold boundaryProduct
  rw [source_central]
  change _ * star (KPGlobalResidualConstruction.upperConstantTerm F ζ hζ
    (KPWildKernelUpperBound.quotientHaar F) (coreResidue R P C x) (_*g)) = _
  rw [coreResidue_upper_central,star_mul]
  have hχ : star (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Circle.normSq_coe,Complex.ofReal_one]
  calc
    _ = (star (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ)) * boundaryProduct R P C f x g := by
      unfold boundaryProduct KPGlobalResidualConstruction.upperConstantTerm
      ring
    _ = _ := by rw [hχ,one_mul]; rfl

theorem boundaryProduct_right_level
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (f : Source) (x : V)
    (hf : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U → f.val.val (g*u)=f.val.val g)
    (hx : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
      coreResidue R P C x (g*u)=coreResidue R P C x g)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U) (g : G) :
    boundaryProduct R P C f x (g*u.val)=boundaryProduct R P C f x g := by
  unfold boundaryProduct
  rw [KPContFlatSourceRecipe.flatR_zero,hf g u.val u.property]
  congr 2
  apply integral_congr_ae
  filter_upwards with q
  rw [← mul_assoc,hx _ u.val u.property]
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.UpperConstantTerm.RationalTorusInvariance
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualBoundaryInvariance
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPGlobalCenterRationalCharacter renaming p_rational → p_rational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ

theorem rational_torus_mem (y : Fˣ) :
    (KPGlobalTorusFunctionData.s F ζ hζ y).val ∈ KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ := by
  refine ⟨KPRationalAdelicSplitting.rationalPGLQuotient F (KubotaRankTwo.d F y 1),?_⟩
  rw [KPRationalAdelicSplitting.rationalPGLHom_mk]
  rfl

theorem rational_root_commute (y : Fˣ) (a : KPGlobalTorusFunctionData.Adeles F) :
    KPGlobalTorusFunctionData.N F ζ hζ a * (KPGlobalTorusFunctionData.s F ζ hζ y).val =
      (KPGlobalTorusFunctionData.s F ζ hζ y).val *
        KPGlobalTorusFunctionData.N F ζ hζ (KPAdditiveRationalDilation.dilation F y⁻¹ a) := by
  have hn := ActualBorelRetraction.torus_conjugates_root F ζ hζ
    (KPGlobalTorusFunctionData.s F ζ hζ y) (KPAdditiveRationalDilation.dilation F y⁻¹ a)
  rw [p_rational] at hn
  have ha : (IdeleGroup.unitEmbedding (𝓞 F) F y : KPGlobalTorusFunctionData.Adeles F) *
      KPAdditiveRationalDilation.dilation F y⁻¹ a = a := by
    change algebraMap F (KPGlobalTorusFunctionData.Adeles F) (y:F) *
      (algebraMap F (KPGlobalTorusFunctionData.Adeles F) (↑y⁻¹:F) * a) = a
    simp [← mul_assoc,← map_mul]
  rw [ha] at hn
  rw [← hn]
  group

theorem upper_rational (f : G → ℂ) (hc : Continuous f)
    (hr : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀g, f (γ.val*g)=f g)
    (y : Fˣ) (g : G) :
    upperConstantTerm F ζ hζ (KPWildKernelUpperBound.quotientHaar F) f
      ((KPGlobalTorusFunctionData.s F ζ hζ y).val*g) =
    upperConstantTerm F ζ hζ (KPWildKernelUpperBound.quotientHaar F) f g := by
  let φ : KPAdditiveQuotient F → ℂ := fun q => f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*g)
  let μ := KPWildKernelUpperBound.quotientHaar F
  have he (q : KPAdditiveQuotient F) :
      f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*((KPGlobalTorusFunctionData.s F ζ hζ y).val*g)) =
      φ (KPAdditiveRationalDilation.quotientDilation F y⁻¹ q) := by
    rw [← mul_assoc,rational_root_commute,mul_assoc,hr ⟨_,rational_torus_mem y⟩]
    dsimp [φ]
    apply upper_integrand_descends f hr g
    exact (congrArg (KPAdditiveRationalDilation.quotientDilation F y⁻¹) (Quotient.out_eq q)).trans
      (Quotient.out_eq _).symm
  change (∫q, f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*((KPGlobalTorusFunctionData.s F ζ hζ y).val*g)) ∂μ) = ∫q,φ q ∂μ
  simp_rw [he]
  obtain ⟨e,heq⟩ := KPAdditiveRationalDilation.quotientDilation_is_additive_homeomorphism F y⁻¹
  have hmp := KPAdditiveRationalDilation.quotientDilation_measurePreserving F y⁻¹ μ
  have hfun : (e : KPAdditiveQuotient F → KPAdditiveQuotient F) = KPAdditiveRationalDilation.quotientDilation F y⁻¹ := funext heq
  rw [← hfun] at hmp ⊢
  exact hmp.integral_comp e.toHomeomorph.measurableEmbedding φ
end DedekindZetaZeroFree.FourierContinuation.ResidualBoundaryInvariance

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Boundary.AngularCoordinates
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource ResidualBoundaryInvariance
open _root_.DedekindZetaZeroFree.KPMsRationalCompactCrossPairingProof.ScalarAngularDescent renaming eqv_eval → eqv_eval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
local notation "Source" => KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)

theorem boundaryProduct_rational_unipotent (f : Source) (x : V)
    (y : Fˣ) (a : KPGlobalTorusFunctionData.Adeles F) (g : G F ζ hζ) :
    boundaryProduct R P C f x (((KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ a)*g)=boundaryProduct R P C f x g := by
  unfold boundaryProduct
  rw [KPMsRationalCompactCrossPairingProof.ScalarAngularDescent.source_rational]
  change _ * star (KPGlobalResidualConstruction.upperConstantTerm F ζ hζ
    (KPWildKernelUpperBound.quotientHaar F) (coreResidue R P C x) _) = _
  rw [mul_assoc,upper_rational _ (coreResidue_raw_automorphic R P C x).1.1
    (coreResidue_rational_subgroup R P C x),upper_unipotent _ (coreResidue_rational_subgroup R P C x)]
  rfl

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Boundary.QuotientAverages
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource
open _root_.DedekindZetaZeroFree.KPMsRationalCompactCrossPairingProof.ScalarAngularDescent renaming eqv_eval → eqv_eval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
local notation "Source" => KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)
local notation "K" => KPMsGreenFlux.K F

def boundaryAverage (dk : Measure K) (f : Source) (x : V) (g : G F ζ hζ) : ℂ :=
  ∫k, boundaryProduct R P C f x (g*KPMsGreenFlux.compactInsertion F ζ hζ k) ∂dk

theorem boundaryAverage_continuous (dk : Measure K) [IsFiniteMeasure dk] (f : Source) (x : V) :
    Continuous (boundaryAverage R P C dk f x) := by
  let : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let : CompactSpace KPCplxPrincipalSeriesCharts.compactSubgroup :=
    isCompact_iff_compactSpace.mp KPCplxPrincipalSeriesCharts.compactSubgroup_isCompact
  have hk : Continuous (KPMsGreenFlux.compactInsertion F ζ hζ) := by
    apply (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
    exact continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i))
  unfold boundaryAverage
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k:=Set.univ) isCompact_univ
  · exact ((boundaryProduct_continuous R P C f x).comp
      (continuous_fst.mul (hk.comp continuous_snd))).continuousOn
  · intro p k hp hk
    exact False.elim (hk (Set.mem_univ k))

theorem boundaryAverage_rational_unipotent (dk : Measure K) (f : Source) (x : V)
    (y : Fˣ) (a : KPGlobalTorusFunctionData.Adeles F) (g : G F ζ hζ) :
    boundaryAverage R P C dk f x (((KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ a)*g)=boundaryAverage R P C dk f x g := by
  unfold boundaryAverage
  apply integral_congr_ae
  filter_upwards with k
  rw [mul_assoc,boundaryProduct_rational_unipotent]

def boundaryFullAverage (D : Iwasawa F ζ hζ) (dk : Measure K) (f : Source) (x : V) :
    FullOmega F ζ hζ D → ℂ :=
  Quotient.lift (fun g : NormOne F ζ hζ D => boundaryAverage R P C dk f x g.val) (by
    intro a b hab
    apply eqv_eval (v := fun g : NormOne F ζ hζ D => boundaryAverage R P C dk f x g.val) ?_ hab
    rintro a b ⟨y,t,hb⟩
    rw [hb,boundaryAverage_rational_unipotent])

theorem boundaryFullAverage_continuous (D : Iwasawa F ζ hζ)
    (dk : Measure K) [IsFiniteMeasure dk] (f : Source) (x : V) :
    Continuous (boundaryFullAverage R P C D dk f x) :=
  ((boundaryAverage_continuous R P C dk f x).comp continuous_subtype_val).quotient_lift _
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Boundary.SphericalAverages
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open _root_.DedekindZetaZeroFree.KPContSectorArchSphericalFibers renaming mem_KInfinity_iff_stab → mem_KInfinity_iff_stab
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabFullAngularHaar renaming compactSubgroup_eq_origin_stabilizer → compactSubgroup_eq_origin_stabilizer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
local notation "K" => KPMsGreenFlux.K F

theorem spherical_source_compact
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (k : K) :
    (KPContFlatSourceRecipe.flatR F ζ hζ 0 v.val).val
      (g*KPMsGreenFlux.compactInsertion F ζ hζ k) =
    (KPContFlatSourceRecipe.flatR F ζ hζ 0 v.val).val g := by
  rw [KPContFlatSourceRecipe.flatR_zero]
  let a : KPContSectorArchSphericalFibers.KInfinity F := ⟨fun w => (k w).val, by
    apply (mem_KInfinity_iff_stab F _).mpr
    intro i
    rw [← compactSubgroup_eq_origin_stabilizer]
    exact (k (KPCusp.complexPlace F i)).property⟩
  exact v.property.2 g a

theorem boundaryAverage_spherical
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (dk : Measure K) (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (x : Core) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    boundaryAverage R P C dk v.val x g =
      (KPContFlatSourceRecipe.flatR F ζ hζ 0 v.val).val g *
      star (∫k, KPGlobalResidualConstruction.upperConstantTerm F ζ hζ
        (KPWildKernelUpperBound.quotientHaar F) (coreResidue R P C x)
        (g*KPMsGreenFlux.compactInsertion F ζ hζ k) ∂dk) := by
  unfold boundaryAverage boundaryProduct
  simp_rw [spherical_source_compact R U v g]
  rw [integral_const_mul]
  congr 1
  simp only [KPGlobalResidualConstruction.upperConstantTerm, Complex.star_def]
  exact integral_conj
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.ClosedLocalCompactSubgroups
section






noncomputable section

namespace DedekindZetaZeroFree.ThetaForwardQuotientMeasurability.FullSplitProduct.RestrictedDensity

open NumberField IsDedekindDomain
open scoped Classical

theorem isClosed_range_kStar {F : Type} [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (p : HeightOneSpectrum (𝓞 F))
    (hw : ringChar (KPTameCompact.O F p ⧸ KPTameCompact.p F p) ≠ 3) :
    letI := KPLocalChartTopology.translatedTopology F ζ hζ p
      (KPAdelicCoverRestrictedProduct.depth F ζ hζ p)
    IsClosed (Set.range (KPGoodCompactSplitting.kStar F ζ hζ p hw)) := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ p
    (KPAdelicCoverRestrictedProduct.depth F ζ hζ p)
  haveI : T2Space (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr p)) :=
    (KPLocalChartTopology.finite_topological_group F ζ hζ p _
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ p)).1
  exact (KPGoodCompactSplitting.kStar_compact_image F ζ hζ p hw _
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ p)).isClosed

theorem isClosed_bot_localCover {F : Type} [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : KPHilbert.Place F) :
    letI := KPAdelicCoverRestrictedProduct.localTopology F ζ hζ v
    IsClosed ((⊥ : Subgroup (KPLocalCover.CubicGL2Raw F ζ hζ v)) :
      Set (KPLocalCover.CubicGL2Raw F ζ hζ v)) := by
  letI := KPAdelicCoverRestrictedProduct.localTopology F ζ hζ v
  have h1 : IsClosed ({1} : Set (KPLocalCover.CubicGL2Raw F ζ hζ v)) := by
    rcases v with w | p
    · haveI : T2Space (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) :=
        (KPLocalChartTopology.complex_topological_cover F ζ hζ w).1
      exact isClosed_singleton
    · haveI : T2Space (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr p)) :=
        (KPLocalChartTopology.finite_topological_group F ζ hζ p _
          (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ p)).1
      exact isClosed_singleton
  simpa [Subgroup.coe_bot] using h1

end DedekindZetaZeroFree.ThetaForwardQuotientMeasurability.FullSplitProduct.RestrictedDensity

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.IwasawaDoubleAveraging
section








set_option synthInstance.maxHeartbeats 100000
open scoped Classical BigOperators Matrix.Norms.Elementwise ComplexConjugate
open MeasureTheory Complex

noncomputable section
open scoped NumberField Classical Matrix
open NumberField
namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ArchRowFactorization
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def sectionTuple (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ :=
  ⟨fun v => match v with
    | Sum.inl w => KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (Matrix.GeneralLinearGroup.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (r w))
    | Sum.inr _ => 1,
    Filter.Eventually.of_forall (by
      intro v; cases v <;> simp [KPAdelicCoverRestrictedProduct.compact])⟩

private theorem tuple_prod (a : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (ha : ∀ q, a (Sum.inr q) = 1) :
    a = ((Finset.univ : Finset (InfinitePlace F)).toList.map
      (fun w => KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ (Sum.inl w)
        (a (Sum.inl w)))).prod := by
  apply RestrictedProduct.ext
  intro v
  change a v = (RestrictedProduct.evalMonoidHom _ v) _
  rw [map_list_prod, List.map_map]
  cases v with
  | inl w =>
    simp only [Function.comp_def, KPAdelicCoverRestrictedProduct.localToRestricted,
      RestrictedProduct.mulSingleMonoidHom_apply]
    simp only [RestrictedProduct.evalMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply]
    have he : (fun x : InfinitePlace F => Pi.mulSingle (Sum.inl x) (a (Sum.inl x)) (Sum.inl w)) =
        fun x => if x = w then a (Sum.inl w) else 1 := by
      funext x
      by_cases h : x = w
      · subst x; simp
      · simp [Pi.mulSingle_apply, Sum.inl_injective.ne h, h]
    rw [he]
    rw [List.prod_map_eq_pow_single w _ (by intro x hx _; simp [hx])]
    rw [List.nodup_iff_count_le_one.mp (Finset.nodup_toList _) w |>.antisymm
      (Nat.succ_le_of_lt (List.count_pos_iff.mpr (by simp)))]
    simp
  | inr q =>
    simp [ha, KPAdelicCoverRestrictedProduct.localToRestricted, Function.comp_def,
      RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_apply]

private theorem sectionTuple_insertion
    (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (sectionTuple F ζ hζ r)) =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (r w)) := by
  rw [tuple_prod F ζ hζ (sectionTuple F ζ hζ r) (by intro q; rfl)]
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro w hw
  obtain ⟨j, hj, hjf⟩ := KPAdelicCoverRestrictedProduct.local_pgl_injection F ζ hζ (Sum.inl w)
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl w)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inl w) (Matrix.GeneralLinearGroup.map e.symm.toRingHom (r w)))) =
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl w)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inl w) (Matrix.GeneralLinearGroup.map e.symm.toRingHom (Matrix.ProjGenLinGroup.mk (r w)).out)))
  rw [← hjf.2, ← hjf.2]
  apply congrArg j
  let f : Matrix.GeneralLinearGroup (Fin 2) ℂ →* KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inl w) :=
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)).comp
      { toFun := fun g => KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
          (Matrix.GeneralLinearGroup.map e.symm.toRingHom g)
        map_one' := by simp [KPLocalCover.sectionMap]; rfl
        map_mul' := by
          intro g h
          change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ _
          congr 1
          · simp
          · simp [KPLocalChartTopology.complex_sigmaTwo_eq_one] }
  have hf : f.comp (Matrix.GeneralLinearGroup.scalar (Fin 2)) = 1 := by
    ext u
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨Units.map e.symm.toRingHom u, ?_⟩
    simp [f, KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift,
      KPScalarSplitCentral.scalarMatrix, Matrix.GeneralLinearGroup.map_scalar]
  have he := Matrix.ProjGenLinGroup.lift_mk hf (r w)
  have he' := Matrix.ProjGenLinGroup.lift_mk hf (Matrix.ProjGenLinGroup.mk (r w)).out
  rw [show Matrix.ProjGenLinGroup.mk (Matrix.ProjGenLinGroup.mk (r w)).out = Matrix.ProjGenLinGroup.mk (r w) from Quotient.out_eq _] at he'
  exact he.symm.trans he'

private lemma gl_map_d {K L : Type*} [Field K] [Field L] (φ : K →+* L) (u v : Kˣ) :
    Matrix.GeneralLinearGroup.map φ (KubotaRankTwo.d K u v) =
      KubotaRankTwo.d L (Units.map φ u) (Units.map φ v) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KubotaRankTwo.d, Matrix.GeneralLinearGroup.map_apply, Units.coe_map]

private lemma gl_map_n {K L : Type*} [Field K] [Field L] (φ : K →+* L) (t : K) :
    Matrix.GeneralLinearGroup.map φ (KubotaRankTwo.n K t) = KubotaRankTwo.n L (φ t) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KubotaRankTwo.n, Matrix.GeneralLinearGroup.map_apply]

private lemma archDiagonalTuple_eq_sectionTuple (u : InfinitePlace F → ℂˣ) :
    KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun w => (u w : ℂ)) =
      sectionTuple F ζ hζ (fun w => KubotaRankTwo.d ℂ (u w) 1) := by
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inl w =>
    change KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w))
          (if h : ((u w : ℂˣ) : ℂ) = 0 then 1
            else Units.mk0 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ w)).symm ((u w : ℂˣ) : ℂ)) _) 1)
      = KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
          (Matrix.GeneralLinearGroup.map
            (InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom
            (KubotaRankTwo.d ℂ (u w) 1))
    simp only [Units.ne_zero, ↓reduceDIte, gl_map_d]
    congr 1
    apply Units.ext
    simp [Units.coe_map]
  | inr q => rfl

private theorem archDiagonalLift_eq_insertion (u : InfinitePlace F → ℂˣ) :
    KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (u w : ℂ)) =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (u w) 1)) := by
  unfold KPGlobalTorusFunctionData.archDiagonalLift
  rw [archDiagonalTuple_eq_sectionTuple F ζ hζ u, sectionTuple_insertion]

 def adeleOfArch (c : InfinitePlace F → ℂ) : KPGlobalTorusFunctionData.Adeles F :=
  ((fun w => (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm (c w)), 0)

private theorem rootTuple_eq_sectionTuple (c : InfinitePlace F → ℂ) :
    KPGlobalTorusFunctionData.rootTuple F ζ hζ (adeleOfArch F ζ hζ c) =
      sectionTuple F ζ hζ (fun w => KubotaRankTwo.n ℂ (c w)) := by
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inl w =>
    change KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (KubotaRankTwo.n (KPHilbert.Completion F (Sum.inl w))
          ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm (c w)))
      = KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
          (Matrix.GeneralLinearGroup.map
            (InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom
            (KubotaRankTwo.n ℂ (c w)))
    rw [gl_map_n]
    rfl
  | inr q =>
    change KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) 0 = 1
    simp

private theorem N_eq_insertion (c : InfinitePlace F → ℂ) :
    KPGlobalTorusFunctionData.N F ζ hζ (adeleOfArch F ζ hζ c) =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n ℂ (c w))) := by
  unfold KPGlobalTorusFunctionData.N
  rw [rootTuple_eq_sectionTuple F ζ hζ c, sectionTuple_insertion]

 def archDen (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2
 def archS (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := Real.sqrt (archDen A)

 lemma archDen_pos (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) : 0 < archDen A := by
  unfold archDen
  have h : A 1 0 ≠ 0 ∨ A 1 1 ≠ 0 := by
    by_contra hc; push Not at hc
    exact hA (by rw [Matrix.det_fin_two]; simp [hc.1, hc.2])
  rcases h with h | h
  · nlinarith [norm_pos_iff.mpr h, sq_nonneg ‖A 1 1‖, sq_nonneg ‖A 1 0‖]
  · nlinarith [norm_pos_iff.mpr h, sq_nonneg ‖A 1 1‖, sq_nonneg ‖A 1 0‖]

private lemma archS_sq (A : Matrix (Fin 2) (Fin 2) ℂ) : archS A ^ 2 = archDen A :=
  Real.sq_sqrt (by unfold archDen; positivity)

private lemma archS_pos (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) : 0 < archS A :=
  Real.sqrt_pos.mpr (archDen_pos A hA)

 def archK (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star (A 1 1) / ((archS A : ℝ) : ℂ), -star (A 1 0) / ((archS A : ℝ) : ℂ);
     A 1 0 / ((archS A : ℝ) : ℂ), A 1 1 / ((archS A : ℝ) : ℂ)]
 def archY (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) : ℂˣ :=
  Units.mk0 (A.det / ((archDen A : ℝ) : ℂ))
    (div_ne_zero hA (by
      simp only [ne_eq, Complex.ofReal_eq_zero]
      exact ne_of_gt (archDen_pos A hA)))
 def archX (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (A 0 0 * star (A 1 0) + A 0 1 * star (A 1 1)) / A.det

private lemma archK_mul_star (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    archK A * star (archK A) = 1 := by
  have hspos : 0 < archS A := archS_pos A hA
  have hs : ((archS A : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt hspos
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [archK, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      star_div₀, star_inv₀, star_star, Complex.conj_ofReal, Complex.mul_conj',
      Complex.conj_mul', ← Complex.ofReal_add, ← Complex.ofReal_pow,
      archS_sq, archDen, Complex.ofReal_inj]
  · rw [abs_of_pos hspos]; field_simp; rw [archS_sq]; unfold archDen; ring
  · ring
  · ring
  · rw [abs_of_pos hspos]; field_simp; rw [archS_sq]; unfold archDen; ring

private lemma archK_det (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    (archK A).det = 1 := by
  have hspos : 0 < archS A := archS_pos A hA
  have hs : ((archS A : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt hspos
  rw [Matrix.det_fin_two]
  simp only [archK, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one]
  field_simp
  rw [Complex.star_def]
  rw [Complex.conj_mul', Complex.conj_mul']
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
  rw [sub_neg_eq_add, ← Complex.ofReal_add, Complex.ofReal_inj, archS_sq]
  unfold archDen
  ring

private lemma archK_mem (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    archK A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  exact ⟨Matrix.mem_unitaryGroup_iff.mpr (archK_mul_star A hA), archK_det A hA⟩

end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ArchRowFactorization

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ArchRowFactorization
open scoped Matrix

private lemma archY_norm (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    ‖(archY A hA : ℂ)‖ = ‖A.det‖ / archDen A := by
  rw [archY, Units.val_mk0, norm_div, Complex.norm_of_nonneg (le_of_lt (archDen_pos A hA))]

private lemma archY_archX_left (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    (archY A hA : ℂ) * (star (A 1 1) + archX A * A 1 0) = A 0 0 := by
  have hden : ((archDen A : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt (archDen_pos A hA)
  rw [archY, archX, Units.val_mk0]
  field_simp
  rw [Matrix.det_fin_two, Complex.star_def]
  ring_nf
  rw [mul_assoc, Complex.mul_conj', mul_assoc, Complex.mul_conj']
  rw [← mul_add, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  rw [show ‖A 1 1‖ ^ 2 + ‖A 1 0‖ ^ 2 = archDen A by unfold archDen; ring]

end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ArchRowFactorization

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ArchRowFactorization
open scoped Matrix

private lemma archY_archX_right (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    (archY A hA : ℂ) * (-star (A 1 0) + archX A * A 1 1) = A 0 1 := by
  have hden : ((archDen A : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt (archDen_pos A hA)
  rw [archY, archX, Units.val_mk0]
  field_simp
  rw [Matrix.det_fin_two, Complex.star_def]
  ring_nf
  rw [mul_comm (A 1 1) (A 0 1), mul_assoc, mul_assoc, Complex.mul_conj',
    Complex.mul_conj']
  rw [← mul_add, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  rw [show ‖A 1 1‖ ^ 2 + ‖A 1 0‖ ^ 2 = archDen A by unfold archDen; ring]

end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ArchRowFactorization

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ArchRowFactorization
open scoped Matrix

private lemma arch_matrix_identity (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    (KubotaRankTwo.d ℂ (archY A hA) 1 : Matrix (Fin 2) (Fin 2) ℂ) *
      (KubotaRankTwo.n ℂ (archX A) : Matrix (Fin 2) (Fin 2) ℂ) * archK A =
      Matrix.scalar (Fin 2) (((archS A : ℝ) : ℂ)⁻¹) * A := by
  have hspos : 0 < archS A := archS_pos A hA
  have hs : ((archS A : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt hspos
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [archK, KubotaRankTwo.d, KubotaRankTwo.n, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
      Matrix.cons_val_fin_one]
  · rw [← archY_archX_left A hA]; field_simp; rw [Complex.star_def]
  · rw [← archY_archX_right A hA]; field_simp; rw [Complex.star_def]
  · field_simp
  · field_simp

end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ArchRowFactorization

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ArchRowFactorization
open scoped Matrix
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem archimedean_factorization
    (a : PGLComplex.AdelicSlicesRaw.ArchGroup F) :
    ∃ (y : InfinitePlace F → ℂˣ)
      (x : KPGlobalTorusFunctionData.Adeles F)
      (u : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2),
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a =
        (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (y w : ℂ)) *
          KPGlobalTorusFunctionData.N F ζ hζ x) *
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
          (fun w => Matrix.ProjGenLinGroup.mk
            (KPCplxCharacterHaar.complexSU2Embedding (u w))) ∧
      ∀ w : InfinitePlace F, ‖(y w : ℂ)‖ =
        ‖((a w).out : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
          (‖(a w).out 1 0‖ ^ 2 + ‖(a w).out 1 1‖ ^ 2) := by
  classical
  let Aw : InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ :=
    fun w => ((a w).out : Matrix (Fin 2) (Fin 2) ℂ)
  have hAw : ∀ w, (Aw w).det ≠ 0 :=
    fun w => Matrix.GeneralLinearGroup.det_ne_zero (a w).out
  obtain ⟨ih, hih⟩ := RepresentationTheory.ArchFiniteSplitting.insertion_hom F ζ hζ
  have hhom (g h : PGLComplex.AdelicSlicesRaw.ArchGroup F) :
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (g * h) =
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ g *
          PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ h := by
    change RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ _ =
      RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ _ * RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ _
    rw [← hih, ← hih, ← hih]
    exact map_mul ih g h
  refine ⟨fun w => archY (Aw w) (hAw w),
    adeleOfArch F ζ hζ (fun w => archX (Aw w)),
    fun w => ⟨archK (Aw w), archK_mem (Aw w) (hAw w)⟩, ?_, ?_⟩
  · have key : (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
          (fun w => (archY (Aw w) (hAw w) : ℂ)) *
        KPGlobalTorusFunctionData.N F ζ hζ (adeleOfArch F ζ hζ (fun w => archX (Aw w)))) *
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
          (fun w => Matrix.ProjGenLinGroup.mk
            (KPCplxCharacterHaar.complexSU2Embedding
              (⟨archK (Aw w), archK_mem (Aw w) (hAw w)⟩))) =
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a := by
      rw [archDiagonalLift_eq_insertion F ζ hζ (fun w => archY (Aw w) (hAw w)),
        N_eq_insertion F ζ hζ (fun w => archX (Aw w))]
      rw [← hhom, ← hhom]
      congr 1
      funext w
      simp only [Pi.mul_apply]
      rw [← map_mul, ← map_mul]
      have hGL : (KubotaRankTwo.d ℂ (archY (Aw w) (hAw w)) 1 *
            KubotaRankTwo.n ℂ (archX (Aw w)) *
            KPCplxCharacterHaar.complexSU2Embedding
              (⟨archK (Aw w), archK_mem (Aw w) (hAw w)⟩)) =
          Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.mk0 (((archS (Aw w) : ℝ) : ℂ)⁻¹) (by
              simp only [ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
              exact ne_of_gt (archS_pos (Aw w) (hAw w)))) * (a w).out := by
        apply Units.ext
        simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
        exact arch_matrix_identity (Aw w) (hAw w)
      rw [hGL, map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul]
      exact Quotient.out_eq (a w)
    exact key.symm
  · intro w
    rw [archY_norm]
    rfl

end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ArchRowFactorization

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ArchRowFactorization
open scoped NumberField Classical Matrix
open NumberField
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
 def diagonalUnit (x : ℂ) : ℂˣ := if h : x = 0 then 1 else Units.mk0 x h

def leftMatrix (x : Fin 3 → ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  KPStandardLocalRootLifts.lowerN ℂ (x 0) * KubotaRankTwo.d ℂ (diagonalUnit (x 1)) 1 *
    KubotaRankTwo.n ℂ (x 2)

 def complexSectionHom (w : InfinitePlace F) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ →* KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) where
  toFun r := KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
    (Matrix.GeneralLinearGroup.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom r)
  map_one' := by simp [KPLocalCover.sectionMap]; rfl
  map_mul' := by
    intro r s
    change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ _
    congr 1
    · simp
    · simp [KPLocalChartTopology.complex_sigmaTwo_eq_one]

private theorem mapped_diagonalUnit (w : InfinitePlace F) (x : ℂ) :
    Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (diagonalUnit x) =
      (if h : x = 0 then (1 : (w.Completion)ˣ) else Units.mk0
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm x)
        (by
          intro hx
          apply h
          simpa using congrArg (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)) hx)) := by
  by_cases hx : x = 0
  · simp [diagonalUnit, hx]
  · simp only [diagonalUnit, hx, ↓reduceDIte]
    apply Units.ext; rfl

private theorem sectionTuple_left (x : KPGlobalTorusBorelNormTwistTransport.GroupArch F) :
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
          (sectionTuple F ζ hζ (fun w => leftMatrix (x w)))) =
      KPGlobalTorusBorelNormTwistTransport.groupArchChart F ζ hζ x := by
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q => rfl
  | inl w =>
    change complexSectionHom F ζ hζ w (leftMatrix (x w)) = _
    simp only [leftMatrix, map_mul]
    congr 1
    · congr 1
      · simp [complexSectionHom, KPStandardLocalRootLifts.LowerN, KPLocalCover.sectionMap]
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map, KPStandardLocalRootLifts.lowerN]
      · simp [complexSectionHom, KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
        rw [← mapped_diagonalUnit F ζ hζ w (x w 1)]
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]
    · simp [complexSectionHom, KPStandardLocalRootLifts.N, KPLocalCover.sectionMap]
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]

theorem groupArchChart_eq_archimedeanInsertion
    (x : KPGlobalTorusBorelNormTwistTransport.GroupArch F) :
    KPGlobalTorusBorelNormTwistTransport.groupArchChart F ζ hζ x =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (leftMatrix (x w))) := by
  rw [← sectionTuple_left F ζ hζ, sectionTuple_insertion]

theorem leftMatrix_val (x : Fin 3 → ℂ) (hx : x 1 ≠ 0) :
    (leftMatrix x).val = !![x 1, x 1*x 2; x 0*x 1, 1+x 0*x 1*x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftMatrix, diagonalUnit, hx,
    KPStandardLocalRootLifts.lowerN, Matrix.mul_apply, Fin.sum_univ_two]
  ring

end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.ArchRowFactorization
noncomputable section
open scoped Classical NumberField NNReal
namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.NormContinuity
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPAdelicCoverRestrictedProduct

theorem fullCusp_isClosed_ordinaryBorel :
    IsClosed (KPGlobalTorusFunctionData.ordinaryBorel F : Set (AdelicPGL2 F)) := by
  letI : IsTopologicalGroup (AdelicGL2 F) := inferInstance
  rw [← (QuotientGroup.isQuotientMap_mk (scalarSubgroup F)).isClosed_preimage]
  have he : (QuotientGroup.mk (s := scalarSubgroup F)) ⁻¹'
      (KPGlobalTorusFunctionData.ordinaryBorel F : Set (AdelicPGL2 F)) =
      {A : AdelicGL2 F | A 1 0 = 0} := by
    ext A
    constructor
    · rintro ⟨B,hB,h10⟩
      have hm := QuotientGroup.eq.mp hB
      obtain ⟨z,hz⟩ := hm
      have he : A = B * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
        change Matrix.GeneralLinearGroup.scalar (Fin 2) z = B⁻¹ * A at hz
        rw [hz]
        group
      rw [he]
      simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.scalar, h10]
    · intro h
      exact ⟨A,rfl,h⟩
  rw [he]
  exact isClosed_eq (by fun_prop) continuous_const
theorem fullCusp_isClosed_borel :
    IsClosed (KPGlobalTorusFunctionData.borel F ζ hζ : Set (KPGlobalTorusFunctionData.G F ζ hζ)) := by
  exact (fullCusp_isClosed_ordinaryBorel F).preimage
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous

theorem fullCusp_iwasawaNorm_continuous_of_borel
    (D : KPGlobalTorusBorelNormTwistTransport.IwasawaData F ζ hζ)
    (hcont : ContinuousOn (fun g =>
      (((KPGlobalTorusBorelNormTwistTransport.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)))
      (KPGlobalTorusFunctionData.borel F ζ hζ : Set _)) :
    Continuous (fun g =>
      (((KPGlobalTorusBorelNormTwistTransport.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ))) := by
  letI : IsTopologicalGroup (KPGlobalTorusFunctionData.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let raw : KPGlobalTorusBorelNormTwistTransport.IwasawaData F ζ hζ :=
    { K := D.K, compact := D.compact, decomposition := D.decomposition, overlap := D.overlap }
  apply DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.continuous_of_closed_compact_factor (fullCusp_isClosed_borel F ζ hζ) D.compact
  · intro g
    obtain ⟨t,x,k,hg⟩ := D.decomposition g
    refine ⟨t.val * KPGlobalTorusFunctionData.N F ζ hζ x, ?_, k.val, k.property, hg⟩
    have ht : t.val ∈ KPGlobalTorusFunctionData.borel F ζ hζ := by
      obtain ⟨A,hA,h10,h01⟩ := t.property
      exact ⟨A,hA,h10⟩
    apply Subgroup.mul_mem _ ht
    refine ⟨KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
      (KPGlobalTorusFunctionData.rootTuple F ζ hζ x), rfl, ?_⟩
    apply Prod.ext
    · funext w
      simp [KPAdelicCoverRestrictedProduct.restrictedProjection,
        KPAdelicCoverRestrictedProduct.matrixValue, KPAdelicCoverRestrictedProduct.matrixEntry,
        KPGlobalTorusFunctionData.rootTuple, KPStandardLocalRootLifts.N]
      rfl
    · apply RestrictedProduct.ext
      intro q
      simp [KPAdelicCoverRestrictedProduct.restrictedProjection,
        KPAdelicCoverRestrictedProduct.matrixValue, KPAdelicCoverRestrictedProduct.matrixEntry,
        KPGlobalTorusFunctionData.rootTuple, KPStandardLocalRootLifts.N]
      rfl
  · intro b hb k hk
    obtain ⟨t,x,hb⟩ := KPGlobalTorusBorelNormTwistTransport.actual_borel_factorization F ζ hζ ⟨b,hb⟩
    change b = t.val * KPGlobalTorusFunctionData.N F ζ hζ x at hb
    rw [hb]
    have hk' := KPGlobalTorusBorelNormTwistTransport.iwasawaNorm_formula F ζ hζ raw t x ⟨k,hk⟩
    have h1 := KPGlobalTorusBorelNormTwistTransport.iwasawaNorm_formula F ζ hζ raw t x 1
    simp only [OneMemClass.coe_one, mul_one] at h1
    change KPGlobalTorusBorelNormTwistTransport.iwasawaNorm F ζ hζ D
      (t.val * KPGlobalTorusFunctionData.N F ζ hζ x * k) = _ at hk'
    change KPGlobalTorusBorelNormTwistTransport.iwasawaNorm F ζ hζ D
      (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) = _ at h1
    rw [hk',h1]
  · exact hcont

end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.NormContinuity

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField NNReal
namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.NormContinuity
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPAdelicCoverRestrictedProduct
open KPGlobalTorusBorelNormTwistTransport

private theorem upperRatio_det (A : AdelicGL2 F) (h : A 1 0 = 0) :
    iwasawaUpperRatio F A h = (iwasawaUpperUnits F A h).1.unit ^ 2 * (Matrix.GeneralLinearGroup.det A)⁻¹ ∧
    (iwasawaUpperRatio F A h)⁻¹ = (iwasawaUpperUnits F A h).2.unit ^ 2 * (Matrix.GeneralLinearGroup.det A)⁻¹ := by
  have hd : Matrix.GeneralLinearGroup.det A =
      (iwasawaUpperUnits F A h).1.unit * (iwasawaUpperUnits F A h).2.unit := by
    apply Units.ext
    change (A : Matrix (Fin 2) (Fin 2) (Adeles F)).det = _
    simp [Matrix.det_fin_two, h, IsUnit.unit_spec]
  rw [hd]
  unfold iwasawaUpperRatio
  constructor <;> simp [pow_two, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

private theorem upperRatio_continuous :
    Continuous (fun A : {A : AdelicGL2 F | A 1 0 = 0} => iwasawaUpperRatio F A.val A.property) := by
  apply Units.continuous_iff.mpr
  have hc (i j : Fin 2) : Continuous (fun A : {A : AdelicGL2 F | A 1 0 = 0} => A.val i j) :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  have hd : Continuous (fun A : {A : AdelicGL2 F | A 1 0 = 0} =>
      ((Matrix.GeneralLinearGroup.det A.val)⁻¹ : (Adeles F)ˣ).val) := by
    exact Units.continuous_coe_inv.comp (Matrix.GeneralLinearGroup.continuous_det.comp continuous_subtype_val)
  constructor
  · have he : (fun A : {A : AdelicGL2 F | A 1 0 = 0} =>
        (iwasawaUpperRatio F A.val A.property).val) =
        fun A => (A.val 0 0)^2 * ((Matrix.GeneralLinearGroup.det A.val)⁻¹ : (Adeles F)ˣ).val := by
      funext A
      rw [(upperRatio_det F A.val A.property).1]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    change Continuous (fun A : {A : AdelicGL2 F | A 1 0 = 0} => (iwasawaUpperRatio F A.val A.property).val)
    rw [he]
    exact (hc 0 0).pow 2 |>.mul hd
  · have he : (fun A : {A : AdelicGL2 F | A 1 0 = 0} =>
        ((iwasawaUpperRatio F A.val A.property)⁻¹).val) =
        fun A => (A.val 1 1)^2 * ((Matrix.GeneralLinearGroup.det A.val)⁻¹ : (Adeles F)ˣ).val := by
      funext A
      rw [(upperRatio_det F A.val A.property).2]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    rw [he]
    exact (hc 1 1).pow 2 |>.mul hd

 def ordinaryUpperRatio (b : KPGlobalTorusFunctionData.ordinaryBorel F) : (Adeles F)ˣ :=
  iwasawaUpperRatio F (Classical.choose b.property) (Classical.choose_spec b.property).2

private theorem ordinaryUpperRatio_formula (b : KPGlobalTorusFunctionData.ordinaryBorel F)
    (A : AdelicGL2 F) (hA : QuotientGroup.mk' (scalarSubgroup F) A = b.val) (h : A 1 0 = 0) :
    ordinaryUpperRatio F b = iwasawaUpperRatio F A h := by
  apply iwasawaUpperRatio_scalar
  exact (Classical.choose_spec b.property).1.trans hA.symm

private theorem upper_preimage_zero (A : AdelicGL2 F)
    (h : QuotientGroup.mk' (scalarSubgroup F) A ∈ KPGlobalTorusFunctionData.ordinaryBorel F) :
    A 1 0 = 0 := by
  obtain ⟨B,hB,h10⟩ := h
  have hm := QuotientGroup.eq.mp hB
  obtain ⟨z,hz⟩ := hm
  have he : A = B * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
    change Matrix.GeneralLinearGroup.scalar (Fin 2) z = B⁻¹ * A at hz
    rw [hz]; group
  rw [he]
  simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.scalar, h10]

private theorem ordinaryUpperRatio_continuous : Continuous (ordinaryUpperRatio F) := by
  let q : AdelicGL2 F → AdelicPGL2 F := QuotientGroup.mk' (scalarSubgroup F)
  let S : Set (AdelicPGL2 F) := KPGlobalTorusFunctionData.ordinaryBorel F
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk (N := scalarSubgroup F)
  apply (hq.restrictPreimage S).isQuotientMap.continuous_iff.mpr
  let u : (q ⁻¹' S) → {A : AdelicGL2 F | A 1 0 = 0} :=
    fun A => ⟨A.val, upper_preimage_zero F A.val A.property⟩
  have he : (ordinaryUpperRatio F) ∘ S.restrictPreimage q =
      (fun A : {A : AdelicGL2 F | A 1 0 = 0} => iwasawaUpperRatio F A.val A.property) ∘ u := by
    funext A
    exact ordinaryUpperRatio_formula F _ _ rfl (u A).property
  rw [he]
  exact (upperRatio_continuous F).comp (continuous_subtype_val.subtype_mk _)

private theorem fullCusp_ideleAbs_continuous : Continuous (KPGlobalTorusFunctionData.ideleAbs F) := by
  have hfinite : Continuous (FiniteIdeleGroup.absoluteNorm (K := F)) := by
    apply continuous_of_continuousAt_one
    apply (continuousAt_const (y := (1 : ℝ≥0ˣ))).congr_of_eventuallyEq
    have ho : IsOpen (FiniteIdeleGroup.integralSubgroup (K := F) : Set (FiniteIdeleGroup F)) := by
      simpa only [Finset.coe_empty, FiniteIdeleGroup.supportedAt_empty] using
        (FiniteIdeleGroup.isOpen_supportedAt (K := F) ∅)
    filter_upwards [ho.mem_nhds (Subgroup.one_mem _)] with a ha
    exact IdeleGroup.finite_absoluteNorm_eq_one_of_integral a ha
  have hidele : Continuous (IdeleGroup.absoluteNorm (K := F)) :=
    (hfinite.comp continuous_snd).mul
      ((InfiniteIdeleGroup.continuous_archimedeanNorm.comp continuous_fst).inv)
  exact (hidele.comp (IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm.continuous).inv

theorem fullCusp_iwasawaNorm_continuousOn_borel
    (D : KPGlobalTorusBorelNormTwistTransport.IwasawaData F ζ hζ) :
    ContinuousOn (fun g =>
      (((KPGlobalTorusBorelNormTwistTransport.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)))
      (KPGlobalTorusFunctionData.borel F ζ hζ : Set _) := by
  apply continuousOn_iff_continuous_restrict.mpr
  let proj : KPGlobalTorusFunctionData.borel F ζ hζ → KPGlobalTorusFunctionData.ordinaryBorel F :=
    fun b => ⟨pglProjection F ζ hζ b.val, b.property⟩
  have hp : Continuous proj :=
    ((adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous.comp
      continuous_subtype_val).subtype_mk _
  have he : (KPGlobalTorusFunctionData.borel F ζ hζ : Set _).domRestrict (fun g =>
      (((KPGlobalTorusBorelNormTwistTransport.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ))) =
      fun b => (((KPGlobalTorusFunctionData.ideleAbs F (ordinaryUpperRatio F (proj b)) : ℝ≥0) : ℝ)) := by
    funext b
    obtain ⟨t,x,hb⟩ := actual_borel_factorization F ζ hζ b
    obtain ⟨B,hB,h10⟩ := b.property
    have hr := iwasawaUpperRatio_torus_root F ζ hζ t x B h10 (hB.trans (congrArg (pglProjection F ζ hζ) hb))
    have hf := KPGlobalTorusBorelNormTwistTransport.iwasawaNorm_formula F ζ hζ D t x 1
    simp only [OneMemClass.coe_one, mul_one] at hf
    change (((KPGlobalTorusBorelNormTwistTransport.iwasawaNorm F ζ hζ D b.val : ℝ≥0) : ℝ)) = _
    rw [hb, hf, ordinaryUpperRatio_formula F (proj b) B hB h10, hr]
    rfl
  rw [he]
  exact NNReal.continuous_coe.comp (Units.continuous_val.comp
    ((fullCusp_ideleAbs_continuous F).comp ((ordinaryUpperRatio_continuous F).comp hp)))

theorem fullCusp_iwasawaNorm_continuous
    (D : KPGlobalTorusBorelNormTwistTransport.IwasawaData F ζ hζ) :
    Continuous (fun g =>
      (((KPGlobalTorusBorelNormTwistTransport.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ))) :=
  fullCusp_iwasawaNorm_continuous_of_borel F ζ hζ D
    (fullCusp_iwasawaNorm_continuousOn_borel F ζ hζ D)

end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.NormContinuity
open scoped NumberField Classical NNReal BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.DoubleAverage
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPGlobalTorusBorelNormTwistTransport
abbrev ArchCompact := InfinitePlace F → KPCplxCharacterHaar.ComplexSU2
 local instance su_compact : CompactSpace KPCplxCharacterHaar.ComplexSU2 := by
  apply isCompact_iff_compactSpace.mp
  exact (show IsCompact (KPCplxCharacterHaar.ComplexSU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) from by
    convert KPCplxCharacterHaar.complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
 local instance su_group : IsTopologicalGroup KPCplxCharacterHaar.ComplexSU2 where
  continuous_mul := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd) |>.subtype_mk _
  continuous_inv := (continuous_star.comp continuous_subtype_val).subtype_mk _
 local instance archCompactMeas : MeasurableSpace (ArchCompact F) := borel _
 local instance archCompactBorel : BorelSpace (ArchCompact F) := ⟨rfl⟩
 local instance coverGroup : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1

def compactInsert (k : ArchCompact F) : G F ζ hζ :=
  PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
    (fun w => Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (k w)))

lemma compactInsert_continuous : Continuous (compactInsert F ζ hζ) := by
  apply (RepresentationTheory.ArchFiniteSplitting.splitting_maps_continuous F ζ hζ).1.comp
  apply continuous_pi
  intro w
  apply QuotientGroup.continuous_mk.comp
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_subtype_val.comp (continuous_apply w)
  · rw [show (fun k : ArchCompact F => (KPCplxCharacterHaar.complexSU2Embedding (k w))⁻¹.val) =
      (fun k => (k w)⁻¹.val) by funext k; rw [← map_inv]; rfl]
    exact continuous_subtype_val.comp ((continuous_apply w).inv)

lemma compactInsert_mul (k l : ArchCompact F) :
    compactInsert F ζ hζ (k * l) = compactInsert F ζ hζ k * compactInsert F ζ hζ l := by
  obtain ⟨ih, hih⟩ := RepresentationTheory.ArchFiniteSplitting.insertion_hom F ζ hζ
  unfold compactInsert
  change RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ _ =
    RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ _ * RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ _
  rw [← hih, ← hih, ← hih, ← map_mul]
  congr 1
  funext w
  simp only [Pi.mul_apply, map_mul]

def firstAverage (D : IwasawaData F ζ hζ) (g : G F ζ hζ) : ℝ :=
  ∫ k : ArchCompact F,
    (((iwasawaNorm F ζ hζ D (g * compactInsert F ζ hζ k) : ℝ≥0) : ℝ)).rpow (-(1:ℝ)/2) ∂Measure.haar

lemma firstAverage_compactInsert (D : IwasawaData F ζ hζ) (g : G F ζ hζ)
    (k : ArchCompact F) :
    firstAverage F ζ hζ D (g * compactInsert F ζ hζ k) = firstAverage F ζ hζ D g := by
  unfold firstAverage
  have he : (fun l : ArchCompact F =>
    (((iwasawaNorm F ζ hζ D ((g * compactInsert F ζ hζ k) * compactInsert F ζ hζ l) : ℝ≥0) : ℝ)).rpow (-(1:ℝ)/2)) =
    (fun l : ArchCompact F =>
    (((iwasawaNorm F ζ hζ D (g * compactInsert F ζ hζ (k * l)) : ℝ≥0) : ℝ)).rpow (-(1:ℝ)/2)) := by
    funext l
    rw [compactInsert_mul, mul_assoc]
  rw [he]
  exact integral_mul_left_eq_self (μ := (Measure.haar : Measure (ArchCompact F))) (fun l : ArchCompact F => (((iwasawaNorm F ζ hζ D (g * compactInsert F ζ hζ l) : ℝ≥0) : ℝ)).rpow (-(1:ℝ)/2)) k

lemma firstAverage_borel (D : IwasawaData F ζ hζ) (t : E F ζ hζ)
    (x : KPGlobalTorusFunctionData.Adeles F) (g : G F ζ hζ) :
    firstAverage F ζ hζ D ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)).rpow (-(1:ℝ)/2) *
        firstAverage F ζ hζ D g := by
  unfold firstAverage
  have he : ∀ k : ArchCompact F,
    (((iwasawaNorm F ζ hζ D (((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) * compactInsert F ζ hζ k) : ℝ≥0) : ℝ)).rpow (-(1:ℝ)/2) =
    (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)).rpow (-(1:ℝ)/2) *
    (((iwasawaNorm F ζ hζ D (g * compactInsert F ζ hζ k) : ℝ≥0) : ℝ)).rpow (-(1:ℝ)/2) := by
    intro k
    rw [mul_assoc, iwasawaNorm_borel_mul, Units.val_mul, NNReal.coe_mul]
    simp only [Real.rpow_eq_pow]
    apply Real.mul_rpow
    all_goals positivity
  simp_rw [he]
  rw [integral_const_mul]

lemma firstAverage_pos (D : IwasawaData F ζ hζ) (g : G F ζ hζ)
    (hcont : Continuous (fun g => (((iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)))) :
    0 < firstAverage F ζ hζ D g := by
  let v (k : ArchCompact F) : ℝ :=
    (((iwasawaNorm F ζ hζ D (g * compactInsert F ζ hζ k) : ℝ≥0) : ℝ)).rpow (-(1:ℝ)/2)
  have hp (k : ArchCompact F) : 0 < v k := by
    dsimp only [v]
    simp only [Real.rpow_eq_pow]
    apply Real.rpow_pos_of_pos
    exact_mod_cast pos_iff_ne_zero.mpr (Units.ne_zero _)
  have hc : Continuous v := by
    dsimp only [v]
    simp only [Real.rpow_eq_pow]
    apply Continuous.rpow_const
    · exact hcont.comp (continuous_const.mul (compactInsert_continuous F ζ hζ))
    · intro k
      left
      exact_mod_cast (Units.ne_zero (iwasawaNorm F ζ hζ D (g * compactInsert F ζ hζ k)))
  apply (integral_pos_iff_support_of_nonneg
    (μ := (Measure.haar : Measure (ArchCompact F))) (fun k => (hp k).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
  have he : Function.support v = Set.univ := by
    ext k
    simp [Function.mem_support, ne_of_gt (hp k)]
  rw [he]
  exact isOpen_univ.measure_pos _ Set.univ_nonempty

lemma firstAverage_continuous (D : IwasawaData F ζ hζ)
    (hcont : Continuous (fun g => (((iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)))) :
    Continuous (firstAverage F ζ hζ D) := by
  letI : SecondCountableTopology (G F ζ hζ) := ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI : LocallyCompactSpace (G F ζ hζ) := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  unfold firstAverage
  simp only [Real.rpow_eq_pow]
  have hc : Continuous (fun p : G F ζ hζ × ArchCompact F =>
      (((iwasawaNorm F ζ hζ D (p.1 * compactInsert F ζ hζ p.2) : ℝ≥0) : ℝ)) ^ (-(1:ℝ)/2)) := by
    apply Continuous.rpow_const
    · exact hcont.comp (continuous_fst.mul ((compactInsert_continuous F ζ hζ).comp continuous_snd))
    · intro p
      left
      exact_mod_cast (Units.ne_zero (iwasawaNorm F ζ hζ D (p.1 * compactInsert F ζ hζ p.2)))
  simpa using continuous_parametric_integral_of_continuous
    (μ := (Measure.haar : Measure (ArchCompact F))) hc isCompact_univ

end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.DoubleAverage

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.DoubleAverage
open scoped NumberField Classical NNReal BigOperators ComplexConjugate
open NumberField MeasureTheory
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPGlobalTorusBorelNormTwistTransport
open ArchRowFactorization ProjectiveAverage
 local instance coverGroup' : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1

def finiteComponent (g : G F ζ hζ) : G F ζ hζ :=
  (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
    (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g))⁻¹ * g

lemma finiteComponent_raw (g : G F ζ hζ) :
    finiteComponent F ζ hζ g ∈ PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ := by
  apply RepresentationTheory.ArchFiniteSplitting.arch_kernel_le_finite F ζ hζ
  change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ (finiteComponent F ζ hζ g) = 1
  unfold finiteComponent
  rw [map_mul, map_inv, PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion]
  simp

lemma finiteComponent_continuous : Continuous (finiteComponent F ζ hζ) := by
  unfold finiteComponent
  have hc := RepresentationTheory.ArchFiniteSplitting.splitting_maps_continuous F ζ hζ
  exact ((hc.1.comp hc.2).inv).mul continuous_id

lemma firstAverage_factorization (D : IwasawaData F ζ hζ) (g : G F ζ hζ) :
    firstAverage F ζ hζ D g =
      (∏ w : InfinitePlace F, projectiveRowWeight (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w)) *
        firstAverage F ζ hζ D (finiteComponent F ζ hζ g) := by
  let a := PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g
  obtain ⟨y, x, u, hfac, hy⟩ := archimedean_factorization F ζ hζ a
  let k := compactInsert F ζ hζ u
  have hc : Commute k (finiteComponent F ζ hζ g) :=
    RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ _
      ⟨_, finiteComponent_raw F ζ hζ g⟩
  have hg : g = ((KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (y w : ℂ)) *
      KPGlobalTorusFunctionData.N F ζ hζ x) * finiteComponent F ζ hζ g) * k := by
    calc g = PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a * finiteComponent F ζ hζ g := by
              dsimp [a, finiteComponent]; group
         _ = _ := by rw [hfac]; dsimp [k, compactInsert] at hc ⊢; rw [mul_assoc, hc.eq, ← mul_assoc]
  conv_lhs => rw [hg, firstAverage_compactInsert]
  have hb := firstAverage_borel F ζ hζ D
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ (fun w => (y w : ℂ))) x (finiteComponent F ζ hζ g)
  change firstAverage F ζ hζ D ((KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (y w : ℂ)) *
    KPGlobalTorusFunctionData.N F ζ hζ x) * finiteComponent F ζ hζ g) = _ at hb
  rw [hb]
  congr 1
  rw [AnalyticInputs.delta_chart_formula F ζ hζ _ (fun w => (y w).ne_zero)]
  simp only [Real.rpow_eq_pow]
  rw [← Real.finsetProd_rpow _ _ (fun w _ => sq_nonneg ‖(y w : ℂ)‖)]
  apply Finset.prod_congr rfl
  intro w _
  have hn : (‖(y w : ℂ)‖ ^ 2 : ℝ) ^ (-(1:ℝ)/2) = ‖(y w : ℂ)‖⁻¹ := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _) 2]
    norm_num
    rw [Real.rpow_neg_one]
  rw [hn, hy w]
  have he : projectiveRowWeight (a w) =
      (‖(a w).out 1 0‖ ^ 2 + ‖(a w).out 1 1‖ ^ 2) / ‖((a w).out.val).det‖ := by
    have hh := projectiveRowWeight_mk (a w).out
    rw [show Matrix.ProjGenLinGroup.mk (a w).out = a w from Quotient.out_eq _] at hh
    exact hh
  rw [he, inv_div]

end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.DoubleAverage

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.DoubleAverage
open scoped NumberField Classical NNReal BigOperators ComplexConjugate
open NumberField MeasureTheory
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPGlobalTorusBorelNormTwistTransport
open ArchRowFactorization ProjectiveAverage
 local instance coverGroup'' : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1

lemma finiteComponent_groupChart (g : G F ζ hζ) (z : GroupArch F) :
    finiteComponent F ζ hζ (groupArchChart F ζ hζ z * g) = finiteComponent F ζ hζ g := by
  obtain ⟨ih, hih⟩ := RepresentationTheory.ArchFiniteSplitting.insertion_hom F ζ hζ
  have hmult (u v : PGLComplex.AdelicSlicesRaw.ArchGroup F) :
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (u * v) =
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ u *
          PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ v := by
    change RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ _ =
      RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ _ * RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ _
    rw [← hih, ← hih, ← hih]
    exact map_mul ih u v
  have hχ := groupArchChart_eq_archimedeanInsertion F ζ hζ z
  have hp : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ (groupArchChart F ζ hζ z) =
      (fun w => Matrix.ProjGenLinGroup.mk (leftMatrix (z w))) := by
    rw [hχ, PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion]
  unfold finiteComponent
  rw [map_mul, hp, hχ, hmult]
  group

 local instance compactD (D : IwasawaData F ζ hζ) : CompactSpace D.K :=
  isCompact_iff_compactSpace.mp D.compact
 local instance measurableD (D : IwasawaData F ζ hζ) : MeasurableSpace D.K := borel _
 local instance borelD (D : IwasawaData F ζ hζ) : BorelSpace D.K := ⟨rfl⟩

lemma secondAverage_smooth (D : IwasawaData F ζ hζ) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => ∫ k : D.K, firstAverage F ζ hζ D ((groupArchChart F ζ hζ z * g) * k.val) ∂Measure.haar)
      (groupArchDomain F) := by
  have hn := NormContinuity.fullCusp_iwasawaNorm_continuous F ζ hζ D
  let B (k : D.K) (w : InfinitePlace F) :=
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ (g * k.val) w
  let h (k : D.K) := firstAverage F ζ hζ D (finiteComponent F ζ hζ (g * k.val))
  let A (z : GroupArch F) (w : InfinitePlace F) := leftMatrix (z w)
  have hB (w : InfinitePlace F) : Continuous (fun k : D.K => B k w) :=
    (continuous_apply w).comp
      ((RepresentationTheory.ArchFiniteSplitting.splitting_maps_continuous F ζ hζ).2.comp
        (continuous_const.mul continuous_subtype_val))
  have hh : Continuous h :=
    (firstAverage_continuous F ζ hζ D hn).comp
      ((finiteComponent_continuous F ζ hζ).comp (continuous_const.mul continuous_subtype_val))
  have hA (w : InfinitePlace F) (p q : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : GroupArch F => A z w p q) (groupArchDomain F) := by
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun z : GroupArch F =>
      (!![z w 1, z w 1 * z w 2; z w 0 * z w 1, 1 + z w 0 * z w 1 * z w 2]) p q) := by
      fin_cases p <;> fin_cases q <;> simp <;> fun_prop
    apply hs.contDiffOn.congr
    intro z hz
    dsimp [A]
    rw [leftMatrix_val _ (hz w)]
    rfl
  have hs := projective_compact_average_smooth (Measure.haar : Measure D.K) B h hB hh
    (groupArchDomain F) A hA
  apply hs.congr
  intro z hz
  apply integral_congr_ae
  filter_upwards [] with k
  rw [firstAverage_factorization, mul_assoc, finiteComponent_groupChart]
  rw [mul_comm (h k)]
  apply congrArg (fun r : ℝ => r * h k)
  apply Finset.prod_congr rfl
  intro w _
  rw [groupArchChart_eq_archimedeanInsertion, map_mul,
    PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion]
  rfl

open _root_.DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport renaming iwasawa_compactAverage_normalization → iwasawa_compactAverage_normalization
open _root_.DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport renaming iwasawaNorm_pos → iwasawaNorm_pos

lemma genuine_weight_smooth (D : IwasawaData F ζ hζ) (s : ℂ) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => iwasawaWeight F ζ hζ D s (groupArchChart F ζ hζ z * g))
      (groupArchDomain F) := by
  have hn := NormContinuity.fullCusp_iwasawaNorm_continuous F ζ hζ D
  have ha := iwasawa_compactAverage_normalization F ζ hζ D (-(1:ℝ)/2)
    (firstAverage F ζ hζ D) (firstAverage_continuous F ζ hζ D hn)
    (firstAverage_pos F ζ hζ D · hn) (firstAverage_borel F ζ hζ D)
  have hl := GramCoefficients.normalized_average_log_smooth (groupArchDomain F)
    (fun z => (((iwasawaNorm F ζ hζ D (groupArchChart F ζ hζ z * g) : ℝ≥0) : ℝ)))
    (fun z => ∫ k : D.K, firstAverage F ζ hζ D ((groupArchChart F ζ hζ z * g) * k.val) ∂Measure.haar)
    (∫ k : D.K, firstAverage F ζ hζ D k.val ∂Measure.haar)
    ha.1 (fun z _ => iwasawaNorm_pos F ζ hζ D _) (secondAverage_smooth F ζ hζ D g)
    (fun z _ => ha.2 _)
  exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hl)).cexp

end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.DoubleAverage

end
end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.Complex.OperatorWordBounds
section







noncomputable section
open scoped Topology NNReal Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open KPGlobalResidualConstruction KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming evaluation_principalSeries_barrelled_complex → evaluation_principalSeries_barrelled_complex
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming evaluation_linearMap_continuous_of_point_evaluations → evaluation_linearMap_continuous_of_point_evaluations
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming evaluation_point_eval_continuous → evaluation_point_eval_continuous
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem actualDerivative_continuous (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (NativeComplexHCOperators.derivative s X) := by
  apply evaluation_linearMap_continuous_of_point_evaluations
  intro g
  letI := evaluation_principalSeries_barrelled_complex s
  letI : IsUniformAddGroup (PrincipalSeries s) := isUniformAddGroup_of_addCommGroup
  let ev (a : ComplexGL2) : PrincipalSeries s →L[ℂ] ℂ :=
    { toFun := fun f => f a
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      cont := evaluation_point_eval_continuous s a }
  let D (t : ℝ) : PrincipalSeries s →L[ℂ] ℂ :=
    (t : ℂ)⁻¹ • (ev (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X)) - ev g)
  have ht : Filter.Tendsto (fun t f => D t f) (nhdsWithin 0 {0}ᶜ)
      (nhds (fun f => NativeComplexHCOperators.derivative s X f g)) := by
    rw [tendsto_pi_nhds]
    intro f
    have hd := NativeComplexHCOperators.hasDerivAt_flow s X f g
    have hz : KPSmoothActualFlowData.matrixExponential ((0 : ℂ) • X) = 1 := by
      apply Units.ext
      simp [KPSmoothActualFlowData.matrixExponential]
    convert hd.tendsto_slope_zero using 1
    funext t
    simp only [D, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ev,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, zero_add,
      Complex.ofReal_zero, hz, mul_one]
  exact (continuousLinearMapOfTendsto D ht).continuous

theorem native_operators_continuous (i : Fin 6) :
    Continuous (NativeComplexHCOperators.operators i) := by
  exact ((actualDerivative_continuous negativeParameter (KPSmoothActualFlowData.basisMatrix i)).comp
    continuous_subtype_val).subtype_mk _

theorem complexGenerator_continuous (a : HCGeneration.ComplexGenerator) :
    Continuous (HCGeneration.complexGenerator a) := by
  cases a with
  | inr i => exact native_operators_continuous i
  | inl k =>
    apply Continuous.subtype_mk
    have hc : Continuous (fun f : complexCore =>
        (Matrix.ProjGenLinGroup.mk (complexSU2Embedding k),f.val)) :=
      continuous_const.prodMk continuous_subtype_val
    exact (pi_continuous negativeParameter).comp hc

theorem complexWord_continuous (a : List HCGeneration.ComplexGenerator) :
    Continuous (HCGeneration.complexWord a) := by
  induction a with
  | nil => exact continuous_id
  | cons a w hw => exact (complexGenerator_continuous a).comp hw

theorem complexWord_seminorm_bound (a : List HCGeneration.ComplexGenerator) (orders : Finset ℕ) :
    ∃ inputOrders : Finset ℕ, ∃ B : ℝ≥0, B ≠ 0 ∧
      ∀ v : complexCore, (orders.sup coreSeminorm) (HCGeneration.complexWord a v) ≤
        B * (inputOrders.sup coreSeminorm) v := by
  let Q : Seminorm ℂ complexCore := (orders.sup coreSeminorm).comp (HCGeneration.complexWord a)
  have hQ : Continuous Q :=
    (Seminorm.continuous_finsetSup (fun i _ => core_withSeminorms.continuous_seminorm i)).comp (complexWord_continuous a)
  exact Seminorm.bound_of_continuous core_withSeminorms Q hQ
end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.BoundaryFlows
section







noncomputable section
open MeasureTheory
open scoped Topology Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.CurrentComplexBoundary
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPGlobalResidualConstruction
open NativeComplexHCOperators KPSmoothActualFlowData
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCOperators renaming mf_diff → mf_diff
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCOperators renaming mf_gl → mf_gl
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming topology_withSeminorms → topology_withSeminorms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
 abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
open scoped Matrix.Norms.Operator in
 instance : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℝ _
open scoped Matrix.Norms.Operator in
theorem flow_hasDerivAt (s : ℝ) (X : Mat) (f : PrincipalSeries s) (g : ComplexGL2) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f (g * matrixExponential ((u : ℂ) • X)))
      (derivative s X f (g * matrixExponential ((t : ℂ) • X))) t := by
  have hm : HasDerivAt (fun u : ℝ => (g : Mat) * NormedSpace.exp ((u : ℂ) • X))
      (((g : Mat) * NormedSpace.exp ((t : ℂ) • X)) * X) t := by
    have h := (((hasDerivAt_exp_smul_const (𝕂 := ℂ) X (t : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (f := fun u : ℝ => (u : ℂ)) t Complex.ofRealCLM.hasDerivAt)
    have ht := h.const_mul (g : Mat)
    change HasDerivAt (fun u : ℝ => (g : Mat) * NormedSpace.exp ((u : ℂ) • X))
      ((g : Mat) * ((1 : ℂ) • (NormedSpace.exp ((t : ℂ) • X) * X))) t at ht
    simpa only [one_smul, mul_assoc] using ht
  have hc := (mf_diff s f (g * matrixExponential ((t : ℂ) • X))).hasFDerivAt.comp_hasDerivAt_of_eq t hm rfl
  have heq : (fun u : ℝ => f (g * matrixExponential ((u : ℂ) • X))) =
      matrixFunction f ∘ (fun u : ℝ => (g : Mat) * NormedSpace.exp ((u : ℂ) • X)) := by
    funext u
    exact (mf_gl f (g * matrixExponential ((u : ℂ) • X))).symm
  rw [heq]
  exact hc

open scoped Matrix.Norms.Operator in
theorem flow_continuous (X : Mat) : Continuous (fun t : ℝ => matrixExponential ((t : ℂ) • X)) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  · change Continuous (fun t : ℝ => ((NormedSpace.isUnit_exp ((t : ℂ) • X)).unit⁻¹).val)
    simp only [← Ring.inverse_of_isUnit, Ring.inverse_exp]
    exact NormedSpace.exp_continuous.comp ((Complex.continuous_ofReal.smul continuous_const).neg)

theorem translated_flow_continuous (s : ℝ) (X : Mat) (f : PrincipalSeries s) :
    Continuous (fun t : ℝ => KPCplxPrincipalSeriesCharts.rightTranslate s (matrixExponential ((t : ℂ) • X)) f) := by
  exact (pi_continuous s).comp ((QuotientGroup.continuous_mk.comp (flow_continuous X)).prodMk continuous_const)

theorem translated_flow_seminorm_bound (s : ℝ) (X : Mat) (f : PrincipalSeries s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      chartSeminorm s 0 (KPCplxPrincipalSeriesCharts.rightTranslate s (matrixExponential ((t : ℂ) • X)) f) ≤ B := by
  have hc := ((topology_withSeminorms s).continuous_seminorm 0).comp (translated_flow_continuous s X f)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ht => (hB ⟨t,ht,rfl⟩).trans (le_max_left _ _)⟩
end DedekindZetaZeroFree.CurrentComplexBoundary

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.SmoothFlowDifferences
section






noncomputable section
open scoped Classical Topology Matrix.Norms.Operator
open Filter
namespace DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts KPCplxCharacterHaar
open _root_.DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve renaming instNormedAddCommGroupHarmonicLieRawMat → instNormedAddCommGroupRawMat
open _root_.DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve renaming instNormedSpaceRealHarmonicLieRawMat → instNormedSpaceRealRawMat
attribute [-instance] instNormedAddCommGroupRawMat instNormedSpaceRealRawMat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem source_flow_smooth_operator (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ=>(KPSmoothActualFlowData.matrixExponential ((t:ℂ) • X) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ=>NormedSpace.exp ((t:ℂ) • X))
  have hh : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) :=
    contDiff_iff_contDiffAt.mpr (fun a=>(NormedSpace.exp_analytic (𝕂:=ℝ) a).contDiffAt)
  exact hh.comp (Complex.ofRealCLM.contDiff.smul contDiff_const)

theorem source_flow_entry (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ=>(KPSmoothActualFlowData.matrixExponential ((t:ℂ) • X) : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
  let ev : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
    { toFun := fun a=>a i j
      map_add' := by intros;rfl
      map_smul' := by intros;rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact ev.contDiff.comp (source_flow_smooth_operator X)

open scoped Matrix.Norms.Elementwise in
theorem source_flow_smooth (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ=>(KPSmoothActualFlowData.matrixExponential ((t:ℂ) • X) : Matrix (Fin 2) (Fin 2) ℂ)) :=
  contDiff_pi.mpr (fun i=>contDiff_pi.mpr (fun j=>source_flow_entry X i j))

theorem source_flow_difference (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) (f : PrincipalSeries s) :
    Tendsto (fun t : ℝ=>(t:ℂ)⁻¹ •
      (KPCplxPrincipalSeriesCharts.rightTranslate s (KPSmoothActualFlowData.matrixExponential ((t:ℂ) • X)) f-f))
      (𝓝[≠] 0) (𝓝 (NativeComplexHCOperators.derivative s X f)) := by
  have hz : KPSmoothActualFlowData.matrixExponential ((0:ℂ) • X)=1 := by
    apply Units.ext
    simp [KPSmoothActualFlowData.matrixExponential]
  obtain ⟨D,hD,hd⟩ := KPCplxLoweringOrbitDifferentiation.smooth_matrix_orbit_derivative s
    (fun t=>KPSmoothActualFlowData.matrixExponential ((t:ℂ) • X)) (source_flow_smooth X) hz f
  have he : D=NativeComplexHCOperators.derivative s X f := by
    apply Subtype.ext
    funext g
    exact (hd g).unique (NativeComplexHCOperators.hasDerivAt_flow s X f g)
  simpa only [he] using hD
attribute [instance] instNormedAddCommGroupRawMat instNormedSpaceRealRawMat
end DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.BoundaryLieAdjoint
section






noncomputable section
open MeasureTheory
open scoped Topology Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.CurrentComplexBoundary
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPGlobalResidualConstruction
open NativeComplexHCOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem pairing_lie_adjoint (β : ℂˣ) (s : ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    pairing β s (derivative s X f) g + pairing β s f (derivative (-s) X g) = 0 := by
  let T (t : ℝ) := KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X)
  let f₀ (t : ℝ) := KPCplxPrincipalSeriesCharts.rightTranslate s (T t) f
  let g₀ (t : ℝ) := KPCplxPrincipalSeriesCharts.rightTranslate (-s) (T t) g
  let f₁ (t : ℝ) := KPCplxPrincipalSeriesCharts.rightTranslate s (T t) (derivative s X f)
  let g₁ (t : ℝ) := KPCplxPrincipalSeriesCharts.rightTranslate (-s) (T t) (derivative (-s) X g)
  let I (t : ℝ) (z : ℂ) := star (openCoordinate (f₀ t) z) * openCoordinate (g₀ t) z
  let J (t : ℝ) (z : ℂ) := star (openCoordinate (f₁ t) z) * openCoordinate (g₀ t) z +
    star (openCoordinate (f₀ t) z) * openCoordinate (g₁ t) z
  obtain ⟨B₀,hB₀,hf₀⟩ := translated_flow_seminorm_bound s X f
  obtain ⟨B₁,hB₁,hf₁⟩ := translated_flow_seminorm_bound s X (derivative s X f)
  obtain ⟨C₀,hC₀,hg₀⟩ := translated_flow_seminorm_bound (-s) X g
  obtain ⟨C₁,hC₁,hg₁⟩ := translated_flow_seminorm_bound (-s) X (derivative (-s) X g)
  let b (z : ℂ) := (4*B₁*C₀+4*B₀*C₁)*(1+‖z‖^2)^(-2 : ℝ)
  have hbound (z : ℂ) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : ‖J t z‖ ≤ b z := by
    have h₁ := boundary_product_bound s (f₁ t) (g₀ t) z
    have h₂ := boundary_product_bound s (f₀ t) (g₁ t) z
    have hn (r : ℝ) (u : PrincipalSeries r) : 0 ≤ chartSeminorm r 0 u :=
      apply_nonneg (chartSeminorm r 0) u
    have ha := mul_le_mul (hf₁ t ht) (hg₀ t ht) (hn _ _) hB₁
    have hb := mul_le_mul (hf₀ t ht) (hg₁ t ht) (hn _ _) hB₀
    have hp : 0 ≤ (1+‖z‖^2)^(-2 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hd := add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ)≤4)) hp)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤4)) hp)
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (by dsimp [b]; nlinarith [hd]))
  have hint (t : ℝ) : Integrable (I t) (characterHaar β) := pairing_integrable β s (f₀ t) (g₀ t)
  have hjint (t : ℝ) : Integrable (J t) (characterHaar β) :=
    (pairing_integrable β s (f₁ t) (g₀ t)).add (pairing_integrable β s (f₀ t) (g₁ t))
  have hbint : Integrable b (characterHaar β) := by
    letI := characterHaar_isAddHaarMeasure β
    have hi := integrable_rpow_neg_one_add_norm_sq (μ := characterHaar β) (r := 4)
      (by norm_num : (Module.finrank ℝ ℂ : ℝ) < 4)
    have hi' : Integrable (fun z : ℂ => (1+‖z‖^2)^(-2 : ℝ)) (characterHaar β) := by
      convert hi using 1 <;> norm_num [mul_comm]
    exact hi'.const_mul _
  have hdiff (z : ℂ) (t : ℝ) : HasDerivAt (fun u => I u z) (J t z) t := by
    exact (flow_hasDerivAt s X f (weyl * upperUnipotent z) t).star.mul
      (flow_hasDerivAt (-s) X g (weyl * upperUnipotent z) t)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := characterHaar β) (x₀ := (0:ℝ)) (F := I) (F' := J) (bound := b)
    (s := Set.Icc (-1:ℝ) 1) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun t => (hint t).aestronglyMeasurable) (hint 0)
    (hjint 0).aestronglyMeasurable (Filter.Eventually.of_forall hbound) hbint
    (Filter.Eventually.of_forall fun z t _ => hdiff z t)
  have hconst : (fun t : ℝ => ∫ z, I t z ∂characterHaar β) = fun _ => pairing β s f g := by
    funext t
    exact pairing_group_invariant β s (T t) f g
  rw [hconst] at h
  have hz := h.2.unique (hasDerivAt_const (0:ℝ) (pairing β s f g))
  have hT : T 0 = 1 := by apply Units.ext; simp [T,KPSmoothActualFlowData.matrixExponential]
  change (∫ z, star (openCoordinate (f₁ 0) z) * openCoordinate (g₀ 0) z +
    star (openCoordinate (f₀ 0) z) * openCoordinate (g₁ 0) z ∂characterHaar β) = 0 at hz
  rw [integral_add (pairing_integrable β s (f₁ 0) (g₀ 0))
    (pairing_integrable β s (f₀ 0) (g₁ 0))] at hz
  simpa only [pairing,f₀,g₀,f₁,g₁,hT,KPCplxPrincipalSeriesCharts.rightTranslate,LinearMap.coe_mk,AddHom.coe_mk,mul_one] using hz
end DedekindZetaZeroFree.CurrentComplexBoundary

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.CompactBoundaryIntegration
section






noncomputable section
open MeasureTheory
open scoped Topology Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.CurrentComplexBoundary
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming evaluation_point_eval_continuous → evaluation_point_eval_continuous
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming evaluation_rightTranslate_orbit_continuous → evaluation_rightTranslate_orbit_continuous
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming topology_withSeminorms → topology_withSeminorms
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming compact_chart → compact_chart
open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming spherical_su2 → spherical_su2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
 instance : CompactSpace ComplexSU2 := by
  apply isCompact_iff_compactSpace.mp
  convert complexSU2_isCompact using 1
  exact Subtype.range_coe.symm

theorem su2Embedding_continuous : Continuous complexSU2Embedding := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_subtype_val
  · have hi (k : ComplexSU2) : (↑(complexSU2Embedding k)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = star (k : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← map_inv]
      rfl
    simp_rw [hi]
    exact continuous_subtype_val.star

theorem section_continuous (s : ℝ) (f : PrincipalSeries s) : Continuous (f : ComplexGL2 → ℂ) := by
  have h := (evaluation_point_eval_continuous s 1).comp (evaluation_rightTranslate_orbit_continuous s f)
  simpa only [Function.comp_def,KPCplxPrincipalSeriesCharts.rightTranslate,LinearMap.coe_mk,AddHom.coe_mk,one_mul] using h

def compactPairing (ν : Measure ComplexSU2) (s : ℝ)
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) : ℂ :=
  ∫ k, star (f (complexSU2Embedding k)) * g (complexSU2Embedding k) ∂ν

theorem compact_pairing_integrable (ν : Measure ComplexSU2) [IsFiniteMeasure ν] (s : ℝ)
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    Integrable (fun k => star (f (complexSU2Embedding k)) * g (complexSU2Embedding k)) ν := by
  exact (((section_continuous s f).comp su2Embedding_continuous).star.mul
    ((section_continuous (-s) g).comp su2Embedding_continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem compact_translated_bound (s : ℝ) (f : PrincipalSeries s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ComplexSU2,
      chartSeminorm s 0 (KPCplxPrincipalSeriesCharts.rightTranslate s (complexSU2Embedding k) f) ≤ B := by
  have hc := ((topology_withSeminorms s).continuous_seminorm 0).comp
    ((evaluation_rightTranslate_orbit_continuous s f).comp su2Embedding_continuous)
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  exact ⟨max B 0,le_max_right _ _, fun k => (hB ⟨k,Set.mem_univ _,rfl⟩).trans (le_max_left _ _)⟩

theorem compact_product_integrable (β : ℂˣ) (ν : Measure ComplexSU2) [IsFiniteMeasure ν]
    (s : ℝ) (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    Integrable (fun p : ℂ × ComplexSU2 => star (f (weyl*upperUnipotent p.1*complexSU2Embedding p.2)) *
      g (weyl*upperUnipotent p.1*complexSU2Embedding p.2)) ((characterHaar β).prod ν) := by
  obtain ⟨B,hB,hf⟩ := compact_translated_bound s f
  obtain ⟨C,hC,hg⟩ := compact_translated_bound (-s) g
  have hu : Continuous upperUnipotent := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun z : ℂ => !![1,z;0,1])
      fun_prop
    · have hi (z : ℂ) : (upperUnipotent z)⁻¹ = upperUnipotent (-z) := by
        apply inv_eq_of_mul_eq_one_left
        apply Units.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [upperUnipotent,Matrix.mul_apply,Fin.sum_univ_two]
      simp_rw [hi]
      change Continuous (fun z : ℂ => !![1,-z;0,1])
      fun_prop
  have hc : Continuous (fun p : ℂ × ComplexSU2 => weyl*upperUnipotent p.1*complexSU2Embedding p.2) :=
    (continuous_const.mul (hu.comp continuous_fst)).mul (su2Embedding_continuous.comp continuous_snd)
  have hmeas : AEStronglyMeasurable (fun p : ℂ × ComplexSU2 => star (f (weyl*upperUnipotent p.1*complexSU2Embedding p.2)) * g (weyl*upperUnipotent p.1*complexSU2Embedding p.2)) ((characterHaar β).prod ν) := (((section_continuous s f).comp hc).star.mul ((section_continuous (-s) g).comp hc)).aestronglyMeasurable
  letI := characterHaar_isAddHaarMeasure β
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := characterHaar β) (r := 4)
    (by norm_num : (Module.finrank ℝ ℂ : ℝ) < 4)
  have hi' : Integrable (fun z : ℂ => (1+‖z‖^2)^(-2 : ℝ)) (characterHaar β) := by
    convert hi using 1 <;> norm_num [mul_comm]
  apply ((hi'.const_mul (4*B*C)).comp_fst ν).mono' hmeas
  filter_upwards [] with p
  have hb := boundary_product_bound s (KPCplxPrincipalSeriesCharts.rightTranslate s (complexSU2Embedding p.2) f)
    (KPCplxPrincipalSeriesCharts.rightTranslate (-s) (complexSU2Embedding p.2) g) p.1
  have hbc := mul_le_mul (hf p.2) (hg p.2) (apply_nonneg (chartSeminorm (-s) 0) _) hB
  have hd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbc (by norm_num : (0:ℝ)≤4))
    (Real.rpow_nonneg (by positivity : 0 ≤ 1+‖p.1‖^2) (-2))
  exact hb.trans (by simpa only [mul_assoc] using hd)

theorem compact_open_average (ν : Measure ComplexSU2) [ν.IsMulLeftInvariant] (s : ℝ)
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) (z : ℂ) :
    (∫ k, star (f (weyl*upperUnipotent z*complexSU2Embedding k)) *
      g (weyl*upperUnipotent z*complexSU2Embedding k) ∂ν) =
    (star (openCoordinate (sphericalSection s) z) * openCoordinate (sphericalSection (-s)) z) *
      compactPairing ν s f g := by
  obtain ⟨a,d,b,k₀,hz⟩ := compact_chart z
  have hs (r : ℝ) (k : ComplexSU2) : sphericalSection r (complexSU2Embedding k) = 1 := by
    have he := spherical_su2 r 1 k
    change sphericalFunction r (complexSU2Embedding k) = 1
    simpa only [one_mul,show sphericalFunction r 1 = 1 from sphericalSection_one r] using he
  have he (k : ComplexSU2) :
      star (f (weyl*upperUnipotent z*complexSU2Embedding k)) *
        g (weyl*upperUnipotent z*complexSU2Embedding k) =
      ((inductionWeight s a d * inductionWeight (-s) a d : ℝ) : ℂ) *
        (star (f (complexSU2Embedding (k₀*k))) * g (complexSU2Embedding (k₀*k))) := by
    rw [hz,mul_assoc,← map_mul,f.property.1 a d b,g.property.1 a d b]
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_mul_left_eq_self (fun k : ComplexSU2 => star (f (complexSU2Embedding k)) * g (complexSU2Embedding k)) k₀]
  change _ = (star ((sphericalSection s) (weyl*upperUnipotent z)) *
    (sphericalSection (-s)) (weyl*upperUnipotent z)) * _
  rw [hz,(sphericalSection s).property.1 a d b,(sphericalSection (-s)).property.1 a d b,hs,hs]
  simp [compactPairing,Complex.ofReal_mul]

end DedekindZetaZeroFree.CurrentComplexBoundary

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.SphericalPairing
section






noncomputable section
open MeasureTheory
open scoped Topology Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.CurrentComplexBoundary
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPGlobalResidualConstruction
open NativeComplexHCOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem pairing_eq_compact (β : ℂˣ) (ν : Measure ComplexSU2) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (s : ℝ) (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    pairing β s f g = pairing β s (sphericalSection s) (sphericalSection (-s)) *
      compactPairing ν s f g := by
  letI := characterHaar_isAddHaarMeasure β
  have he := integral_integral_swap (f := fun z k => star (f (weyl*upperUnipotent z*complexSU2Embedding k)) * g (weyl*upperUnipotent z*complexSU2Embedding k)) (compact_product_integrable β ν s f g)
  have hl : (∫ k, ∫ z, star (f (weyl*upperUnipotent z*complexSU2Embedding k)) *
      g (weyl*upperUnipotent z*complexSU2Embedding k) ∂characterHaar β ∂ν) = pairing β s f g := by
    calc
      _ = ∫ k, pairing β s f g ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k => pairing_group_invariant β s (complexSU2Embedding k) f g
      _ = _ := by simp
  rw [hl] at he
  rw [integral_congr_ae (Filter.Eventually.of_forall (compact_open_average ν s f g)),integral_mul_const] at he
  exact he.symm

private theorem spherical_open (s : ℝ) (z : ℂ) :
    openCoordinate (sphericalSection s) z = ((1+‖z‖^2)^(-(1+2*s) : ℝ) : ℝ) := by
  change openCoordinate (sphericalFunction s) z = _
  simp [openCoordinate,sphericalFunction,bottomRowNormSq,weyl,upperUnipotent,
    Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_mul,Matrix.det_fin_two,
    Matrix.mul_apply,Fin.sum_univ_two,Real.rpow_eq_pow]
  rw [Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity)]
  congr 1 <;> ring

theorem spherical_pairing_ne_zero (β : ℂˣ) (s : ℝ) :
    pairing β s (sphericalSection s) (sphericalSection (-s)) ≠ 0 := by
  have he (z : ℂ) : star (openCoordinate (sphericalSection s) z) *
      openCoordinate (sphericalSection (-s)) z = (((1+‖z‖^2)^(-2 : ℝ) : ℝ) : ℂ) := by
    rw [spherical_open,spherical_open]
    simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul]
    rw [← Real.rpow_add (by positivity)]
    congr 2 <;> ring
  change (∫ z, star (openCoordinate (sphericalSection s) z) *
    openCoordinate (sphericalSection (-s)) z ∂characterHaar β) ≠ 0
  simp_rw [he]
  rw [integral_complex_ofReal]
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  letI := characterHaar_isAddHaarMeasure β
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := characterHaar β) (r := 4)
    (by norm_num : (Module.finrank ℝ ℂ : ℝ) < 4)
  have hi' : Integrable (fun z : ℂ => (1+‖z‖^2)^(-2 : ℝ)) (characterHaar β) := by
    convert hi using 1 <;> norm_num [mul_comm]
  apply (integral_pos_iff_support_of_nonneg (fun z => Real.rpow_nonneg (by positivity) _) hi').mpr
  have hs : Function.support (fun z : ℂ => (1+‖z‖^2)^(-2 : ℝ)) = Set.univ := by
    ext z
    simp only [Function.mem_support,Set.mem_univ,iff_true]
    exact ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
  rw [hs]
  exact isOpen_univ.measure_pos (characterHaar β) Set.univ_nonempty

theorem compact_pairing_lie_adjoint (ν : Measure ComplexSU2) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    compactPairing ν s (derivative s X f) g +
      compactPairing ν s f (derivative (-s) X g) = 0 := by
  have h := pairing_lie_adjoint (1 : ℂˣ) s X f g
  rw [pairing_eq_compact (1 : ℂˣ) ν s (derivative s X f) g,
    pairing_eq_compact (1 : ℂˣ) ν s f (derivative (-s) X g),← mul_add] at h
  exact (mul_eq_zero.mp h).resolve_left (spherical_pairing_ne_zero 1 s)
end DedekindZetaZeroFree.CurrentComplexBoundary

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.BoundaryOperatorWords
section






noncomputable section
open MeasureTheory
open scoped Topology Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.CurrentComplexBoundary
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPGlobalResidualConstruction
open NativeComplexHCOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def compactBoundary (ν : Measure ComplexSU2) (s : ℝ)
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) : ℂ :=
  ∫ k, f (complexSU2Embedding k) * star (g (complexSU2Embedding k)) ∂ν

theorem compactBoundary_eq_star (ν : Measure ComplexSU2) (s : ℝ)
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    compactBoundary ν s f g = star (compactPairing ν s f g) := by
  simp only [compactBoundary,compactPairing,Complex.star_def,← integral_conj,map_mul,starRingEnd_self_apply]

theorem compactBoundary_lie_adjoint (ν : Measure ComplexSU2) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    compactBoundary ν s (derivative s X f) g +
      compactBoundary ν s f (derivative (-s) X g) = 0 := by
  have h := congrArg star (compact_pairing_lie_adjoint ν s X f g)
  simpa only [compactBoundary_eq_star,star_add,star_zero] using h

def matrixWord (s : ℝ) : List (Matrix (Fin 2) (Fin 2) ℂ) → PrincipalSeries s → PrincipalSeries s
  | [],f => f
  | X::w,f => derivative s X (matrixWord s w f)

theorem matrixWord_append (s : ℝ) (w u : List (Matrix (Fin 2) (Fin 2) ℂ))
    (f : PrincipalSeries s) : matrixWord s (w++u) f = matrixWord s w (matrixWord s u f) := by
  induction w with
  | nil => rfl
  | cons X w hw => simpa only [List.cons_append,matrixWord,hw]

theorem compactBoundary_word_adjoint (ν : Measure ComplexSU2) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (s : ℝ) (w : List (Matrix (Fin 2) (Fin 2) ℂ))
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    compactBoundary ν s (matrixWord s w f) g = (-1 : ℂ)^w.length *
      compactBoundary ν s f (matrixWord (-s) w.reverse g) := by
  induction w generalizing f g with
  | nil => simp [matrixWord]
  | cons X w hw =>
    have he := compactBoundary_lie_adjoint ν s X (matrixWord s w f) g
    rw [hw] at he
    rw [matrixWord,List.reverse_cons,matrixWord_append,List.length_cons,pow_succ]
    change compactBoundary ν s (derivative s X (matrixWord s w f)) g =
      (-1 : ℂ)^w.length * (-1) * compactBoundary ν s f (matrixWord (-s) w.reverse (derivative (-s) X g))
    linear_combination he

end DedekindZetaZeroFree.CurrentComplexBoundary

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.DifferentialWords.MatrixModelsAndGerms
section






noncomputable section
open scoped Classical Topology Matrix.Norms.Operator
open Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPGlobalResidualConstruction
open NativeComplexHCOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
 instance : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℝ _
 theorem exponential_continuous (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (fun t : ℝ => KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X)) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  · change Continuous (fun t : ℝ => ((NormedSpace.isUnit_exp ((t : ℂ) • X)).unit⁻¹).val)
    simp only [← Ring.inverse_of_isUnit, Ring.inverse_exp]
    exact NormedSpace.exp_continuous.comp ((Complex.continuous_ofReal.smul continuous_const).neg)
 theorem exponential_zero : KPSmoothActualFlowData.matrixExponential
    (0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  apply Units.ext
  exact NormedSpace.exp_zero

def literalMatrixWord : List (Matrix (Fin 2) (Fin 2) ℂ) →
    (ComplexGL2 → ℂ) → ComplexGL2 → ℂ
  | [],f => f
  | X::w,f => fun g => deriv (fun t : ℝ => literalMatrixWord w f
      (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0

theorem literalMatrixWord_model (s : ℝ) (w : List (Matrix (Fin 2) (Fin 2) ℂ))
    (f : PrincipalSeries s) : literalMatrixWord w f =
      (CurrentComplexBoundary.matrixWord s w f).val := by
  induction w with
  | nil => rfl
  | cons X w hw =>
    funext g
    change deriv (fun t : ℝ => literalMatrixWord w f
      (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0 = _
    rw [hw]
    exact (hasDerivAt_flow s X (CurrentComplexBoundary.matrixWord s w f) g).deriv

theorem literalMatrixWord_germ (w : List (Matrix (Fin 2) (Fin 2) ℂ))
    {f h : ComplexGL2 → ℂ} {g : ComplexGL2} (he : f =ᶠ[𝓝 g] h) :
    literalMatrixWord w f =ᶠ[𝓝 g] literalMatrixWord w h := by
  induction w with
  | nil => exact he
  | cons X w hw =>
    filter_upwards [hw.eventuallyEq_nhds] with a ha
    have hc : Tendsto (fun t : ℝ => a * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))
        (𝓝 0) (𝓝 a) := by
      simpa only [Complex.ofReal_zero,zero_smul,exponential_zero,mul_one] using
        (show Continuous (fun t : ℝ => a * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X)) from continuous_const.mul (exponential_continuous X)).tendsto 0
    exact (ha.comp_tendsto hc).deriv_eq

theorem literalMatrixWord_of_model_germ (s : ℝ)
    (w : List (Matrix (Fin 2) (Fin 2) ℂ)) (f : ComplexGL2 → ℂ)
    (h : PrincipalSeries s) (g : ComplexGL2) (he : f =ᶠ[𝓝 g] h.val) :
    literalMatrixWord w f g = CurrentComplexBoundary.matrixWord s w h g := by
  have hword := (literalMatrixWord_germ w he).eq_of_nhds
  rw [literalMatrixWord_model] at hword
  exact hword
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.PU2Boundary
section






open _root_.DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts renaming evaluation_point_eval_continuous → evaluation_point_eval_continuous
noncomputable section
open MeasureTheory
open scoped Topology Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.CurrentComplexBoundary
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPGlobalResidualConstruction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def compactQuotient : ComplexSU2 →* compactSubgroup :=
  (Matrix.ProjGenLinGroup.mk.comp complexSU2Embedding).rangeRestrict

theorem compactQuotient_surjective : Function.Surjective compactQuotient := by
  intro k
  obtain ⟨u,hu⟩ := k.property
  exact ⟨u,Subtype.ext hu⟩

theorem compactQuotient_continuous : Continuous compactQuotient := by
  apply Continuous.subtype_mk
  have he : Continuous complexSU2Embedding := by
    apply Units.continuous_iff.mpr
    constructor
    · exact continuous_subtype_val
    · have hi (k : ComplexSU2) :
          (↑(complexSU2Embedding k)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
            star (k : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [← map_inv]
        rfl
      simp_rw [hi]
      exact continuous_subtype_val.star
  exact (show Continuous (Matrix.ProjGenLinGroup.mk : ComplexGL2 → ComplexPGL2) from
    continuous_coinduced_rng).comp he

local instance : CompactSpace compactSubgroup :=
  isCompact_iff_compactSpace.mp compactSubgroup_isCompact

theorem compactQuotient_measurePreserving
    (ν : Measure ComplexSU2) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (μ : Measure compactSubgroup) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    MeasurePreserving compactQuotient ν μ :=
  MonoidHom.measurePreserving compactQuotient_continuous compactQuotient_surjective (by simp)

def quotientBoundary (μ : Measure compactSubgroup) (s : ℝ)
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) : ℂ :=
  ∫ k, (KPCplxPrincipalSeriesCharts.pi s k.val f) 1 * star ((KPCplxPrincipalSeriesCharts.pi (-s) k.val g) 1) ∂μ

theorem quotientBoundary_eq (ν : Measure ComplexSU2) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (μ : Measure compactSubgroup) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (s : ℝ) (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    quotientBoundary μ s f g = compactBoundary ν s f g := by
  have hc : Continuous (fun k : compactSubgroup =>
      (KPCplxPrincipalSeriesCharts.pi s k.val f) 1 * star ((KPCplxPrincipalSeriesCharts.pi (-s) k.val g) 1)) := by
    exact ((evaluation_point_eval_continuous s 1).comp
      ((pi_continuous s).comp (continuous_subtype_val.prodMk continuous_const))).mul
      (((evaluation_point_eval_continuous (-s) 1).comp
        ((pi_continuous (-s)).comp (continuous_subtype_val.prodMk continuous_const))).star)
  have hh := integral_map (μ := ν) compactQuotient_continuous.measurable.aemeasurable hc.aestronglyMeasurable
  rw [(compactQuotient_measurePreserving ν μ).map_eq] at hh
  change quotientBoundary μ s f g = ∫ k : ComplexSU2,
    (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (complexSU2Embedding k)) f) 1 *
      star ((KPCplxPrincipalSeriesCharts.pi (-s) (Matrix.ProjGenLinGroup.mk (complexSU2Embedding k)) g) 1) ∂ν at hh
  simpa only [compactBoundary,pi_mk,KPCplxPrincipalSeriesCharts.rightTranslate,one_mul] using hh

theorem quotientBoundary_word_adjoint
    (ν : Measure ComplexSU2) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (μ : Measure compactSubgroup) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (s : ℝ) (w : List (Matrix (Fin 2) (Fin 2) ℂ))
    (f : PrincipalSeries s) (g : PrincipalSeries (-s)) :
    quotientBoundary μ s (matrixWord s w f) g = (-1 : ℂ)^w.length *
      quotientBoundary μ s f (matrixWord (-s) w.reverse g) := by
  simp only [quotientBoundary_eq ν μ]
  exact compactBoundary_word_adjoint ν s w f g
end DedekindZetaZeroFree.CurrentComplexBoundary

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.ProductBoundary
section






noncomputable section
open MeasureTheory
open scoped Topology Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.CurrentComplexBoundary
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPGlobalResidualConstruction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι]
local instance : CompactSpace compactSubgroup :=
  isCompact_iff_compactSpace.mp compactSubgroup_isCompact

local instance : SecondCountableTopology compactSubgroup := by
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology ComplexGL2 := Units.isEmbedding_embedProduct.secondCountableTopology
  letI : SecondCountableTopology ComplexPGL2 :=
    inferInstanceAs (SecondCountableTopology (ComplexGL2 ⧸ Subgroup.center _))
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

def productBoundary (μ : Measure (ι → compactSubgroup)) (s : ι → ℝ)
    (f : ∀ i, PrincipalSeries (s i)) (g : ∀ i, PrincipalSeries (-s i)) : ℂ :=
  ∫ k, ∏ i, (KPCplxPrincipalSeriesCharts.pi (s i) (k i).val (f i)) 1 * star ((KPCplxPrincipalSeriesCharts.pi (-s i) (k i).val (g i)) 1) ∂μ

theorem productBoundary_factor
    (μ : Measure (ι → compactSubgroup)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (ν : ι → Measure compactSubgroup) [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, (ν i).IsHaarMeasure] (s : ι → ℝ)
    (f : ∀ i, PrincipalSeries (s i)) (g : ∀ i, PrincipalSeries (-s i)) :
    productBoundary μ s f g = ∏ i, quotientBoundary (ν i) (s i) (f i) (g i) := by
  have hm : μ = Measure.pi ν := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (Measure.pi ν)
  unfold productBoundary quotientBoundary
  rw [hm]
  exact integral_fintype_prod_eq_prod (μ := ν) (fun i (k : compactSubgroup) =>
    (KPCplxPrincipalSeriesCharts.pi (s i) k.val (f i)) 1 * star ((KPCplxPrincipalSeriesCharts.pi (-s i) k.val (g i)) 1))

theorem productBoundary_word_adjoint
    (ρ : Measure ComplexSU2) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (μ : Measure (ι → compactSubgroup)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (ν : ι → Measure compactSubgroup) [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, (ν i).IsHaarMeasure] (s : ι → ℝ)
    (w : ι → List (Matrix (Fin 2) (Fin 2) ℂ))
    (f : ∀ i, PrincipalSeries (s i)) (g : ∀ i, PrincipalSeries (-s i)) :
    productBoundary μ s (fun i => matrixWord (s i) (w i) (f i)) g =
      (-1 : ℂ)^(∑ i, (w i).length) *
        productBoundary μ s f (fun i => matrixWord (-s i) (w i).reverse (g i)) := by
  rw [productBoundary_factor μ ν, productBoundary_factor μ ν]
  simp_rw [quotientBoundary_word_adjoint ρ]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
end DedekindZetaZeroFree.CurrentComplexBoundary

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactDerivatives.SumPairing
section






noncomputable section
open scoped Classical BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
set_option backward.isDefEq.respectTransparency false
variable {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
variable {κ κ₂ : Type*} [Fintype κ] [Fintype κ₂]
theorem compact_pairing_sum (μ : Measure α) [IsFiniteMeasure μ]
    (c : κ → ℂ) (d : κ₂ → ℂ) (f : κ → α → ℂ) (g : κ₂ → α → ℂ)
    (hf : ∀i,Continuous (f i)) (hg : ∀j,Continuous (g j)) :
    (∫x, (∑i,c i*f i x)*star (∑j,d j*g j x) ∂μ) =
      ∑i, ∑j, c i*star (d j)*(∫x,f i x*star (g j x) ∂μ) := by
  have hi (i : κ) (j : κ₂) : Integrable (fun x => c i*star (d j)*(f i x*star (g j x))) μ :=
    ((continuous_const.mul ((hf i).mul (hg j).star))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (x : α) : (∑i,c i*f i x)*star (∑j,d j*g j x) =
      ∑i,∑j,c i*star (d j)*(f i x*star (g j x)) := by
    simp only [star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hmem
    apply Finset.sum_congr rfl
    intro j hmemj
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i hmem
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul]
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.TranslationFlow
section






noncomputable section
open scoped Classical Topology Matrix.Norms.Operator
namespace DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts KPCplxCharacterHaar
set_option backward.isDefEq.respectTransparency false

def sourceFlow (X : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : ComplexGL2 :=
  KPSmoothActualFlowData.matrixExponential ((t:ℂ) • X)

theorem sourceFlow_zero (X : Matrix (Fin 2) (Fin 2) ℂ) : sourceFlow X 0=1 := by
  apply Units.ext
  simp [sourceFlow,KPSmoothActualFlowData.matrixExponential]

theorem sourceFlow_add (X : Matrix (Fin 2) (Fin 2) ℂ) (r t : ℝ) :
    sourceFlow X (r+t)=sourceFlow X r*sourceFlow X t := by
  apply Units.ext
  change NormedSpace.exp (((r+t:ℝ):ℂ) • X)=NormedSpace.exp ((r:ℂ) • X)*NormedSpace.exp ((t:ℂ) • X)
  rw [Complex.ofReal_add,add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl X).smul_left (r:ℂ)).smul_right (t:ℂ))

theorem sourceTranslate_add (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) (r t : ℝ) (v : PrincipalSeries s) :
    KPCplxPrincipalSeriesCharts.rightTranslate s (sourceFlow X r)
      (KPCplxPrincipalSeriesCharts.rightTranslate s (sourceFlow X t) v)=
    KPCplxPrincipalSeriesCharts.rightTranslate s (sourceFlow X (r+t)) v := by
  apply Subtype.ext
  funext g
  simp only [KPCplxPrincipalSeriesCharts.rightTranslate,sourceFlow_add,mul_assoc]

theorem sourceDerivative_neg (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) (v : PrincipalSeries s) :
    NativeComplexHCOperators.derivative s (-X) v = -NativeComplexHCOperators.derivative s X v := by
  apply Subtype.ext
  funext g
  have hd := NativeComplexHCOperators.hasDerivAt_flow s X v g
  rw [←neg_zero] at hd
  have h := hd.scomp 0 (show HasDerivAt (fun t : ℝ=> -t) (-1) 0 from (hasDerivAt_id (0:ℝ)).neg)
  have he : (fun t : ℝ=>v (g*KPSmoothActualFlowData.matrixExponential (((-t):ℂ) • X)))=
      fun t : ℝ=>v (g*KPSmoothActualFlowData.matrixExponential ((t:ℂ) • (-X))) := by
    funext t
    simp only [Complex.ofReal_neg,neg_smul,smul_neg]
  simp only [Function.comp_def,Complex.ofReal_neg] at h
  rw [he] at h
  have H := (NativeComplexHCOperators.hasDerivAt_flow s (-X) v g).unique h
  simpa using H

theorem sourceFlow_neg (X : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    sourceFlow (-X) t=sourceFlow X (-t) := by
  simp only [sourceFlow,Complex.ofReal_neg,neg_smul,smul_neg]

theorem sourceTranslate_inverse (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (v : PrincipalSeries s) :
    KPCplxPrincipalSeriesCharts.rightTranslate s (sourceFlow (-X) t)
      (KPCplxPrincipalSeriesCharts.rightTranslate s (sourceFlow X t) v)=v := by
  rw [sourceFlow_neg,sourceTranslate_add,neg_add_cancel,sourceFlow_zero]
  apply Subtype.ext
  funext g
  simp only [KPCplxPrincipalSeriesCharts.rightTranslate,mul_one]
end DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Flows.LowerUnipotent
section







noncomputable section
open scoped Classical Topology Matrix Matrix.Norms.Operator
namespace DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPSmoothActualFlowData
open _root_.DedekindZetaZeroFree.RootDerivatives renaming exp_upper → RootDerivatives.exp_upper
set_option backward.isDefEq.respectTransparency false

def lowerGL (z : ℂ) : ComplexGL2 :=
  Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection (i:=1) (j:=0) (by decide) z)

theorem lowerGL_val (z : ℂ) : (lowerGL z : Matrix (Fin 2) (Fin 2) ℂ)=!![1,0;z,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerGL,Matrix.SpecialLinearGroup.toGL,Matrix.SpecialLinearGroup.transvection_coe,Matrix.transvection]

theorem exp_lower (z : ℂ) : NormedSpace.exp (!![0,0;z,0] : Matrix (Fin 2) (Fin 2) ℂ)=!![1,0;z,1] := by
  have he : (!![0,0;z,0] : Matrix (Fin 2) (Fin 2) ℂ)=(!![0,z;0,0])ᵀ := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  rw [he,Matrix.exp_transpose,RootDerivatives.exp_upper]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sourceFlow_lower_real (t : ℝ) : sourceFlow (basisMatrix 4) t=lowerGL (t:ℂ) := by
  apply Units.ext
  change NormedSpace.exp ((t:ℂ) • basisMatrix 4)=_
  have hm : (t:ℂ) • basisMatrix 4=(!![0,0;(t:ℂ),0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [basisMatrix,sl2Matrix,Matrix.smul_apply,smul_eq_mul]
  rw [hm,exp_lower,lowerGL_val]

theorem sourceFlow_lower_imag (t : ℝ) : sourceFlow (basisMatrix 5) t=lowerGL (Complex.I*(t:ℂ)) := by
  apply Units.ext
  change NormedSpace.exp ((t:ℂ) • basisMatrix 5)=_
  have hm : (t:ℂ) • basisMatrix 5=(!![0,0;Complex.I*(t:ℂ),0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [basisMatrix,sl2Matrix,Matrix.smul_apply,smul_eq_mul,mul_comm]
  rw [hm,exp_lower,lowerGL_val]

theorem lowerGL_flow_factor (z : ℂ) :
    lowerGL z=sourceFlow (basisMatrix 4) z.re*sourceFlow (basisMatrix 5) z.im := by
  rw [sourceFlow_lower_real,sourceFlow_lower_imag]
  apply Units.ext
  change (lowerGL z : Matrix (Fin 2) (Fin 2) ℂ)= (lowerGL (z.re:ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * (lowerGL (Complex.I*(z.im:ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [lowerGL_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  exact (Complex.re_add_im z).symm.trans (by ring)
end DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RestrictedTensors.FiniteStageCyclicity
section






noncomputable section
open scoped Classical TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.HCGeneration

section Algebraic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
variable {A : ι → Type*} (op : ∀ i, A i → Module.End ℂ (V i))

def tupleOperator (a : ∀ i, A i) : Module.End ℂ (PiTensorProduct ℂ V) :=
  PiTensorProduct.map (fun i => op i (a i))

def tupleOrbitSpan (v : ∀ i, V i) : Submodule ℂ (PiTensorProduct ℂ V) :=
  Submodule.span ℂ (Set.range (fun a => tupleOperator op a (PiTensorProduct.tprod ℂ v)))

private theorem tprod_mem_of_slot_spans (v x : ∀ i, V i)
    (hx : ∀ i, x i ∈ Submodule.span ℂ (Set.range (fun a => op i a (v i)))) :
    PiTensorProduct.tprod ℂ x ∈ tupleOrbitSpan op v := by
  let P (s : Finset ι) : Prop := ∀ y : ∀ i, V i,
    (∀ i ∈ s, y i ∈ Submodule.span ℂ (Set.range (fun a => op i a (v i)))) →
    (∀ i, i ∉ s → ∃ a, y i = op i a (v i)) →
    PiTensorProduct.tprod ℂ y ∈ tupleOrbitSpan op v
  have hP : ∀ s, P s := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y hy ho
      choose a ha using fun i => ho i (by simp)
      have he : y = fun i => op i (a i) (v i) := funext ha
      rw [he]
      exact Submodule.subset_span ⟨a, PiTensorProduct.map_tprod _ _⟩
    | @insert i s hi ih =>
      intro y hy ho
      have hyi := hy i (Finset.mem_insert_self i s)
      have hm : ∀ z ∈ Submodule.span ℂ (Set.range (fun a => op i a (v i))),
          PiTensorProduct.tprod ℂ (Function.update y i z) ∈ tupleOrbitSpan op v := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨a, rfl⟩ := hz
          apply ih
          · intro j hj
            rw [Function.update_of_ne (by intro h; subst j; exact hi hj)]
            exact hy j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases hji : j = i
            · subst j; exact ⟨a, by simp⟩
            · rw [Function.update_of_ne hji]
              exact ho j (by simpa [hji, hj])
        | zero =>
          rw [(PiTensorProduct.tprod ℂ).map_coord_zero i (by simp)]
          exact Submodule.zero_mem _
        | add z u hz hu ihz ihu =>
          rw [(PiTensorProduct.tprod ℂ).map_update_add]
          exact Submodule.add_mem _ ihz ihu
        | smul c z hz ihz =>
          rw [(PiTensorProduct.tprod ℂ).map_update_smul]
          exact Submodule.smul_mem _ c ihz
      simpa only [Function.update_eq_self] using hm (y i) hyi
  apply hP Finset.univ x
  · exact fun i _ => hx i
  · intro i hi
    exact (hi (Finset.mem_univ i)).elim

theorem tupleOrbitSpan_eq_top (v : ∀ i, V i)
    (hv : ∀ i, Submodule.span ℂ (Set.range (fun a => op i a (v i))) = ⊤) :
    tupleOrbitSpan op v = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    apply Submodule.smul_mem
    apply tprod_mem_of_slot_spans
    intro i
    rw [hv i]
    exact Submodule.mem_top
  | add x y hx hy => exact Submodule.add_mem _ hx hy
end Algebraic

open MomentSources KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (M : ∀ q, LocalImageData R q)

abbrev LocalOperation : KPHilbert.Place F → Type
  | Sum.inl _ => List ComplexGenerator
  | Sum.inr q => KPLocalExceptionalConstruction.ActualCover F R.A.zeta12 R.A.primitive_zeta12 q

def localOperation (p : KPHilbert.Place F) :
    LocalOperation R p → Module.End ℂ (actualLocal R M p) := by
  cases p with
  | inl w => exact complexWord
  | inr q =>
    exact fun a => KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
      R.A.primitive_zeta12 q (M q).inducing (M q).inducing.polarization (M q).haar (M q).haar_integer a

theorem localOperation_cyclic (p : KPHilbert.Place F) (v : actualLocal R M p) (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range (fun a => localOperation R M p a v)) = ⊤ := by
  cases p with
  | inl w => exact complexWordSpan_eq_top v hv
  | inr q => exact finite_orbit_span R M q v hv

theorem actual_stage_cyclic (s : Finset (KPHilbert.Place F))
    (v : ∀ p : s, actualLocal R M p) (hv : ∀ p, v p ≠ 0) :
    tupleOrbitSpan (fun p : s => localOperation R M p) v = ⊤ := by
  apply tupleOrbitSpan_eq_top
  exact fun p => localOperation_cyclic R M p (v p) (hv p)

end DedekindZetaZeroFree.FourierContinuation.HCGeneration

end

end
