-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0535
public import DZ436.P0454
public import DZ436.P0519
public import DZ436.P0434
public import DZ436.P0488
public import DZ436.P0518
public import DZ436.P0567
public import DZ436.P0442
public import DZ436.P0388
public import DZ436.P0323
public import DZ436.P0244
public import DZ436.P0394
public import DZ436.P0597
public import DZ436.P0599
public import DZ436.P0273
public import DZ436.P0252
public import DZ436.P0595
public import DZ436.P0502
public import DZ436.P0395
public import DZ436.P0609
public import DZ436.P0503
public import DZ436.P0472
public import DZ436.P0600
public import DZ436.P0241

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Theta.Digits.FiniteCharacterMasks
section






noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources NumberField
open scoped Classical BigOperators
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem character_order (p : ThetaBranch.ExteriorPrime R.A) :
    orderOf (ThetaBranch.residueCharacter R.A R.σ p) = 6 :=
  DHCubic.orderOf_normalizedSextic_complex F R.A p.val p.property R.σ _
    (DHCubic.existsUnique_normalizedSextic F R.A p.val p.property).exists.choose_spec

theorem mask_mul_kernel {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (z : kˣ) (hz : χ z = 1)
    (j : Fin 6) (d : k) :
    sexticFourierMask χ ψ j (z * d) = sexticFourierMask χ ψ j d := by
  have hzero : (z : k) * d = 0 ↔ d = 0 := mul_eq_zero.trans (by simp)
  by_cases hj : j.val = 0
  · simp only [sexticFourierMask, if_pos hj, hzero]
  · have hz' : (χ⁻¹ ^ j.val) (z : k) = 1 := by
      rw [MulChar.pow_apply' χ⁻¹ hj, MulChar.inv_apply_eq_inv', hz]
      simp
    simp only [sexticFourierMask, if_neg hj, hzero, map_mul, hz', one_mul]

theorem mask_mul_sixth {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (hχ : orderOf χ = 6)
    (z : kˣ) (j : Fin 6) (d : k) :
    sexticFourierMask χ ψ j ((z : k) ^ 6 * d) = sexticFourierMask χ ψ j d := by
  have hz : χ ((z ^ 6 : kˣ) : k) = 1 := by
    have h := congrArg (fun c : MulChar k ℂ => c (z : k)) (pow_orderOf_eq_one χ)
    simpa [hχ, MulChar.pow_apply_coe, MulChar.one_apply z.isUnit, map_pow] using h
  exact mask_mul_kernel χ ψ (z ^ 6) hz j d

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.WeylInvariantAverages
section







noncomputable section
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources NumberField MeasureTheory
open scoped Classical BigOperators
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem rationalLift_mk (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12
      (Matrix.ProjGenLinGroup.mk g) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.rationalHom F R.A.zeta12 R.A.primitive_zeta12 g) := by
  rw [KPLiteralExceptionalResidue.rationalLift_eq_constructed]
  exact (KPGlobalResidualConstruction.ElementaryOutputs.rationalSplitting
    F R.A.zeta12 R.A.primitive_zeta12).on_matrix g

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.AdelicPhases
section








noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources NumberField IsDedekindDomain
open scoped Classical BigOperators
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem rational_mul_local (p : KPFinitePlace F) (a : F) (x : p.adicCompletion F) :
    algebraMap F (KPAdeles F) a * KPRationalAdelicSplitting.localAdele F (Sum.inr p) x =
      KPRationalAdelicSplitting.localAdele F (Sum.inr p)
        (algebraMap F (p.adicCompletion F) a * x) := by
  apply Prod.ext
  · change (algebraMap F (KPAdeles F) a).1 * 0 = 0
    exact mul_zero _
  · apply Subtype.ext
    funext q
    change (algebraMap F (q.adicCompletion F) a) *
      (RestrictedProduct.single (fun q : KPFinitePlace F => q.adicCompletionIntegers F) p x) q =
      (RestrictedProduct.single (fun q : KPFinitePlace F => q.adicCompletionIntegers F) p
        (algebraMap F (p.adicCompletion F) a * x)) q
    by_cases h : q = p
    · subst q
      simp
    · simp [RestrictedProduct.single_eq_of_ne _ _ h]

theorem trace_local (p : KPFinitePlace F) (x : p.adicCompletion F) :
    adelicTraceCharacter F (KPRationalAdelicSplitting.localAdele F (Sum.inr p) x) =
      ResidueTrace.localTraceCharacter p x := by
  rw [KPRationalAdelicSplitting.localAdele, adelicTraceCharacter_finite_single,
    ← CodifferentResidueSieve.localTraceCharacter_eq_localFiniteCharacter]

theorem digitParameter_phase (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) (a : F) :
    (adelicTraceCharacter F (algebraMap F (KPAdeles F) a * digitParameter R m d) : ℂ) =
      ∏ p : ThetaDigitAverage.rowPrimes R.A m.val m.property,
        (ResidueTrace.localTraceCharacter p.val
          (algebraMap F (p.val.adicCompletion F) a *
            (-algebraMap (𝓞 F) (p.val.adicCompletion F)
              ((ThetaDigitAverage.residueLifts (ThetaDigitAverage.rowPrimes R.A m.val m.property)).lift p (d p)) /
              algebraMap F (p.val.adicCompletion F)
                (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A ⟨p.val,
                  ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1⟩) : F))) : ℂ) := by
  have hsum {ι : Type} (s : Finset ι) (f : ι → KPAdeles F) :
      adelicTraceCharacter F (∑ i ∈ s, f i) = ∏ i ∈ s, adelicTraceCharacter F (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
  simp only [digitParameter, Finset.mul_sum, rational_mul_local]
  rw [hsum Finset.univ]
  simp only [trace_local]
  exact map_prod (Circle.coeHom : Circle →* ℂ) _ _

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.RationalMaskFrequencies
section






noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources NumberField IsDedekindDomain
open scoped Classical BigOperators NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem rational_residue_approx (p : KPFinitePlace F) (a : Fˣ)
    (ha : p.valuation F (a : F) ≤ 1) :
    ∃ r : 𝓞 F, p.valuation F ((r : F) - (a : F)) < 1 ∧
      Ideal.Quotient.mk p.asIdeal r = ThetaBranch.unitResidue p a := by
  obtain ⟨r, hr⟩ := p.exists_valuation_sub_lt_of_integer ha (1 : (WithZero (Multiplicative ℤ))ˣ)
  change p.valuation F ((r : F) - (a : F)) < 1 at hr
  refine ⟨r, hr, ?_⟩
  by_cases horder : ThetaBranch.order p a = 0
  · have hs : ThetaBranch.IsUnitResidue p a (ThetaBranch.unitResidue p a) := by
      simpa only [ThetaBranch.unitResidue, dif_pos horder] using
        (ThetaBranch.existsUnique_unitResidue p a horder).exists.choose_spec
    obtain ⟨b, c, hb, hc, he, ht⟩ := hs
    have hcval : p.valuation F (c : F) = 1 := p.valuation_eq_one_iff_notMem.mpr hc
    have hmul : p.valuation F ((c : F) * ((r : F) - (a : F))) < 1 := by
      rw [map_mul, hcval, one_mul]
      exact hr
    have he' : (c : F) * ((r : F) - (a : F)) = ((c * r - b : 𝓞 F) : F) := by
      rw [he]
      have hc0 : (c : F) ≠ 0 := by
        exact_mod_cast (fun h => hc (h ▸ p.asIdeal.zero_mem) : c ≠ 0)
      push_cast
      field_simp
    rw [he'] at hmul
    have hmem : c * r - b ∈ p.asIdeal := (p.valuation_lt_one_iff_mem (K := F) (c * r - b)).mp hmul
    have hred : Ideal.Quotient.mk p.asIdeal c * Ideal.Quotient.mk p.asIdeal r =
        Ideal.Quotient.mk p.asIdeal b := by
      have hh := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      simpa only [map_sub, map_mul, sub_eq_zero] using hh
    rw [ht]
    exact (eq_div_iff (fun h => hc (Ideal.Quotient.eq_zero_iff_mem.mp h))).mpr (by
      simpa only [mul_comm] using hred)
  · have hva : p.valuation F (a : F) ≠ 1 := by
      intro hv
      apply horder
      simp [ThetaBranch.order, hv]
    have hlt : p.valuation F (a : F) < 1 := lt_of_le_of_ne ha hva
    have hrv : p.valuation F (r : F) < 1 := by
      have hh := ValuationClass.map_add_le_max (p.valuation F) ((r : F) - (a : F)) (a : F)
      rw [sub_add_cancel] at hh
      exact hh.trans_lt (max_lt hr hlt)
    rw [ThetaBranch.unitResidue, dif_neg horder]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((p.valuation_lt_one_iff_mem (K := F) r).mp hrv)

theorem generator_valuation (p : ThetaBranch.ExteriorPrime R.A) :
    p.val.valuation F (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F) =
      WithZero.exp (-1 : ℤ) := by
  obtain ⟨r, hr, he⟩ := R.probe.allowed.generates (ThetaBranch.primeIdeal R.A p)
  rw [he]
  have h := SIntegerLocalization.generator_valuation R.A.Sf
    (ThetaBranch.primeIdeal R.A p).val (ThetaBranch.primeIdeal R.A p).property.1
    r hr.1 hr.2 p.val p.property
  simpa [ThetaBranch.primeIdeal, idealPrimeExponent,
    UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible] using h

theorem valuation_le_exp_neg_one {z : WithZero (Multiplicative ℤ)} (hz : z < 1) :
    z ≤ WithZero.exp (-1 : ℤ) := by
  induction z using WithZero.expRecOn with
  | zero => simp
  | exp n =>
    simp only [WithZero.exp_lt_one_iff] at hz
    rw [WithZero.exp_le_exp]
    omega

theorem rational_local_phase (p : ThetaBranch.ExteriorPrime R.A) (a : Fˣ)
    (ha : p.val.valuation F (a : F) ≤ 1) (s : 𝓞 F) :
    (ResidueTrace.localTraceCharacter p.val
      (algebraMap F (p.val.adicCompletion F) (a : F) *
        (-algebraMap (𝓞 F) (p.val.adicCompletion F) s) /
          algebraMap F (p.val.adicCompletion F)
            (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)) : ℂ) =
      Characters.psi R p (ThetaBranch.unitResidue p.val a * Ideal.Quotient.mk p.val.asIdeal s) := by
  obtain ⟨r, hr, hred⟩ := rational_residue_approx p.val a ha
  let g : F := R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p)
  have hg : p.val.valuation F g = WithZero.exp (-1 : ℤ) := generator_valuation R p
  have hs : p.val.valuation F (s : F) ≤ 1 := p.val.valuation_le_one s
  have hi : algebraMap F (p.val.adicCompletion F) (((r : F) - (a : F)) * (s : F) / g) ∈
      p.val.adicCompletionIntegers F := by
    change Valued.v (algebraMap F (p.val.adicCompletion F) _) ≤ 1
    change Valued.v (((((r : F) - (a : F)) * (s : F) / g) : F) : p.val.adicCompletion F) ≤ 1
    rw [HeightOneSpectrum.adicCompletion.valued_coe, map_div₀, hg]
    apply (div_le_one₀ (by simp)).mpr
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hs zero_le).trans (by
      simpa using valuation_le_exp_neg_one hr)
  have hc := CodifferentResidueSieve.localTraceCharacter_eq_one_of_integral p.val _ hi
  rw [← hred, ← map_mul, TraceHaarTransport.divided_negative_trace R p (r * s)]
  have he : algebraMap F (p.val.adicCompletion F) (a : F) *
      (-algebraMap (𝓞 F) (p.val.adicCompletion F) s) /
        algebraMap F (p.val.adicCompletion F) g =
      algebraMap F (p.val.adicCompletion F) (((r : F) - (a : F)) * (s : F) / g) +
        algebraMap F (p.val.adicCompletion F) (-(((r * s : 𝓞 F) : F) / g)) := by
    simp only [map_div₀, map_mul, map_sub, map_neg,
      ← IsScalarTower.algebraMap_apply (𝓞 F) F (p.val.adicCompletion F)]
    push_cast
    ring
  rw [he, AddChar.map_add_eq_mul, hc, one_mul]

theorem digitParameter_rational_phase (m : ThetaReflectionData.Row R.A) (a : Fˣ)
    (ha : ∀ p ∈ ThetaDigitAverage.rowPrimes R.A m.val m.property,
      p.valuation F (a : F) ≤ 1)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    (adelicTraceCharacter F (algebraMap F (KPAdeles F) (a : F) * digitParameter R m d) : ℂ) =
      ∏ p : ThetaDigitAverage.rowPrimes R.A m.val m.property,
        let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
        Characters.psi R ⟨p.val, hp⟩ (ThetaBranch.unitResidue p.val a * d p) := by
  rw [digitParameter_phase R]
  apply Finset.prod_congr rfl
  intro p _
  have h := rational_local_phase R ⟨p.val,
    ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1⟩
    a (ha p.val p.property)
    ((ThetaDigitAverage.residueLifts (ThetaDigitAverage.rowPrimes R.A m.val m.property)).lift p (d p))
  rw [ThetaDigitAverage.ResidueLifts.residue_lift] at h
  convert h using 2 <;> ring

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.TracePhasesAndMaskInversion
section






noncomputable section
open scoped NumberField Classical
open NumberField
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem sextic_fourier_mask_inversion (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) (j : Fin 6) (t : DHCubic.Residue F p.val) :
    (∑ d : DHCubic.Residue F p.val,
      sexticFourierMask (ThetaBranch.residueCharacter R.A R.σ p) (Characters.psi R p) j d *
        Characters.psi R p (t * d)) =
      sexticUnitPower (ThetaBranch.residueCharacter R.A R.σ p) j t := by
  have ho : orderOf (ThetaBranch.residueCharacter R.A R.σ p) = 6 :=
    DHCubic.orderOf_normalizedSextic_complex F R.A p.val p.property R.σ _
      (DHCubic.existsUnique_normalizedSextic F R.A p.val p.property).exists.choose_spec
  have hd := MulChar.orderOf_dvd_card_sub_one (DHCubic.Residue F p.val)
    (ThetaBranch.residueCharacter R.A R.σ p)
  rw [ho] at hd
  obtain ⟨n, hn⟩ := hd
  have hc := Fintype.one_lt_card (α := DHCubic.Residue F p.val)
  have he : Fintype.card (DHCubic.Residue F p.val) = 6 * n + 1 := by omega
  have hq : Nat.Coprime (Fintype.card (DHCubic.Residue F p.val)) 6 := by
    rw [he, Nat.coprime_comm]
    simp
  exact sexticFourierMask_sum _ _ ho (Characters.primitive R p) hq j t

namespace QuotientDescent
abbrev Digits (R : PrincipalMellin.ActualRecipe S η) (m : ThetaReflectionData.Row R.A) :=
  ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)

theorem selected_digit_phase (R : PrincipalMellin.ActualRecipe S η)
    (m : ThetaReflectionData.Row R.A) (a : Fˣ)
    (ha : ∀ p ∈ ThetaDigitAverage.rowPrimes R.A m.val m.property,
      p.valuation F (a : F) ≤ 1) (d : Digits R m) :
    (adelicTraceCharacter F
      (algebraMap F (KPAdeles F) (a : F) * digitParameter R m d) : ℂ) =
    ∏ p : ThetaDigitAverage.rowPrimes R.A m.val m.property,
      let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
      Characters.psi R ⟨p.val, hp⟩ (ThetaBranch.unitResidue p.val a * d p) := by
  exact DedekindZetaZeroFree.DigitMasks.digitParameter_rational_phase R m a ha d

end QuotientDescent
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.CompactDigitContinuity
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem theta_upper_integrable {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R) :
    Integrable (fun q : KPAdditiveQuotient F => T.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) Q.dq :=
  CompactPeriodAnalyticity.CompactPeriod.cleared_integrable T v 0 (Metric.mem_ball_self T.radius_pos) g

theorem theta_upper_joint_continuous {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) :
    Continuous (fun p : Group R × KPAdditiveQuotient F => T.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out p.2) * p.1)) := by
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  apply ((IsOpenQuotientMap.id (X := Group R)).prodMap
    (QuotientAddGroup.isOpenQuotientMap_mk
      (N := AdeleRing.principalSubgroup (𝓞 F) F))).continuous_comp_iff.mp
  have hc : Continuous (fun p : Group R × KPAdeles F => T.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 p.2 * p.1)) :=
    (T.smooth v 0 (Metric.mem_ball_self T.radius_pos)).1.comp
      (((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
        F R.A.zeta12 R.A.primitive_zeta12).comp continuous_snd).mul continuous_fst)
  simpa only [Function.comp_def, Prod.map, id_eq, Realization.theta,
    CompactPeriodAnalyticity.CompactPeriod.cleared_integrand_mk T v 0 (Metric.mem_ball_self T.radius_pos),
    Pi.mul_apply] using hc

theorem upper_continuous {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) : Continuous (upper R Q.dq (T.theta v)) := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  have hi := theta_upper_integrable R T v
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
    (theta_upper_joint_continuous R T v).continuousOn (by simp)

theorem upperDigits_continuous {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool) :
    Continuous (upperDigits R Q T v m b) := by
  apply continuous_finsetSum
  intro d _
  exact continuous_const.mul ((upper_continuous R T v).comp (signedArgument_continuous R m b d))

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.ExteriorSphericalInvariance
section






noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources NumberField MeasureTheory Filter
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem cleared_right_fixed {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (k : Group R)
    (hk : ∀ s g, (Q.flat v).val s (g * k) = (Q.flat v).val s g)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) (g : Group R) :
    T.cleared v s (g * k) = T.cleared v s g := by
  have hopen : IsOpen {z : ℂ | (1 : ℝ) / 3 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1 : ℂ) ∈ {z : ℂ | (1 : ℝ) / 3 < z.re} := by norm_num
  have hnear : (fun z => T.E v z (g * k)) =ᶠ[𝓝[≠] (1 : ℂ)] (fun z => T.E v z g) := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h1)] with z hz
    rw [T.chamber v z hz (g * k), T.chamber v z hz g]
    unfold KPLiteralRaw.eisenstein
    apply tsum_congr
    intro c
    rw [← mul_assoc, hk]
  have htop : meromorphicOrderAt (fun z => T.E v z (g * k) - T.E v z g) 1 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hnear] with z hz
    exact sub_eq_zero.mpr hz
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) T.radius := Metric.mem_ball_self T.radius_pos
  have htop0 := ((T.meromorphic v (g * k)).sub (T.meromorphic v g)).meromorphicOrderAt_eq_top_of_isPreconnected
    KPContinuation.spectralDomain_isConnected.isPreconnected
    (KPContinuation.convergenceHalfPlane_subset_spectralDomain h1) (T.disc_domain hz) htop
  have hcleared : (fun z => T.cleared v z (g * k)) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => T.cleared v z g) := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop0,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) T.radius_pos), self_mem_nhdsWithin]
      with z he hz hz0
    have ha := congrFun (T.clears v z hz hz0) (g * k)
    have hb := congrFun (T.clears v z hz hz0) g
    simp only [Pi.smul_apply, smul_eq_mul] at ha hb
    change T.E v z (g * k) - T.E v z g = 0 at he
    rw [ha, hb, sub_eq_zero.mp he]
  have ha := T.analytic v (g * k)
  have hb := T.analytic v g
  have he := ((ha 0 hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hb 0 hz).continuousAt).mp hcleared
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball (0 : ℂ) T.radius).isPreconnected
    hz he hs

theorem theta_exterior_spherical {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (p : KPFinitePlace F) (hp : p ∉ R.A.Sf)
    (k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (hk : k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (g : Group R) :
    T.theta v (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
      T.theta v g :=
  cleared_right_fixed R T v _ (fun s g => Q.exterior_spherical v s p hp k hk g)
    0 (Metric.mem_ball_self T.radius_pos) g

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Cusps.BalancedFramesAndRayGeometry
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField NNReal ENNReal Topology BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.CurrentBoundaryFrame
open KPMsGreenFlux KPContFlatArchDiagonalMultiplier
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames renaming balancedArch_eq_section → balancedArch_eq_section
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.GradientCollar renaming balancedArch_basepoint → balancedArch_basepoint
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
def shapeAt (b : KPCuspCharts.Shape F) : NumberField.InfinitePlace F → ℝ := fun w => b.val ((Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex}) ⟨w,KPHilbert.infinite_isComplex F ζ hζ w⟩)
theorem shapeAt_sum (b : KPCuspCharts.Shape F) : ∑ w, shapeAt (ζ := ζ) (hζ := hζ) b w = 0 := by
  let e : NumberField.InfinitePlace F ≃ Fin (KPCuspLogShape.dimension F) :=
    (Equiv.subtypeUnivEquiv (fun w => KPHilbert.infinite_isComplex F ζ hζ w)).symm.trans
      (Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex})
  change ∑ w, b.val (e w) = 0
  rw [Equiv.sum_comp e]
  exact b.property
theorem heights_sum (p : KPCuspCharts.Cross F) (t : ℝ) :
    ∑ i, KPContinuation.ChamberFlatCasimir.heights F ζ hζ (KPCuspCharts.toArch F (p,t)) i =
      (Fintype.card (NumberField.InfinitePlace F) : ℝ) * t := by
  have he : KPContinuation.ChamberFlatCasimir.heights F ζ hζ (KPCuspCharts.toArch F (p,t)) =
      fun i => t + shapeAt (ζ := ζ) (hζ := hζ) p.2 i := rfl
  rw [he, Finset.sum_add_distrib, shapeAt_sum, add_zero]
  simp

theorem balanced_insertion_factor (p : KPCuspCharts.Cross F)
    (k : KPMsGreenFlux.K F) (r : ℝ) :
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPMsGreenFlux.balancedArch (ζ := ζ) (hζ := hζ) p k r) =
    KPGlobalTorusFunctionData.N F ζ hζ
      (KPContinuation.ChamberFlatCasimir.horizontalAdele F ζ hζ
        (KPCuspCharts.toArch F (p,KPMsFixedHaarDisintegration.logHeight (F := F) r)), 0) *
      (aInfinity F ζ hζ (KPContinuation.ChamberFlatCasimir.heights F ζ hζ
        (KPCuspCharts.toArch F (p,KPMsFixedHaarDisintegration.logHeight (F := F) r)))).val *
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (fun i => (k i).val) := by
  have he : KPMsGreenFlux.balancedArch (ζ := ζ) (hζ := hζ) p k r =
      KPMsGreenFlux.balancedArch (ζ := ζ) (hζ := hζ) p 1 r * (fun i => (k i).val) := by
    funext i
    simp only [KPMsGreenFlux.balancedArch, Pi.one_apply, OneMemClass.coe_one,
      mul_one, Pi.mul_apply]
  rw [he, balancedArch_eq_section p _ r rfl,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1,
    KPContinuation.ChamberFlatCasimir.iwasawa_insertion]

variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

def cuspOffset (j : Cusps A) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup) :
    KPMsFixedHaarDisintegration.Radius :=
  KPMsAngularSourceRecipe.finiteOffset F ζ hζ
    (KPMsActualCuspSource.rationalLift F ζ hζ ((A.cuspAtlas j.1).representative j.2))
    ((A.representative j.1 * KPCuspGenuineMonodromy.central F ζ hζ ε * u.val).val)

def actualPoint (j : Cusps A) (p : KPCuspCharts.Cross F) (k : K F)
    (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup) (r : ℝ) : Cover F ζ hζ :=
  (cuspRepresentative A j)⁻¹ * KPBoundedCuspFrames.actualCuspLift A j p k r *
    KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val

theorem actual_ray_norm (j : Cusps A) (p : KPCuspCharts.Cross F) (k : K F)
    (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup) (r : ℝ) (hr : 0 < r) :
    ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ) (actualPoint A j p k ε u r) : ℝ≥0) : ℝ) =
        (cuspOffset A j ε u).val * r := by
  let σ := (A.cuspAtlas j.1).representative j.2
  let a := KPMsActualCuspSource.archRational F σ *
    balancedArch (ζ := ζ) (hζ := hζ) p k r
  let c : KPFiniteCuspAtlas.FiniteCover F ζ hζ :=
    A.representative j.1 * KPCuspGenuineMonodromy.central F ζ hζ ε * u.val
  have ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F σ (KPCuspCharts.toArch F
        (p,KPMsFixedHaarDisintegration.logHeight (F := F) r)) := by
    rw [KPMsActualCuspSource.archBasepoint_rational_mul, balancedArch_basepoint]
  have hn := KPMsAngularSourceRecipe.actual_frame_norm_factorization
    F ζ hζ σ a c p (KPMsFixedHaarDisintegration.logHeight (F := F) r) ha
  have hσ : KPMsActualCuspSource.rationalLift F ζ hζ σ = cuspRepresentative A j := by
    have h := KPMsActualCuspSource.rationalLift_mk F ζ hζ σ.out
    rw [show Matrix.ProjGenLinGroup.mk σ.out = σ from Quotient.out_eq _] at h
    exact h.trans (KPRationalAdelicSplitting.rationalPGLHom_mk F ζ hζ _).symm
  have hp : actualPoint A j p k ε u r =
      (KPMsActualCuspSource.rationalLift F ζ hζ σ)⁻¹ *
        KPMsAngularSourceRecipe.frame F ζ hζ a c.val := by
    unfold actualPoint KPMsAngularSourceRecipe.frame
    rw [hσ, KPBoundedCuspFrames.actualCuspLift_arch_finite_formula]
    change (_ * (_ * _)) * _ * _ = _ * (_ * ((_ * _) * _))
    have ha' : a = (fun w => Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map w.embedding ((A.cuspAtlas j.1).representative j.2).out)) *
          balancedArch (ζ := ζ) (hζ := hζ) p k r := rfl
    have hcentral : (KPCuspGenuineMonodromy.central F ζ hζ ε).val =
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε := rfl
    rw [ha', hcentral]
    group
  rw [hp]
  have hd : (2 * (KPCuspLogShape.dimension F : ℝ)) ≠ 0 := by
    have h := KPCuspLogShape.dimension_pos F hF
    positivity
  have he : Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) *
      KPMsFixedHaarDisintegration.logHeight (F := F) r) = r := by
    unfold KPMsFixedHaarDisintegration.logHeight
    rw [mul_div_cancel₀ _ hd, Real.exp_log hr]
  exact hn.trans (congrArg (fun x => (cuspOffset A j ε u).val * x) he)

end DedekindZetaZeroFree.CurrentBoundaryFrame

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Cusps.ScalarRadialNormalization
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open scoped Classical NumberField NNReal ENNReal Topology BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.CurrentBoundaryFrame
open KPMsGreenFlux KPContFlatArchDiagonalMultiplier KPMsActualAngularSource
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable (φ : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
variable (ha : ∀ (u : NumberField.InfinitePlace F → ℝ) g,
  φ ((aInfinity F ζ hζ u).val * g) =
    Complex.exp ((2:ℂ) * ((∑v, u v : ℝ):ℂ)) * φ g)
variable (hn : ∀ n g, φ (KPGlobalTorusFunctionData.N F ζ hζ n * g) = φ g)

private theorem radialSection_eq (w : NumberField.InfinitePlace F)
    (r : KPMsFixedHaarDisintegration.Radius) :
    KPMsFixedHaarDisintegration.radialSection F ζ hζ w r =
      (aInfinity F ζ hζ (fun v => if v = w then Real.log r.val / 2 else 0)).val := by
  change KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ _ =
    KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ _
  congr 1
  funext v
  by_cases hv : v = w
  · simp only [KPMsFixedHaarDisintegration.positiveSlots, hv, if_pos]
    rw [Real.exp_half, Real.exp_log r.property]
  · simp [KPMsFixedHaarDisintegration.positiveSlots,hv]

include ha in
theorem scalar_radial (w : NumberField.InfinitePlace F)
    (r : KPMsFixedHaarDisintegration.Radius) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    φ (KPMsFixedHaarDisintegration.radialSection F ζ hζ w r * g) = (r.val:ℂ)*φ g := by
  rw [radialSection_eq, ha]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_pos]
  rw [show (2:ℂ)*((Real.log r.val/2:ℝ):ℂ) = (Real.log r.val:ℂ) by push_cast; ring,
    ← Complex.ofReal_exp,Real.exp_log r.property]

include ha in
theorem scalar_normalization (D : Iwasawa F ζ hζ)
    (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ) (σ g : KPGlobalTorusFunctionData.G F ζ hζ) :
    φ (framedNormalization F ζ hζ D B σ g) =
      ((framedRadius F ζ hζ D σ g).val:ℂ)⁻¹ * φ (σ⁻¹*g) := by
  let r := framedRadius F ζ hζ D σ g
  have h := scalar_radial φ ha B.slot r (framedNormalization F ζ hζ D B σ g)
  simp only [framedNormalization, ← show framedRadius F ζ hζ D σ g = r from rfl,
    mul_inv_cancel_left] at h
  rw [h,← mul_assoc,inv_mul_cancel₀ (show (r.val:ℂ) ≠ 0 by exact_mod_cast r.property.ne'),one_mul]
  rfl

include ha hn in
theorem scalar_corrected_ray
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (j : Cusps A) (p : KPCuspCharts.Cross F) (k : K F)
    (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup) (r : ℝ) (hr : 0<r) :
    φ ((cuspRepresentative A j)⁻¹ * KPBoundedCuspFrames.actualCuspLift A j p k r *
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val) =
      (r:ℂ) * φ (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (fun i => (k i).val) *
        (KPBoundedCuspFrames.actualFiniteRepresentative A j).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val) := by
  unfold KPBoundedCuspFrames.actualCuspLift
  simp only [mul_assoc,inv_mul_cancel_left]
  rw [balanced_insertion_factor]
  simp only [mul_assoc]
  rw [hn,ha,heights_sum]
  have hcard : Fintype.card (NumberField.InfinitePlace F) = KPCuspLogShape.dimension F := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,hF,zero_add]
  have hd := (KPCuspLogShape.dimension_pos F hF).ne'
  have hs : (Fintype.card (NumberField.InfinitePlace F):ℝ) *
      KPMsFixedHaarDisintegration.logHeight (F:=F) r = Real.log r / 2 := by
    rw [hcard,KPMsFixedHaarDisintegration.logHeight]
    field_simp
  rw [hs,show (2:ℂ)*((Real.log r/2:ℝ):ℂ) = (Real.log r:ℂ) by push_cast; ring,
    ← Complex.ofReal_exp,Real.exp_log hr]
end DedekindZetaZeroFree.CurrentBoundaryFrame

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Cusps.NormalizedScalarRay
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open scoped Classical NumberField NNReal ENNReal Topology BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.CurrentBoundaryFrame
open KPMsGreenFlux KPContFlatArchDiagonalMultiplier KPMsActualAngularSource
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable (φ : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
variable (ha : ∀ (u : NumberField.InfinitePlace F → ℝ) g,
  φ ((aInfinity F ζ hζ u).val * g) =
    Complex.exp ((2:ℂ) * ((∑v, u v : ℝ):ℂ)) * φ g)
variable (hn : ∀ n g, φ (KPGlobalTorusFunctionData.N F ζ hζ n * g) = φ g)
include ha hn in
theorem scalar_normalized_actual_ray
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (j : Cusps A) (p : KPCuspCharts.Cross F) (k : K F)
    (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup) (r : ℝ) (hr : 0<r) :
    φ (framedNormalization F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ) B
      (cuspRepresentative A j) (KPBoundedCuspFrames.actualCuspLift A j p k r *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val)) =
      ((cuspOffset A j ε u).val:ℂ)⁻¹ *
        φ (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (fun i => (k i).val) *
          (KPBoundedCuspFrames.actualFiniteRepresentative A j).val *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val) := by
  have hray : (framedRadius F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)
      (cuspRepresentative A j) (KPBoundedCuspFrames.actualCuspLift A j p k r *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val)).val =
      (cuspOffset A j ε u).val * r := by
    simpa only [framedRadius,actualPoint,mul_assoc] using actual_ray_norm A j p k ε u r hr
  rw [scalar_normalization φ ha,hray]
  rw [show (cuspRepresentative A j)⁻¹ *
      (KPBoundedCuspFrames.actualCuspLift A j p k r *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val) =
      (cuspRepresentative A j)⁻¹ * KPBoundedCuspFrames.actualCuspLift A j p k r *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val by group]
  rw [scalar_corrected_ray φ ha hn A j p k ε u r hr]
  push_cast
  have hc : ((cuspOffset A j ε u).val:ℂ) ≠ 0 := by exact_mod_cast (cuspOffset A j ε u).property.ne'
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
end DedekindZetaZeroFree.CurrentBoundaryFrame

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.NormLevelQuotientDescent
section








namespace DedekindZetaZeroFree
namespace ThetaDigitDescent

noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField Classical BigOperators

variable {F : Type} [Field F] [NumberField F]

def residueComparison (A : SArithmeticData F) (p : KPFinitePlace F)
    (hp : p ∉ A.Sf) :
    ThetaDigitAverage.Residue p ≃+*
      (A.R ⧸ Ideal.map (algebraMap (𝓞 F) A.R) p.asIdeal) :=
  Classical.choose (ThetaDigitAverage.residue_SInteger_comparison A p hp)

def residueSixthUnit (A : SArithmeticData F) (p : KPFinitePlace F)
    (hp : p ∉ A.Sf) (u : A.U) : (ThetaDigitAverage.Residue p)ˣ :=
  Units.map (residueComparison A p hp).symm.toRingHom.toMonoidHom
    (Units.map (Ideal.Quotient.mk _).toMonoidHom (A.unitEquiv u ^ 6))

def reindex (A : SArithmeticData F) (P : Finset (KPFinitePlace F))
    (hP : ∀ p ∈ P, p ∉ A.Sf) (u : A.U) :
    ThetaDigitAverage.Dig P ≃ ThetaDigitAverage.Dig P :=
  Equiv.piCongrRight (fun p => (residueSixthUnit A p.val
    (hP p.val p.property) u).mulLeft)

section KP

theorem chi_sixth_pow_eq_one {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (hχ : orderOf χ = 6) {x : k} (hx : x ≠ 0) : χ (x ^ 6) = 1 := by
  have h6 : χ ^ 6 = 1 := by rw [← hχ]; exact pow_orderOf_eq_one χ
  have hx6 : χ x ^ 6 = 1 := by
    rw [← MulChar.pow_apply' χ (by norm_num : (6 : ℕ) ≠ 0) x, h6]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)
  rw [map_pow, hx6]

theorem sexticFourierMask_mul_eq {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (hχ : orderOf χ = 6)
    {γ : k} (hγ : χ γ = 1) (j : Fin 6) (v : k) :
    sexticFourierMask χ ψ j (γ * v) = sexticFourierMask χ ψ j v := by
  have hγ0 : γ ≠ 0 := by
    intro h
    rw [h, MulChar.map_nonunit χ (by simp [IsUnit])] at hγ
    exact one_ne_zero hγ.symm
  have hzv : γ * v = 0 ↔ v = 0 := by
    constructor
    · intro h; exact (mul_eq_zero.mp h).resolve_left hγ0
    · intro h; rw [h, mul_zero]
  by_cases hj : j.val = 0
  · have hmask (w : k) : sexticFourierMask χ ψ j w =
        if w = 0 then 1 - (Fintype.card k : ℂ)⁻¹ else -(Fintype.card k : ℂ)⁻¹ := by
      simp only [sexticFourierMask, if_pos hj]
    rw [hmask, hmask]
    by_cases hv : v = 0
    · subst hv; simp [sexticFourierMask, if_pos hj]
    · rw [if_neg hv, if_neg (fun h => hv (hzv.mp h))]
  · have hg : (χ⁻¹ ^ j.val) γ = 1 := by
      rw [MulChar.pow_apply' χ⁻¹ hj γ, MulChar.inv_apply_eq_inv', hγ, inv_one, one_pow]
    have hγv : (χ⁻¹ ^ j.val) (γ * v) = (χ⁻¹ ^ j.val) v := by
      rw [map_mul, hg, one_mul]
    have hmask (w : k) (hw : w ≠ 0) : sexticFourierMask χ ψ j w =
        (χ⁻¹ ^ j.val) w / sexticMaskGaussSum χ ψ j := by
      simp only [sexticFourierMask, if_neg hj, if_neg hw]
    by_cases hv : v = 0
    · subst hv; simp [sexticFourierMask, if_neg hj]
    · rw [hmask (γ * v) (mul_ne_zero hγ0 hv), hmask v hv, hγv]

def scale (t : F) : KPAdditiveQuotient F →+ KPAdditiveQuotient F := by
  let S := NumberField.AdeleRing.principalSubgroup (𝓞 F) F
  let m : KPAdeles F →+ KPAdeles F :=
    { toFun := fun z => algebraMap F (KPAdeles F) t * z
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  apply QuotientAddGroup.lift S ((QuotientAddGroup.mk' S).comp m)
  rintro z ⟨s, rfl⟩
  change QuotientAddGroup.mk (algebraMap F (KPAdeles F) t *
    algebraMap F (KPAdeles F) s) = 0
  rw [← map_mul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨t * s, rfl⟩

theorem scale_mk (t : F) (x : KPAdeles F) :
    scale (F := F) t (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (algebraMap F (KPAdeles F) t * x) := rfl

theorem scale_continuous (t : F) : Continuous (scale (F := F) t) := by
  apply (QuotientAddGroup.isQuotientMap_mk
    (NumberField.AdeleRing.principalSubgroup (𝓞 F) F)).continuous_iff.mpr
  change Continuous (fun z : KPAdeles F => scale (F := F) t (QuotientAddGroup.mk z))
  simp_rw [scale_mk]
  exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)

theorem scale_inverse (q : Fˣ) (z : KPAdditiveQuotient F) :
    scale (F := F) (q⁻¹ : Fˣ) (scale (F := F) (q : F) z) = z := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [scale_mk, scale_mk, ← mul_assoc, ← map_mul,
    Units.inv_mul, map_one, one_mul]

end KP
end
end ThetaDigitDescent
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.SixthPowerReindexing
section







noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources NumberField
open scoped Classical BigOperators
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem residueSixthUnit_is_sixth (p : ThetaBranch.ExteriorPrime R.A) (u : R.A.U) :
    ∃ z : (ThetaDigitAverage.Residue p.val)ˣ,
      ThetaDigitDescent.residueSixthUnit R.A p.val p.property u = z ^ 6 := by
  refine ⟨Units.map (ThetaDigitDescent.residueComparison R.A p.val p.property).symm.toRingHom.toMonoidHom
    (Units.map (Ideal.Quotient.mk _).toMonoidHom (R.A.unitEquiv u)), ?_⟩
  simp only [ThetaDigitDescent.residueSixthUnit, map_pow]

theorem mask_residueSixthUnit (p : ThetaBranch.ExteriorPrime R.A) (u : R.A.U)
    (j : Fin 6) (d : DHCubic.Residue F p.val) :
    sexticFourierMask (ThetaBranch.residueCharacter R.A R.σ p) (Characters.psi R p) j
      (ThetaDigitDescent.residueSixthUnit R.A p.val p.property u * d) =
    sexticFourierMask (ThetaBranch.residueCharacter R.A R.σ p) (Characters.psi R p) j d := by
  obtain ⟨z, hz⟩ := residueSixthUnit_is_sixth R p u
  rw [hz, Units.val_pow_eq_pow_val]
  exact mask_mul_sixth _ _ (character_order R p) z j d

def digitReindex (m : ThetaReflectionData.Row R.A) (u : R.A.U) :
    ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property) ≃
      ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property) :=
  ThetaDigitDescent.reindex R.A _
    (fun p hp => ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp hp).1) u

theorem digitWeight_reindex (m : ThetaReflectionData.Row R.A) (u : R.A.U)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    digitWeight R m (digitReindex R m u d) = digitWeight R m d := by
  unfold digitWeight
  apply Finset.prod_congr rfl
  intro p _
  exact mask_residueSixthUnit R ⟨p.val,
    ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1⟩
    u (ThetaDigitAverage.rowExponent R.A m.val p.val) (d p)

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.RationalDiagonalInvariance
section








noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources NumberField MeasureTheory
open scoped Classical Topology
open _root_.DedekindZetaZeroFree.ThetaDigitDescent renaming scale → scale
open _root_.DedekindZetaZeroFree.ThetaDigitDescent renaming scale_mk → scale_mk
open _root_.DedekindZetaZeroFree.ThetaDigitDescent renaming scale_continuous → scale_continuous
open _root_.DedekindZetaZeroFree.ThetaDigitDescent renaming scale_inverse → scale_inverse
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem pglA_rational (a : Fˣ) :
    KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a) =
    KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12
      (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d F a 1)) := by
  rw [rationalLift_mk]
  unfold KPRationalAdelicSplitting.pglA
  exact congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12)
    (KPRationalAdelicSplitting.A_rational F R.A.zeta12 R.A.primitive_zeta12 a)

theorem theta_rational_diagonal {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (a : Fˣ) (g : Group R) :
    T.theta v (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a) * g) = T.theta v g := by
  rw [pglA_rational R]
  exact (T.automorphic v).2.1 _ g

theorem upper_rational_diagonal {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (a : Fˣ) (g : Group R) :
    upper R Q.dq (T.theta v)
      (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
        (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a) * g) =
      upper R Q.dq (T.theta v) g := by
  letI : Q.dq.IsAddHaarMeasure := Q.quotientHaar
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  let D := scale (F := F) (a : F)
  have hc : Continuous D := scale_continuous _
  have hsurj : Function.Surjective D := by
    intro z
    exact ⟨scale (F := F) (a⁻¹ : Fˣ) z, scale_inverse a⁻¹ z⟩
  have hinj : Function.Injective D := Function.LeftInverse.injective (scale_inverse a)
  have hmp : MeasurePreserving D Q.dq Q.dq := D.measurePreserving hc hsurj rfl
  let A := KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
    (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a)
  let f := fun q : KPAdditiveQuotient F => T.theta v
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * (A * g))
  have hint : Integrable f Q.dq := theta_upper_integrable R T v (A * g)
  have htrans (q : KPAdditiveQuotient F) : f (D q) = T.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [f, D, scale_mk, Realization.theta,
      CompactPeriodAnalyticity.CompactPeriod.cleared_integrand_mk T v 0 (Metric.mem_ball_self T.radius_pos)]
    change T.theta v (KPRationalAdelicSplitting.pglN F R.A.zeta12 R.A.primitive_zeta12
      (algebraMap F (KPAdeles F) (a : F) * x) * (A * g)) = _
    rw [← mul_assoc, KPRationalAdelicSplitting.quotient_upper_diagonal, mul_assoc]
    have he : (algebraMap F (KPAdeles F) (a : F) * x) *
        (((Units.map (algebraMap F (KPAdeles F)).toMonoidHom a)⁻¹ : (KPAdeles F)ˣ) : KPAdeles F) = x := by
      change (algebraMap F (KPAdeles F) (a : F) * x) *
        algebraMap F (KPAdeles F) ((a⁻¹ : Fˣ) : F) = x
      rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
    rw [he, theta_rational_diagonal R T]
    rfl
  have hi := (hc.isClosedEmbedding hinj).integral_map (μ := Q.dq) f
  rw [hmp.map_eq] at hi
  simp_rw [htrans] at hi
  exact hi

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.SUnitReindexingCongruence
section








noncomputable section
namespace DedekindZetaZeroFree.ThetaForwardQuotientMeasurability.MatrixConstruction
open NumberField IsDedekindDomain
open scoped Classical

namespace ArithmeticCongruence
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (p : KPFinitePlace F) (hp : p ∉ A.Sf)
local instance : ValuativeRel (p.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F p
local instance : (Valued.v : Valuation (p.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
 lemma vmap (x : F) : Valued.v (algebraMap F (p.adicCompletion F) x) = p.valuation F x := by
  exact p.valuedAdicCompletion_eq_valuation' x
 lemma memO (x : p.adicCompletion F) : x ∈ KPTameCompact.O F p ↔ Valued.v x ≤ 1 := by
  change ValuativeRel.valuation (p.adicCompletion F) x ≤ 1 ↔ _
  exact (ValuativeRel.isEquiv _ _).le_one_iff_le_one
def loc : A.R →+* KPTameCompact.O F p :=
  ((algebraMap F (p.adicCompletion F)).comp A.R.val).codRestrict _ (fun x =>
    (memO p _).mpr (by rw [RingHom.comp_apply, vmap]; exact x.property p hp))
lemma loc_val (x : A.R) : ((loc A p hp x : KPTameCompact.O F p) : p.adicCompletion F) =
    algebraMap F (p.adicCompletion F) (x : F) := rfl
lemma loc_int (x : 𝓞 F) : ((loc A p hp (algebraMap (𝓞 F) A.R x) : KPTameCompact.O F p) : p.adicCompletion F) =
    algebraMap (𝓞 F) (p.adicCompletion F) x := by
  change algebraMap F _ (algebraMap (𝓞 F) F x) = _
  exact (IsScalarTower.algebraMap_apply _ _ _ x).symm
private lemma loc_prime (x : 𝓞 F) (hx : x ∈ p.asIdeal) :
    loc A p hp (algebraMap (𝓞 F) A.R x) ∈ KPTameCompact.p F p := by
  rw [KPTameCompact.p, KPLocalCube.maximalIdeal, IsLocalRing.mem_maximalIdeal]
  change ¬ IsUnit _
  rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  apply (ValuativeRel.isEquiv (ValuativeRel.valuation (p.adicCompletion F))
    (Valued.v : Valuation (p.adicCompletion F) (WithZero (Multiplicative ℤ)))).lt_one_iff_lt_one.mpr
  rw [loc_int, IsScalarTower.algebraMap_apply (𝓞 F) F (p.adicCompletion F), vmap]
  exact (p.valuation_lt_one_iff_mem (K := F) x).mpr hx
lemma loc_ideal (x : A.R) (hx : x ∈ Ideal.map (algebraMap (𝓞 F) A.R) p.asIdeal) :
    loc A p hp x ∈ KPTameCompact.p F p := by
  have hle : Ideal.map (algebraMap (𝓞 F) A.R) p.asIdeal ≤ Ideal.comap (loc A p hp) (KPTameCompact.p F p) := by
    rw [Ideal.map_le_iff_le_comap]
    exact fun x hx => loc_prime A p hp x hx
  exact hle hx

set_option synthInstance.maxHeartbeats 180000 in
lemma digit_diff (u : A.U) (P : Finset (KPFinitePlace F)) (hP : ∀ q ∈ P, q ∉ A.Sf)
    (v : ThetaDigitAverage.Dig P) (q : P) :
    let L := ThetaDigitAverage.residueLifts P
    let v' := ThetaDigitDescent.reindex A P hP u v
    algebraMap (𝓞 F) A.R (L.lift q (v' q)) -
      (A.unitEquiv u : A.R) ^ 6 * algebraMap (𝓞 F) A.R (L.lift q (v q)) ∈
        Ideal.map (algebraMap (𝓞 F) A.R) q.val.asIdeal := by
  dsimp only
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [RingHom.map_sub, RingHom.map_mul, map_pow]
  have he := Classical.choose_spec (ThetaDigitAverage.residue_SInteger_comparison A q.val (hP _ q.property))
  change ∀ r, ThetaDigitDescent.residueComparison A q.val (hP _ q.property)
    (Ideal.Quotient.mk q.val.asIdeal r) = Ideal.Quotient.mk _ (algebraMap (𝓞 F) A.R r) at he
  rw [← he, ← he, (ThetaDigitAverage.residueLifts P).residue_lift,
    (ThetaDigitAverage.residueLifts P).residue_lift]
  change ThetaDigitDescent.residueComparison A q.val (hP _ q.property)
    (↑(ThetaDigitDescent.residueSixthUnit A q.val (hP _ q.property) u) * v q) - _ = 0
  rw [map_mul]
  simp [ThetaDigitDescent.residueSixthUnit]

end ArithmeticCongruence

end DedekindZetaZeroFree.ThetaForwardQuotientMeasurability.MatrixConstruction

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.NonconstantQuotientAverage
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem quotientNonconstant_integrable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool) (l : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    Integrable (fun z => quotientTheta R C.sources C.realization C.packet v m b l z -
      quotientUpper R C.sources C.realization C.packet v m b l z)
      (sheetQuotientHaar R.A C.packet.v₀ C.transport.groupHaar l) := by
  letI := C.transport.groupHaar_isHaar
  exact (C.descent.theta_integrable v m b l).sub (C.descent.upper_integrable v m b l)

theorem thetaAverage_sub_upperAverage {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool) (l : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    thetaAverage R C.transport C.sources C.realization C.packet v m b l -
      upperAverage R C.transport C.sources C.realization C.packet v m b l =
    ∫ z, (quotientTheta R C.sources C.realization C.packet v m b l z -
      quotientUpper R C.sources C.realization C.packet v m b l z)
      ∂sheetQuotientHaar R.A C.packet.v₀ C.transport.groupHaar l := by
  letI := C.transport.groupHaar_isHaar
  exact (integral_sub (C.descent.theta_integrable v m b l)
    (C.descent.upper_integrable v m b l)).symm

theorem smoothedTheta_sub_mainTerm {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z)
    (hi : Integrable (fun t : PositiveAxis => C.packet.kernel t.val *
      thetaAverage R C.transport C.sources C.realization C.packet v m b
        ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar) :
    smoothedTheta R C.transport C.sources C.realization C.packet v m b Z -
      mainTerm R C.transport C.sources C.realization C.packet v m b Z =
    ∫ t : PositiveAxis, C.packet.kernel t.val *
      (thetaAverage R C.transport C.sources C.realization C.packet v m b
        ⟨t.val / Z, div_pos t.property hZ⟩ -
       upperAverage R C.transport C.sources C.realization C.packet v m b
        ⟨t.val / Z, div_pos t.property hZ⟩) ∂positiveHaar := by
  rw [smoothedTheta, mainTerm, dif_pos hZ, dif_pos hZ]
  simp_rw [mul_sub]
  exact (integral_sub hi (C.descent.smoothing_integrable v m b Z hZ)).symm

theorem thetaAverage_sub_upperAverage_domain {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool) (l : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    thetaAverage R C.transport C.sources C.realization C.packet v m b l -
      upperAverage R C.transport C.sources C.realization C.packet v m b l =
    ∫ z : Sheet R.A l, (weightedDigits R C.sources C.realization C.packet v m b z.val -
      weightedUpper R C.sources C.realization C.packet v m b z.val)
      ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l := by
  letI := C.transport.groupHaar_isHaar
  rw [thetaAverage_sub_upperAverage,
    pregroupingSheet_integral R.A C.packet.v₀ C.transport.groupHaar l _
      (quotientNonconstant_integrable R C v m b l)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [C.descent.quotientTheta_projection R]
  congr 1
  unfold quotientUpper
  have h := Quotient.exact (Quotient.out_eq (sheetProjection R.A l y))
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  have hv := congrArg Subtype.val hγ
  change γ.val.val * y.val = (Quotient.out (sheetProjection R.A l y)).val at hv
  rw [← hv]
  exact C.descent.weighted_upper_descent v m b ⟨γ.val.val, γ.property⟩ _

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.AbsoluteOrbitExtraction
section









noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem orbitSheet_hasSum {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (l : PositiveAxis) (z : Sheet R.A l) :
    HasSum (fun i : OrbitIndex R => orbitSheet R C v m b i l z)
      (weightedDigits R C.sources C.realization C.packet v m b z.val -
        weightedUpper R C.sources C.realization C.packet v m b z.val) := by
  apply orbitSheet_hasSum_of_rationalPeriod_norm_summable R C v m b l z
  intro d
  obtain ⟨K, hKc, hKo, hl⟩ := thetaFiber_exists_compact_open_level R C.realization v
    (signedArgument R m b z.val d)
  exact rationalPeriod_norm_summable_at_smooth_level R C.realization v _ K hKc hKo hl
    (thetaFiber_isArchSmooth R C.realization v _)

theorem absolute_extraction {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N) :
    AbsoluteExtraction R C := by
  intro v m b Z hZ
  letI := C.transport.groupHaar_isHaar
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable Fˣ := Units.val_injective.countable
  letI : Countable (OrbitIndex R) := Countable.of_equiv Fˣ (orbitFrequencyEquiv R).symm
  have hq (i : OrbitIndex R) (l : PositiveAxis) := orbitSheet_integrable R C v m b i l
  have ht (i : OrbitIndex R) := smoothingIntegrand_integrable R C v m b Z hZ i
  have hsheetSum : ∀ᵐ t ∂positiveHaar,
      HasSum (fun i : OrbitIndex R => C.packet.kernel t.val *
        orbitIntegral R C v m b i ⟨t.val / Z, div_pos t.property hZ⟩)
      (C.packet.kernel t.val *
        (thetaAverage R C.transport C.sources C.realization C.packet v m b
          ⟨t.val / Z, div_pos t.property hZ⟩ -
         upperAverage R C.transport C.sources C.realization C.packet v m b
          ⟨t.val / Z, div_pos t.property hZ⟩)) := by
    filter_upwards [smoothingMajorant_summable_ae R C v m b Z hZ] with t htmaj
    let l : PositiveAxis := ⟨t.val / Z, div_pos t.property hZ⟩
    have hi (i : OrbitIndex R) := (hq i l).const_mul (C.packet.kernel t.val)
    have hmass : Summable (fun i : OrbitIndex R =>
        ∫ z, ‖C.packet.kernel t.val * orbitSheet R C v m b i l z‖
          ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l) := by
      exact htmaj.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
        (fun i => mul_orbitSheet_integral_norm_le R C v m b Z hZ i t)
    have hx := (AbsoluteIntegration.hasSum_integral hi hmass
      (Filter.Eventually.of_forall (fun z =>
        (orbitSheet_hasSum R C v m b l z).mul_left (C.packet.kernel t.val)))).2
    simp only [integral_const_mul] at hx
    rw [← thetaAverage_sub_upperAverage_domain R C v m b l] at hx
    exact hx
  have hmass := smoothingIntegrand_integral_norm_summable R C v m b Z hZ
    (fun i => (ht i).aestronglyMeasurable)
  obtain ⟨hnonconstant, hsum⟩ := AbsoluteIntegration.hasSum_integral ht hmass hsheetSum
  have hupper := C.descent.smoothing_integrable v m b Z hZ
  have htheta : Integrable (fun t : PositiveAxis => C.packet.kernel t.val *
      thetaAverage R C.transport C.sources C.realization C.packet v m b
        ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar := by
    convert hnonconstant.add hupper using 1
    funext t
    simp only [Pi.add_apply, mul_sub, sub_add_cancel]
  refine ⟨hq, ht, orbitTerm_norm_summable R C v m b Z hZ, ?_, htheta⟩
  rw [smoothedTheta_sub_mainTerm R C v m b Z hZ htheta]
  exact hsum

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.AdditiveFourierExtraction
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion.SignedExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem absolute_extraction {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N) :
    AbsoluteExtraction R C :=
  DedekindZetaZeroFree.OrbitExpansion.absolute_extraction R C

end DedekindZetaZeroFree.ThetaExpansion.SignedExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.CoefficientDefinitions
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion.SignedExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def exteriorDigitFactor {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : ThetaBranch.ExteriorPrime R.A) : ℂ :=
  C.factorization.ell (Sum.inr p.val)
    (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
      p.val (C.factorization.finiteData p.val).inducing
      (C.factorization.finiteData p.val).inducing.polarization
      (C.factorization.finiteData p.val).haar (C.factorization.finiteData p.val).haar_integer
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
        (KPRationalAdelicSplitting.ACoordinates F R.A.zeta12 R.A.primitive_zeta12
          (KPRationalAdelicSplitting.localIdele F (Sum.inr p.val)
            (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)) (Sum.inr p.val) *
          KPRationalAdelicSplitting.WCoordinates F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
          KPRationalAdelicSplitting.NCoordinates F R.A.zeta12 R.A.primitive_zeta12
            (digitParameter R m d) (Sum.inr p.val)))
      (C.factorization.references (Sum.inr p.val)))

def exteriorDigitCoefficient {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (m : ThetaReflectionData.Row R.A) (x : Fˣ) : ℂ :=
  ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
    digitWeight R m d * ∏ᶠ p : ThetaBranch.ExteriorPrime R.A, exteriorDigitFactor R C m x d p

end DedekindZetaZeroFree.ThetaExpansion.SignedExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.RationalDilation
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma rationalLift_mk (m : Matrix.GeneralLinearGroup (Fin 2) F) :
    KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 (Matrix.ProjGenLinGroup.mk m) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.rationalHom F R.A.zeta12 R.A.primitive_zeta12 m) := by
  let n := Quotient.out (Matrix.ProjGenLinGroup.mk m)
  have hn : Matrix.ProjGenLinGroup.mk n = Matrix.ProjGenLinGroup.mk m := Quotient.out_eq' _
  obtain ⟨z, hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hn
  let φ := (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12).comp
    (KPAdelicCoverRestrictedProduct.rationalHom F R.A.zeta12 R.A.primitive_zeta12)
  have hs : φ (Matrix.GeneralLinearGroup.scalar (Fin 2) z) = 1 :=
    KPRationalAdelicSplitting.rationalScalars_le_ker F R.A.zeta12 R.A.primitive_zeta12 ⟨z, rfl⟩
  change φ n = φ m
  rw [← hz, map_mul, hs, mul_one]

lemma theta_rational_root {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (a : F) (g : Group R) :
    T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (algebraMap F (KPAdeles F) a) * g) = T.theta v g := by
  have h := (T.automorphic v).2.1 (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n F a)) g
  rw [rationalLift_mk] at h
  change T.theta v (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (KPRationalAdelicSplitting.N F R.A.zeta12 R.A.primitive_zeta12 _) * g) = _
  rw [KPRationalAdelicSplitting.N_rational]
  exact h

lemma theta_rational_diagonal {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (a : Fˣ) (g : Group R) :
    T.theta v (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a) * g) = T.theta v g := by
  have h := (T.automorphic v).2.1 (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d F a 1)) g
  rw [rationalLift_mk] at h
  have he := KPRationalAdelicSplitting.A_rational F R.A.zeta12 R.A.primitive_zeta12 a
  exact (congrArg (fun b => T.theta v
    (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 b * g)) he).trans h

lemma theta_root_representative {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R) (x y : KPAdeles F)
    (hxy : (QuotientAddGroup.mk x : KPAdditiveQuotient F) = QuotientAddGroup.mk y) :
    T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) =
      T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 y * g) := by
  have hmem := QuotientAddGroup.eq.mp hxy
  obtain ⟨a, ha⟩ := hmem
  have hx : x = algebraMap F (KPAdeles F) (-a) + y := by
    change algebraMap F (KPAdeles F) a = -x + y at ha
    rw [map_neg]
    linear_combination ha
  rw [hx, KPGlobalTorusFunctionData.N_add, mul_assoc, theta_rational_root]

lemma fourier_integrand_mk {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R) (x : KPAdeles F) :
    T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (Quotient.out (QuotientAddGroup.mk x : KPAdditiveQuotient F)) * g) *
        star (adelicTraceQuotientCharacter F (QuotientAddGroup.mk x) : ℂ) =
    T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) *
      star (adelicTraceCharacter F x : ℂ) := by
  rw [theta_root_representative R T v g _ x (Quotient.out_eq _)]
  exact congrArg (fun c : Circle => T.theta v
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) * star (c : ℂ))
      (adelicTraceQuotientCharacter_mk F x)

def rationalFrequencyValue {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (a : Fˣ) (g : Group R) : ℂ :=
  ∫ q : KPAdditiveQuotient F,
    T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
      star (adelicTraceCharacter F (algebraMap F (KPAdeles F) (a : F) * Quotient.out q) : ℂ) ∂Q.dq

theorem rationalFrequencyValue_integrable_eq {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (a : Fˣ) (g : Group R) :
    Integrable (fun q : KPAdditiveQuotient F => C.realization.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceCharacter F (algebraMap F (KPAdeles F) (a : F) * Quotient.out q) : ℂ)) C.sources.dq ∧
    rationalFrequencyValue R C.realization v a g =
      fourier R C.sources.dq (C.realization.theta v)
        (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
          (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a) * g) := by
  let D := KPAdditiveRationalDilation.quotientDilation F a
  let A := KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
    (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a)
  let f : KPAdditiveQuotient F → ℂ := fun q => C.realization.theta v
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * (A * g)) *
      star (adelicTraceQuotientCharacter F q : ℂ)
  letI := C.sources.quotientHaar
  letI : IsProbabilityMeasure C.sources.dq := ⟨C.sources.probability⟩
  have hmp := KPAdditiveRationalDilation.quotientDilation_measurePreserving F a C.sources.dq
  obtain ⟨e, he⟩ := KPAdditiveRationalDilation.quotientDilation_is_additive_homeomorphism F a
  have hme : MeasurableEmbedding D := by
    have hef : (e : _ → _) = D := funext he
    rw [← hef]
    exact e.toHomeomorph.measurableEmbedding
  have hint : Integrable f C.sources.dq := C.factorization.period_integrable v (A * g)
  have htransform (q : KPAdditiveQuotient F) : f (D q) =
      C.realization.theta v
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceCharacter F (algebraMap F (KPAdeles F) (a : F) * Quotient.out q) : ℂ) := by
    let x := Quotient.out q
    have hq : (QuotientAddGroup.mk x : KPAdditiveQuotient F) = q := Quotient.out_eq q
    have hd : D q = QuotientAddGroup.mk (algebraMap F (KPAdeles F) (a : F) * x) := by
      rw [← hq]; rfl
    change C.realization.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out (D q)) * (A * g)) *
        star (adelicTraceQuotientCharacter F (D q) : ℂ) = _
    rw [hd, fourier_integrand_mk]
    congr 1
    rw [← mul_assoc]
    have hc := KPRationalAdelicSplitting.quotient_upper_diagonal F R.A.zeta12 R.A.primitive_zeta12
      (algebraMap F (KPAdeles F) (a : F) * x)
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a)
    change KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (algebraMap F (KPAdeles F) (a : F) * x) * A = A *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
          ((algebraMap F (KPAdeles F) (a : F) * x) * algebraMap F (KPAdeles F) (a⁻¹ : Fˣ)) at hc
    have hx : (algebraMap F (KPAdeles F) (a : F) * x) *
        algebraMap F (KPAdeles F) (a⁻¹ : Fˣ) = x := by
      rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
    rw [hx] at hc
    rw [hc, mul_assoc, theta_rational_diagonal]
  have h := hmp.integral_comp hme f
  change (∫ q, f (D q) ∂C.sources.dq) = _ at h
  simp_rw [htransform] at h
  refine ⟨?_, h⟩
  have hi := (hmp.integrable_comp_emb hme).mpr hint
  change Integrable (fun q => f (D q)) C.sources.dq at hi
  simpa only [htransform] using hi

theorem rationalFrequencyValue_eq {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (a : Fˣ) (g : Group R) :
    rationalFrequencyValue R C.realization v a g =
      fourier R C.sources.dq (C.realization.theta v)
        (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
          (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a) * g) :=
  (rationalFrequencyValue_integrable_eq R C v a g).2

lemma orbitFrequencyValue_eq_fourier {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (i : ThetaExpansion.SignedExpansion.OrbitIndex R) (g : Group R) :
    orbitFrequencyValue R C.sources C.realization v i g =
      fourier R C.sources.dq (C.realization.theta v)
        (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
          (Units.map (algebraMap F (KPAdeles F)).toMonoidHom ((Quotient.out i.1) * i.2.val)) * g) :=
  rationalFrequencyValue_eq R C v _ g

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.BranchCoordinateFrequencySeries
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion.BranchCoordinateSeries
open MomentSources ThetaBranch ThetaPhaseSeparation
open scoped NumberField Classical
open IsDedekindDomain UniqueFactorizationMonoid
variable {F : Type} [Field F] [NumberField F]

abbrev BranchCoordinateIndex (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) :=
  (b : Branch A G m D) × Coordinates A G m D b

def branchCoordinateSummand (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (Z : ℝ) (i : BranchCoordinateIndex A G m D) : ℂ :=
  exactCoefficient A G U σ ψ m D i.1 i.2 *
    (L (coordinateRepresentative A G U m D i.1 i.2))⁻¹ *
    H (ThetaReflectionData.frequencyClass A (coordinateFrequency A G U m D i.1 i.2))
      (Z * ThetaReflectionData.frequencyNorm A (coordinateFrequency A G U m D i.1 i.2))

def branchCoordinateSeries (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (Z : ℝ) : ℂ :=
  ∑' i : BranchCoordinateIndex A G m D, branchCoordinateSummand A G U σ ψ L H m D Z i

def branchCoordinateIndexMap (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) :
    BranchCoordinateIndex A G m D → RMSeparatedExpansion.Index A D.h :=
  fun i => (⟨freeze A G m D i.1 i.2, rfl⟩, ⟨i.2.c, i.2.c_squarefree⟩)

theorem branchCoordinateIndexMap_injective (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) :
    Function.Injective (branchCoordinateIndexMap A G m D) := by
  intro i j hij
  have hf : i.1.f = j.1.f := congrArg (fun k => k.1.val.f) hij
  have he : i.2.epsilon = j.2.epsilon := congrArg (fun k => k.1.val.epsilon) hij
  have ha : i.2.a = j.2.a := congrArg (fun k => k.1.val.a) hij
  have hn : i.2.n = j.2.n := congrArg (fun k => k.1.val.n) hij
  have hc : i.2.c = j.2.c := congrArg (fun k => k.2.val) hij
  rcases i with ⟨b, v⟩
  rcases j with ⟨b', v'⟩
  have hb : b = b' := by cases b; cases b'; simp_all
  subst b'
  have hv : v = v' := by cases v; cases v'; simp_all
  subst v'
  rfl

theorem branchCoordinateSummand_norm_summable_of_separated
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p, (ψ p).IsPrimitive) (L : Fˣ →* ℂ) (hL : ∀ x, ‖L x‖ = 1)
    (hrec : SquarefreeGeneratorReciprocity A G σ) (H : A.V → ℝ → ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) (Z : ℝ)
    (hs : Summable (fun i : RMSeparatedExpansion.Index A D.h =>
      ‖RMSeparatedExpansion.summand A G U σ ψ L H i.1.val D.d i.2 Z‖)) :
    Summable (fun i : BranchCoordinateIndex A G m D =>
      ‖branchCoordinateSummand A G U σ ψ L H m D Z i‖) := by
  have hs' := hs.comp_injective (branchCoordinateIndexMap_injective A G m D)
  apply hs'.congr
  intro i
  exact congrArg norm (RMSeparatedExpansion.coordinate_summand_exact_squarefree
    A G U σ ψ hψ L hL hrec H m D i.1 i.2 Z).symm

private theorem order_mul (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ) :
    order p (x * y) = order p x + order p y := by
  have hx : p.valuation F (x : F) ≠ 0 := (map_ne_zero (p.valuation F)).mpr x.ne_zero
  have hy : p.valuation F (y : F) ≠ 0 := (map_ne_zero (p.valuation F)).mpr y.ne_zero
  simp only [order, Units.val_mul, map_mul, WithZero.log_mul hx hy]
  omega
private theorem order_U (A : SArithmeticData F) (u : A.U)
    (p : HeightOneSpectrum (𝓞 F)) (hp : p ∉ A.Sf) : order p u.val = 0 := by
  simp only [order, u.property p hp, WithZero.log_one, neg_zero]
private theorem exp_zero (p : HeightOneSpectrum (𝓞 F)) (I J : Ideal (𝓞 F))
    (hp : p ∈ support I) (hIJ : I ⊔ J = ⊤) : idealPrimeExponent p.asIdeal J = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro hj
  have hi : p.asIdeal ∈ normalizedFactors I := by
    have hh : p.asIdeal ∈ (normalizedFactors I).toFinset := Finset.mem_preimage.mp hp
    exact Multiset.mem_toFinset.mp hh
  have hI : I ≤ p.asIdeal := Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hi)
  have hJ : J ≤ p.asIdeal := Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hj)
  have : (⊤ : Ideal (𝓞 F)) ≤ p.asIdeal := by rw [← hIJ]; exact sup_le hI hJ
  exact p.isPrime.ne_top (top_le_iff.mp this)
private theorem rowIndex_eq_of_mem (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (p : HeightOneSpectrum (𝓞 F)) (hp : p ∈ support D.h.val) :
    rowIndex A m p = ⟨idealPrimeExponent p.asIdeal D.h.val % 6, Nat.mod_lt _ (by decide)⟩ := by
  have hv : order p (ThetaReflectionData.rowUnit A m) = (idealPrimeExponent p.asIdeal D.h.val : ℤ) := by
    rw [D.row_eq, order_mul, order_U A D.epsilon p (support_outside A D.h p hp), zero_add,
      generator_order A G D.rowIdeal ⟨p, support_outside A D.h p hp⟩, D.factorization]
    simp only [idealPrimeExponent, normalizedFactors_mul D.h.property.1 D.d.property.1,
      Multiset.count_add]
    rw [show (normalizedFactors D.d.val).count p.asIdeal = 0 from exp_zero p D.h.val D.d.val hp D.coprime]
    simp
  apply Fin.ext
  simp only [rowIndex, hv]
  omega

theorem branch_coordinate_series_eq_expansion
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p, (ψ p).IsPrimitive) (L : Fˣ →* ℂ) (hL : ∀ x, ‖L x‖ = 1)
    (hrec : SquarefreeGeneratorReciprocity A G σ) (H : A.V → ℝ → ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) (Z : ℝ)
    (hsum : Summable fun i : BranchCoordinateIndex A G m D =>
      ‖branchCoordinateSummand A G U σ ψ L H m D Z i‖) :
    branchCoordinateSeries A G U σ ψ L H m D Z =
      RMSeparatedExpansion.expansion A G U σ ψ L H D.h D.d Z := by
  let Φ := branchCoordinateIndexMap A G m D
  let f : RMSeparatedExpansion.Index A D.h → ℂ :=
    fun j => RMSeparatedExpansion.summand A G U σ ψ L H j.1.val D.d j.2 Z
  let g : BranchCoordinateIndex A G m D → ℂ := fun i => f (Φ i)
  have hterm : ∀ i, g i = branchCoordinateSummand A G U σ ψ L H m D Z i := fun i =>
    (RMSeparatedExpansion.coordinate_summand_exact_squarefree A G U σ ψ hψ L hL hrec H m D i.1 i.2 Z).symm
  have hsupp : Function.support f ⊆ Set.range (fun x : Function.support g => Φ x.val) := by
    intro j hj
    obtain ⟨⟨T, hT⟩, c⟩ := j
    let cc : A.Exterior := c.val
    have hsc : separatedCoefficient A G U σ ψ L T D.d cc ≠ 0 := by
      intro h0
      exact hj (by simp only [f, RMSeparatedExpansion.summand, cc, h0, zero_mul])
    have hmask : D.d.val ⊔ (T.h.val * T.n.val) = ⊤ ∧ cc.val ⊔ T.f.val = ⊤ ∧ D.d.val ⊔ cc.val = ⊤ := by
      by_contra hcon
      exact hsc (by rw [RMSeparatedExpansion.separatedCoefficient_support, if_neg hcon])
    obtain ⟨hm1, hm2, hm3⟩ := hmask
    have hcop : (cc.val * T.n.val) ⊔ (D.d.val * T.f.val) = ⊤ := by
      have hnd : IsCoprime T.n.val D.d.val := Ideal.isCoprime_iff_sup_eq.mpr (by
        rw [sup_comm]
        have hle : D.d.val ⊔ (T.h.val * T.n.val) ≤ D.d.val ⊔ T.n.val :=
          sup_le_sup_left (Ideal.mul_le_right : T.h.val * T.n.val ≤ T.n.val) D.d.val
        rw [hm1] at hle
        exact le_antisymm le_top hle)
      have hcd : IsCoprime cc.val D.d.val := Ideal.isCoprime_iff_sup_eq.mpr (by rw [sup_comm]; exact hm3)
      have hcf : IsCoprime cc.val T.f.val := Ideal.isCoprime_iff_sup_eq.mpr hm2
      have hnf : IsCoprime T.n.val T.f.val := Ideal.isCoprime_iff_sup_eq.mpr T.n_f_coprime
      exact Ideal.isCoprime_iff_sup_eq.mp ((hcd.mul_right hcf).mul_left (hnd.mul_right hnf))
    have hdiv : T.f.val ∣ idealRadical D.h.val := by
      rw [← congrArg (fun h : A.Exterior => idealRadical h.val) hT]
      exact T.f_divides_radical
    have hmand : ∀ p ∈ support D.h.val, rowIndex A m p ≠ 0 → p ∈ support T.f.val := by
      intro p hp hr
      have hp' : p ∈ support T.h.val := by rw [congrArg (fun h : A.Exterior => support h.val) hT]; exact hp
      refine T.mandatory p hp' ?_
      intro hz
      apply hr
      have h1 : idealPrimeExponent p.asIdeal D.h.val = idealPrimeExponent p.asIdeal T.h.val := by rw [hT]
      apply Fin.ext
      rw [rowIndex_eq_of_mem A G m D p hp]
      simp only [Fin.val_zero, h1, hz]
    let b₀ : Branch A G m D := ⟨T.f, T.f_squarefree, hdiv, hmand⟩
    let v₀ : Coordinates A G m D b₀ :=
      ⟨T.epsilon, T.a, cc, T.n, T.a_supported, T.a_exponents, c.property, hcop⟩
    have hΦj : Φ ⟨b₀, v₀⟩ = (⟨T, hT⟩, c) := by
      refine Prod.ext ?_ ?_
      · apply Subtype.ext
        change freeze A G m D b₀ v₀ = T
        have ht : D.h = T.h := hT.symm
        cases T
        dsimp [freeze, b₀, v₀] at *
        subst ht
        rfl
      · exact Subtype.ext rfl
    refine ⟨⟨⟨b₀, v₀⟩, ?_⟩, hΦj⟩
    change f (Φ ⟨b₀, v₀⟩) ≠ 0
    simpa only [Function.mem_support, hΦj] using hj
  have hmain : (∑' j : RMSeparatedExpansion.Index A D.h, f j) = ∑' i : BranchCoordinateIndex A G m D, g i :=
    tsum_eq_tsum_of_ne_zero_bij (f := f) (g := g) (fun x : Function.support g => Φ x.val)
      (fun x y hxy => Subtype.ext (branchCoordinateIndexMap_injective A G m D hxy)) hsupp (fun _ => rfl)
  change (∑' i, branchCoordinateSummand A G U σ ψ L H m D Z i) = ∑' j, f j
  rw [← tsum_congr hterm]
  exact hmain.symm

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def sourceFrequencyCharacter (R : PrincipalMellin.ActualRecipe S η)
    (_ψ : ∀ p : ExteriorPrime R.A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : R.A.UnitQuotient → Fˣ →* ℂ)
    (hsource : PrincipalMellinSource.SourceCharacterCompatibility R _ψ L)
    (v : R.A.UnitQuotient) : ThetaReflectionData.Frequency R.A →* ℂ :=
  QuotientGroup.lift _ (L v) (by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective R.A.unitSixthPowers v
    have hone : L (QuotientGroup.mk ε) u = 1 := by
      rw [hsource.2]
      have hc : R.A.correctionLS R.probe.correction.Λ R.probe.correction.G
          R.probe.correction.η_id (R.A.diagonal u) = 1 := R.probe.correction.theta_unit ⟨u, hu⟩
      have hh : R.A.H_S (R.A.diagonal ε.val) (R.A.diagonal u) = 1 :=
        R.A.H_S_sunit_isotropy ε ⟨u, hu⟩
      simp [hc, hh]
    change L (QuotientGroup.mk ε) (u ^ 6) = 1
    rw [map_pow, hone, one_pow])

@[simp] theorem sourceFrequencyCharacter_mk (R : PrincipalMellin.ActualRecipe S η)
    (ψ : ∀ p : ExteriorPrime R.A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : R.A.UnitQuotient → Fˣ →* ℂ)
    (hsource : PrincipalMellinSource.SourceCharacterCompatibility R ψ L)
    (v : R.A.UnitQuotient) (x : Fˣ) :
    sourceFrequencyCharacter R ψ L hsource v (QuotientGroup.mk x) = L v x := rfl

set_option maxHeartbeats 800000 in
theorem branchFrequency_hasSum_iff_coordinates
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (P : ℂ → E) (hP : P 0 = 0)
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p, (ψ p).IsPrimitive) (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (K : ThetaReflectionData.Frequency A → ℂ) (s : E) :
    HasSum (fun i : Branch A G m D × ThetaReflectionData.Frequency A =>
      P (branchFrequencyCoefficient A G σ ψ m D i.1 i.2 * K i.2)) s ↔
    HasSum (fun i : BranchCoordinateIndex A G m D =>
      P (exactCoefficient A G U σ ψ m D i.1 i.2 * K (coordinateFrequency A G U m D i.1 i.2))) s := by
  let f := fun i : Branch A G m D × ThetaReflectionData.Frequency A =>
    P (branchFrequencyCoefficient A G σ ψ m D i.1 i.2 * K i.2)
  let g := fun i : BranchCoordinateIndex A G m D =>
    P (exactCoefficient A G U σ ψ m D i.1 i.2 * K (coordinateFrequency A G U m D i.1 i.2))
  have hfg (i : BranchCoordinateIndex A G m D) : f (i.1, coordinateFrequency A G U m D i.1 i.2) = g i := by
    dsimp [f, g]
    rw [branch_frequency_coefficient_exact A G U σ ψ hψ m D i.1 i.2]
  have hsupp (i : Branch A G m D × ThetaReflectionData.Frequency A) (hf : f i ≠ 0) : Supported A G m D i.1 i.2 := by
    by_contra hn
    apply hf
    simp [f, branchCoefficient_zero_outside A G σ ψ hψ m D i.1 i.2 hn, hP]
  let e : Function.support g → Branch A G m D × ThetaReflectionData.Frequency A :=
    fun i => (i.val.1, coordinateFrequency A G U m D i.val.1 i.val.2)
  apply hasSum_iff_hasSum_of_ne_zero_bij e
  · intro i j hij
    have hb : i.val.1 = j.val.1 := congrArg Prod.fst hij
    have hv := congrArg Prod.snd hij
    apply Subtype.ext
    rcases i with ⟨⟨b, v⟩, hi⟩
    rcases j with ⟨⟨b', v'⟩, hj⟩
    dsimp at hb
    subst b'
    dsimp [e] at hv
    have hf : f (b, coordinateFrequency A G U m D b v) ≠ 0 := by rw [hfg ⟨b, v⟩]; exact hi
    have h := (coordinates_unique A G U m D b (coordinateFrequency A G U m D b v)).mp
      (hsupp (b, coordinateFrequency A G U m D b v) hf)
    have he : v = v' := h.unique rfl hv.symm
    subst v'
    rfl
  · intro i hi
    obtain ⟨v, hv, _⟩ := (coordinates_unique A G U m D i.1 i.2).mp (hsupp i hi)
    refine ⟨⟨⟨i.1, v⟩, ?_⟩, ?_⟩
    · change g ⟨i.1, v⟩ ≠ 0
      rw [← hfg, hv]
      exact hi
    · exact Prod.ext rfl hv
  · intro i
    exact hfg i.val

set_option maxHeartbeats 800000 in

theorem branchCoordinateSeries_eq_frequencySeries (R : PrincipalMellin.ActualRecipe S η)
    (ψ : ∀ p : ExteriorPrime R.A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : R.A.UnitQuotient → Fˣ →* ℂ) (hψ : ∀ p, (ψ p).IsPrimitive)
    (hsource : PrincipalMellinSource.SourceCharacterCompatibility R ψ L)
    (H : R.A.V → ℝ → ℂ) (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (D : RowFactorization R.A R.probe.allowed m) (Z : ℝ)
    (hs : Summable (fun i : BranchCoordinateIndex R.A R.probe.allowed m D =>
      ‖branchCoordinateSummand R.A R.probe.allowed R.probe.unitReps R.σ ψ (L v) H m D Z i‖)) :
    (Summable fun ν : ThetaReflectionData.Frequency R.A =>
      ‖exteriorFrequencyCoefficient R.A R.probe.allowed R.σ ψ m D ν *
        (sourceFrequencyCharacter R ψ L hsource v ν)⁻¹ *
        H (ThetaReflectionData.frequencyClass R.A ν) (Z * ThetaReflectionData.frequencyNorm R.A ν)‖) ∧
    branchCoordinateSeries R.A R.probe.allowed R.probe.unitReps R.σ ψ (L v) H m D Z =
      ∑' ν : ThetaReflectionData.Frequency R.A,
        exteriorFrequencyCoefficient R.A R.probe.allowed R.σ ψ m D ν *
          (sourceFrequencyCharacter R ψ L hsource v ν)⁻¹ *
          H (ThetaReflectionData.frequencyClass R.A ν) (Z * ThetaReflectionData.frequencyNorm R.A ν) := by
  let A := R.A
  let G := R.probe.allowed
  let U := R.probe.unitReps
  let K : ThetaReflectionData.Frequency A → ℂ := fun ν =>
    (sourceFrequencyCharacter R ψ L hsource v ν)⁻¹ * H (ThetaReflectionData.frequencyClass A ν) (Z * ThetaReflectionData.frequencyNorm A ν)
  let f := fun i : Branch A G m D × ThetaReflectionData.Frequency A => branchFrequencyCoefficient A G R.σ ψ m D i.1 i.2 * K i.2
  let g := fun i : BranchCoordinateIndex A G m D => exactCoefficient A G U R.σ ψ m D i.1 i.2 * K (coordinateFrequency A G U m D i.1 i.2)
  have hg (i : BranchCoordinateIndex A G m D) : g i = branchCoordinateSummand A G U R.σ ψ (L v) H m D Z i := by
    dsimp [g, K, branchCoordinateSummand, coordinateFrequency]
    rw [sourceFrequencyCharacter_mk]
    exact (mul_assoc _ _ _).symm
  have hgs : Summable g := hs.of_norm.congr (fun i => (hg i).symm)
  have hfs : Summable f := ((branchFrequency_hasSum_iff_coordinates id rfl A G U R.σ ψ hψ m D K _).mpr hgs.hasSum).summable
  have heq : (∑' i, g i) = ∑' i, f i := ((branchFrequency_hasSum_iff_coordinates id rfl A G U R.σ ψ hψ m D K _).mpr hgs.hasSum).tsum_eq.symm
  letI := branches_finite A G m D
  letI : Fintype (Branch A G m D) := Fintype.ofFinite _
  have hsum (ν : ThetaReflectionData.Frequency A) : (∑' b : Branch A G m D, f (b, ν)) = exteriorFrequencyCoefficient A G R.σ ψ m D ν * K ν := by
    rw [tsum_fintype]
    dsimp [f]
    rw [← Finset.sum_mul, sum_branches_frequency]
  have hex : Summable (fun ν => exteriorFrequencyCoefficient A G R.σ ψ m D ν * K ν) := hfs.prod_symm.prod.congr hsum
  refine ⟨hex.norm.congr (fun ν => ?_), ?_⟩
  · dsimp [K]
    rw [mul_assoc]
  · change (∑' i, branchCoordinateSummand A G U R.σ ψ (L v) H m D Z i) = _
    rw [← tsum_congr hg, heq]
    calc
      (∑' i, f i) = ∑' i : ThetaReflectionData.Frequency A × Branch A G m D, f i.swap :=
        (Equiv.prodComm (ThetaReflectionData.Frequency A) (Branch A G m D)).tsum_eq f |>.symm
      _ = ∑' ν, ∑' b, f (b, ν) := hfs.prod_symm.tsum_prod
      _ = ∑' ν, exteriorFrequencyCoefficient A G R.σ ψ m D ν * K ν := tsum_congr hsum
      _ = _ := by apply tsum_congr; intro ν; exact (mul_assoc _ _ _).symm

end DedekindZetaZeroFree.ThetaExpansion.BranchCoordinateSeries

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.CompactWordInvariance
section








noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open MomentSources NumberField IsDedekindDomain ThetaExpansion
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)

 theorem weyl_compact (p : ThetaBranch.ExteriorPrime R.A) :
    KPStandardLocalRootLifts.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) ∈
      KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) := by
  have hg := exterior_prime_not_bad R p
  change _ ∈ KPAdelicCoverRestrictedProduct.finiteCompact F R.A.zeta12 R.A.primitive_zeta12 p.val
  rw [KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hg]
  exact ⟨KPStandardLocalRootLifts.integralW F p.val,
    (KPStandardLocalRootLifts.W_eq_compact F R.A.zeta12 R.A.primitive_zeta12 p.val
      (fun h => hg (Or.inr h))).symm⟩

 theorem lower_compact (p : ThetaBranch.ExteriorPrime R.A) (o : KPTameCompact.O F p.val) :
    KPStandardLocalRootLifts.LowerN F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) o.val ∈
      KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) := by
  have hg := exterior_prime_not_bad R p
  change _ ∈ KPAdelicCoverRestrictedProduct.finiteCompact F R.A.zeta12 R.A.primitive_zeta12 p.val
  rw [KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hg]
  exact ⟨KPStandardLocalRootLifts.integralLowerN F p.val o,
    (KPStandardLocalRootLifts.LowerN_eq_compact F R.A.zeta12 R.A.primitive_zeta12 p.val
      (fun h => hg (Or.inr h)) o).symm⟩

 theorem weyl_fixed (p : ThetaBranch.ExteriorPrime R.A) :
    exteriorImageAction R C.toJointHaarFactorizedSources p
      (KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
      (C.factorization.references (Sum.inr p.val)) = C.factorization.references (Sum.inr p.val) :=
  (C.factorization.spherical_reference p.val p.property).2 _ (weyl_compact R p)

 theorem lower_fixed (p : ThetaBranch.ExteriorPrime R.A) (o : KPTameCompact.O F p.val) :
    exteriorImageAction R C.toJointHaarFactorizedSources p
      (KPPGLLocalCover.LowerN F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) o.val)
      (C.factorization.references (Sum.inr p.val)) = C.factorization.references (Sum.inr p.val) :=
  (C.factorization.spherical_reference p.val p.property).2 _ (lower_compact R p o)

 theorem digit_word (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : ThetaBranch.ExteriorPrime R.A) :
    ThetaExpansion.SignedExpansion.exteriorDigitFactor R C m x d p =
      C.factorization.ell (Sum.inr p.val) (exteriorImageAction R C.toJointHaarFactorizedSources p
        (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
          (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x) *
          KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
          KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
            (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p.val) (digitParameter R m d)))
        (C.factorization.references (Sum.inr p.val))) := by
  unfold ThetaExpansion.SignedExpansion.exteriorDigitFactor
  simp only [map_mul]
  rw [show KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
      (KPRationalAdelicSplitting.ACoordinates F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.localIdele F (Sum.inr p.val)
          (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)) (Sum.inr p.val)) =
      KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
        (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x) from
      exterior_diagonal_eq_standard_lift R p _]
  rfl

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.ComplexRotationOddness
section






set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.IdeleInsertion
open NumberField MeasureTheory
open scoped Classical
open MomentSources ThetaProfileHaarSheets ThetaSheetExactUnfolding
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localIdele → eval_localIdele
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def infiniteInsertion (A : SArithmeticData F) (w : InfinitePlace F)
    (z : w.Completionˣ) : A.G :=
  (Function.update (fun u : InfinitePlace F => (1 : u.Completionˣ)) w z, 1)

lemma localIdele_mul (y z : R.A.G) :
    MomentSources.localIdele R (y * z) = MomentSources.localIdele R y * MomentSources.localIdele R z := by
  simp only [MomentSources.localIdele, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    KPRationalAdelicSplitting.localIdele, map_mul, Finset.prod_mul_distrib]
  ac_rfl

lemma localIdele_insertion (w : InfinitePlace F) (z : w.Completionˣ) :
    MomentSources.localIdele R (infiniteInsertion R.A w z) =
      KPRationalAdelicSplitting.localIdele F (Sum.inl w) z := by
  unfold MomentSources.localIdele
  have hf : (∏ p : R.A.Sf, KPRationalAdelicSplitting.localIdele F (Sum.inr p.val)
      ((infiniteInsertion R.A w z).2 p)) = 1 := by
    simp [infiniteInsertion, KPRationalAdelicSplitting.localIdele]
  rw [hf, mul_one, Finset.prod_eq_single w]
  · simp [infiniteInsertion]
  · intro b _ hb
    simp [infiniteInsertion, hb, KPRationalAdelicSplitting.localIdele]
  · simp

lemma pglA_complex_mul (w : InfinitePlace F) (z : w.Completionˣ)
    (y : KPAdelicCoverRestrictedProduct.Ideles F) :
    KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
      (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z * y) =
    KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
      (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z) *
        KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12 y := by
  unfold KPRationalAdelicSplitting.pglA KPRationalAdelicSplitting.A
  rw [← map_mul, ← map_mul]
  congr 2
  apply RestrictedProduct.ext
  intro v
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 v
    (Units.map (KPAdelicCoverRestrictedProduct.adeleEval F v) (_ * y)) =
      KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 v _ *
        KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 v _
  rw [map_mul]
  have he := eval_localIdele F (Sum.inl w) v z
  have he' : Units.map (KPAdelicCoverRestrictedProduct.adeleEval F v)
      (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z) =
      Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) (Sum.inl w) z v := he
  rw [he']
  by_cases hv : v = Sum.inl w
  · subst v
    rw [KPStandardLocalRootLifts.A_mul]
    simp [KPHilbert.B3, KPHilbert.B6_infinite]
  · simp [Pi.mulSingle_eq_of_ne hv]

lemma diagonal_insertion (w : InfinitePlace F) (z : w.Completionˣ) (y : R.A.G) :
    diagonal R (infiniteInsertion R.A w z * y) =
      KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z) * diagonal R y := by
  unfold diagonal
  rw [localIdele_mul, localIdele_insertion, pglA_complex_mul]

lemma upper_signedArgument_rotation {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (C : ResidualConstantTerm R Q T) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (w : InfinitePlace F)
    (z : w.Completionˣ) (hz : ‖(z : w.Completion)‖ = 1) (y : R.A.G)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    upper R Q.dq (T.theta v)
      (signedArgument R m b (infiniteInsertion R.A w z * y) d) =
    upper R Q.dq (T.theta v) (signedArgument R m b y d) := by
  cases b
  · simp only [signedArgument, Bool.false_eq_true, if_false, diagonal_insertion]
    rw [← mul_assoc, KPRationalAdelicSplitting.quotient_weyl_diagonal]
    simp only [mul_assoc]
    have he : (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z)⁻¹ =
        KPRationalAdelicSplitting.localIdele F (Sum.inl w) z⁻¹ := by
      simp [KPRationalAdelicSplitting.localIdele]
    rw [he, C.radial]
    simp [Units.val_inv_eq_inv_val, norm_inv, hz]
  · simp only [signedArgument, if_true, one_mul, diagonal_insertion, mul_assoc]
    rw [C.radial]
    simp [hz]

lemma upperDigits_rotation {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (C : ResidualConstantTerm R Q T) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (w : InfinitePlace F)
    (z : w.Completionˣ) (hz : ‖(z : w.Completion)‖ = 1) (y : R.A.G) :
    upperDigits R Q T v m b (infiniteInsertion R.A w z * y) =
      upperDigits R Q T v m b y := by
  unfold upperDigits
  apply Finset.sum_congr rfl
  intro d _
  rw [upper_signedArgument_rotation R C v m b w z hz]

lemma branch_neg_one {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (w : InfinitePlace F) :
    P.branch v (infiniteInsertion R.A w (-1)) = -1 := by
  rw [P.branch_exact v _ (fun p => by
    simpa [infiniteInsertion] using (P.cutoff p).one_mem)]
  rw [Finset.prod_eq_single w]
  · rcases P.first_root v w with h | h <;>
      simp [infiniteInsertion, h, DHCubic.angular,
        InfinitePlace.Completion.extensionEmbedding]
  · intro b _ hb
    simp [infiniteInsertion, hb, DHCubic.angular]
  · simp

lemma insertion_class_eq_one (w : InfinitePlace F) (z : w.Completionˣ) :
    QuotientGroup.mk' R.A.sixthPowers (infiniteInsertion R.A w z) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  obtain ⟨r, hr⟩ := R.A.infinite_unit_isPower w 6 (Or.inr (Or.inr rfl)) z
  refine ⟨infiniteInsertion R.A w r, ?_⟩
  apply Prod.ext
  · funext u
    by_cases hu : u = w
    · subst u
      simpa [infiniteInsertion] using hr
    · simp [infiniteInsertion, hu]
  · funext p
    simp [infiniteInsertion]

lemma weightedUpper_neg_one {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (P : Packet R Q) (C : ResidualConstantTerm R Q T) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (w : InfinitePlace F) (y : R.A.G) :
    weightedUpper R Q T P v m b (infiniteInsertion R.A w (-1) * y) =
      -weightedUpper R Q T P v m b y := by
  unfold weightedUpper
  rw [map_mul, insertion_class_eq_one,
    one_mul (QuotientGroup.mk' R.A.sixthPowers y), map_mul, branch_neg_one, upperDigits_rotation R C v m b w (-1) (by simp)]
  simp only [neg_one_mul, inv_neg]
  ring
end DedekindZetaZeroFree.IdeleInsertion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.OddUpperAverageVanishing
section






set_option synthInstance.maxHeartbeats 160000

noncomputable section
namespace DedekindZetaZeroFree.IdeleInsertion
open NumberField MeasureTheory
open scoped Classical
open MomentSources ThetaProfileHaarSheets ThetaSheetExactUnfolding
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

 instance sheetContinuousConstSMul (A : SArithmeticData F) (l : PositiveAxis) :
    ContinuousConstSMul A.Gamma1 (Sheet A l) where
  continuous_const_smul γ := (continuous_const.mul continuous_subtype_val).subtype_mk _

 instance sheetInvariant (A : SArithmeticData F) (w : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (l : PositiveAxis) :
    SMulInvariantMeasure A.Gamma1 (Sheet A l) (sheetHaar A w μG l) := by
  have he (γ : A.Gamma1) (z : A.G1) :
      sheetTranslation A w l (γ • z) = γ • sheetTranslation A w l z := by
    apply Subtype.ext
    change normSection A w l * (γ.val.val * z.val) =
      γ.val.val * (normSection A w l * z.val)
    ac_rfl
  exact smulInvariantMeasure_map (kernelHaar A w μG) (sheetTranslation A w l)
    he (sheetTranslation A w l).measurable

lemma norm_insertion_one (w : InfinitePlace F) (z : w.Completionˣ)
    (hz : ‖(z : w.Completion)‖ = 1) : R.A.norm (infiniteInsertion R.A w z) = 1 := by
  unfold SArithmeticData.norm infiniteInsertion
  have hi : ∀ u : InfinitePlace F,
      ‖((Function.update (fun u : InfinitePlace F => (1 : u.Completionˣ)) w z u :
        u.Completionˣ) : u.Completion)‖ = 1 := by
    intro u
    by_cases hu : u = w
    · subst u; simpa using hz
    · simp [Function.update_of_ne hu]
  simp only [hi, one_pow, Finset.prod_const_one, Pi.one_apply, Units.val_one, norm_one,
    one_mul]

theorem quotient_integral_zero_of_odd (A : SArithmeticData F) (w : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (l : PositiveAxis)
    (t : A.G1) (f : SheetQuotient A l → ℂ)
    (hf : Integrable f (sheetQuotientHaar A w μG l))
    (hodd : ∀ y y' : Sheet A l, y'.val = t.val * y.val →
      f (sheetProjection A l y') = -f (sheetProjection A l y)) :
    (∫ q, f q ∂sheetQuotientHaar A w μG l) = 0 := by
  let T := sheetTranslation A w l
  let e : Sheet A l ≃ₜ Sheet A l := T.symm.trans ((Homeomorph.mulLeft t).trans T)
  have he (y : Sheet A l) : (e y).val = t.val * y.val := by
    change normSection A w l * (t.val * ((normSection A w l)⁻¹ * y.val)) = _
    calc
      _ = t.val * (normSection A w l * ((normSection A w l)⁻¹ * y.val)) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel_left]
  let μ := sheetHaar A w μG l
  have hT : MeasurePreserving T (kernelHaar A w μG) μ := ⟨T.measurable, rfl⟩
  have hep : MeasurePreserving e μ μ :=
    hT.comp ((measurePreserving_mul_left (kernelHaar A w μG) t).comp
      (hT.symm T.toMeasurableEquiv))
  obtain ⟨Ω, _, _, _, hΩ⟩ := exists_sheetFundamentalDomain A w μG l
  have hΩ' : IsFundamentalDomain A.Gamma1 (e '' Ω) μ := by
    apply hΩ.image_of_equiv e.toEquiv (hep.symm e.toMeasurableEquiv).quasiMeasurePreserving
      (Equiv.refl A.Gamma1)
    intro γ y
    apply Subtype.ext
    change (e (γ • y)).val = (γ • e y).val
    rw [he]
    change t.val * (γ.val.val * y.val) = γ.val.val * (e y).val
    rw [he]
    ac_rfl
  let g := fun y : Sheet A l => f (sheetProjection A l y)
  have hg : ∀ γ : A.Gamma1, ∀ y, g (γ • y) = g y := by
    intro γ y
    apply congrArg f
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    exact ⟨γ, rfl⟩
  have hneg (y : Sheet A l) : g (e y) = -g y := hodd y (e y) (he y)
  have hmap : (∫ q, f q ∂sheetQuotientHaar A w μG l) = ∫ y in Ω, g y ∂μ := by
    rw [sheetQuotientHaar_eq A w μG l Ω hΩ]
    apply integral_map measurable_quotient_mk''.aemeasurable
    simpa only [sheetQuotientHaar_eq A w μG l Ω hΩ, sheetProjection] using hf.aestronglyMeasurable
  have hz : (∫ y in Ω, g y ∂μ) = -(∫ y in Ω, g y ∂μ) := by
    calc
      _ = ∫ y in e '' Ω, g y ∂μ := hΩ.setIntegral_eq hΩ' hg
      _ = ∫ y in Ω, g (e y) ∂μ := hep.setIntegral_image_emb e.measurableEmbedding g Ω
      _ = _ := by simp only [hneg, integral_neg]
  rw [hmap]
  have htwo : (2 : ℂ) * (∫ y in Ω, g y ∂μ) = 0 := by linear_combination hz
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

lemma quotientUpper_projection {N : TraceHaarTransport R} {Q : AdmissibleFlatSources R}
    {T : Realization R Q} {P : Packet R Q} (D : DigitsDescent R N Q T P)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (l : PositiveAxis) (y : Sheet R.A l) :
    quotientUpper R Q T P v m b l (sheetProjection R.A l y) =
      weightedUpper R Q T P v m b y.val := by
  unfold quotientUpper
  have h := Quotient.exact (Quotient.out_eq (sheetProjection R.A l y))
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  have hv := congrArg Subtype.val hγ
  change γ.val.val * y.val = (Quotient.out (sheetProjection R.A l y)).val at hv
  rw [← hv]
  exact D.weighted_upper_descent v m b ⟨γ.val.val, γ.property⟩ _

theorem bothUpperZero {N : TraceHaarTransport R} {Q : AdmissibleFlatSources R}
    {T : Realization R Q} {P : Packet R Q} (C : ResidualConstantTerm R Q T)
    (D : DigitsDescent R N Q T P) : BothUpperZero R N Q T P := by
  letI := N.groupHaar_isHaar
  intro v m b l
  let t : R.A.G1 := ⟨infiniteInsertion R.A P.v₀ (-1), norm_insertion_one R P.v₀ (-1) (by simp)⟩
  apply quotient_integral_zero_of_odd R.A P.v₀ N.groupHaar l t
    (quotientUpper R Q T P v m b l) (D.upper_integrable v m b l)
  intro y y' hy'
  rw [quotientUpper_projection R D, quotientUpper_projection R D, hy']
  exact weightedUpper_neg_one R P C v m b P.v₀ y.val

end DedekindZetaZeroFree.IdeleInsertion

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.SixthPowerDiagonalLifts
section








noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources NumberField
open scoped Classical BigOperators
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localIdele → eval_localIdele
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem local_A_pow_six_mul (w : KPHilbert.Place F)
    (x y : (KPHilbert.Completion F w)ˣ) :
    KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 w (x ^ 6 * y) =
      KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 w (x ^ 6) *
        KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 w y := by
  rw [KPStandardLocalRootLifts.A_mul]
  have hb : KPHilbert.B3 F R.A.zeta12 R.A.primitive_zeta12 w (x ^ 6) y = 1 := by
    rw [show x ^ 6 = (x ^ 2) ^ 3 by rw [← pow_mul]]
    exact ((KPHilbert.B3_laws F R.A.zeta12 R.A.primitive_zeta12 w).2.2.2.2.1 _ _).1
  rw [hb, one_pow, map_one, one_mul]

private theorem eval_localIdele_raw (v w : KPHilbert.Place F)
    (y : (KPHilbert.Completion F v)ˣ) :
    Units.map (KPAdelicCoverRestrictedProduct.adeleEval F w)
      (KPRationalAdelicSplitting.localIdele F v y) =
      Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) v y w := by
  apply Units.ext
  exact congrArg Units.val (eval_localIdele F v w y)

private theorem eval_selected_localIdele (y : R.A.G) (v : KPHilbert.Place F) :
    Units.map (KPAdelicCoverRestrictedProduct.adeleEval F v)
      (MomentSources.localIdele R y) =
    (∏ w : InfinitePlace F,
      Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) (Sum.inl w) (y.1 w) v) *
    ∏ p : R.A.Sf,
      Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) (Sum.inr p.val) (y.2 p) v := by
  rw [MomentSources.localIdele, map_mul, map_prod, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro w _
    exact eval_localIdele_raw _ _ _
  · apply Finset.prod_congr rfl
    intro p _
    exact eval_localIdele_raw _ _ _

theorem localIdele_arch (y : R.A.G) (w : InfinitePlace F) :
    Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w)) (MomentSources.localIdele R y) = y.1 w := by
  rw [eval_selected_localIdele]
  have hf : (∏ p : R.A.Sf,
      Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) (Sum.inr p.val) (y.2 p) (Sum.inl w)) = 1 := by simp
  rw [hf, mul_one, Finset.prod_eq_single w]
  · exact Pi.mulSingle_eq_same _ _
  · intro b _ hb
    exact Pi.mulSingle_eq_of_ne (Sum.inl_injective.ne hb.symm) _
  · simp

theorem localIdele_finite (y : R.A.G) (p : KPFinitePlace F) (hp : p ∈ R.A.Sf) :
    Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p)) (MomentSources.localIdele R y) =
      y.2 ⟨p, hp⟩ := by
  rw [eval_selected_localIdele]
  have hf : (∏ w : InfinitePlace F,
      Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) (Sum.inl w) (y.1 w) (Sum.inr p)) = 1 := by simp
  rw [hf, one_mul, Finset.prod_eq_single (⟨p, hp⟩ : R.A.Sf)]
  · simp
  · intro b _ hb
    simp [Pi.mulSingle_eq_of_ne (show Sum.inr p ≠ Sum.inr b.val from fun h =>
      hb (Subtype.ext (Sum.inr_injective h.symm)))]
  · simp

theorem localIdele_exterior (y : R.A.G) (p : KPFinitePlace F) (hp : p ∉ R.A.Sf) :
    Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p)).toMonoidHom (MomentSources.localIdele R y) = 1 := by
  have he := eval_selected_localIdele R y (Sum.inr p)
  apply he.trans
  have hf : (∏ w : InfinitePlace F,
      Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) (Sum.inl w) (y.1 w) (Sum.inr p)) = 1 := by simp
  rw [hf, one_mul]
  apply Finset.prod_eq_one
  intro b _
  apply Pi.mulSingle_eq_of_ne
  intro h
  apply hp
  have he : p = b.val := Sum.inr_injective h
  exact he.symm ▸ b.property

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.ExteriorCompactInvariance
section








noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources NumberField IsDedekindDomain
open scoped Classical Topology
open _root_.DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw renaming char_mem → char_mem
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem exterior_not_bad (p : KPFinitePlace F) (hp : p ∉ R.A.Sf) :
    ¬ KPAdelicCoverRestrictedProduct.Bad F p := by
  intro h
  apply hp
  apply R.A.above_six
  rcases h with h2 | h3
  · have hm := char_mem F p 2 h2
    convert p.asIdeal.mul_mem_left 3 hm using 1 <;> norm_num
  · have hm := char_mem F p 3 h3
    convert p.asIdeal.mul_mem_left 2 hm using 1 <;> norm_num

def exteriorFactor (w : KPHilbert.Place F) :
    Subgroup (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 w) :=
  match w with
  | Sum.inl _ => ⊥
  | Sum.inr p => if hp : p ∉ R.A.Sf then
      (KPGoodCompactSplitting.kStar F R.A.zeta12 R.A.primitive_zeta12 p
        (fun h3 => exterior_not_bad R p hp (Or.inr h3))).range
    else ⊥

theorem exteriorFactor_le_compact (w : KPHilbert.Place F) :
    exteriorFactor R w ≤ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 w := by
  cases w with
  | inl w => exact bot_le
  | inr p =>
    by_cases hp : p ∉ R.A.Sf
    · simp only [exteriorFactor, dif_pos hp, KPAdelicCoverRestrictedProduct.compact,
        KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg (exterior_not_bad R p hp)]
      exact le_rfl
    · simp only [exteriorFactor, dif_neg hp]
      exact bot_le

theorem exteriorFactor_closed (w : KPHilbert.Place F) :
    letI := KPAdelicCoverRestrictedProduct.localTopology F R.A.zeta12 R.A.primitive_zeta12 w
    IsClosed (exteriorFactor R w : Set (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 w)) := by
  letI := KPAdelicCoverRestrictedProduct.localTopology F R.A.zeta12 R.A.primitive_zeta12 w
  cases w with
  | inl w =>
    exact ThetaForwardQuotientMeasurability.FullSplitProduct.RestrictedDensity.isClosed_bot_localCover
      R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
  | inr p =>
    by_cases hp : p ∉ R.A.Sf
    · simp only [exteriorFactor, dif_pos hp]
      exact ThetaForwardQuotientMeasurability.FullSplitProduct.RestrictedDensity.isClosed_range_kStar
        R.A.zeta12 R.A.primitive_zeta12 p _
    · simp only [exteriorFactor, dif_neg hp]
      exact ThetaForwardQuotientMeasurability.FullSplitProduct.RestrictedDensity.isClosed_bot_localCover
        R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)

theorem theta_full_exterior {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient)
    (k : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (hk : ∀ w, k w ∈ exteriorFactor R w) (g : Group R) :
    T.theta v (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 k)) = T.theta v g := by
  letI : ∀ w : KPHilbert.Place F,
      TopologicalSpace (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 w) :=
    KPAdelicCoverRestrictedProduct.localTopology F R.A.zeta12 R.A.primitive_zeta12
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  let H := ((KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12).comp
    (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12))
  let C := KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12
  let J : Subgroup (KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12) :=
    { carrier := {a | ∀ h : Group R, T.theta v (h * H a) = T.theta v h}
      one_mem' := by intro h; simp
      mul_mem' := by
        intro a b ha hb h
        rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := by
        intro a ha h
        have he := ha (h * H a⁻¹)
        simpa only [map_inv, mul_assoc, inv_mul_cancel, mul_one] using he.symm }
  have hclosed : IsClosed (J : Set (KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)) := by
    change IsClosed {a | ∀ h : Group R, T.theta v (h * H a) = T.theta v h}
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro h
    exact isClosed_eq (((T.automorphic v).1.1).comp
      (continuous_const.mul (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk))) continuous_const
  have hsingle : RestrictedProductDensity.singleSet C (exteriorFactor R) ⊆ (J : Set _) := by
    rintro a ⟨w, b, hb, rfl⟩ h
    cases w with
    | inl w =>
      have he : b = 1 := hb
      simp [he, H]
    | inr p =>
      by_cases hp : p ∉ R.A.Sf
      · exact theta_exterior_spherical R T v p hp b
          (exteriorFactor_le_compact R (Sum.inr p) hb) h
      · have he : b = 1 := by simpa only [exteriorFactor, dif_neg hp, Subgroup.mem_bot] using hb
        simp [he, H]
  have hle : Subgroup.closure (RestrictedProductDensity.singleSet C (exteriorFactor R)) ≤ J :=
    (Subgroup.closure_le J).mpr hsingle
  have hd := RestrictedProductDensity.closure_closure_singleSet_eq_forall_mem C
    (exteriorFactor R) (exteriorFactor_closed R)
  have hmem : k ∈ closure (Subgroup.closure (RestrictedProductDensity.singleSet C (exteriorFactor R)) : Set _) := by
    rw [hd]
    exact hk
  exact (closure_minimal hle hclosed hmem) g

theorem upper_full_exterior {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient)
    (k : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (hk : ∀ w, k w ∈ exteriorFactor R w) (g : Group R) :
    upper R Q.dq (T.theta v)
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 k)) =
      upper R Q.dq (T.theta v) g := by
  have hint := theta_upper_integrable R T v g
  unfold upper
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with q
  rw [← mul_assoc, theta_full_exterior R T v k hk]

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.ExteriorCongruences
section









noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources NumberField IsDedekindDomain
open scoped Classical BigOperators
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localAdele → eval_localAdele
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming integral_iff → integral_iff
open _root_.DedekindZetaZeroFree.ThetaForwardQuotientMeasurability.MatrixConstruction.ArithmeticCongruence renaming loc → loc
open _root_.DedekindZetaZeroFree.ThetaForwardQuotientMeasurability.MatrixConstruction.ArithmeticCongruence renaming loc_val → loc_val
open _root_.DedekindZetaZeroFree.ThetaForwardQuotientMeasurability.MatrixConstruction.ArithmeticCongruence renaming loc_int → loc_int
open _root_.DedekindZetaZeroFree.ThetaForwardQuotientMeasurability.MatrixConstruction.ArithmeticCongruence renaming loc_ideal → loc_ideal
open _root_.DedekindZetaZeroFree.ThetaForwardQuotientMeasurability.MatrixConstruction.ArithmeticCongruence renaming digit_diff → digit_diff

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def exteriorUnit (p : KPFinitePlace F) (hp : p ∉ R.A.Sf) (u : R.A.U) :
    (KPTameCompact.O F p)ˣ := Units.map (loc R.A p hp) (R.A.unitEquiv u)

theorem exteriorUnit_inclusion (p : KPFinitePlace F) (hp : p ∉ R.A.Sf) (u : R.A.U) :
    KPTameCompact.unitInclusion F p (exteriorUnit R p hp u) =
      Units.map (algebraMap F (p.adicCompletion F)) u.val := by
  apply Units.ext
  rfl

theorem digitParameter_arch (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (w : InfinitePlace F) :
    KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w) (digitParameter R m d) = 0 := by
  rw [digitParameter, map_sum]
  apply Finset.sum_eq_zero
  intro p _
  change (0 : InfiniteAdeleRing F) w = 0
  rfl

theorem digitParameter_S (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : KPFinitePlace F) (hp : p ∈ R.A.Sf) :
    KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p) (digitParameter R m d) = 0 := by
  simp only [digitParameter, map_sum, eval_localAdele]
  apply Finset.sum_eq_zero
  intro q _
  apply Pi.single_eq_of_ne
  intro h
  have he : p = q.val := h
  exact ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp q.property).1
    (he ▸ hp)

theorem digit_lift_congruence (m : ThetaReflectionData.Row R.A) (u : R.A.U)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : ThetaDigitAverage.rowPrimes R.A m.val m.property) :
    let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
    let L := ThetaDigitAverage.residueLifts (ThetaDigitAverage.rowPrimes R.A m.val m.property)
    let g : F := R.probe.allowed.generator (ThetaBranch.primeIdeal R.A ⟨p.val, hp⟩)
    (-algebraMap (𝓞 F) (p.val.adicCompletion F) (L.lift p (digitReindex R m u d p)) / algebraMap F _ g) -
      (algebraMap F (p.val.adicCompletion F) (u.val : F)) ^ 6 *
        (-algebraMap (𝓞 F) (p.val.adicCompletion F) (L.lift p (d p)) / algebraMap F _ g) ∈
          KPTameCompact.O F p.val := by
  letI : ValuativeRel (p.val.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F p.val
  letI : (Valued.v : Valuation (p.val.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  dsimp only
  let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
  let L := ThetaDigitAverage.residueLifts (ThetaDigitAverage.rowPrimes R.A m.val m.property)
  let z : R.A.R := algebraMap (𝓞 F) R.A.R (L.lift p (digitReindex R m u d p)) -
    (R.A.unitEquiv u : R.A.R) ^ 6 * algebraMap (𝓞 F) R.A.R (L.lift p (d p))
  have hz : z ∈ Ideal.map (algebraMap (𝓞 F) R.A.R) p.val.asIdeal :=
    digit_diff R.A u _
      (fun q hq => ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp hq).1) d p
  have hzO := loc_ideal R.A p.val hp z hz
  have hzlt : Valued.v ((loc R.A p.val hp z : KPTameCompact.O F p.val) : p.val.adicCompletion F) < 1 := by
    rw [KPTameCompact.p, KPLocalCube.maximalIdeal, IsLocalRing.mem_maximalIdeal] at hzO
    have hv := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hzO
    exact (ValuativeRel.isEquiv (ValuativeRel.valuation (p.val.adicCompletion F))
      (Valued.v : Valuation (p.val.adicCompletion F) (WithZero (Multiplicative ℤ)))).lt_one_iff_lt_one.mp hv
  let g : F := R.probe.allowed.generator (ThetaBranch.primeIdeal R.A ⟨p.val, hp⟩)
  have hg : Valued.v (algebraMap F (p.val.adicCompletion F) g) = WithZero.exp (-1 : ℤ) := by
    change Valued.v (g : p.val.adicCompletion F) = _
    rw [HeightOneSpectrum.adicCompletion.valued_coe]
    exact generator_valuation R ⟨p.val, hp⟩
  have hint : -((loc R.A p.val hp z : KPTameCompact.O F p.val) : p.val.adicCompletion F) /
      algebraMap F (p.val.adicCompletion F) g ∈ KPTameCompact.O F p.val := by
    apply (ValuativeRel.isEquiv (ValuativeRel.valuation (p.val.adicCompletion F))
      (Valued.v : Valuation (p.val.adicCompletion F) (WithZero (Multiplicative ℤ)))).le_one_iff_le_one.mpr
    rw [map_div₀, Valuation.map_neg, hg]
    apply (div_le_one₀ (by simp)).mpr
    exact valuation_le_exp_neg_one hzlt
  convert hint using 1
  have he : ((loc R.A p.val hp z : KPTameCompact.O F p.val) : p.val.adicCompletion F) =
      algebraMap (𝓞 F) (p.val.adicCompletion F) (L.lift p (digitReindex R m u d p)) -
        (algebraMap F (p.val.adicCompletion F) (u.val : F)) ^ 6 *
          algebraMap (𝓞 F) (p.val.adicCompletion F) (L.lift p (d p)) := by
    rw [show z = algebraMap (𝓞 F) R.A.R (L.lift p (digitReindex R m u d p)) -
      (R.A.unitEquiv u : R.A.R) ^ 6 * algebraMap (𝓞 F) R.A.R (L.lift p (d p)) from rfl,
      map_sub, map_mul, map_pow]
    change (↑(loc R.A p.val hp (algebraMap (𝓞 F) R.A.R (L.lift p (digitReindex R m u d p)))) :
      p.val.adicCompletion F) -
      (↑(loc R.A p.val hp (R.A.unitEquiv u : R.A.R)) : p.val.adicCompletion F) ^ 6 *
        (↑(loc R.A p.val hp (algebraMap (𝓞 F) R.A.R (L.lift p (d p)))) : p.val.adicCompletion F) = _
    rw [loc_int, loc_int, loc_val]
    rfl
  rw [he]
  ring

theorem digitParameter_congruence (m : ThetaReflectionData.Row R.A) (u : R.A.U)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : KPFinitePlace F) :
    KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p) (digitParameter R m (digitReindex R m u d)) -
      (algebraMap F (p.adicCompletion F) (u.val : F)) ^ 6 *
        KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p) (digitParameter R m d) ∈ KPTameCompact.O F p := by
  simp only [digitParameter, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, eval_localAdele]
  apply (KPTameCompact.O F p).sum_mem
  intro q _
  by_cases he : p = q.val
  · subst p
    change _ ∈ KPTameCompact.O F q.val
    have hz (x : q.val.adicCompletion F) :
        KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr q.val)
          (KPRationalAdelicSplitting.localAdele F (Sum.inr q.val) x) = x := by
      change Pi.single q.val x q.val = x
      exact Pi.single_eq_same _ _
    rw [hz, hz]
    exact digit_lift_congruence R m u d q
  · have hz (x : q.val.adicCompletion F) :
        KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p)
          (KPRationalAdelicSplitting.localAdele F (Sum.inr q.val) x) = 0 := by
      change Pi.single q.val x p = 0
      exact Pi.single_eq_of_ne he _
    rw [hz, hz]
    simp

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.FiniteSupport
section







noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open MomentSources NumberField IsDedekindDomain ThetaExpansion
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localAdele → eval_localAdele
open _root_.DedekindZetaZeroFree.ThetaBranch renaming order_finite_support → order_finite_support
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)

 theorem parameter_offrow (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : KPFinitePlace F) (hp : p ∉ ThetaDigitAverage.rowPrimes R.A m.val m.property) :
    KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p) (digitParameter R m d) = 0 := by
  simp only [digitParameter, map_sum, eval_localAdele]
  apply Finset.sum_eq_zero
  intro q _
  apply Pi.single_eq_of_ne
  intro he
  exact hp (he ▸ q.property)

 theorem offrow_value (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : ThetaBranch.ExteriorPrime R.A)
    (hp : p.val ∉ ThetaDigitAverage.rowPrimes R.A m.val m.property) :
    ThetaExpansion.SignedExpansion.exteriorDigitFactor R C m x d p =
      ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p x := by
  rw [digit_word, parameter_offrow R m d p.val hp]
  have hn : KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) 0 = 1 := by
    simp [KPPGLLocalCover.N]
  simp only [hn, mul_one, map_mul, Module.End.mul_apply, weyl_fixed R C p]
  rw [← exterior_diagonal_eq_standard_lift R p]
  exact C.exterior.rational_exact p x

 theorem finite_support (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    Function.HasFiniteMulSupport (ThetaExpansion.SignedExpansion.exteriorDigitFactor R C m x d) := by
  have hs := (((ThetaDigitAverage.rowPrimes R.A m.val m.property).finite_toSet).union
    (order_finite_support x)).preimage
      (f := fun p : ThetaBranch.ExteriorPrime R.A => p.val) Subtype.val_injective.injOn
  apply hs.subset
  intro p hp
  by_contra h
  have hh : p.val ∉ ThetaDigitAverage.rowPrimes R.A m.val m.property ∧ ThetaBranch.order p.val x = 0 := by
    simpa only [Set.mem_preimage, Set.mem_union, Finset.mem_coe,
      Set.mem_setOf_eq, not_or, not_not] using h
  apply hp
  rw [offrow_value R C m x d p hh.1]
  simp [ThetaBranch.sphericalFactor, hh.2, sexticSphericalCoefficient]

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.CompactRightCorrections
section






noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.DigitMasks
open MomentSources NumberField IsDedekindDomain
open scoped Classical BigOperators
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def diagonalTuple (y : R.A.G) :=
  KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 (MomentSources.localIdele R y)

def digitRightTuple (m : ThetaReflectionData.Row R.A) (u : R.A.U) (y : R.A.G)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :=
  (diagonalTuple R (R.A.diagonal (u.val ^ 6) * y) *
    KPRationalAdelicSplitting.NTuple F R.A.zeta12 R.A.primitive_zeta12
      (digitParameter R m (digitReindex R m u d)))⁻¹ *
    KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom (u.val ^ 6)) *
    (diagonalTuple R y * KPRationalAdelicSplitting.NTuple F R.A.zeta12 R.A.primitive_zeta12
      (digitParameter R m d))

private theorem diagonalTuple_arch (y : R.A.G) (w : InfinitePlace F) :
    diagonalTuple R y (Sum.inl w) =
      KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) (y.1 w) := by
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) _ = _
  rw [localIdele_arch]
private theorem diagonalTuple_S (y : R.A.G) (p : KPFinitePlace F) (hp : p ∈ R.A.Sf) :
    diagonalTuple R y (Sum.inr p) =
      KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) (y.2 ⟨p, hp⟩) := by
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) _ = _
  rw [localIdele_finite R y p hp]
private theorem diagonalTuple_exterior (y : R.A.G) (p : KPFinitePlace F) (hp : p ∉ R.A.Sf) :
    diagonalTuple R y (Sum.inr p) = 1 := by
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) _ = _
  have he := localIdele_exterior R y p hp
  have he' := congrArg (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) he
  exact he'.trans (KPStandardLocalRootLifts.A_one F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))

private theorem nt_eval (x : KPAdeles F) (w : KPHilbert.Place F) :
    KPRationalAdelicSplitting.NTuple F R.A.zeta12 R.A.primitive_zeta12 x w =
      KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 w
        (KPAdelicCoverRestrictedProduct.adeleEval F w x) := rfl
private theorem at_eval (x : KPAdelicCoverRestrictedProduct.Ideles F) (w : KPHilbert.Place F) :
    KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 x w =
      KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 w
        (Units.map (KPAdelicCoverRestrictedProduct.adeleEval F w) x) := rfl

private theorem rational_eval_pow (u : Fˣ) (w : KPHilbert.Place F) :
    Units.map (KPAdelicCoverRestrictedProduct.adeleEval F w)
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom (u ^ 6)) =
      (Units.map (algebraMap F (KPHilbert.Completion F w)).toMonoidHom u) ^ 6 := by
  apply Units.ext
  cases w <;> change algebraMap F _ ((u : F) ^ 6) = _ <;> exact map_pow _ _ _

theorem digitRightTuple_arch (m : ThetaReflectionData.Row R.A) (u : R.A.U) (y : R.A.G)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) (w : InfinitePlace F) :
    digitRightTuple R m u y d (Sum.inl w) = 1 := by
  unfold digitRightTuple
  simp only [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply, nt_eval, at_eval]
  rw [diagonalTuple_arch, diagonalTuple_arch, digitParameter_arch, digitParameter_arch,
    KPStandardLocalRootLifts.N_zero, mul_one, mul_one, rational_eval_pow]
  have hd : (R.A.diagonal (u.val ^ 6) * y).1 w =
      (Units.map (algebraMap F w.Completion).toMonoidHom u.val) ^ 6 * y.1 w := by
    exact congrArg (fun z => z * y.1 w) (map_pow _ _ _)
  rw [hd, local_A_pow_six_mul]
  group

theorem digitRightTuple_S (m : ThetaReflectionData.Row R.A) (u : R.A.U) (y : R.A.G)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : KPFinitePlace F) (hp : p ∈ R.A.Sf) :
    digitRightTuple R m u y d (Sum.inr p) = 1 := by
  unfold digitRightTuple
  simp only [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply, nt_eval, at_eval]
  rw [diagonalTuple_S R _ p hp, diagonalTuple_S R _ p hp,
    digitParameter_S R _ _ p hp, digitParameter_S R _ _ p hp,
    KPStandardLocalRootLifts.N_zero, mul_one, mul_one, rational_eval_pow]
  have hd : (R.A.diagonal (u.val ^ 6) * y).2 ⟨p, hp⟩ =
      (Units.map (algebraMap F (p.adicCompletion F)).toMonoidHom u.val) ^ 6 * y.2 ⟨p, hp⟩ := by
    exact congrArg (fun z => z * y.2 ⟨p, hp⟩) (map_pow _ _ _)
  rw [hd, local_A_pow_six_mul]
  group

theorem digitRightTuple_exterior (m : ThetaReflectionData.Row R.A) (u : R.A.U) (y : R.A.G)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : KPFinitePlace F) (hp : p ∉ R.A.Sf) :
    digitRightTuple R m u y d (Sum.inr p) ∈ exteriorFactor R (Sum.inr p) := by
  unfold digitRightTuple
  simp only [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply, nt_eval, at_eval]
  rw [diagonalTuple_exterior R _ p hp, diagonalTuple_exterior R _ p hp, one_mul, one_mul,
    rational_eval_pow]
  simp only [exteriorFactor, dif_pos hp]
  have hu := exteriorUnit_inclusion R p hp u
  have hu' : KPTameCompact.unitInclusion F p (exteriorUnit R p hp u) =
      Units.map (algebraMap F (p.adicCompletion F)).toMonoidHom u.val := hu
  rw [← hu']
  apply ThetaForwardQuotientMeasurability.MatrixConstruction.root_torus_sixth_mem_kStar
  rw [hu']
  exact digitParameter_congruence R m u d p

theorem digitRightTuple_mem (m : ThetaReflectionData.Row R.A) (u : R.A.U) (y : R.A.G)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    ∀ w, digitRightTuple R m u y d w ∈ exteriorFactor R w := by
  intro w
  cases w with
  | inl w => exact (Subgroup.mem_bot).mpr (digitRightTuple_arch R m u y d w)
  | inr p =>
    by_cases hp : p ∉ R.A.Sf
    · exact digitRightTuple_exterior R m u y d p hp
    · simp only [exteriorFactor, dif_neg hp, Subgroup.mem_bot]
      exact digitRightTuple_S R m u y d p (not_not.mp hp)

def digitRight (m : ThetaReflectionData.Row R.A) (u : R.A.U) (y : R.A.G)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) : Group R :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12
      (digitRightTuple R m u y d))

theorem signedArgument_reindex_true (m : ThetaReflectionData.Row R.A) (u : R.A.U) (y : R.A.G)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    signedArgument R m true (R.A.diagonal (u.val ^ 6) * y) (digitReindex R m u d) =
      KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
        (Units.map (algebraMap F (KPAdeles F)).toMonoidHom (u.val ^ 6)) *
        signedArgument R m true y d * (digitRight R m u y d)⁻¹ := by
  have ht : digitRight R m u y d =
      (signedArgument R m true (R.A.diagonal (u.val ^ 6) * y) (digitReindex R m u d))⁻¹ *
        KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
          (Units.map (algebraMap F (KPAdeles F)).toMonoidHom (u.val ^ 6)) *
        signedArgument R m true y d := by
    unfold digitRight digitRightTuple
    simp only [map_mul, map_inv]
    simp only [signedArgument, if_true, one_mul, diagonal, diagonalTuple,
      KPRationalAdelicSplitting.pglA, KPRationalAdelicSplitting.A,
      KPRationalAdelicSplitting.pglN, KPRationalAdelicSplitting.N]
  rw [ht]
  group

theorem signedArgument_reindex_false (m : ThetaReflectionData.Row R.A) (u : R.A.U) (y : R.A.G)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    signedArgument R m false (R.A.diagonal (u.val ^ 6) * y) (digitReindex R m u d) =
      KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
        (Units.map (algebraMap F (KPAdeles F)).toMonoidHom (u.val ^ 6)⁻¹) *
        signedArgument R m false y d * (digitRight R m u y d)⁻¹ := by
  have he (z : R.A.G) (e : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
      signedArgument R m false z e =
        KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 * signedArgument R m true z e := by
    simp only [signedArgument, Bool.false_eq_true, if_false, if_true, one_mul, mul_assoc]
  rw [he, signedArgument_reindex_true, ← mul_assoc, ← mul_assoc,
    KPRationalAdelicSplitting.quotient_weyl_diagonal, he, map_inv]
  simp only [mul_assoc]

end DedekindZetaZeroFree.DigitMasks

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Cusps.BalancedArchimedeanFibers
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
namespace DedekindZetaZeroFree.CurrentBoundaryArchFiber
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsGreenFlux
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.GradientCollar renaming balancedArch_basepoint → balancedArch_basepoint
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabFullAngularHaar renaming compactSubgroup_eq_origin_stabilizer → compactSubgroup_eq_origin_stabilizer
open _root_.DedekindZetaZeroFree.KPContSectorArchSphericalFibers renaming mem_KInfinity_iff_stab → mem_KInfinity_iff_stab
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming actualFrame_spec → actualFrame_spec
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeFullDomain → nativeFullDomain

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem arch_fiber_eq_balanced
    (σ : KPCuspArithmetic.PGL2 F) (a : KPSmoothActualFlowData.GInfinity F)
    (p : KPCuspCharts.Cross F) (t : ℝ)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F σ (KPCuspCharts.toArch F (p,t))) :
    ∃ k : K F, a = KPMsActualCuspSource.archRational F σ *
      balancedArch (ζ := ζ) (hζ := hζ) p k
        (Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t)) := by
  let r := Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t)
  have hd : (2 * (KPCuspLogShape.dimension F : ℝ)) ≠ 0 := by
    have hp := KPCuspLogShape.dimension_pos F (NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by norm_num) hζ)
    positivity
  have hr : KPMsFixedHaarDisintegration.logHeight (F := F) r = t := by
    unfold KPMsFixedHaarDisintegration.logHeight r
    rw [Real.log_exp]
    exact mul_div_cancel_left₀ t hd
  let a₀ := KPMsActualCuspSource.archRational F σ *
    balancedArch (ζ := ζ) (hζ := hζ) p 1 r
  have hbase : KPMsFixedHaarDisintegration.archBasepoint F a₀ =
      KPMsFixedHaarDisintegration.archBasepoint F a := by
    dsimp only [a₀]
    rw [KPMsActualCuspSource.archBasepoint_rational_mul, balancedArch_basepoint, hr]
    exact ha.symm
  obtain ⟨κ,hκ⟩ :=
    (KPContSectorArchSphericalFibers.archBasepoint_eq_iff F a₀ a).mp hbase
  let k : K F := fun w => ⟨κ.val w, by
    rw [compactSubgroup_eq_origin_stabilizer]
    have hw := (mem_KInfinity_iff_stab F κ.val).mp κ.property
    have hi : KPCusp.complexPlace F
        (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w) = w :=
      (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ).left_inv w
    have hkw := hw (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)
    rw [hi] at hkw
    exact hkw⟩
  have hk : balancedArch (ζ := ζ) (hζ := hζ) p k r =
      balancedArch (ζ := ζ) (hζ := hζ) p 1 r * κ.val := by
    funext w
    simp only [balancedArch, Pi.mul_apply, Pi.one_apply, OneMemClass.coe_one, mul_one]
    rfl
  refine ⟨k, ?_⟩
  rw [hk, ← mul_assoc]
  exact hκ

end DedekindZetaZeroFree.CurrentBoundaryArchFiber

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.BoundaryFrameAveraging
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open scoped Classical NumberField Topology NNReal ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.CurrentNativeBoundaryFrame
open KPMsActualAngularSource KPMsNativeOffsetMass
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeFullDomain → nativeFullDomain
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming actualFrame_spec → actualFrame_spec
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
private theorem actual_ray_right_compact
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U₀ : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U₀)
    (j : KPMsGreenFlux.Cusps A) (p : KPCuspCharts.Cross F)
    (κ k : KPMsGreenFlux.K F) (r : ℝ) (ε : rootsOfUnity 3 F) (u : U₀.toOpenSubgroup) :
    (KPBoundedCuspFrames.actualCuspLift A j p κ r *
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val) *
        KPMsGreenFlux.compactInsertion F ζ hζ k =
      KPBoundedCuspFrames.actualCuspLift A j p (κ*k) r *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val := by
  have hb : KPMsGreenFlux.balancedArch (ζ := ζ) (hζ := hζ) p (κ*k) r =
      KPMsGreenFlux.balancedArch (ζ := ζ) (hζ := hζ) p κ r * (fun w => (k w).val) := by
    funext w
    simp only [KPMsGreenFlux.balancedArch, Pi.mul_apply, Subgroup.coe_mul, mul_assoc]
  have hfinite := KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.insertion_commutes_cover
    F ζ hζ (fun w => (k w).val) (KPBoundedCuspFrames.actualFiniteRepresentative A j *
      KPCuspGenuineMonodromy.central F ζ hζ ε * u.val)
  unfold KPBoundedCuspFrames.actualCuspLift
  rw [hb, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  simp only [Subgroup.coe_mul] at hfinite
  change Commute (KPMsGreenFlux.compactInsertion F ζ hζ k)
    ((KPBoundedCuspFrames.actualFiniteRepresentative A j).val *
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val) at hfinite
  simpa only [KPMsGreenFlux.compactInsertion, mul_assoc] using
    congrArg (fun z => KPMsGreenFlux.cuspRepresentative A j *
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPMsGreenFlux.balancedArch (ζ := ζ) (hζ := hζ) p κ r) * z)) hfinite.eq.symm

theorem native_frame_average
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)
    (φ : G F ζ hζ → ℂ)
    (haφ : ∀ (u : NumberField.InfinitePlace F → ℝ) g,
      φ ((KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ u).val * g) =
        Complex.exp ((2:ℂ) * ((∑v,u v:ℝ):ℂ)) * φ g)
    (hnφ : ∀ n g, φ (KPGlobalTorusFunctionData.N F ζ hζ n * g) = φ g)
    (hcφ : ∀ ε g, φ (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) = φ g)
    (huφ : ∀ (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ V) g, φ (g*u.val) = φ g)
    (dk : Measure (KPMsGreenFlux.K F)) [dk.IsHaarMeasure]
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (x : KPSmoothLocalQuotientCharts.X F ζ hζ) (hx : x ∈ cuspShell F ζ hζ R P S V j Y) :
    (∫ k, φ (framedNormalization F ζ hζ (nativeDatum F ζ hζ)
      (nativeDisintegration F ζ hζ R P S V).radial
      (KPMsActualCuspSource.rationalLift F ζ hζ
        (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2))
      (actualFrame F ζ hζ R P S V j Y x * KPMsGreenFlux.compactInsertion F ζ hζ k)) ∂dk) =
    ((cuspOffset F ζ hζ R P S V j).val:ℂ)⁻¹ *
      ∫ k, φ (KPMsGreenFlux.compactInsertion F ζ hζ k *
        (KPBoundedCuspFrames.actualFiniteRepresentative (nativeAtlas F ζ hζ R P S V) j).val) ∂dk := by
  obtain ⟨a,p,t,ε,u,ht,ha,he⟩ :=
    (actualFrame_spec F ζ hζ R P S V j Y x hx.1).2
  let A := nativeAtlas F ζ hζ R P S V
  let B := (nativeDisintegration F ζ hζ R P S V).radial
  let σ := KPMsGreenFlux.cuspRepresentative A j
  let r := Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t)
  obtain ⟨κ,hκ⟩ := CurrentBoundaryArchFiber.arch_fiber_eq_balanced
    (ζ := ζ) (hζ := hζ) _ a p t ha
  have hu : u.val ∈ (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup.toSubgroup.map
      (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype := by
    simpa only [← S.level_matching (cofinalLevel F ζ hζ V)] using u.property
  obtain ⟨u₀,hu₀,hu₀eq⟩ := hu
  let u' : (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup := ⟨u₀,hu₀⟩
  have hu'eq : u'.val.val = u.val := hu₀eq
  have hσ : KPMsActualCuspSource.rationalLift F ζ hζ
      (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2) = σ := by
    have hh := KPMsActualCuspSource.rationalLift_mk F ζ hζ
      (((A.cuspAtlas j.1).representative j.2).out)
    rw [show Matrix.ProjGenLinGroup.mk (((A.cuspAtlas j.1).representative j.2).out) =
      ((A.cuspAtlas j.1).representative j.2) from Quotient.out_eq _] at hh
    exact hh.trans (KPRationalAdelicSplitting.rationalPGLHom_mk F ζ hζ _).symm
  have hframe : actualFrame F ζ hζ R P S V j Y x =
      KPBoundedCuspFrames.actualCuspLift A j p κ r *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u'.val.val := by
    rw [he, hκ, KPBoundedCuspFrames.actualCuspLift_arch_finite_formula, hu'eq]
    rfl
  have hc : CurrentBoundaryFrame.cuspOffset A j ε u' = cuspOffset F ζ hζ R P S V j := by
    unfold CurrentBoundaryFrame.cuspOffset
    simp only [Subgroup.coe_mul]
    rw [hu'eq]
    exact cuspOffset_right_center_cofinal F ζ hζ R P S V j ε u
  let uV : KPGlobalTorusFunctionData.globalLevel F ζ hζ V :=
    ⟨u.val,KPShift81CoherentLevel.globalLevel_le F ζ hζ V u.property⟩
  have hp (k : KPMsGreenFlux.K F) :
      φ (framedNormalization F ζ hζ (nativeDatum F ζ hζ) B σ
        (actualFrame F ζ hζ R P S V j Y x * KPMsGreenFlux.compactInsertion F ζ hζ k)) =
      ((cuspOffset F ζ hζ R P S V j).val:ℂ)⁻¹ *
        φ (KPMsGreenFlux.compactInsertion F ζ hζ (κ*k) *
          (KPBoundedCuspFrames.actualFiniteRepresentative A j).val) := by
    rw [hframe,actual_ray_right_compact]
    rw [CurrentBoundaryFrame.scalar_normalized_actual_ray φ haφ hnφ A B j p (κ*k) ε u' r (Real.exp_pos _)]
    rw [hc,hu'eq]
    rw [huφ uV]
    have hz := Subgroup.mem_center_iff.mp
      (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε,rfl⟩)
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (fun i => ((κ*k) i).val) *
        (KPBoundedCuspFrames.actualFiniteRepresentative A j).val)
    rw [hz,hcφ]
    rfl
  rw [hσ]
  change (∫ k, φ (framedNormalization F ζ hζ (nativeDatum F ζ hζ) B σ
    (actualFrame F ζ hζ R P S V j Y x * KPMsGreenFlux.compactInsertion F ζ hζ k)) ∂dk) = _
  simp_rw [hp]
  rw [integral_const_mul]
  congr 1
  exact integral_mul_left_eq_self (μ := dk)
    (fun k => φ (KPMsGreenFlux.compactInsertion F ζ hζ k *
      (KPBoundedCuspFrames.actualFiniteRepresentative A j).val)) κ
end DedekindZetaZeroFree.CurrentNativeBoundaryFrame

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAverages.ArchimedeanProjection
section






noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualCompactAverageProjection
open KPContSectorCoveredQuotientVocabulary KPMsGreenFlux
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming productEquiv → productEquiv
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming productEquiv_apply → productEquiv_apply
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_eq → K_U_eq
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabFullAngularHaar renaming compactSubgroup_eq_origin_stabilizer → compactSubgroup_eq_origin_stabilizer
open _root_.DedekindZetaZeroFree.KPContSectorArchSphericalFibers renaming mem_KInfinity_iff_stab → mem_KInfinity_iff_stab
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : CompactOpenLevel (FiniteCover F ζ hζ))
local instance : MeasurableSpace (K_U F ζ hζ U) := borel _
local instance : BorelSpace (K_U F ζ hζ U) := ⟨rfl⟩
local instance : CompactSpace (K_U F ζ hζ U) := isCompact_iff_compactSpace.mp (K_U_compact F ζ hζ U)
local instance : CompactSpace KPCplxPrincipalSeriesCharts.compactSubgroup :=
  isCompact_iff_compactSpace.mp KPCplxPrincipalSeriesCharts.compactSubgroup_isCompact

theorem split_mem (k : K_U F ζ hζ U) :
    ((productEquiv F ζ hζ).symm k.val).1 ∈ KPContSectorArchSphericalFibers.KInfinity F ∧
    ((productEquiv F ζ hζ).symm k.val).2 ∈ U.toOpenSubgroup := by
  rcases k with ⟨k,hk⟩
  rw [K_U_eq] at hk
  obtain ⟨p,hp,he⟩ := hk
  change productEquiv F ζ hζ p = k at he
  subst k
  change ((productEquiv F ζ hζ).symm (productEquiv F ζ hζ p)).1 ∈ _ ∧
    ((productEquiv F ζ hζ).symm (productEquiv F ζ hζ p)).2 ∈ _
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact hp

def archProjection : K_U F ζ hζ U →* K F where
  toFun k w := ⟨((productEquiv F ζ hζ).symm k.val).1 w, by
    rw [compactSubgroup_eq_origin_stabilizer]
    have hw := (mem_KInfinity_iff_stab F _).mp (split_mem F ζ hζ U k).1
    have he : KPCusp.complexPlace F (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w) = w :=
      (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ).left_inv w
    simpa only [he] using hw (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)⟩
  map_one' := by ext w; simp
  map_mul' a b := by ext w; simp

theorem archProjection_continuous : Continuous (archProjection F ζ hζ U) := by
  apply continuous_pi
  intro w
  apply Continuous.subtype_mk
  exact (continuous_apply w).comp (continuous_fst.comp
    ((productEquiv F ζ hζ).symm.continuous.comp continuous_subtype_val))

theorem archProjection_surjective : Function.Surjective (archProjection F ζ hζ U) := by
  intro k
  let a : KPSmoothActualFlowData.GInfinity F := fun w => (k w).val
  have ha : a ∈ KPContSectorArchSphericalFibers.KInfinity F := by
    rw [mem_KInfinity_iff_stab]
    intro i
    rw [←compactSubgroup_eq_origin_stabilizer]
    exact (k (KPCusp.complexPlace F i)).property
  have hg : productEquiv F ζ hζ (a,1) ∈ K_U F ζ hζ U := by
    rw [K_U_eq]
    exact ⟨(a,1),⟨ha,U.toOpenSubgroup.one_mem⟩,rfl⟩
  refine ⟨⟨_,hg⟩,?_⟩
  ext w
  change ((productEquiv F ζ hζ).symm (productEquiv F ζ hζ (a,1))).1 w = _
  rw [ContinuousMulEquiv.symm_apply_apply]

theorem archProjection_measurePreserving
    (μ : Measure (K_U F ζ hζ U)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (ν : Measure (K F)) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] :
    MeasurePreserving (archProjection F ζ hζ U) μ ν :=
  MonoidHom.measurePreserving (archProjection_continuous F ζ hζ U)
    (archProjection_surjective F ζ hζ U) (by simp)

end DedekindZetaZeroFree.FourierContinuation.ResidualCompactAverageProjection

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Cusps.CrossTestIntegrability
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.CurrentBoundaryShapeTransport
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable (M : NativeMeasuredSource F ζ hζ R P) (V : Level F ζ hζ)

def crossTest (φ : G F ζ hζ → ℂ)
    (z : KPMsFixedHaarDisintegration.Omega
      (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V) × KPMsGreenFlux.K F) : ℂ :=
  ((cuspOffset F ζ hζ R P (nativeRecipe F ζ hζ R P) V z.1.1).val:ℂ)⁻¹ *
    φ (KPMsGreenFlux.compactInsertion F ζ hζ z.2 *
      (KPBoundedCuspFrames.actualFiniteRepresentative
        (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V) z.1.1).val)

theorem crossTest_integrable (φ : G F ζ hζ → ℂ) (hφ : Continuous φ)
    (dk : Measure (KPMsGreenFlux.K F)) [IsFiniteMeasure dk] :
    Integrable (crossTest (R:=R) (P:=P) V φ) ((normalizedShapeBeta M V).prod dk) := by
  let A := nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V
  let J := KPMsFixedHaarDisintegration.CuspIndex A
  letI : TopologicalSpace J := ⊥
  letI : DiscreteTopology J := ⟨rfl⟩
  letI : CompactSpace KPCplxPrincipalSeriesCharts.compactSubgroup :=
    isCompact_iff_compactSpace.mp KPCplxPrincipalSeriesCharts.compactSubgroup_isCompact
  letI := normalizedShapeBeta_probability M V
  let H : J × KPMsGreenFlux.K F → ℂ := fun z =>
    ((cuspOffset F ζ hζ R P (nativeRecipe F ζ hζ R P) V z.1).val:ℂ)⁻¹ *
      φ (KPMsGreenFlux.compactInsertion F ζ hζ z.2 *
        (KPBoundedCuspFrames.actualFiniteRepresentative A z.1).val)
  have hc : Continuous H := by
    apply continuous_prod_of_discrete_left.mpr
    intro j
    dsimp only [H]
    apply Continuous.const_mul
    apply hφ.comp
    apply Continuous.mul_const
    change Continuous (fun k : KPMsGreenFlux.K F => KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (fun i => (k i).val))
    apply (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
    exact continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i))
  obtain ⟨b,hb⟩ := (isCompact_univ : IsCompact (Set.univ : Set (J × KPMsGreenFlux.K F))).bddAbove_image hc.norm.continuousOn
  have hp : Continuous (fun ω : KPMsFixedHaarDisintegration.Omega A => (ω.1 : J)) :=
    continuous_sigma (fun _ => continuous_const)
  have hi : Integrable (fun z : KPMsFixedHaarDisintegration.Omega A × KPMsGreenFlux.K F => H (z.1.1,z.2))
      ((normalizedShapeBeta M V).prod dk) := by
    apply Integrable.of_bound (hc.comp ((hp.comp continuous_fst).prodMk continuous_snd)).aestronglyMeasurable b
    exact Filter.Eventually.of_forall (fun z => hb ⟨(z.1.1,z.2),Set.mem_univ _,rfl⟩)
  exact hi
end DedekindZetaZeroFree.CurrentBoundaryShapeTransport

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteAverages.AnchorIntegrability
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualFiniteAnchor
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable (V : Level F ζ hζ)

def anchorAverage (dk : Measure (KPMsGreenFlux.K F)) (φ : G F ζ hζ → ℂ)
    (ω : KPMsFixedHaarDisintegration.Omega
      (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V)) : ℂ :=
  ∫k, φ (KPMsGreenFlux.compactInsertion F ζ hζ k *
    (KPBoundedCuspFrames.actualFiniteRepresentative
      (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V) ω.1).val) ∂dk

end DedekindZetaZeroFree.FourierContinuation.ResidualFiniteAnchor

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Cusps.CompactRightNormalization
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField
namespace DedekindZetaZeroFree.CurrentNativeBoundaryFrame
open KPMsActualAngularSource KPMsNativeOffsetMass
open _root_.DedekindZetaZeroFree.KPContFlatLogNormSmooth renaming compact_insertion → compact_insertion
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem compact_mem (k : KPMsGreenFlux.K F) :
    KPMsGreenFlux.compactInsertion F ζ hζ k ∈ (nativeDatum F ζ hζ).K := by
  have hk (w : NumberField.InfinitePlace F) : ∃ q : KPCplxCharacterHaar.ComplexSU2,
      Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding q) = (k w).val :=
    (k w).property
  choose q hq using hk
  have he : (fun w => (k w).val) = fun w =>
      Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (q w)) := by
    funext w
    exact (hq w).symm
  unfold KPMsGreenFlux.compactInsertion
  rw [he]
  exact compact_insertion F ζ hζ q

theorem normalization_right_compact
    (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ) (σ g : G F ζ hζ)
    (k : KPMsGreenFlux.K F) :
    framedNormalization F ζ hζ (nativeDatum F ζ hζ) B σ
      (g * KPMsGreenFlux.compactInsertion F ζ hζ k) =
    framedNormalization F ζ hζ (nativeDatum F ζ hζ) B σ g *
      KPMsGreenFlux.compactInsertion F ζ hζ k := by
  let a : (nativeDatum F ζ hζ).K := ⟨_,compact_mem k⟩
  have hr : framedRadius F ζ hζ (nativeDatum F ζ hζ) σ (g*a.val) =
      framedRadius F ζ hζ (nativeDatum F ζ hζ) σ g := by
    apply Subtype.ext
    dsimp only [framedRadius]
    rw [← mul_assoc,KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_right_compact]
  change framedNormalization F ζ hζ (nativeDatum F ζ hζ) B σ (g*a.val) = _
  unfold framedNormalization
  rw [hr]
  group
  rfl
end DedekindZetaZeroFree.CurrentNativeBoundaryFrame

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Cusps.CrossTestIntegralTransport
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.CurrentBoundaryShapeTransport
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeFullDomain → nativeFullDomain
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming actualFrame_spec → actualFrame_spec
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable (M : NativeMeasuredSource F ζ hζ R P) (V : Level F ζ hζ)

theorem cross_shape_cusp (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P (nativeRecipe F ζ hζ R P) V Y)
    (j : NativeCusp F ζ hζ R P (nativeRecipe F ζ hζ R P) V)
    (x : KPSmoothLocalQuotientCharts.X F ζ hζ)
    (hx : x ∈ cuspShell F ζ hζ R P (nativeRecipe F ζ hζ R P) V j Y) :
    (M.shape V (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)
      (fullCoordinate F ζ hζ R P (nativeRecipe F ζ hζ R P) V j Y x))).1 = j := by
  obtain ⟨a,p,t,ε,u,ht,ha,he⟩ :=
    (actualFrame_spec F ζ hζ R P (nativeRecipe F ζ hζ R P) V j Y x hx.1).2
  rw [M.shape_on_source_frame V j Y hY x hx a p t ε u he ha]

theorem cross_full_integral (φ : G F ζ hζ → ℂ) (hφ : Continuous φ)
    (dk : Measure (KPMsGreenFlux.K F)) [IsFiniteMeasure dk] :
    (∫ ω, ∫ k, crossTest (R:=R) (P:=P) V φ
      (M.shape V (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) ω),k)
      ∂dk ∂fullNu M) =
    ∫ η, ∫ k, crossTest (R:=R) (P:=P) V φ (η,k) ∂dk ∂normalizedShapeBeta M V :=
  averaged_shape_integral M V dk _ (crossTest_integrable M V φ hφ dk)
end DedekindZetaZeroFree.CurrentBoundaryShapeTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Cusps.CrossMassCancellation
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.CurrentBoundaryShapeTransport
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable (M : NativeMeasuredSource F ζ hζ R P) (V : Level F ζ hζ)

theorem weighted_cross_cancel (φ : G F ζ hζ → ℂ)
    (dk : Measure (KPMsGreenFlux.K F)) :
    (∫ ω, ∫ k, crossTest (R:=R) (P:=P) V φ (ω,k) ∂dk
      ∂weightedBeta F ζ hζ R P (nativeRecipe F ζ hζ R P) V) =
    ∫ ω, ∫ k, φ (KPMsGreenFlux.compactInsertion F ζ hζ k *
      (KPBoundedCuspFrames.actualFiniteRepresentative
        (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V) ω.1).val) ∂dk
      ∂(nativeDisintegration F ζ hζ R P (nativeRecipe F ζ hζ R P) V).beta := by
  unfold weightedBeta
  have hm : Measurable (fun ω : KPMsFixedHaarDisintegration.Omega
      (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V) =>
      ENNReal.ofReal (cuspOffset F ζ hζ R P (nativeRecipe F ζ hζ R P) V ω.1).val) :=
    KPMsActualNativeWeightedShapeMeasure.cuspDensity_measurable
      (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V)
      (fun j => ENNReal.ofReal (cuspOffset F ζ hζ R P (nativeRecipe F ζ hζ R P) V j).val)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [crossTest,integral_const_mul,
    ENNReal.toReal_ofReal (cuspOffset F ζ hζ R P (nativeRecipe F ζ hζ R P) V ω.1).property.le,
    RCLike.real_smul_eq_coe_mul,← mul_assoc]
  change (((cuspOffset F ζ hζ R P (nativeRecipe F ζ hζ R P) V ω.1).val:ℂ) *
    ((cuspOffset F ζ hζ R P (nativeRecipe F ζ hζ R P) V ω.1).val:ℂ)⁻¹) * _ = _
  rw [mul_inv_cancel₀ (show ((cuspOffset F ζ hζ R P (nativeRecipe F ζ hζ R P) V ω.1).val:ℂ) ≠ 0 by
    exact_mod_cast (cuspOffset F ζ hζ R P (nativeRecipe F ζ hζ R P) V ω.1).property.ne'),one_mul]

theorem full_mass_cross_cancel (φ : G F ζ hζ → ℂ) (hφ : Continuous φ)
    (dk : Measure (KPMsGreenFlux.K F)) [IsFiniteMeasure dk] :
    ((fullMass M).toReal:ℂ) *
      (∫ ω, ∫ k, crossTest (R:=R) (P:=P) V φ
        (M.shape V (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) ω),k)
        ∂dk ∂fullNu M) =
    ∫ ω, ∫ k, φ (KPMsGreenFlux.compactInsertion F ζ hζ k *
      (KPBoundedCuspFrames.actualFiniteRepresentative
        (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V) ω.1).val) ∂dk
      ∂(nativeDisintegration F ζ hζ R P (nativeRecipe F ζ hζ R P) V).beta := by
  rw [cross_full_integral M V φ hφ dk,normalizedShapeBeta,integral_smul_measure]
  simp only [ENNReal.toReal_inv,RCLike.real_smul_eq_coe_mul,Complex.ofReal_inv,← mul_assoc]
  have hm : ((fullMass M).toReal:ℂ) * (((fullMass M).toReal)⁻¹:ℝ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ (ENNReal.toReal_pos (fullMass_pos M).ne' (fullMass_ne_top M)).ne'
  change (((fullMass M).toReal:ℂ) * (((fullMass M).toReal)⁻¹:ℝ)) * _ = _
  rw [hm,one_mul]
  exact weighted_cross_cancel V φ dk
end DedekindZetaZeroFree.CurrentBoundaryShapeTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Cusps.CrossTestFrameIdentity
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.CurrentBoundaryShapeTransport
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}

theorem frame_eq_crossTest
    (M : NativeMeasuredSource F ζ hζ R P) (V : Level F ζ hζ)
    (φ : G F ζ hζ → ℂ)
    (haφ : ∀ (u : NumberField.InfinitePlace F → ℝ) g,
      φ ((KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ u).val * g) =
        Complex.exp ((2:ℂ) * ((∑v,u v:ℝ):ℂ)) * φ g)
    (hnφ : ∀ n g, φ (KPGlobalTorusFunctionData.N F ζ hζ n * g) = φ g)
    (hcφ : ∀ ε g, φ (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) = φ g)
    (huφ : ∀ (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ V) g, φ (g*u.val) = φ g)
    (dk : Measure (KPMsGreenFlux.K F)) [dk.IsHaarMeasure]
    (j : NativeCusp F ζ hζ R P (nativeRecipe F ζ hζ R P) V) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P (nativeRecipe F ζ hζ R P) V Y)
    (x : KPSmoothLocalQuotientCharts.X F ζ hζ)
    (hx : x ∈ cuspShell F ζ hζ R P (nativeRecipe F ζ hζ R P) V j Y) :
    (∫ k, φ (framedNormalization F ζ hζ (nativeDatum F ζ hζ)
      (nativeDisintegration F ζ hζ R P (nativeRecipe F ζ hζ R P) V).radial
      (KPMsActualCuspSource.rationalLift F ζ hζ
        (((nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V).cuspAtlas j.1).representative j.2))
      (actualFrame F ζ hζ R P (nativeRecipe F ζ hζ R P) V j Y x *
        KPMsGreenFlux.compactInsertion F ζ hζ k)) ∂dk) =
    ∫ k, crossTest (R:=R) (P:=P) V φ
      (M.shape V (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)
        (fullCoordinate F ζ hζ R P (nativeRecipe F ζ hζ R P) V j Y x)),k) ∂dk := by
  rw [CurrentNativeBoundaryFrame.native_frame_average R P (nativeRecipe F ζ hζ R P) V
    φ haφ hnφ hcφ huφ dk j Y x hx]
  simp only [crossTest,cross_shape_cusp M V Y hY j x hx,integral_const_mul]
end DedekindZetaZeroFree.CurrentBoundaryShapeTransport

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Boundary.AverageMass
section









noncomputable section
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open CurrentBoundaryShapeTransport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
local notation "Source" => KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)
variable {HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12}
variable {HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12}
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
variable (dk : Measure (KPMsGreenFlux.K F)) [IsFiniteMeasure dk] [dk.IsHaarMeasure]
theorem boundaryFullAverage_ae_cross (f : Source) (x : Core)
    (hf : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U → f.val.val (g*u)=f.val.val g)
    (hx : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U → coreResidue R P C x (g*u)=coreResidue R P C x g) :
    boundaryFullAverage R P C (nativeDatum F ζ hζ) dk f x =ᵐ[fullNu M]
      fun ω => ∫k, crossTest (R:=HR) (P:=HP) U (boundaryProduct R P C f x)
        (M.shape U (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ U) ω),k) ∂dk := by
  let : BorelSpace (FullOmega F ζ hζ (nativeDatum F ζ hζ)) := ⟨rfl⟩
  have ht : Continuous (fun ω : KPMsFixedHaarDisintegration.Omega
      (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U) =>
      ∫k, crossTest (R:=HR) (P:=HP) U (boundaryProduct R P C f x) (ω,k) ∂dk) := by
    apply continuous_sigma
    intro j
    dsimp only [crossTest]
    exact continuous_const
  have hm := ht.measurable.comp ((M.shape_measurable U).comp
    (KPMsActualAngularShellSource.fullToLevel_measurable _ _))
  obtain ⟨Y,hYpos,hY⟩ := exists_offset_admissible F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U
  apply ae_fullNu_of_shells M U Y hY _
    (measurableSet_eq_fun (boundaryFullAverage_continuous R P C _ dk f x).measurable hm)
  intro j
  filter_upwards [ae_restrict_mem (FullSupportGeometry.cuspShell_measurable
    (nativeRecipe F ζ hζ HR HP) U j Y hY)] with y hy
  change (∫k, boundaryProduct R P C f x
    (framedNormalization F ζ hζ (nativeDatum F ζ hζ)
      (nativeDisintegration F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U).radial
      (KPMsActualCuspSource.rationalLift F ζ hζ
        (((nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U).cuspAtlas j.1).representative j.2))
      (actualFrame F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U j Y y) *
      KPMsGreenFlux.compactInsertion F ζ hζ k) ∂dk) = _
  trans (∫k, boundaryProduct R P C f x
    (framedNormalization F ζ hζ (nativeDatum F ζ hζ)
      (nativeDisintegration F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U).radial
      (KPMsActualCuspSource.rationalLift F ζ hζ
        (((nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U).cuspAtlas j.1).representative j.2))
      (actualFrame F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U j Y y *
        KPMsGreenFlux.compactInsertion F ζ hζ k)) ∂dk)
  · apply integral_congr_ae
    filter_upwards with k
    rw [CurrentNativeBoundaryFrame.normalization_right_compact]
  exact frame_eq_crossTest M U (boundaryProduct R P C f x)
    (boundaryProduct_arch_covariance R P C f x)
    (boundaryProduct_unipotent R P C f x)
    (boundaryProduct_central R P C f x)
    (boundaryProduct_right_level R P C U f x hf hx) dk j Y hY y hy

theorem boundary_full_mass_eq_beta (f : Source) (x : Core)
    (hf : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U → f.val.val (g*u)=f.val.val g)
    (hx : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U → coreResidue R P C x (g*u)=coreResidue R P C x g) :
    ((fullMass M).toReal : ℂ) *
      (∫ω,boundaryFullAverage R P C (nativeDatum F ζ hζ) dk f x ω ∂fullNu M) =
    ∫ω, ∫k, boundaryProduct R P C f x
      (KPMsGreenFlux.compactInsertion F ζ hζ k *
        (KPBoundedCuspFrames.actualFiniteRepresentative
          (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U) ω.1).val) ∂dk
      ∂(nativeDisintegration F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U).beta := by
  rw [integral_congr_ae (boundaryFullAverage_ae_cross R P C M U dk f x hf hx)]
  exact full_mass_cross_cancel M U _ (boundaryProduct_continuous R P C f x) dk
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteAverages.CompactAnchorLifts
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualFiniteAnchor
open KPCplxCharacterHaar KPAdelicCoverRestrictedProduct KPLiteralChamber
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_insertion → sectionTuple_insertion
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem exists_compact_raw_anchors {ι : Type*} [Fintype ι]
    (c : ι → KPLiteralRaw.G F ζ hζ) :
    ∃K : Set (RestrictedCover F ζ hζ), IsCompact K ∧
      ∀i (k : KPMsGreenFlux.K F), ∃a∈K,
        scalarQuotient F ζ hζ (amalgamation F ζ hζ a) =
          KPMsGreenFlux.compactInsertion F ζ hζ k * c i := by
  letI : TopologicalSpace ι := ⊥
  letI : DiscreteTopology ι := ⟨rfl⟩
  have hs : Function.Surjective ((scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ)) :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  choose r hr using fun i => hs (c i)
  let f : ι × (InfinitePlace F → ComplexSU2) → RestrictedCover F ζ hζ := fun p =>
    sectionTuple F ζ hζ (fun w => complexSU2Embedding (p.2 w)) * r p.1
  have hf : Continuous f := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    dsimp only [f]
    apply Continuous.mul_const
    apply (ResidualPrincipalSlices.sectionTuple_continuous F ζ hζ).comp
    exact continuous_pi (fun w => KPActualReflectionData.StandardLocalSource.complexSU2Embedding_continuous.comp (continuous_apply w))
  refine ⟨Set.range f, isCompact_range hf, ?_⟩
  intro i k
  have hk (w : InfinitePlace F) : ∃q : ComplexSU2,
      Matrix.ProjGenLinGroup.mk (complexSU2Embedding q) = (k w).val := (k w).property
  choose q hq using hk
  refine ⟨f (i,q), ⟨(i,q),rfl⟩, ?_⟩
  simp only [f,map_mul,sectionTuple_insertion,show scalarQuotient F ζ hζ
    (amalgamation F ζ hζ (r i)) = c i from hr i]
  congr 1
  change KPSmoothActualFlowData.archimedeanInsertion F ζ hζ _ =
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ _
  congr 1
  exact funext hq

end DedekindZetaZeroFree.FourierContinuation.ResidualFiniteAnchor

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAverages.ArchimedeanReduction
section






noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualCompactAverageProjection
open KPContSectorCoveredQuotientVocabulary KPMsGreenFlux
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming productEquiv → productEquiv
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming productEquiv_apply → productEquiv_apply
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : CompactOpenLevel (FiniteCover F ζ hζ))
local instance : MeasurableSpace (K_U F ζ hζ U) := borel _
local instance : BorelSpace (K_U F ζ hζ U) := ⟨rfl⟩

theorem split_eq (k : K_U F ζ hζ U) :
    k.val = compactInsertion F ζ hζ (archProjection F ζ hζ U k) *
      (((productEquiv F ζ hζ).symm k.val).2).val := by
  have he := productEquiv_apply F ζ hζ ((productEquiv F ζ hζ).symm k.val).1
    ((productEquiv F ζ hζ).symm k.val).2
  rw [Prod.mk.eta,ContinuousMulEquiv.apply_symm_apply] at he
  exact he

theorem average_eq_arch
    (μ : Measure (K_U F ζ hζ U)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (ν : Measure (K F)) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (φ : ActualCover F ζ hζ → ℂ) (hφ : Continuous φ)
    (hU : ∀ (g : ActualCover F ζ hζ) (c : FiniteCover F ζ hζ), c ∈ U.toOpenSubgroup →
      φ (g * c.val) = φ g) (g : ActualCover F ζ hζ) :
    (∫k : K_U F ζ hζ U, φ (g * k.val) ∂μ) =
      ∫k : K F, φ (g * compactInsertion F ζ hζ k) ∂ν := by
  have hi (k : K F) : compactInsertion F ζ hζ k =
      productEquiv F ζ hζ ((fun w => (k w).val),1) := by
    rw [productEquiv_apply]
    simp [compactInsertion]
  have hp : Continuous (fun k : K F => productEquiv F ζ hζ ((fun w => (k w).val),1)) :=
    (productEquiv F ζ hζ).continuous.comp
      ((continuous_pi fun w => continuous_subtype_val.comp (continuous_apply w)).prodMk continuous_const)
  have hins : Continuous (fun k : K F => compactInsertion F ζ hζ k) :=
    hp.congr (fun k => (hi k).symm)
  have hc : Continuous (fun k : K F => φ (g * compactInsertion F ζ hζ k)) :=
    hφ.comp (continuous_const.mul hins)
  have he := integral_map (μ := μ) (archProjection_continuous F ζ hζ U).measurable.aemeasurable
    hc.aestronglyMeasurable
  rw [(archProjection_measurePreserving F ζ hζ U μ ν).map_eq] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards [] with k
  rw [split_eq F ζ hζ U k,←mul_assoc]
  exact hU _ _ (split_mem F ζ hζ U k).2

end DedekindZetaZeroFree.FourierContinuation.ResidualCompactAverageProjection

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Spherical.FullBoundaryLaw
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable {HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12}
variable {HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12}
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
variable (dk : Measure (KPMsGreenFlux.K F)) [IsFiniteMeasure dk] [dk.IsHaarMeasure]

theorem spherical_boundary_full_law (hU : cofinalLevel F ζ hζ U = U)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U) (x : Core)
    (hx : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
      coreResidue R P C x (g*u)=coreResidue R P C x g) :
    ((fullMass M).toReal : ℂ) *
      (∫ω, boundaryFullAverage R P C (nativeDatum F ζ hζ) dk v.val x ω ∂fullNu M) =
    ∫ω,
      (KPContFlatSourceRecipe.flatR F ζ hζ 0 v.val).val
        (KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ D HR HP
          (nativeFamily F ζ hζ HR HP) U ω.1 1).val *
      star (∫k, KPGlobalResidualConstruction.upperConstantTerm F ζ hζ
        (KPWildKernelUpperBound.quotientHaar F) (coreResidue R P C x)
        ((KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ D HR HP
          (nativeFamily F ζ hζ HR HP) U ω.1 1).val *
          KPMsGreenFlux.compactInsertion F ζ hζ k) ∂dk)
      ∂((nativeFamily F ζ hζ HR HP).disintegration
        (EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U)).beta := by
  have hf : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
      v.val.val.val (g*u)=v.val.val.val g := fun g u hu => (v.property.1 g ⟨u,hu⟩).1
  rw [boundary_full_mass_eq_beta R P C M U dk v.val x hf hx]
  calc
    _ = ∫ω, boundaryAverage R P C dk v.val x
        (KPBoundedCuspFrames.actualFiniteRepresentative
          (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U) ω.1).val
        ∂(nativeDisintegration F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U).beta := by
      apply integral_congr_ae
      filter_upwards with ω
      apply integral_congr_ae
      filter_upwards with k
      have hc := KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.insertion_commutes_cover
        F ζ hζ (fun w => (k w).val)
        (KPBoundedCuspFrames.actualFiniteRepresentative
          (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U) ω.1)
      exact congrArg (boundaryProduct R P C v.val x) hc.eq
    _ = _ := by
      rw [ResidualNativeBetaBinding.native_beta_integral F ζ hζ D HR HP U hU]
      apply integral_congr_ae
      filter_upwards with ω
      exact boundaryAverage_spherical R P C U dk v x _

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAverages.ProbabilityHaarIdentification
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualCompactAverageProjection
open KPContSectorCoveredQuotientVocabulary KPMsGreenFlux
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : CompactOpenLevel (FiniteCover F ζ hζ))
local instance : MeasurableSpace (K_U F ζ hζ U) := borel _
local instance : BorelSpace (K_U F ζ hζ U) := ⟨rfl⟩
local instance : CompactSpace (K_U F ζ hζ U) := isCompact_iff_compactSpace.mp (K_U_compact F ζ hζ U)

theorem probability_isHaar (μ : Measure (K_U F ζ hζ U))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : μ.IsHaarMeasure := by
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ
  · simp
  · simp
  · simp

theorem probability_average_eq_arch
    (μ : Measure (K_U F ζ hζ U)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ν : Measure (K F)) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (φ : ActualCover F ζ hζ → ℂ) (hφ : Continuous φ)
    (hU : ∀ (g : ActualCover F ζ hζ) (c : FiniteCover F ζ hζ), c ∈ U.toOpenSubgroup →
      φ (g * c.val) = φ g) (g : ActualCover F ζ hζ) :
    (∫k : K_U F ζ hζ U, φ (g * k.val) ∂μ) =
      ∫k : K F, φ (g * compactInsertion F ζ hζ k) ∂ν := by
  letI := probability_isHaar F ζ hζ U μ
  exact average_eq_arch F ζ hζ U μ ν φ hφ hU g
end DedekindZetaZeroFree.FourierContinuation.ResidualCompactAverageProjection

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SphericalGeneratorExpansion
section






noncomputable section
namespace DedekindZetaZeroFree.ExteriorWhittakerValues.NumericalSpherical
open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain UniqueFactorizationMonoid
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]

local notation "KPFinitePlace" F => HeightOneSpectrum (𝓞 F)

private lemma ord_mul (q : KPFinitePlace F) (x y : Fˣ) :
    ThetaBranch.order q (x * y) = ThetaBranch.order q x + ThetaBranch.order q y := by
  simp only [ThetaBranch.order, Units.val_mul, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.ne_zero)
    ((Valuation.ne_zero_iff _).mpr y.ne_zero), neg_add]

lemma ord_pow (q : KPFinitePlace F) (x : Fˣ) (n : ℕ) :
    ThetaBranch.order q (x ^ n) = n * ThetaBranch.order q x := by
  rw [← zpow_natCast]
  simp only [ThetaBranch.order, Units.val_zpow_eq_zpow_val, map_zpow₀, WithZero.log_zpow,
    smul_eq_mul]
  ring

lemma ord_prod {ι : Type*} (q : KPFinitePlace F) (T : Finset ι) (x : ι → Fˣ) :
    ThetaBranch.order q (∏ i ∈ T, x i) = ∑ i ∈ T, ThetaBranch.order q (x i) := by
  induction T using Finset.induction_on with
  | empty => simp [ThetaBranch.order]
  | @insert i T hi ih => rw [Finset.prod_insert hi, ord_mul, ih, Finset.sum_insert hi]

lemma prime_ord (A : SArithmeticData F) (G : ThetaBranch.AllowedRecipe A)
    (p q : ThetaBranch.ExteriorPrime A) :
    ThetaBranch.order p.val (G.generator (ThetaBranch.primeIdeal A q)) =
      if q = p then 1 else 0 := by
  rw [ThetaBranch.generator_order]
  by_cases h : q = p
  · subst q
    simp [ThetaBranch.primeIdeal, idealPrimeExponent,
      normalizedFactors_irreducible p.val.irreducible]
  · have hI : p.val.asIdeal ≠ q.val.asIdeal := fun he => h
      (Subtype.ext (HeightOneSpectrum.ext he.symm))
    simp [h, ThetaBranch.primeIdeal, idealPrimeExponent,
      normalizedFactors_irreducible q.val.irreducible, hI]

private lemma symbol_six (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ThetaBranch.ExteriorPrime A) (x : Fˣ) (hx : ThetaBranch.order p.val x = 0) :
    ThetaBranch.symbol A σ p x ^ 6 = 1 := by
  have hχ : orderOf (ThetaBranch.residueCharacter A σ p) = 6 := by
    apply DHCubic.orderOf_normalizedSextic_complex F A p.val p.property σ
    exact (DHCubic.existsUnique_normalizedSextic F A p.val p.property).exists.choose_spec
  have h := congrArg (fun c : MulChar (DHCubic.Residue F p.val) ℂ =>
    c (ThetaBranch.unitResidue p.val x)) (pow_orderOf_eq_one (ThetaBranch.residueCharacter A σ p))
  simpa [hχ, MulChar.pow_apply' _ (by norm_num : (6 : ℕ) ≠ 0),
    MulChar.one_apply (isUnit_iff_ne_zero.mpr (ThetaBranch.unitResidue_ne_zero _ _ hx)),
    ThetaBranch.symbol] using h

theorem spherical_table (A : SArithmeticData F) (G : ThetaBranch.AllowedRecipe A)
    (σ : F →+* ℂ) (ψ : ∀ p : ThetaBranch.ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (p : ThetaBranch.ExteriorPrime A) (x : Fˣ) (d k : ℕ) (hd : d = 0 ∨ d = 1)
    (hx : ThetaBranch.order p.val x = (d + 3 * k : ℕ)) :
    ThetaBranch.sphericalFactor A G σ ψ p x =
      (idealNorm p.val.asIdeal : ℂ) ^ (-(k : ℤ)) *
      (Real.sqrt (idealNorm p.val.asIdeal) : ℂ)⁻¹ ^ d *
      ThetaBranch.gaussTwo A σ ψ p ^ d *
      ThetaBranch.symbol A σ p (ThetaBranch.localUnit A G p x) ^ (2 * d) := by
  have h6 := symbol_six A σ p (ThetaBranch.localUnit A G p x)
    (ThetaBranch.localUnit_order A G p x)
  have hcard : (Fintype.card (DHCubic.Residue F p.val) : ℝ) = idealNorm p.val.asIdeal := by
    simp only [idealNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hcardC : (Fintype.card (DHCubic.Residue F p.val) : ℂ) = (idealNorm p.val.asIdeal : ℂ) := by
    exact_mod_cast hcard
  rw [ThetaBranch.sphericalFactor, hx]
  rcases hd with rfl | rfl
  · have he : (2 : ℤ) * (0 + 3 * (k : ℤ)) = (6 * k : ℕ) := by push_cast; ring
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, zero_add,
      he, zpow_natCast, pow_mul, h6, one_pow, mul_one, pow_zero]
    simp only [sexticSphericalCoefficient]
    rw [if_neg (by omega), if_pos (by omega), hcardC]
    rw [show (3 * (k : ℤ)) / 3 = k by omega,
      show (2 : ℤ) * (3 * (k : ℤ)) = (6 * k : ℕ) by push_cast; ring,
      zpow_natCast, pow_mul, h6, one_pow, mul_one]
  · have he : (2 : ℤ) * (1 + 3 * (k : ℤ)) = (2 + 6 * k : ℕ) := by push_cast; ring
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, he,
      zpow_natCast, pow_add, pow_mul, h6, one_pow, mul_one, pow_one]
    simp only [sexticSphericalCoefficient, ThetaBranch.gaussTwo]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hcard, hcardC,
      show (1 + 3 * (k : ℤ)) / 3 = k by omega]
    rw [show (2 + 6 * (k : ℤ)) = (2 + 6 * k : ℕ) by push_cast; ring,
      zpow_natCast, pow_add, pow_mul, h6, one_pow, mul_one]

theorem sphericalFactor_generatorProduct (A : SArithmeticData F) (G : ThetaBranch.AllowedRecipe A)
    (σ : F →+* ℂ) (ψ : ∀ p : ThetaBranch.ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (P : Finset (ThetaBranch.ExteriorPrime A)) (d k : ThetaBranch.ExteriorPrime A → ℕ)
    (p : ThetaBranch.ExteriorPrime A) (hp : p ∈ P) (hd : d p = 0 ∨ d p = 1) :
    let b := ∏ q ∈ P, G.generator (ThetaBranch.primeIdeal A q) ^ (d q + 3 * k q)
    ThetaBranch.sphericalFactor A G σ ψ p b =
      (idealNorm p.val.asIdeal : ℂ) ^ (-(k p : ℤ)) *
      (Real.sqrt (idealNorm p.val.asIdeal) : ℂ)⁻¹ ^ d p *
      ThetaBranch.gaussTwo A σ ψ p ^ d p *
      ThetaBranch.symbol A σ p
        (∏ q ∈ P.erase p, G.generator (ThetaBranch.primeIdeal A q) ^ (d q + 3 * k q)) ^ (2 * d p) := by
  dsimp only
  let b := ∏ q ∈ P, G.generator (ThetaBranch.primeIdeal A q) ^ (d q + 3 * k q)
  have hx : ThetaBranch.order p.val b = (d p + 3 * k p : ℕ) := by
    dsimp [b]
    rw [ord_prod]
    simp_rw [ord_pow, prime_ord]
    simp [hp]
  rw [spherical_table A G σ ψ p b (d p) (k p) hd hx]
  congr 2
  unfold ThetaBranch.localUnit
  rw [hx, zpow_natCast]
  have hh := Finset.prod_erase_mul P (fun q => G.generator (ThetaBranch.primeIdeal A q) ^
    (d q + 3 * k q)) hp
  congr 1
  change b / _ = _
  dsimp [b]
  rw [← hh]
  exact mul_div_cancel_right _ _

private lemma char_one (A : SArithmeticData F) (σ : F →+* ℂ) (I : A.Exterior) (t : A.R) :
    A.sexticResiduePowerChar σ I 1 (Ideal.Quotient.mk (A.extendIdeal I) t) =
      σ (A.sexticResidue I t) := by
  simp only [SArithmeticData.sexticResiduePowerChar,
    show SArithmeticData.sexticExponent (1 : ℤ) = 1 from rfl, pow_one]
  by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) t)
  · change _ = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [← hx.unit_spec, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    rfl
  · rw [MulChar.map_nonunit _ hx]
    change 0 = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [MulChar.map_nonunit _ hx, map_zero]

private lemma symbol_integral (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ThetaBranch.ExteriorPrime A) (x : Fˣ) (t : A.R) (hx : (x : F) = (t : F)) :
    ThetaBranch.symbol A σ p x = σ (A.sexticResidue (ThetaBranch.primeIdeal A p) t) := by
  have ht : t ≠ 0 := by intro h; exact x.ne_zero (hx.trans (by simp [h]))
  have he : x = ThetaReflectionData.rowUnit A ⟨t, ht⟩ := Units.ext hx
  rw [he, NormalizedProbe.principal_prime_symbol_eq_sexticResiduePowerChar, char_one]

theorem generatorProduct_phase (A : SArithmeticData F) (G : ThetaBranch.AllowedRecipe A)
    (σ : F →+* ℂ) (P : Finset (ThetaBranch.ExteriorPrime A))
    (d k : ThetaBranch.ExteriorPrime A → ℕ)
    (r : ThetaBranch.ExteriorPrime A → A.R)
    (hr : ∀ q, (G.generator (ThetaBranch.primeIdeal A q) : F) = (r q : F))
    (p : ThetaBranch.ExteriorPrime A) :
    ThetaBranch.symbol A σ p
      (∏ q ∈ P.erase p, G.generator (ThetaBranch.primeIdeal A q) ^ (d q + 3 * k q)) ^ (2 * d p) =
      ∏ q ∈ P.erase p, σ (A.sexticResidue (ThetaBranch.primeIdeal A p) (r q)) ^ (2 * d p * d q) := by
  have hval : ((∏ q ∈ P.erase p, G.generator (ThetaBranch.primeIdeal A q) ^
      (d q + 3 * k q) : Fˣ) : F) = ((∏ q ∈ P.erase p, r q ^ (d q + 3 * k q) : A.R) : F) := by
    rw [Units.coe_prod]
    change _ = A.R.subtype (∏ q ∈ P.erase p, r q ^ (d q + 3 * k q))
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro q hq
    simp only [Units.val_pow_eq_pow_val, map_pow, hr q]
    rfl
  rw [symbol_integral A σ p _ _ hval]
  have hprod (T : Finset (ThetaBranch.ExteriorPrime A)) :
      σ (A.sexticResidue (ThetaBranch.primeIdeal A p) (∏ q ∈ T, r q ^ (d q + 3 * k q))) =
        ∏ q ∈ T, σ (A.sexticResidue (ThetaBranch.primeIdeal A p) (r q)) ^ (d q + 3 * k q) := by
    unfold SArithmeticData.sexticResidue SArithmeticData.residueValue
    simp only [map_prod, map_pow]
  rw [hprod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro q hq
  have hne : q ≠ p := (Finset.mem_erase.mp hq).1
  have horder : ThetaBranch.order p.val (G.generator (ThetaBranch.primeIdeal A q)) = 0 := by
    rw [ThetaBranch.generator_order]
    have hI : p.val.asIdeal ≠ q.val.asIdeal := fun he => hne (Subtype.ext (HeightOneSpectrum.ext he.symm))
    simp [ThetaBranch.primeIdeal, idealPrimeExponent, normalizedFactors_irreducible q.val.irreducible, hI]
  have h6 : σ (A.sexticResidue (ThetaBranch.primeIdeal A p) (r q)) ^ 6 = 1 := by
    rw [← symbol_integral A σ p _ _ (hr q)]
    exact symbol_six A σ p _ horder
  rw [← pow_mul, show (d q + 3 * k q) * (2 * d p) =
    2 * d p * d q + 6 * (k q * d p) by ring, pow_add,
    pow_mul _ 6 (k q * d p), h6, one_pow, mul_one]

end DedekindZetaZeroFree.ExteriorWhittakerValues.NumericalSpherical

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.SquarefreeCRT
section






noncomputable section
namespace DedekindZetaZeroFree.ExteriorWhittakerValues.NumericalSpherical
open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain UniqueFactorizationMonoid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem prime_gauss (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) :
    ThetaBranch.gaussTwo R.A R.σ (MomentSources.Characters.psi R) p =
      let r := Classical.choose (R.probe.allowed.generates (ThetaBranch.primeIdeal R.A p))
      R.A.idealGauss R.σ R.traceBad (ThetaBranch.primeIdeal R.A p) r
        (Classical.choose_spec (R.probe.allowed.generates (ThetaBranch.primeIdeal R.A p))).1 2 := by
  let r := Classical.choose (R.probe.allowed.generates (ThetaBranch.primeIdeal R.A p))
  have hr := (Classical.choose_spec (R.probe.allowed.generates (ThetaBranch.primeIdeal R.A p))).1
  have hgen := (Classical.choose_spec (R.probe.allowed.generates (ThetaBranch.primeIdeal R.A p))).2
  change ThetaBranch.gaussTwo R.A R.σ (MomentSources.Characters.psi R) p =
    R.A.idealGauss R.σ R.traceBad (ThetaBranch.primeIdeal R.A p) r hr 2
  let I := ThetaBranch.primeIdeal R.A p
  let E := ArithGaussCRT.exteriorQuotientEquiv R.A I
  letI : Finite (R.A.R ⧸ R.A.extendIdeal I) := R.A.exteriorResidue_finite I
  letI : Fintype (R.A.R ⧸ R.A.extendIdeal I) := Fintype.ofFinite _
  have hadd (d : DHCubic.Residue F p.val) :
      MomentSources.Characters.psi R p d = (R.A.residueTraceCharacter R.traceBad I r hr (E d) : ℂ) := by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [MomentSources.Characters.psi_apply]
    change _ = ((R.A.residueTraceCharacter R.traceBad I r hr)
      (E (Ideal.Quotient.mk I.val t)) : ℂ)
    rw [ArithGaussCRT.exteriorQuotientEquiv_mk,
      R.A.residueTraceCharacter_apply, PrincipalMellinSource.additiveCharacter_eq_fieldTrace,
      hgen]
    rfl
  have hmul (d : DHCubic.Residue F p.val) :
      (ThetaBranch.residueCharacter R.A R.σ p ^ 2) d =
        R.A.sexticResiduePowerChar R.σ I 2 (E d) := by
    rw [MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0),
      NormalizedProbe.principal_prime_residueCharacter_transport]
    simp only [SArithmeticData.sexticResiduePowerChar,
      show SArithmeticData.sexticExponent (1 : ℤ) = 1 from rfl,
      show SArithmeticData.sexticExponent (2 : ℤ) = 2 from rfl, pow_one,
      MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0)]
    rfl
  have hcard : (Fintype.card (DHCubic.Residue F p.val) : ℝ) = R.A.exteriorNorm I := by
    simp only [SArithmeticData.exteriorNorm, idealNorm, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, Nat.card_eq_fintype_card, I, ThetaBranch.primeIdeal]
  unfold ThetaBranch.gaussTwo SArithmeticData.idealGauss
  rw [hcard]
  congr 1
  unfold gaussSum
  change (∑ d : DHCubic.Residue F p.val, _) = ∑ x : R.A.R ⧸ R.A.extendIdeal I, _
  let E' : DHCubic.Residue F p.val ≃ R.A.R ⧸ R.A.extendIdeal I := E.toEquiv
  refine Fintype.sum_equiv E' _ _ ?_
  intro d
  rw [hmul, hadd]
  rfl

theorem squarefree_exps (A : SArithmeticData F) (d : ExteriorSquarefreeIdeal A.cS)
    (p : ThetaBranch.ExteriorPrime A) :
    idealPrimeExponent p.val.asIdeal d.val.val = 0 ∨ idealPrimeExponent p.val.asIdeal d.val.val = 1 := by
  have hh := Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors d.val.property.1).mp d.property) p.val.asIdeal
  change idealPrimeExponent p.val.asIdeal d.val.val ≤ 1 at hh
  omega

theorem gauss_finiteProduct (R : PrincipalMellin.ActualRecipe S η)
    (d : ExteriorSquarefreeIdeal R.A.cS) (P : Finset (ThetaBranch.ExteriorPrime R.A))
    (hd : d.val.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal d.val.val) :
    let e := fun p : ThetaBranch.ExteriorPrime R.A => idealPrimeExponent p.val.asIdeal d.val.val
    let r := fun p : ThetaBranch.ExteriorPrime R.A =>
      Classical.choose (R.probe.allowed.generates (ThetaBranch.primeIdeal R.A p))
    R.probe.coefficients.gammaTwo d =
      (∏ p ∈ P, ThetaBranch.gaussTwo R.A R.σ (MomentSources.Characters.psi R) p ^ e p) *
      (∏ p ∈ P, ∏ q ∈ P.erase p,
        R.σ (R.A.sexticResidue (ThetaBranch.primeIdeal R.A p) (r q)) ^ (2 * e p * e q)) := by
  classical
  letI : DecidableEq (ThetaBranch.ExteriorPrime R.A) := Classical.decEq _
  dsimp only
  let A := R.A
  let G := R.probe.allowed
  let e := fun p : ThetaBranch.ExteriorPrime A => idealPrimeExponent p.val.asIdeal d.val.val
  let r := fun p : ThetaBranch.ExteriorPrime A => Classical.choose (G.generates (ThetaBranch.primeIdeal A p))
  have hr (p : ThetaBranch.ExteriorPrime A) : A.Generates (ThetaBranch.primeIdeal A p) (r p) :=
    (Classical.choose_spec (G.generates (ThetaBranch.primeIdeal A p))).1
  have hu (p : ThetaBranch.ExteriorPrime A) : (G.generator (ThetaBranch.primeIdeal A p) : F) = (r p : F) :=
    (Classical.choose_spec (G.generates (ThetaBranch.primeIdeal A p))).2
  have he (p : ThetaBranch.ExteriorPrime A) : e p = 0 ∨ e p = 1 := squarefree_exps A d p
  let Q : ThetaBranch.ExteriorPrime A → A.Exterior := fun p =>
    if e p = 0 then (exteriorSquarefreeTop A.cS).val else ThetaBranch.primeIdeal A p
  let ρ : ThetaBranch.ExteriorPrime A → A.R := fun p => r p ^ e p
  let a : ThetaBranch.ExteriorPrime A → Fˣ := fun p => G.generator (ThetaBranch.primeIdeal A p) ^ e p
  have hρ (p : ThetaBranch.ExteriorPrime A) : A.Generates (Q p) (ρ p) := by
    rcases he p with hz | ho
    · simp [Q, ρ, hz, SArithmeticData.Generates, SArithmeticData.extendIdeal, exteriorSquarefreeTop,
        Ideal.map_top]
    · simpa [Q, ρ, ho] using hr p
  have hQ : d.val.val = ∏ p ∈ P, (Q p).val := by
    rw [hd]
    apply Finset.prod_congr rfl
    intro p hp
    rcases he p with hz | ho
    · simp [Q, hz, ← show e p = idealPrimeExponent p.val.asIdeal d.val.val from rfl, exteriorSquarefreeTop]
    · simp [Q, ho, ← show e p = idealPrimeExponent p.val.asIdeal d.val.val from rfl, ThetaBranch.primeIdeal]
  have hcop : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (Q p).val ⊔ (Q q).val = ⊤ := by
    intro p hp q hq hpq
    rcases he p with hz | ho
    · simp [Q, hz, exteriorSquarefreeTop]
    rcases he q with hz | ho'
    · simp [Q, hz, exteriorSquarefreeTop]
    simp only [Q, ho, ho', one_ne_zero, ↓reduceIte, ThetaBranch.primeIdeal]
    exact (p.val.isCoprime_of_ne q.val (fun hh => hpq (Subtype.ext hh))).sup_eq
  have hgen : A.Generates d.val (∏ p ∈ P, ρ p) := by
    refine ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => (hρ p).1), ?_⟩
    rw [← Ideal.prod_span_singleton]
    simp_rw [(hρ _).2]
    simp only [SArithmeticData.extendIdeal, hQ]
    exact (map_prod (Ideal.mapHom (algebraMap (𝓞 F) A.R)) _ _).symm
  have hval : ((∏ p ∈ P, a p : Fˣ) : F) = ((∏ p ∈ P, ρ p : A.R) : F) := by
    rw [Units.coe_prod]
    change _ = A.R.subtype (∏ p ∈ P, ρ p)
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [a, ρ, Units.val_pow_eq_pow_val, map_pow, hu p]
    rfl
  have hall (p : ThetaBranch.ExteriorPrime A) : A.IsAllowed R.probe.correction.B (a p) := by
    change A.sClass (G.generator (ThetaBranch.primeIdeal A p) ^ e p) ∈ _
    rw [map_pow]
    have hh : A.sClass (G.generator (ThetaBranch.primeIdeal A p)) ∈ R.probe.correction.B := by
      rw [← R.probe.sameComplement]
      exact G.allowed _
    exact R.probe.correction.B.pow_mem hh _
  have hallowed : A.IsAllowed R.probe.correction.B (∏ p ∈ P, a p) := by
    clear hd hQ hcop hgen hval
    induction P using Finset.induction_on with
    | empty => exact R.probe.correction.B.one_mem
    | @insert p P hp ih =>
      rw [Finset.prod_insert hp]
      change A.sClass (a p * ∏ q ∈ P, a q) ∈ _
      rw [map_mul]
      exact R.probe.correction.B.mul_mem (hall p) ih
  have hb : A.IsAllowed R.probe.correction.B (G.generator d.val) := by
    change A.sClass (G.generator d.val) ∈ _
    rw [← R.probe.sameComplement]
    exact G.allowed _
  have hind := A.idealGauss_allowed_generator_independent R.σ R.traceBad R.classKilled
    R.probe.correction.H R.probe.correction.B R.probe.correction.B_complement d.val
    (∏ p ∈ P, ρ p) (R.probe.coefficients.generator d.val)
    hgen (R.probe.coefficients.generates d.val) (∏ p ∈ P, a p) (G.generator d.val)
    hval (R.probe.sameGenerator d.val) hallowed hb 2
  rw [R.probe.gammaTwo_eq_idealGauss, hind,
    GlobalPairCancel.idealGauss_finite_support_crt A R.σ R.traceBad Q ρ hρ P
      (hQ ▸ d.property) hcop d.val hQ hgen]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rcases he p with hz | ho
    · have ht : (Q p).val = ⊤ := by simp [Q, hz, exteriorSquarefreeTop]
      rw [A.idealGauss_top R.σ R.traceBad (Q p) ht (ρ p) (hρ p) 2]
      simp [← show e p = idealPrimeExponent p.val.asIdeal d.val.val from rfl, hz]
    · simp only [← show e p = idealPrimeExponent p.val.asIdeal d.val.val from rfl, ho, pow_one]
      simpa only [Q, ρ, ho, one_ne_zero, ↓reduceIte, pow_one] using (prime_gauss R p).symm
  · dsimp only [A, G] at *
    unfold GlobalPairCancel.frequencyTheta
    apply Finset.prod_congr rfl
    intro p hp
    have hphase : R.σ (R.A.sexticResidue (Q p) (∏ w ∈ P.erase p, ρ w)) ^ 2 =
        ∏ q ∈ P.erase p, R.σ (R.A.sexticResidue (ThetaBranch.primeIdeal R.A p) (r q)) ^ (2 * e p * e q) := by
      rcases he p with hz | ho
      · change R.σ (R.A.sexticResidue (Q p) _) ^ 2 = _
        have ht : (Q p).val = ⊤ := by simp [Q, hz, exteriorSquarefreeTop]
        rw [show R.A.sexticResidue (Q p) (∏ w ∈ P.erase p, ρ w) = 1 from
          R.A.residueValue_top R.A.sexticResidueFamily (Q p) ht _]
        simp [← show e p = idealPrimeExponent p.val.asIdeal d.val.val from rfl, hz]
      · change R.σ (R.A.sexticResidue (Q p) _) ^ 2 = _
        simp only [Q, ho, one_ne_zero, ↓reduceIte]
        unfold SArithmeticData.sexticResidue SArithmeticData.residueValue
        simp only [map_prod, ← Finset.prod_pow, map_pow, ρ]
        apply Finset.prod_congr rfl
        intro q hq
        change (R.σ (R.A.sexticResidue (ThetaBranch.primeIdeal R.A p) (r q)) ^ e q) ^ 2 = _
        rw [← pow_mul]
        congr 1
        ring
    convert hphase using 1
    congr 1
    ext q; simp

end DedekindZetaZeroFree.ExteriorWhittakerValues.NumericalSpherical

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SphericalCRTProduct
section






noncomputable section
namespace DedekindZetaZeroFree.ExteriorWhittakerValues.NumericalSpherical
open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem norm_prod_eq (A : SArithmeticData F) (I : A.Exterior)
    (P : Finset (ThetaBranch.ExteriorPrime A))
    (hI : I.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val) :
    A.exteriorNorm I = ∏ p ∈ P, idealNorm p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val := by
  unfold SArithmeticData.exteriorNorm idealNorm
  conv_lhs => rw [hI, map_prod]
  simp only [map_pow, Nat.cast_prod, Nat.cast_pow]

private theorem norm_inverse_prod (A : SArithmeticData F) (I : A.Exterior)
    (P : Finset (ThetaBranch.ExteriorPrime A))
    (hI : I.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val) :
    (∏ p ∈ P, (idealNorm p.val.asIdeal : ℂ) ^ (-(idealPrimeExponent p.val.asIdeal I.val : ℤ))) =
      (A.exteriorNorm I : ℂ)⁻¹ := by
  simp only [zpow_neg, zpow_natCast]
  rw [Finset.prod_inv_distrib]
  have h := congrArg (fun x : ℝ => (x : ℂ)) (norm_prod_eq A I P hI)
  push_cast at h
  exact congrArg Inv.inv h.symm

private theorem sqrt_inverse_prod (A : SArithmeticData F) (I : A.Exterior)
    (P : Finset (ThetaBranch.ExteriorPrime A))
    (hI : I.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val) :
    (∏ p ∈ P, (Real.sqrt (idealNorm p.val.asIdeal) : ℂ)⁻¹ ^ idealPrimeExponent p.val.asIdeal I.val) =
      (Real.sqrt (A.exteriorNorm I) : ℂ)⁻¹ := by
  simp only [inv_pow]
  rw [Finset.prod_inv_distrib]
  congr 1
  rw [norm_prod_eq A I P hI]
  have hreal : (∏ p ∈ P, Real.sqrt (idealNorm p.val.asIdeal) ^ idealPrimeExponent p.val.asIdeal I.val) =
      Real.sqrt (∏ p ∈ P, idealNorm p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val) := by
    rw [Real.sqrt_prod _ (fun p hp => pow_nonneg (by unfold idealNorm; positivity) _)]
    apply Finset.prod_congr rfl
    intro p hp
    have hpow (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : Real.sqrt (x ^ m) = Real.sqrt x ^ m := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx m), ih, pow_succ]
    exact (hpow _ (by unfold idealNorm; positivity) _).symm
  have h := congrArg (fun x : ℝ => (x : ℂ)) hreal
  push_cast at h
  exact h

theorem sphericalProduct (R : PrincipalMellin.ActualRecipe S η)
    (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior)
    (P : Finset (ThetaBranch.ExteriorPrime R.A))
    (hc : c.val.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal c.val.val)
    (hn : n.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal n.val) :
    let b := ∏ p ∈ P, R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) ^
      (idealPrimeExponent p.val.asIdeal c.val.val + 3 * idealPrimeExponent p.val.asIdeal n.val)
    (∏ p ∈ P, ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (MomentSources.Characters.psi R) p b) =
      R.probe.coefficients.gammaTwo c /
        ((Real.sqrt (R.A.exteriorNorm c.val) : ℂ) * (R.A.exteriorNorm n : ℂ)) := by
  let e := fun p : ThetaBranch.ExteriorPrime R.A => idealPrimeExponent p.val.asIdeal c.val.val
  let k := fun p : ThetaBranch.ExteriorPrime R.A => idealPrimeExponent p.val.asIdeal n.val
  let r := fun p : ThetaBranch.ExteriorPrime R.A =>
    Classical.choose (R.probe.allowed.generates (ThetaBranch.primeIdeal R.A p))
  have he : ∀ p, e p = 0 ∨ e p = 1 := squarefree_exps R.A c
  have hr (p : ThetaBranch.ExteriorPrime R.A) :
      (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F) = (r p : F) :=
    (Classical.choose_spec (R.probe.allowed.generates (ThetaBranch.primeIdeal R.A p))).2
  have hl (p : ThetaBranch.ExteriorPrime R.A) (hp : p ∈ P) :=
    sphericalFactor_generatorProduct R.A R.probe.allowed R.σ (MomentSources.Characters.psi R) P e k p hp (he p)
  simp_rw [generatorProduct_phase R.A R.probe.allowed R.σ P e k r hr] at hl
  dsimp only
  calc
    _ = ∏ p ∈ P, (idealNorm p.val.asIdeal : ℂ) ^ (-(k p : ℤ)) *
        (Real.sqrt (idealNorm p.val.asIdeal) : ℂ)⁻¹ ^ e p *
        ThetaBranch.gaussTwo R.A R.σ (MomentSources.Characters.psi R) p ^ e p *
        (∏ q ∈ P.erase p, R.σ (R.A.sexticResidue (ThetaBranch.primeIdeal R.A p) (r q)) ^ (2 * e p * e q)) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact hl p hp
    _ = _ := by
      simp only [Finset.prod_mul_distrib]
      rw [norm_inverse_prod R.A n P hn, sqrt_inverse_prod R.A c.val P hc]
      have hg := gauss_finiteProduct R c P hc
      dsimp only at hg
      rw [hg]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end DedekindZetaZeroFree.ExteriorWhittakerValues.NumericalSpherical

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.UnitDiagonalCovariance
section







noncomputable section
set_option maxHeartbeats 1200000

set_option backward.isDefEq.respectTransparency true
open scoped NumberField Classical
namespace DedekindZetaZeroFree.ExteriorWhittakerValues
open NumberField IsDedekindDomain ValuativeRel
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {Q : MomentSources.AdmissibleFlatSources R} {T : MomentSources.Realization R Q}

theorem exterior_good_six (p : ThetaBranch.ExteriorPrime R.A) :
    valuation (p.val.adicCompletion F) (6 : p.val.adicCompletion F) = 1 :=
  (KPHilbert.tame_place_iff F p.val).mpr
    (fun h => p.property (R.A.above_six p.val h))

theorem exterior_not_bad (p : ThetaBranch.ExteriorPrime R.A) :
    ¬ KPAdelicCoverRestrictedProduct.Bad F p.val := by
  have hu : IsUnit (6 : KPTameCompact.O F p.val) :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation (p.val.adicCompletion F)))).mpr
      (by rw [map_ofNat]; exact exterior_good_six p)
  letI : Nontrivial (KPTameCompact.O F p.val ⧸ KPTameCompact.p F p.val) := by
    change Nontrivial (IsLocalRing.ResidueField (valuation (p.val.adicCompletion F)).integer)
    infer_instance
  intro h
  have hz : (6 : KPTameCompact.O F p.val ⧸ KPTameCompact.p F p.val) = 0 := by
    apply (ringChar.spec _ 6).mpr
    rcases h with h | h <;> rw [h] <;> norm_num
  have hh := hu.map (Ideal.Quotient.mk (KPTameCompact.p F p.val))
  rw [map_ofNat, hz] at hh
  exact not_isUnit_zero hh

theorem exterior_unit_diagonal_mem (p : ThetaBranch.ExteriorPrime R.A)
    (u : KPHilbert.LocalIntegerUnits F p.val) :
    KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
      (KPHilbert.integerUnitInclusion F p.val u) ∈
        KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12
          (Sum.inr p.val) := by
  have hn := exterior_not_bad p
  change _ ∈ KPAdelicCoverRestrictedProduct.finiteCompact F R.A.zeta12
    R.A.primitive_zeta12 p.val
  rw [KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hn]
  refine ⟨KPStandardLocalRootLifts.integralA F p.val u, ?_⟩
  exact (KPStandardLocalRootLifts.A_eq_compact F R.A.zeta12
    R.A.primitive_zeta12 p.val (fun h => hn (Or.inr h)) u).symm

theorem exterior_reference_unit_fixed (D : MomentSources.SourceFactorization R Q T)
    (p : ThetaBranch.ExteriorPrime R.A) (u : KPHilbert.LocalIntegerUnits F p.val) :
    KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
      R.A.primitive_zeta12 p.val (D.finiteData p.val).inducing
      (D.finiteData p.val).inducing.polarization (D.finiteData p.val).haar
      (D.finiteData p.val).haar_integer
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
        (KPHilbert.integerUnitInclusion F p.val u)) (D.references (Sum.inr p.val)) =
      D.references (Sum.inr p.val) :=
  (D.spherical_reference p.val p.property).2 _ (exterior_unit_diagonal_mem p u)

private theorem representation_unit_covariance {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (ell : V →ₗ[ℂ] ℂ) (v : V) (x y xy z : G) (c : ℂ)
    (hxy : x * y = z * xy) (hg : ∀ w, ρ z w = c • w)
    (hy : ρ y v = v) (a : ℂˣ) (e : ℤ) (hc : c = (a : ℂ) ^ (-2 * e)) :
    ell (ρ xy v) = (a : ℂ) ^ (2 * e) * ell (ρ x v) := by
  have hm := congrArg (fun g => ρ g v) hxy
  simp only [map_mul, Module.End.mul_apply, hy, hg] at hm
  have hh := congrArg ell hm
  simp only [map_smul, smul_eq_mul] at hh
  rw [hc] at hh
  rw [hh, ← mul_assoc, ← zpow_add₀ a.ne_zero]
  simp

theorem exterior_unit_covariance (D : MomentSources.SourceFactorization R Q T)
    (p : ThetaBranch.ExteriorPrime R.A) (π : (p.val.adicCompletion F)ˣ)
    (hπ : KPHilbert.ordinaryValuation F p.val π = 1)
    (e : ℤ) (u : KPHilbert.LocalIntegerUnits F p.val) :
    let ρ := KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
      R.A.primitive_zeta12 p.val (D.finiteData p.val).inducing
      (D.finiteData p.val).inducing.polarization (D.finiteData p.val).haar
      (D.finiteData p.val).haar_integer
    D.ell (Sum.inr p.val) (ρ
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
        (π ^ e * KPHilbert.integerUnitInclusion F p.val u)) (D.references (Sum.inr p.val))) =
      (KPLocalCover.coefficientEmbedding F R.A.zeta12 R.A.primitive_zeta12
        (KPHilbert.residueSixCharacter F p.val R.A.zeta12 R.A.primitive_zeta12
          (exterior_good_six p) u) : ℂ) ^ (2 * e) *
      D.ell (Sum.inr p.val) (ρ
        (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (π ^ e))
        (D.references (Sum.inr p.val))) := by
  dsimp only
  let ρ := KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
    R.A.primitive_zeta12 p.val (D.finiteData p.val).inducing
    (D.finiteData p.val).inducing.polarization (D.finiteData p.val).haar
    (D.finiteData p.val).haar_integer
  let a : ℂˣ := KPLocalCover.coefficientEmbedding F R.A.zeta12 R.A.primitive_zeta12
    (KPHilbert.residueSixCharacter F p.val R.A.zeta12 R.A.primitive_zeta12
      (exterior_good_six p) u)
  have hc : KPSourceConvention.sourceC F R.A.zeta12 R.A.primitive_zeta12
      (Sum.inr p.val) (π ^ e) (KPHilbert.integerUnitInclusion F p.val u) =
        (a : ℂ) ^ (-2 * e) := by
    have hh := KPSourceConvention.sourceC_valuation_units F R.A.zeta12
      R.A.primitive_zeta12 p.val (exterior_good_six p) π hπ 1 u e 0
    simpa [a, KPHilbert.integerUnitInclusion] using hh
  apply representation_unit_covariance ρ (D.ell (Sum.inr p.val))
    (D.references (Sum.inr p.val))
    (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (π ^ e))
    (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
      (KPHilbert.integerUnitInclusion F p.val u))
    _ _ _ (KPPGLLocalCover.A_mul F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
      (π ^ e) (KPHilbert.integerUnitInclusion F p.val u))
    (KPRankOneShellRepair.actualCanonicalImage_ordinary_genuine F R.A.zeta12
      R.A.primitive_zeta12 p.val (D.finiteData p.val).inducing
      (D.finiteData p.val).inducing.polarization (D.finiteData p.val).haar
      (D.finiteData p.val).haar_integer _)
    (exterior_reference_unit_fixed D p u) a e hc

end DedekindZetaZeroFree.ExteriorWhittakerValues

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.ChineseRemainderCoefficients
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem exterior_spherical_factors_crt (R : PrincipalMellin.ActualRecipe S η)
    (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior)
    (P : Finset (ThetaBranch.ExteriorPrime R.A))
    (hc : c.val.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal c.val.val)
    (hn : n.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal n.val) :
    let b := ∏ p ∈ P, R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) ^
      (idealPrimeExponent p.val.asIdeal c.val.val + 3 * idealPrimeExponent p.val.asIdeal n.val)
    (∏ p ∈ P, ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p b) =
      R.probe.coefficients.gammaTwo c /
        ((Real.sqrt (R.A.exteriorNorm c.val) : ℂ) * (R.A.exteriorNorm n : ℂ)) := by
  exact ExteriorWhittakerValues.NumericalSpherical.sphericalProduct R c n P hc hn

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.LocalUnitCovariance
section







noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField ValuativeRel
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem exterior_whittaker_value_unit_covariance (R : PrincipalMellin.ActualRecipe S η)
    (hR : RootAligned R) {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N)
    (p : ThetaBranch.ExteriorPrime R.A) (e : ℤ)
    (u : (p.val.adicCompletion F)ˣ) (t : 𝓞 F)
    (ht : ‖(u : p.val.adicCompletion F) - algebraMap (𝓞 F) (p.val.adicCompletion F) t‖ < 1)
    (hu : valuation (p.val.adicCompletion F) (u : p.val.adicCompletion F) = 1) :
    exteriorWhittakerValue R C p (exteriorCompletionGenerator R p ^ e * u) =
      exteriorWhittakerValue R C p (exteriorCompletionGenerator R p ^ e) *
        ThetaBranch.residueCharacter R.A R.σ p (Ideal.Quotient.mk p.val.asIdeal t) ^ (2 * e) := by
  obtain ⟨ui, rfl⟩ := ExteriorWhittakerValues.UnitCovarianceCompletion.exists_integerUnit_of_valuation_one p u hu
  have h := ExteriorWhittakerValues.exterior_unit_covariance C.factorization p (exteriorCompletionGenerator R p)
    (ExteriorWhittakerValues.UnitCovarianceCompletion.exterior_completion_generator_ordinary_valuation R p) e ui
  have hp := ExteriorWhittakerValues.UnitCovarianceCompletion.unit_phase_of_norm_sub_lt_one R hR p ui t ht
  simp only [hp] at h
  simpa only [exteriorWhittakerValue, exterior_diagonal_eq_standard_lift, exteriorImageAction, mul_comm] using h

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.LocalTraceAndResidueTransport
section









noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical ValuativeRel
open NumberField IsDedekindDomain ValuativeRel
namespace DedekindZetaZeroFree.ExteriorWhittakerValues.ShellArithmetic
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem allowedGenerator_integer_irreducible (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) :
    ∃ π : (valuation (p.val.adicCompletion F)).integer, Irreducible π ∧
      (π : p.val.adicCompletion F) = (ThetaExpansion.exteriorCompletionGenerator R p : p.val.adicCompletion F) := by
  let x := R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p)
  have ho : ThetaBranch.order p.val x = 1 := by
    rw [← UnitCovarianceCompletion.ordinaryValuation_eq_order]
    exact UnitCovarianceCompletion.exterior_completion_generator_ordinary_valuation R p
  have hv : p.val.valuation F (x : F) = WithZero.exp (-1 : ℤ) := by
    have hn := (Valuation.ne_zero_iff (p.val.valuation F)).mpr x.ne_zero
    have hl : WithZero.log (p.val.valuation F (x : F)) = -1 := by
      unfold ThetaBranch.order at ho
      omega
    rw [← WithZero.exp_log hn, hl]
  have hc : Valued.v (ThetaExpansion.exteriorCompletionGenerator R p : p.val.adicCompletion F) =
      WithZero.exp (-1 : ℤ) :=
    (p.val.valuedAdicCompletion_eq_valuation' (K := F) (x : F)).trans hv
  have hm : (ThetaExpansion.exteriorCompletionGenerator R p : p.val.adicCompletion F) ∈
      p.val.adicCompletionIntegers F := by
    change Valued.v (ThetaExpansion.exteriorCompletionGenerator R p : p.val.adicCompletion F) ≤ (1 : WithZero (Multiplicative ℤ))
    rw [hc, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  let π : p.val.adicCompletionIntegers F := ⟨_, hm⟩
  have hu : (Valued.v : Valuation (p.val.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer
      (π : p.val.adicCompletion F) := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (p.val.valuedAdicCompletion_surjective F)]
    exact hc
  have hi : Irreducible π := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr hu.is_generator
  let J := LocalFiniteSumCompatibility.integerRingEquiv (UnitCovarianceCompletion.localPrime p)
  exact ⟨J π, (MulEquiv.irreducible_iff (f := J)).mpr hi, rfl⟩

def tracePsi (p : KPFinitePlace F) : AddChar (p.adicCompletion F) ℂ where
  toFun x := (ResidueTrace.localTraceCharacter p x : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [AddChar.map_add_eq_mul, Circle.coe_mul]

theorem tracePsi_continuous (p : KPFinitePlace F) : Continuous (tracePsi p) :=
  continuous_subtype_val.comp (ResidueTrace.continuous_localTraceCharacter p)

theorem tracePsi_unitary (p : KPFinitePlace F) (x : p.adicCompletion F) :
    ‖tracePsi p x‖ = 1 := Circle.norm_coe _

theorem tracePsi_conductorZero (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A)
    (π : (valuation (p.val.adicCompletion F)).integer) (hπ : Irreducible π) :
    KPExteriorUnitShellIntegrals.ConductorZero (tracePsi p.val) π := by
  let J := LocalFiniteSumCompatibility.integerRingEquiv (UnitCovarianceCompletion.localPrime p)
  constructor
  · intro u
    have ht := (R.traceBad p.val p.property (1 : p.val.adicCompletion F)).mpr (by simp)
    have h := ht (J.symm u)
    change (ResidueTrace.localTraceCharacter p.val (u : p.val.adicCompletion F) : ℂ) = 1
    have hu : ((J.symm u : p.val.adicCompletionIntegers F) : p.val.adicCompletion F) =
        (u : p.val.adicCompletion F) := by
      exact congrArg (fun a : (valuation (p.val.adicCompletion F)).integer =>
        (a : p.val.adicCompletion F)) (J.apply_symm_apply u)
    simpa only [one_mul, hu, Circle.coe_one] using congrArg (fun z : Circle => (z : ℂ)) h
  · have hπ0 : (π : p.val.adicCompletion F) ≠ 0 := by
      intro h
      exact hπ.ne_zero (Subtype.ext h)
    have hnot : (π : p.val.adicCompletion F)⁻¹ ∉ p.val.adicCompletionIntegers F := by
      intro hh
      let z := J ⟨(π : p.val.adicCompletion F)⁻¹, hh⟩
      apply hπ.not_isUnit
      apply isUnit_iff_exists_inv.mpr
      refine ⟨z, ?_⟩
      apply Subtype.ext
      exact mul_inv_cancel₀ hπ0
    have hex : ∃ o : p.val.adicCompletionIntegers F,
        ResidueTrace.localTraceCharacter p.val
          ((π : p.val.adicCompletion F)⁻¹ * (o : p.val.adicCompletion F)) ≠ 1 :=
      not_forall.mp (fun h => hnot ((R.traceBad p.val p.property _).mp h))
    obtain ⟨o, ho⟩ := hex
    refine ⟨J o, ?_⟩
    intro h
    apply ho
    apply Subtype.ext
    exact h

def residueChi (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) :
    MulChar (IsLocalRing.ResidueField (valuation (p.val.adicCompletion F)).integer) ℂ :=
  MulChar.ofUnitHom
    ((LocalFiniteSums.chi (σ := R.σ) (UnitCovarianceCompletion.localPrime p)).toUnitHom.comp
      (Units.map (LocalFiniteSumCompatibility.cftResidueEquiv
        (UnitCovarianceCompletion.localPrime p)).symm.toMonoidHom))

theorem residueChi_unitCharacter (R : PrincipalMellin.ActualRecipe S η)
    (hR : MomentSources.RootAligned R) (p : ThetaBranch.ExteriorPrime R.A)
    (u : KPHilbert.LocalIntegerUnits F p.val) :
    KPExteriorUnitShellIntegrals.unitCharacter (residueChi R p) u =
      KPExteriorUnitShellIntegrals.arithmeticUnitCharacter F R.A.zeta12
        R.A.primitive_zeta12 p.val (exterior_good_six p) u := by
  let E := LocalFiniteSumCompatibility.cftResidueEquiv (UnitCovarianceCompletion.localPrime p)
  let r := Units.map (IsLocalRing.residue (valuation (p.val.adicCompletion F)).integer).toMonoidHom u
  let q := Units.map E.symm.toMonoidHom r
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q : R.A.R ⧸ R.A.extendIdeal
    (LocalFiniteSums.primeIdeal (UnitCovarianceCompletion.localPrime p)))
  have he : IsLocalRing.residue _ u.val = E (Ideal.Quotient.mk _ x) := by
    rw [hx]
    exact (E.apply_symm_apply r.val).symm
  have hh := UnitCovarianceCompletion.chi_eq_residueSixCharacter_of_residue
    (σ := R.σ) (UnitCovarianceCompletion.localPrime p) x u he
  have hr := hR (KPHilbert.residueSixCharacter F p.val R.A.zeta12 R.A.primitive_zeta12
    (exterior_good_six p) u)
  have hroot : KPLocalCover.coefficientEmbedding F S.zeta12 S.primitive_zeta12 =
      KPLocalCover.coefficientEmbedding F R.A.zeta12 R.A.primitive_zeta12 := by
    congr 1
    exact R.sameRoot.symm
  rw [hroot] at hr
  unfold KPExteriorUnitShellIntegrals.unitCharacter residueChi
  change MulChar.ofUnitHom _ r.val = _
  rw [MulChar.ofUnitHom_coe]
  change LocalFiniteSums.chi (σ := R.σ) (UnitCovarianceCompletion.localPrime p) q.val = _
  rw [← hx]
  exact hh.trans hr

theorem exterior_tame_char (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) :
    ringChar (KPTameCompact.O F p.val ⧸ KPTameCompact.p F p.val) ≠ 3 :=
  fun h => exterior_not_bad p (Or.inr h)

theorem negativeGenerator_integer_irreducible (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) :
    ∃ π : (valuation (p.val.adicCompletion F)).integer, Irreducible π ∧
      (π : p.val.adicCompletion F) = -(ThetaExpansion.exteriorCompletionGenerator R p : p.val.adicCompletion F) := by
  obtain ⟨π, hi, hp⟩ := allowedGenerator_integer_irreducible R p
  have hneg : Associated π (-π) := ⟨-1, by simp⟩
  exact ⟨-π, hneg.irreducible_iff.mp hi, congrArg Neg.neg hp⟩

def residueEquiv (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) :
    DHCubic.Residue F p.val ≃+*
      IsLocalRing.ResidueField (valuation (p.val.adicCompletion F)).integer :=
  (ArithGaussCRT.exteriorQuotientEquiv R.A (ThetaBranch.primeIdeal R.A p)).trans
    (LocalFiniteSumCompatibility.cftResidueEquiv (UnitCovarianceCompletion.localPrime p))

theorem residueEquiv_mk (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) (t : 𝓞 F) :
    residueEquiv R p (Ideal.Quotient.mk p.val.asIdeal t) =
      IsLocalRing.residue _ (LocalFiniteSumCompatibility.integerRingEquiv
        (UnitCovarianceCompletion.localPrime p)
          (LocalFiniteSumCompatibility.integerMap (UnitCovarianceCompletion.localPrime p)
            (algebraMap (𝓞 F) R.A.R t))) := by
  exact LocalFiniteSumCompatibility.cftResidueEquiv_mk _ _

def residuePsi (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) :
    AddChar (IsLocalRing.ResidueField (valuation (p.val.adicCompletion F)).integer) ℂ :=
  (MomentSources.Characters.psi R p).compAddMonoidHom (residueEquiv R p).symm.toAddMonoidHom

theorem residuePsi_trace (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A)
    (π : (valuation (p.val.adicCompletion F)).integer) (hπ : Irreducible π)
    (hp : (π : p.val.adicCompletion F) = -(ThetaExpansion.exteriorCompletionGenerator R p : p.val.adicCompletion F))
    (u : (valuation (p.val.adicCompletion F)).integer) :
    residuePsi R p (IsLocalRing.residue _ u) =
      tracePsi p.val ((π : p.val.adicCompletion F)⁻¹ * (u : p.val.adicCompletion F)) := by
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective
    ((residueEquiv R p).symm (IsLocalRing.residue _ u))
  let a := LocalFiniteSumCompatibility.integerRingEquiv
    (UnitCovarianceCompletion.localPrime p)
      (LocalFiniteSumCompatibility.integerMap (UnitCovarianceCompletion.localPrime p)
        (algebraMap (𝓞 F) R.A.R t))
  have ha : (a : p.val.adicCompletion F) = algebraMap (𝓞 F) (p.val.adicCompletion F) t := by
    exact IsScalarTower.algebraMap_apply (𝓞 F) F (p.val.adicCompletion F) t |>.symm
  have hr : IsLocalRing.residue _ a = IsLocalRing.residue _ u := by
    rw [← residueEquiv_mk R p t, ht, RingEquiv.apply_symm_apply]
  have hphase := KPExteriorUnitShellIntegrals.residuePhase_lift_independent
    π hπ (tracePsi p.val) (tracePsi_continuous p.val) (tracePsi_unitary p.val)
    (tracePsi_conductorZero R p π hπ) a u hr
  change MomentSources.Characters.psi R p ((residueEquiv R p).symm (IsLocalRing.residue _ u)) = _
  rw [← ht, TraceHaarTransport.divided_negative_trace R p t, ← hphase]
  apply congrArg (fun x : p.val.adicCompletion F => (ResidueTrace.localTraceCharacter p.val x : ℂ))
  rw [hp, ha, map_neg, map_div₀, ← IsScalarTower.algebraMap_apply (𝓞 F) F]
  change -(algebraMap (𝓞 F) (p.val.adicCompletion F) t /
    (ThetaExpansion.exteriorCompletionGenerator R p : p.val.adicCompletion F)) =
      (-(ThetaExpansion.exteriorCompletionGenerator R p : p.val.adicCompletion F))⁻¹ *
        algebraMap (𝓞 F) (p.val.adicCompletion F) t
  simp [div_eq_mul_inv, mul_comm]

theorem residueChi_transport (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) (x : DHCubic.Residue F p.val) :
    residueChi R p (residueEquiv R p x) = ThetaBranch.residueCharacter R.A R.σ p x := by
  rw [NormalizedProbe.principal_prime_residueCharacter_transport]
  by_cases hx : x = 0
  · subst x
    rw [map_zero (residueEquiv R p), map_zero (ArithGaussCRT.exteriorQuotientEquiv R.A (ThetaBranch.primeIdeal R.A p))]
    exact (residueChi R p).map_zero.trans (LocalFiniteSums.chi (σ := R.σ) (UnitCovarianceCompletion.localPrime p)).map_zero.symm
  · let E := ArithGaussCRT.exteriorQuotientEquiv R.A (ThetaBranch.primeIdeal R.A p)
    let u := Units.map E.toMonoidHom (Units.mk0 x hx)
    let e := LocalFiniteSumCompatibility.cftResidueEquiv (UnitCovarianceCompletion.localPrime p)
    let r := Units.map e.toMonoidHom u
    change residueChi R p r.val = LocalFiniteSums.chi (σ := R.σ)
      (UnitCovarianceCompletion.localPrime p) u.val
    unfold residueChi
    rw [MulChar.ofUnitHom_coe]
    change LocalFiniteSums.chi (σ := R.σ) (UnitCovarianceCompletion.localPrime p)
      (e.symm (e u.val)) = _
    rw [e.symm_apply_apply]

@[simp] theorem residuePsi_transport (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) (x : DHCubic.Residue F p.val) :
    residuePsi R p (residueEquiv R p x) = MomentSources.Characters.psi R p x := by
  change MomentSources.Characters.psi R p ((residueEquiv R p).symm (residueEquiv R p x)) = _
  rw [RingEquiv.symm_apply_apply]

theorem gauss_two_transport (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A)
    [Fintype (IsLocalRing.ResidueField (valuation (p.val.adicCompletion F)).integer)] :
    gaussSum (residueChi R p ^ 2) (residuePsi R p) =
      gaussSum (ThetaBranch.residueCharacter R.A R.σ p ^ 2) (MomentSources.Characters.psi R p) := by
  unfold gaussSum
  symm
  apply Fintype.sum_equiv (residueEquiv R p).toEquiv
  intro x
  simp only [MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0)]
  change _ = residueChi R p (residueEquiv R p x) ^ 2 * residuePsi R p (residueEquiv R p x)
  rw [residueChi_transport, residuePsi_transport]

end DedekindZetaZeroFree.ExteriorWhittakerValues.ShellArithmetic

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.SphericalExteriorInsertion
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages ThetaExpansion KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem localMaxAction_one (v : KPHilbert.Place F) (f : Plus R.A P C v) :
    localMaxAction R P C v 1 f = f := by
  cases v with
  | inr q => exact congrArg (fun a => a f) (map_one (finiteMaxAction R P C q))
  | inl w =>
    apply Subtype.ext
    apply Subtype.ext
    funext m
    simp [localMaxAction, archMaxAction, KPCplxPrincipalSeriesCharts.pi_one,
      KPLiteralScalarArchTensor.compactAction]

theorem coreFlatInsertion_initial_exterior_spherical
    (hC : C.exceptional = R.A.Sf)
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) (bad R.A P C))
    (z : ℂ) (p : KPFinitePlace F) (hp : p ∉ R.A.Sf)
    (k : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr p))
    (hk : k ∈ compact F ζ hζ (Sum.inr p)) (g : KPLiteralRaw.G F ζ hζ) :
    (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion
      (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
      ⟨bad R.A P C,le_rfl⟩ x)).val z
      (g * scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr p) k)) =
    (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion
      (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
      ⟨bad R.A P C,le_rfl⟩ x)).val z g := by
  classical
  let kr := localToRestricted F ζ hζ (Sum.inr p) k
  have kr_other (v : KPHilbert.Place F) (hv : v ≠ Sum.inr p) : kr v = 1 := by
    simp [kr,localToRestricted,RestrictedProduct.mulSingleMonoidHom_apply,
      RestrictedProduct.coe_mulSingle_apply,Pi.mulSingle_eq_of_ne hv]
  have kr_same : kr (Sum.inr p) = k := by
    simp [kr,localToRestricted,RestrictedProduct.mulSingleMonoidHom_apply,
      RestrictedProduct.coe_mulSingle_apply]
  have hkr : kr ∈ fullProductCompactPreimage R := by
    intro v
    by_cases hv : v = Sum.inr p
    · subst v; rw [kr_same]; exact finite_compact_le_iwasawa_compact_factor R p hk
    · rw [kr_other v hv]; exact (iwasawaCompactFactor R v).one_mem
  let K : fullProductCompactPreimage R := ⟨kr,hkr⟩
  have hpbad : Sum.inr p ∉ bad R.A P C := by
    simpa [bad,KPGlobalResidualConstruction.ScalarAbsorption.fullBad,hC] using hp
  have hfix : ∀ v, v ∉ bad R.A P C →
      localMaxAction R P C v ⟨K.val v,K.property v⟩ (plusReference R.A P C v) =
        plusReference R.A P C v := by
    intro v hv
    by_cases he : v = Sum.inr p
    · subst v
      apply finiteMax_reference R P C p
      · simpa [hC] using hp
      · exact ExteriorWhittakerValues.exterior_not_bad ⟨p,hp⟩
    · have hh : (⟨K.val v,K.property v⟩ : iwasawaCompactFactor R v) = 1 :=
        Subtype.ext (kr_other v he)
      rw [hh,localMaxAction_one]
  let s : RestrictedTensorSimple.Level (bad R.A P C) := ⟨bad R.A P C,le_rfl⟩
  have hact : stageMaxAction R P C s (fun j => ⟨K.val j.val,K.property j.val⟩) x = x := by
    have hi : ∀ j : s.val, localMaxAction R P C j.val ⟨K.val j.val,K.property j.val⟩ =
        LinearMap.id := by
      intro j; ext f
      have hj : j.val ≠ Sum.inr p := fun he => hpbad (he ▸ j.property)
      have hh : (⟨K.val j.val,K.property j.val⟩ : iwasawaCompactFactor R j.val) = 1 :=
        Subtype.ext (kr_other j.val hj)
      rw [hh,localMaxAction_one]; rfl
    simp only [stageMaxAction,hi,PiTensorProduct.map_id,LinearMap.id_apply]
  have hf := congrFun (stageScalarInsertion_maxAction R P C s K hfix x) g
  rw [hact] at hf
  have hm : scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr p) k) ∈ fullProductCompact R :=
    Subgroup.mem_map.mpr ⟨kr,hkr,rfl⟩
  change Complex.exp _ * quotientCoreEvaluator R.A P C _ _ =
    Complex.exp _ * quotientCoreEvaluator R.A P C _ _
  rw [height_compact R g ⟨_,hm⟩]
  exact congrArg (fun a : ℂ => Complex.exp (z * (iwasawaLogHeight R g : ℂ)) * a) hf
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.BruhatEvaluation
section







noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open MomentSources NumberField IsDedekindDomain ThetaExpansion
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)

theorem bruhat_value (p : ThetaBranch.ExteriorPrime R.A)
    (y H : (p.val.adicCompletion F)ˣ)
    (hH : ((H⁻¹ : (p.val.adicCompletion F)ˣ) : p.val.adicCompletion F) ∈ KPTameCompact.O F p.val) :
    C.factorization.ell (Sum.inr p.val) (exteriorImageAction R C.toJointHaarFactorizedSources p
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) y *
       KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
       KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) H.val)
      (C.factorization.references (Sum.inr p.val))) =
    (ResidueTrace.localTraceCharacter p.val (y.val * (H⁻¹).val) : ℂ) *
      KPSourceConvention.sourceC F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) y (-(H⁻¹ ^ 2)) *
      exteriorWhittakerValue R C.toJointHaarFactorizedSources p (y * (-(H⁻¹ ^ 2))) := by
  let A := KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
  let NN := KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
  have hn : A y * NN (H⁻¹).val = NN (y.val * (H⁻¹).val) * A y := by
    dsimp [A, NN]
    rw [KPCorrectedBruhatLifts.quotient_upper_diagonal]
    rw [mul_div_cancel_left₀ _ y.ne_zero]
  have hword : A y * KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) * NN H.val =
      NN (y.val * (H⁻¹).val) * (A y * A (-(H⁻¹ ^ 2))) *
        KPPGLLocalCover.LowerN F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (H⁻¹).val := by
    rw [mul_assoc, KPCorrectedBruhatLifts.quotient_weyl_upper]
    rw [← mul_assoc, ← mul_assoc, hn]
    simp only [mul_assoc]
    rfl
  have hh := representation_bruhat (exteriorImageAction R C.toJointHaarFactorizedSources p)
    (C.factorization.ell (Sum.inr p.val)) (C.factorization.references (Sum.inr p.val))
    (A y) (KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)) (NN H.val)
    (NN (y.val * (H⁻¹).val)) (A (-(H⁻¹ ^ 2)))
    (KPPGLLocalCover.LowerN F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) (H⁻¹).val)
    (KPPGLLocalCover.centralInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
      (KPHilbert.B3 F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) y (-(H⁻¹ ^ 2)) ^ 2))
    (A (y * (-(H⁻¹ ^ 2))))
    (ResidueTrace.localTraceCharacter p.val (y.val * (H⁻¹).val) : ℂ)
    (KPSourceConvention.sourceC F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) y (-(H⁻¹ ^ 2)))
    hword (lower_fixed R C p ⟨_, hH⟩)
    (exterior_whittaker_equivariance R C.toJointHaarFactorizedSources p (y.val * (H⁻¹).val))
    (KPPGLLocalCover.A_mul F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) y (-(H⁻¹ ^ 2)))
    (KPRankOneShellRepair.actualCanonicalImage_ordinary_genuine F R.A.zeta12
      R.A.primitive_zeta12 p.val (C.factorization.finiteData p.val).inducing
      (C.factorization.finiteData p.val).inducing.polarization
      (C.factorization.finiteData p.val).haar (C.factorization.finiteData p.val).haar_integer _)
  rw [hh]
  unfold exteriorWhittakerValue
  rw [exterior_diagonal_eq_standard_lift]

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.RationalUnitCharacters
section







noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open MomentSources NumberField IsDedekindDomain ThetaExpansion ValuativeRel
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_spec → reduction_spec
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_mul → reduction_mul
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_pow → reduction_pow
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

 theorem val_eq_one (p : KPFinitePlace F) (x : Fˣ) (hx : ThetaBranch.order p x = 0) :
    Valued.v (algebraMap F (p.adicCompletion F) x.val) = 1 := by
  change Valued.v ((x.val : F) : p.adicCompletion F) = 1
  rw [HeightOneSpectrum.adicCompletion.valued_coe]
  have hn := (Valuation.ne_zero_iff (p.valuation F)).mpr x.ne_zero
  rw [← WithZero.exp_log hn]
  have hh : WithZero.log (p.valuation F x.val) = 0 := by
    unfold ThetaBranch.order at hx
    omega
  simp [hh]

 theorem rational_unit (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ)
    (hx : ThetaBranch.order p.val x = 0) :
    ∃ u : KPHilbert.LocalIntegerUnits F p.val,
      KPHilbert.integerUnitInclusion F p.val u = Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x := by
  apply ExteriorWhittakerValues.UnitCovarianceCompletion.exists_integerUnit_of_valuation_one
  letI : (Valued.v : Valuation (p.val.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  apply ((ValuativeRel.isEquiv (Valued.v : Valuation (p.val.adicCompletion F) (WithZero (Multiplicative ℤ)))
    (valuation (p.val.adicCompletion F))).eq_one_iff_eq_one).mp
  exact val_eq_one p.val x hx

 theorem residue_norm_approx (p : KPFinitePlace F) (x : Fˣ) (hx : ThetaBranch.order p x = 0) :
    ∃ t : 𝓞 F, ‖algebraMap F (p.adicCompletion F) x.val - algebraMap (𝓞 F) (p.adicCompletion F) t‖ < 1 ∧
      Ideal.Quotient.mk p.asIdeal t = ThetaBranch.unitResidue p x := by
  have hv : p.valuation F x.val = 1 := by
    have hh := val_eq_one p x hx
    change Valued.v ((x.val : F) : p.adicCompletion F) = 1 at hh
    rwa [HeightOneSpectrum.adicCompletion.valued_coe] at hh
  obtain ⟨t, ht, hr⟩ := DigitMasks.rational_residue_approx p x hv.le
  refine ⟨t, ?_, hr⟩
  have hh : Valued.v (algebraMap F (p.adicCompletion F) (t.val - x.val)) < 1 := by
    change Valued.v (((t.val - x.val : F)) : p.adicCompletion F) < 1
    rw [HeightOneSpectrum.adicCompletion.valued_coe]
    exact ht
  rw [map_sub] at hh
  have hn := Valued.toNormedField.norm_lt_one_iff.mpr hh
  rw [norm_sub_rev] at hn
  exact hn

 theorem rational_character (hR : RootAligned R) (p : ThetaBranch.ExteriorPrime R.A)
    (x : Fˣ) (hx : ThetaBranch.order p.val x = 0)
    (u : KPHilbert.LocalIntegerUnits F p.val)
    (hu : KPHilbert.integerUnitInclusion F p.val u = Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x) :
    (KPLocalCover.coefficientEmbedding F R.A.zeta12 R.A.primitive_zeta12
      (KPHilbert.residueSixCharacter F p.val R.A.zeta12 R.A.primitive_zeta12 (ExteriorWhittakerValues.exterior_good_six p) u) : ℂ) =
      ThetaBranch.residueCharacter R.A R.σ p (ThetaBranch.unitResidue p.val x) := by
  obtain ⟨t, ht, hr⟩ := residue_norm_approx p.val x hx
  rw [← hr]
  apply ExteriorWhittakerValues.UnitCovarianceCompletion.unit_phase_of_norm_sub_lt_one R hR p u t
  have he := congrArg Units.val hu
  change (u : p.val.adicCompletion F) = algebraMap F (p.val.adicCompletion F) x.val at he
  rw [he]
  exact ht

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.RationalOrdersAndReduction
section






noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open MomentSources NumberField IsDedekindDomain ThetaExpansion ValuativeRel
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_spec → reduction_spec
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_mul → reduction_mul
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_pow → reduction_pow
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_one → reduction_one
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem order_mul (p : KPFinitePlace F) (x y : Fˣ) :
    ThetaBranch.order p (x * y) = ThetaBranch.order p x + ThetaBranch.order p y := by
  simp only [ThetaBranch.order, Units.val_mul, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.ne_zero)
    ((Valuation.ne_zero_iff _).mpr y.ne_zero), neg_add]

theorem order_zpow (p : KPFinitePlace F) (x : Fˣ) (n : ℤ) :
    ThetaBranch.order p (x ^ n) = n * ThetaBranch.order p x := by
  simp only [ThetaBranch.order, Units.val_zpow_eq_zpow_val, map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

theorem order_inv (p : KPFinitePlace F) (x : Fˣ) :
    ThetaBranch.order p x⁻¹ = -ThetaBranch.order p x := by
  simpa using order_zpow p x (-1)

theorem order_neg (p : KPFinitePlace F) (x : Fˣ) :
    ThetaBranch.order p (-x) = ThetaBranch.order p x := by
  simp [ThetaBranch.order]

theorem generator_order (p : ThetaBranch.ExteriorPrime R.A) :
    ThetaBranch.order p.val (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p)) = 1 := by
  rw [ThetaBranch.generator_order]
  simp [ThetaBranch.primeIdeal, idealPrimeExponent,
    UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible]

theorem reduction_inv (p : KPFinitePlace F) (x : Fˣ) (hx : ThetaBranch.order p x = 0) :
    ThetaBranch.unitResidue p x⁻¹ = (ThetaBranch.unitResidue p x)⁻¹ := by
  have hi : ThetaBranch.order p x⁻¹ = 0 := by rw [order_inv, hx, neg_zero]
  have hm := reduction_mul p x x⁻¹ hx hi
  rw [mul_inv_cancel, reduction_one] at hm
  exact eq_inv_of_mul_eq_one_right hm.symm

theorem reduction_neg (p : KPFinitePlace F) (x : Fˣ) (hx : ThetaBranch.order p x = 0) :
    ThetaBranch.unitResidue p (-x) = -ThetaBranch.unitResidue p x := by
  have hn : ThetaBranch.order p (-x) = 0 := by rw [order_neg, hx]
  apply (ThetaBranch.existsUnique_unitResidue p (-x) hn).unique (reduction_spec p (-x) hn)
  obtain ⟨a,b,ha,hb,he,hr⟩ := reduction_spec p x hx
  refine ⟨-a,b, ?_,hb, ?_, ?_⟩
  · simpa using ha
  · simp only [Units.val_neg, map_neg, he, neg_div]
  · rw [map_neg, neg_div, hr]

theorem reduction_integral (p : KPFinitePlace F) (t : 𝓞 F) (ht : t ∉ p.asIdeal) :
    ThetaBranch.unitResidue p (Units.mk0 (t : F) (by
      exact_mod_cast (fun h => ht (h ▸ p.asIdeal.zero_mem) : t ≠ 0))) = Ideal.Quotient.mk p.asIdeal t := by
  let x := Units.mk0 (t : F) (show (t : F) ≠ 0 by
    exact_mod_cast (fun h => ht (h ▸ p.asIdeal.zero_mem) : t ≠ 0))
  have hx : ThetaBranch.order p x = 0 := by
    simp [ThetaBranch.order, x, p.valuation_eq_one_iff_notMem.mpr ht]
  apply (ThetaBranch.existsUnique_unitResidue p x hx).unique (reduction_spec p x hx)
  exact ⟨t,1,ht,p.isPrime.one_notMem,by simp [x],by simp⟩

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.TameRationalPhases
section






noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open MomentSources NumberField IsDedekindDomain ThetaExpansion ValuativeRel
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem localUnit_factorization (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ) :
    x = R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) ^ ThetaBranch.order p.val x *
      ThetaBranch.localUnit R.A R.probe.allowed p x := by
  unfold ThetaBranch.localUnit
  simp

theorem effective_rational (hR : RootAligned R) (p : ThetaBranch.ExteriorPrime R.A) (x y : Fˣ) :
    KPSourceConvention.sourceC F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
      (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)
      (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom y) =
      ThetaBranch.symbol R.A R.σ p (ThetaBranch.localUnit R.A R.probe.allowed p x) ^ (2 * ThetaBranch.order p.val y) *
      ThetaBranch.symbol R.A R.σ p (ThetaBranch.localUnit R.A R.probe.allowed p y) ^ (-2 * ThetaBranch.order p.val x) := by
  let ux := ThetaBranch.localUnit R.A R.probe.allowed p x
  let uy := ThetaBranch.localUnit R.A R.probe.allowed p y
  have hx := ThetaBranch.localUnit_order R.A R.probe.allowed p x
  have hy := ThetaBranch.localUnit_order R.A R.probe.allowed p y
  obtain ⟨u, hu⟩ := rational_unit R p ux hx
  obtain ⟨v, hv⟩ := rational_unit R p uy hy
  have hh := KPSourceConvention.sourceC_valuation_units F R.A.zeta12 R.A.primitive_zeta12
    p.val (ExteriorWhittakerValues.exterior_good_six p) (exteriorCompletionGenerator R p)
    (ExteriorWhittakerValues.UnitCovarianceCompletion.exterior_completion_generator_ordinary_valuation R p) u v
    (ThetaBranch.order p.val x) (ThetaBranch.order p.val y)
  rw [rational_character R hR p ux hx u hu, rational_character R hR p uy hy v hv] at hh
  rw [hu, hv] at hh
  have he (z : Fˣ) : Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom z =
      exteriorCompletionGenerator R p ^ ThetaBranch.order p.val z *
        Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom
          (ThetaBranch.localUnit R.A R.probe.allowed p z) := by
    conv_lhs => rw [localUnit_factorization R p z]
    rw [map_mul, map_zpow]
  rw [← he x, ← he y] at hh
  exact hh

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.RationalSphericalWords
section






noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open MomentSources NumberField IsDedekindDomain ThetaExpansion ValuativeRel
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)

theorem integral_of_order_nonneg (p : KPFinitePlace F) (x : Fˣ) (hx : 0 ≤ ThetaBranch.order p x) :
    algebraMap F (p.adicCompletion F) x.val ∈ KPTameCompact.O F p := by
  letI : (Valued.v : Valuation (p.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  apply (ValuativeRel.isEquiv (Valued.v : Valuation (p.adicCompletion F) (WithZero (Multiplicative ℤ)))
    (valuation (p.adicCompletion F))).le_one_iff_le_one.mp
  change Valued.v ((x.val : F) : p.adicCompletion F) ≤ 1
  rw [HeightOneSpectrum.adicCompletion.valued_coe]
  have hn := (Valuation.ne_zero_iff (p.valuation F)).mpr x.ne_zero
  rw [← WithZero.exp_log hn, ← WithZero.exp_zero, WithZero.exp_le_exp]
  unfold ThetaBranch.order at hx
  omega

theorem rational_word_value (p : ThetaBranch.ExteriorPrime R.A) (x H : Fˣ)
    (hH : ThetaBranch.order p.val H < 0) :
    C.factorization.ell (Sum.inr p.val) (exteriorImageAction R C.toJointHaarFactorizedSources p
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
          (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x) *
       KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
       KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
          (algebraMap F (p.val.adicCompletion F) H.val))
      (C.factorization.references (Sum.inr p.val))) =
    (ResidueTrace.localTraceCharacter p.val (algebraMap F (p.val.adicCompletion F) (x.val * H.val⁻¹)) : ℂ) *
      KPSourceConvention.sourceC F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
        (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)
        (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom (-(H⁻¹ ^ 2))) *
      ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p (x * (-(H⁻¹ ^ 2))) := by
  let M := Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom
  have hi : ((M H)⁻¹).val ∈ KPTameCompact.O F p.val := by
    rw [← map_inv]
    exact integral_of_order_nonneg p.val H⁻¹ (by rw [order_inv]; omega)
  have hb := bruhat_value R C p (M x) (M H) hi
  have he : -( (M H)⁻¹ ^ 2) = M (-(H⁻¹ ^ 2)) := by
    apply Units.ext
    simp [M]
  rw [he, ← map_mul] at hb
  have hw : exteriorWhittakerValue R C.toJointHaarFactorizedSources p (M (x * -(H⁻¹ ^ 2))) =
      ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p (x * -(H⁻¹ ^ 2)) :=
    C.exterior.rational_exact p _
  rw [hw] at hb
  have hp : (M x).val * ((M H)⁻¹).val =
      algebraMap F (p.val.adicCompletion F) (x.val * H.val⁻¹) := by
    simp [M]
  rw [hp] at hb
  exact hb

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.ShiftedResidueCoordinates
section






noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open MomentSources NumberField IsDedekindDomain ThetaExpansion ValuativeRel
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_mul → reduction_mul
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_pow → reduction_pow
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem digit_coordinates (p : ThetaBranch.ExteriorPrime R.A) (x V : Fˣ)
    (hV : ThetaBranch.order p.val V = 0) :
    let g := R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p)
    let H := -V / g
    let z := -(H⁻¹ ^ 2)
    ThetaBranch.order p.val H = -1 ∧ ThetaBranch.order p.val z = 2 ∧
    ThetaBranch.order p.val (x * z) = ThetaBranch.order p.val x + 2 ∧
    ThetaBranch.localUnit R.A R.probe.allowed p z = -(V⁻¹ ^ 2) ∧
    ThetaBranch.localUnit R.A R.probe.allowed p (x * z) =
      -(ThetaBranch.localUnit R.A R.probe.allowed p x * (V⁻¹ ^ 2)) := by
  dsimp only
  let g := R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p)
  have hg : ThetaBranch.order p.val g = 1 := generator_order R p
  have hH : ThetaBranch.order p.val (-V / g) = -1 := by
    simp only [div_eq_mul_inv, order_mul, order_neg, order_inv, hV, hg]
    norm_num
  have hz : ThetaBranch.order p.val (-((-V / g)⁻¹ ^ 2)) = 2 := by
    rw [order_neg, ← zpow_natCast, order_zpow, order_inv, hH]
    norm_num
  have hxz : ThetaBranch.order p.val (x * -((-V / g)⁻¹ ^ 2)) = ThetaBranch.order p.val x + 2 := by
    rw [order_mul, hz]
  refine ⟨hH, hz, hxz, ?_, ?_⟩
  · unfold ThetaBranch.localUnit
    rw [hz]
    apply Units.ext
    simp only [Units.val_div_eq_div_val, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, zpow_ofNat]
    field_simp
  · unfold ThetaBranch.localUnit
    rw [hxz]
    apply Units.ext
    simp only [Units.val_div_eq_div_val, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val]
    rw [zpow_add₀ (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p)).ne_zero]
    norm_num only [zpow_ofNat]
    field_simp

 theorem digit_reductions (p : ThetaBranch.ExteriorPrime R.A) (u V : Fˣ)
    (hu : ThetaBranch.order p.val u = 0) (hV : ThetaBranch.order p.val V = 0) :
    ThetaBranch.unitResidue p.val (-(V⁻¹ ^ 2)) =
      -(ThetaBranch.unitResidue p.val V)⁻¹ ^ 2 ∧
    ThetaBranch.unitResidue p.val (-(u * (V⁻¹ ^ 2))) =
      -(ThetaBranch.unitResidue p.val u * (ThetaBranch.unitResidue p.val V)⁻¹ ^ 2) := by
  have hv : ThetaBranch.order p.val V⁻¹ = 0 := by rw [order_inv, hV, neg_zero]
  have hv2 : ThetaBranch.order p.val (V⁻¹ ^ 2) = 0 := by
    rw [← zpow_natCast, order_zpow, hv, mul_zero]
  constructor
  · rw [reduction_neg _ _ hv2, reduction_pow _ _ hv, reduction_inv _ _ hV]
  · rw [reduction_neg _ _ (by rw [order_mul, hu, hv2, add_zero]),
      reduction_mul _ _ _ hu hv2, reduction_pow _ _ hv, reduction_inv _ _ hV]

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end
