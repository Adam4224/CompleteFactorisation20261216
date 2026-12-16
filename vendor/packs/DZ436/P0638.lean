-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0607
public import DZ436.P0323
public import DZ436.P0548
public import DZ436.P0613
public import DZ436.P0583
public import DZ436.P0386
public import DZ436.P0567
public import DZ436.P0572
public import DZ436.P0484
public import DZ436.P0599
public import DZ436.P0595
public import DZ436.P0489
public import DZ436.P0299
public import DZ436.P0523
public import DZ436.P0472
public import DZ436.P0461
public import DZ436.P0545
public import DZ436.P0501

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.NonzeroSphericalPhases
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

theorem nonzero_spherical (hR : RootAligned R) (p : ThetaBranch.ExteriorPrime R.A) (x V : Fˣ)
    (hV : ThetaBranch.order p.val V = 0) :
    let g := R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p)
    let H := -V / g
    let z := -(H⁻¹ ^ 2)
    KPSourceConvention.sourceC F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
      (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)
      (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom z) *
      ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p (x * z) =
    sexticSphericalCoefficient (ThetaBranch.residueCharacter R.A R.σ p) (Characters.psi R p)
      (ThetaBranch.order p.val x + 2) *
      ThetaBranch.symbol R.A R.σ p (ThetaBranch.localUnit R.A R.probe.allowed p x) ^
        (4 + 2 * (ThetaBranch.order p.val x + 2)) *
      ThetaBranch.symbol R.A R.σ p V ^ (4 : ℕ) := by
  dsimp only
  obtain ⟨hH,hz,hxz,huz,huxz⟩ := digit_coordinates R p x V hV
  rw [effective_rational R hR, ThetaBranch.sphericalFactor, hz, hxz, huz, huxz]
  let u := ThetaBranch.localUnit R.A R.probe.allowed p x
  have hu := ThetaBranch.localUnit_order R.A R.probe.allowed p x
  obtain ⟨hr1,hr2⟩ := digit_reductions R p u V hu hV
  unfold ThetaBranch.symbol
  rw [hr1,hr2]
  have hχ : orderOf (ThetaBranch.residueCharacter R.A R.σ p) = 6 := by
    apply DHCubic.orderOf_normalizedSextic_complex F R.A p.val p.property R.σ
    exact (DHCubic.existsUnique_normalizedSextic F R.A p.val p.property).exists.choose_spec
  have hh := digit_powers (ThetaBranch.residueCharacter R.A R.σ p) hχ
    (ThetaBranch.unitResidue p.val u) (ThetaBranch.unitResidue p.val V)
    (ThetaBranch.unitResidue_ne_zero p.val u hu) (ThetaBranch.unitResidue_ne_zero p.val V hV)
    (ThetaBranch.order p.val x + 2)
  have he : -2 * ThetaBranch.order p.val x = -2 * (ThetaBranch.order p.val x + 2 - 2) := by ring
  rw [he]
  rw [show (ThetaBranch.residueCharacter R.A R.σ p (ThetaBranch.unitResidue p.val u) ^ (2 * (2 : ℤ)) *
      ThetaBranch.residueCharacter R.A R.σ p (-(ThetaBranch.unitResidue p.val V)⁻¹ ^ 2) ^
        (-2 * (ThetaBranch.order p.val x + 2 - 2))) *
      (sexticSphericalCoefficient (ThetaBranch.residueCharacter R.A R.σ p) (Characters.psi R p)
        (ThetaBranch.order p.val x + 2) *
      ThetaBranch.residueCharacter R.A R.σ p
        (-(ThetaBranch.unitResidue p.val u * (ThetaBranch.unitResidue p.val V)⁻¹ ^ 2)) ^
        (2 * (ThetaBranch.order p.val x + 2))) =
      sexticSphericalCoefficient (ThetaBranch.residueCharacter R.A R.σ p) (Characters.psi R p)
        (ThetaBranch.order p.val x + 2) *
      (ThetaBranch.residueCharacter R.A R.σ p (ThetaBranch.unitResidue p.val u) ^ (4 : ℤ) *
      ThetaBranch.residueCharacter R.A R.σ p (-(ThetaBranch.unitResidue p.val V)⁻¹ ^ 2) ^
        (-2 * (ThetaBranch.order p.val x + 2 - 2)) *
      ThetaBranch.residueCharacter R.A R.σ p
        (-(ThetaBranch.unitResidue p.val u * (ThetaBranch.unitResidue p.val V)⁻¹ ^ 2)) ^
        (2 * (ThetaBranch.order p.val x + 2))) by ring]
  rw [hh]
  ring

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.AdditiveFrequencies
section






noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open MomentSources NumberField IsDedekindDomain ThetaExpansion ValuativeRel
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_mul → reduction_mul
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_one → reduction_one
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem additive_digit (p : ThetaBranch.ExteriorPrime R.A) (x V : Fˣ)
    (hV : ThetaBranch.order p.val V = 0) (he : 0 ≤ ThetaBranch.order p.val x + 2) :
    (ResidueTrace.localTraceCharacter p.val
      (algebraMap F (p.val.adicCompletion F)
        (x.val * ((-V / R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : Fˣ).val)⁻¹)) : ℂ) =
      if ThetaBranch.order p.val x + 2 = 0 then
        Characters.psi R p
          (ThetaBranch.unitResidue p.val (ThetaBranch.localUnit R.A R.probe.allowed p x) /
            ThetaBranch.unitResidue p.val V) else 1 := by
  let g := R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p)
  let a := x * g ^ (2 : ℕ) / V
  have ha : ThetaBranch.order p.val a = ThetaBranch.order p.val x + 2 := by
    simp only [a, div_eq_mul_inv, order_mul, ← zpow_natCast, order_zpow, order_inv,
      hV]
    rw [show ThetaBranch.order p.val g = 1 from generator_order R p]
    ring
  have hi : p.val.valuation F a.val ≤ 1 := by
    have hh := integral_of_order_nonneg p.val a (ha ▸ he)
    letI : (Valued.v : Valuation (p.val.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
      Valuation.Compatible.ofValuation _
    have hv := ((ValuativeRel.isEquiv (valuation (p.val.adicCompletion F))
      (Valued.v : Valuation (p.val.adicCompletion F) (WithZero (Multiplicative ℤ)))).le_one_iff_le_one).mp hh
    change Valued.v ((a.val : F) : p.val.adicCompletion F) ≤ 1 at hv
    rwa [HeightOneSpectrum.adicCompletion.valued_coe] at hv
  have hp := DigitMasks.rational_local_phase R p a hi (1 : 𝓞 F)
  simp only [map_one, mul_neg_one, mul_one] at hp
  have harg : algebraMap F (p.val.adicCompletion F)
      (x.val * ((-V / g : Fˣ).val)⁻¹) =
      -(algebraMap F (p.val.adicCompletion F) a.val) /
        algebraMap F (p.val.adicCompletion F) g.val := by
    simp only [a, Units.val_mul, Units.val_div_eq_div_val, Units.val_neg, Units.val_pow_eq_pow_val,
      map_neg, map_div₀, map_mul, map_pow]
    simp only [map_inv₀, map_div₀, map_neg]
    field_simp
  rw [harg, hp]
  by_cases h0 : ThetaBranch.order p.val x + 2 = 0
  · rw [if_pos h0]
    have hx : ThetaBranch.order p.val x = -2 := by omega
    have hau : a = ThetaBranch.localUnit R.A R.probe.allowed p x * V⁻¹ := by
      unfold ThetaBranch.localUnit
      rw [hx]
      simp only [a, div_eq_mul_inv, zpow_neg, zpow_ofNat, inv_inv]
      rfl
    rw [hau, reduction_mul _ _ _ (ThetaBranch.localUnit_order R.A R.probe.allowed p x)
      (by rw [order_inv,hV,neg_zero]), reduction_inv _ _ hV, div_eq_mul_inv]
  · rw [if_neg h0]
    have hano : ThetaBranch.order p.val a ≠ 0 := by rwa [ha]
    simp [ThetaBranch.unitResidue, hano]

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.NonzeroDigitEvaluation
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

theorem nonzero_value (p : ThetaBranch.ExteriorPrime R.A) (x V : Fˣ)
    (hV : ThetaBranch.order p.val V = 0) :
    C.factorization.ell (Sum.inr p.val) (exteriorImageAction R C.toJointHaarFactorizedSources p
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
          (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x) *
       KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
       KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
          (-algebraMap F (p.val.adicCompletion F) V.val /
            algebraMap F (p.val.adicCompletion F)
              (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)))
      (C.factorization.references (Sum.inr p.val))) =
    sexticSphericalCoefficient (ThetaBranch.residueCharacter R.A R.σ p) (Characters.psi R p)
      (ThetaBranch.order p.val x + 2) *
      ThetaBranch.symbol R.A R.σ p (ThetaBranch.localUnit R.A R.probe.allowed p x) ^
        (4 + 2 * (ThetaBranch.order p.val x + 2)) *
      ThetaBranch.symbol R.A R.σ p V ^ (4 : ℕ) *
      (if ThetaBranch.order p.val x + 2 = 0 then
        Characters.psi R p
          (ThetaBranch.unitResidue p.val (ThetaBranch.localUnit R.A R.probe.allowed p x) /
            ThetaBranch.unitResidue p.val V) else 1) := by
  let g := R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p)
  let H := -V / g
  have hc := digit_coordinates R p x V hV
  dsimp only at hc
  have hword := rational_word_value R C p x H (by rw [hc.1]; norm_num)
  have he : algebraMap F (p.val.adicCompletion F) H.val =
      -algebraMap F (p.val.adicCompletion F) V.val / algebraMap F (p.val.adicCompletion F) g.val := by
    simp [H]
  rw [he] at hword
  rw [hword, mul_assoc, nonzero_spherical R C.aligned p x V hV]
  by_cases hneg : ThetaBranch.order p.val x + 2 < 0
  · simp [sexticSphericalCoefficient, hneg]
  · rw [additive_digit R p x V hV (by omega)]
    ring

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.LocalDigitValues
section






noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open MomentSources NumberField IsDedekindDomain ThetaExpansion ValuativeRel
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localAdele → eval_localAdele
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)

abbrev RowPrime (m : ThetaReflectionData.Row R.A) :=
  {p // p ∈ ThetaDigitAverage.rowPrimes R.A m.val m.property}

abbrev exteriorRowPrime (m : ThetaReflectionData.Row R.A) (p : RowPrime R m) : ThetaBranch.ExteriorPrime R.A :=
  ⟨p.val, ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1⟩

def localDigitValue (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ) (s : 𝓞 F) : ℂ :=
  C.factorization.ell (Sum.inr p.val) (exteriorImageAction R C.toJointHaarFactorizedSources p
    (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
      (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x) *
      KPPGLLocalCover.W F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) *
      KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
        (-algebraMap (𝓞 F) (p.val.adicCompletion F) s /
          algebraMap F (p.val.adicCompletion F)
            (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)))
    (C.factorization.references (Sum.inr p.val)))

theorem parameter_at_row (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : RowPrime R m) :
    KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr p.val) (digitParameter R m d) =
      -algebraMap (𝓞 F) (p.val.adicCompletion F)
        ((ThetaDigitAverage.residueLifts _).lift p (d p)) /
        algebraMap F (p.val.adicCompletion F)
          (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A (exteriorRowPrime R m p)) : F) := by
  simp only [digitParameter, map_sum, eval_localAdele]
  rw [Finset.sum_eq_single p]
  · rw [eval_localAdele]
    simp only [Pi.single_eq_same]
  · intro q _ hq
    apply Pi.single_eq_of_ne
    intro he
    exact hq (Subtype.ext he.symm)
  · simp

theorem factor_at_row (m : ThetaReflectionData.Row R.A) (x : Fˣ)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property))
    (p : RowPrime R m) :
    ThetaExpansion.SignedExpansion.exteriorDigitFactor R C m x d (exteriorRowPrime R m p) =
      localDigitValue R C (exteriorRowPrime R m p) x ((ThetaDigitAverage.residueLifts _).lift p (d p)) := by
  rw [digit_word]
  have hp := parameter_at_row R m d p
  change KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr (exteriorRowPrime R m p).val)
    (digitParameter R m d) = _ at hp
  rw [hp]
  rfl

theorem zero_localDigit (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ) (s : 𝓞 F)
    (hs : Ideal.Quotient.mk p.val.asIdeal s = 0) :
    localDigitValue R C p x s = ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p x := by
  have hm : s ∈ p.val.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hs
  have hv : p.val.valuation F (s : F) < 1 := (p.val.valuation_lt_one_iff_mem s).mpr hm
  let z := -algebraMap (𝓞 F) (p.val.adicCompletion F) s /
    algebraMap F (p.val.adicCompletion F)
      (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)
  have hz : z ∈ p.val.adicCompletionIntegers F := by
    change Valued.v z ≤ 1
    have he : z = algebraMap F (p.val.adicCompletion F)
      (-(s : F) / (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)) := by
      simp [z, ← IsScalarTower.algebraMap_apply (𝓞 F) F (p.val.adicCompletion F)]
    rw [he]
    change Valued.v (algebraMap F (p.val.adicCompletion F)
      (-(s : F) / (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F))) ≤ 1
    change Valued.v ((-(s : F) / (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F) : F) : p.val.adicCompletion F) ≤ 1
    rw [HeightOneSpectrum.adicCompletion.valued_coe, map_div₀, Valuation.map_neg,
      DigitMasks.generator_valuation R p]
    apply (div_le_one₀ (by simp)).mpr
    exact DigitMasks.valuation_le_exp_neg_one hv
  have hf := (C.factorization.spherical_reference p.val p.property).2
    (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) z)
    (exterior_integral_root_mem_compact R p ⟨z,hz⟩)
  change exteriorImageAction R C.toJointHaarFactorizedSources p
    (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) z)
    (C.factorization.references (Sum.inr p.val)) = C.factorization.references (Sum.inr p.val) at hf
  unfold localDigitValue
  change C.factorization.ell (Sum.inr p.val) (exteriorImageAction R C.toJointHaarFactorizedSources p
    (_ * _ * KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) z) _) = _
  simp only [map_mul, Module.End.mul_apply]
  rw [hf, weyl_fixed R C p, ← exterior_diagonal_eq_standard_lift]
  exact C.exterior.rational_exact p x

theorem nonzero_localDigit (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ) (s : 𝓞 F)
    (hs : Ideal.Quotient.mk p.val.asIdeal s ≠ 0) :
    localDigitValue R C p x s =
      sexticSphericalCoefficient (ThetaBranch.residueCharacter R.A R.σ p) (Characters.psi R p)
        (ThetaBranch.order p.val x + 2) *
      ThetaBranch.symbol R.A R.σ p (ThetaBranch.localUnit R.A R.probe.allowed p x) ^
        (4 + 2 * (ThetaBranch.order p.val x + 2)) *
      ThetaBranch.residueCharacter R.A R.σ p (Ideal.Quotient.mk p.val.asIdeal s) ^ (4 : ℕ) *
      (if ThetaBranch.order p.val x + 2 = 0 then
        Characters.psi R p
          (ThetaBranch.unitResidue p.val (ThetaBranch.localUnit R.A R.probe.allowed p x) /
            Ideal.Quotient.mk p.val.asIdeal s) else 1) := by
  have hm : s ∉ p.val.asIdeal := fun h => hs (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hsn : (s : F) ≠ 0 := by
    exact_mod_cast (fun h => hm (h ▸ p.val.asIdeal.zero_mem) : s ≠ 0)
  let V := Units.mk0 (s : F) hsn
  have hv : ThetaBranch.order p.val V = 0 := by
    simp [ThetaBranch.order, V, p.val.valuation_eq_one_iff_notMem.mpr hm]
  have hr := reduction_integral p.val s hm
  have hh := nonzero_value R C p x V hv
  unfold ThetaBranch.symbol at hh
  rw [hr] at hh
  exact hh

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.LocalSignedAverages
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

theorem rowExponent_eq (m : ThetaReflectionData.Row R.A) (p : ThetaBranch.ExteriorPrime R.A) :
    ThetaDigitAverage.rowExponent R.A m.val p.val = ThetaBranch.rowIndex R.A m p.val := by
  have hv : p.val.valuation F (m.val : F) ≤ 1 := m.val.property p.val p.property
  have hnz : p.val.valuation F (m.val : F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (ThetaReflectionData.rowUnit R.A m).ne_zero
  rw [← WithZero.exp_log hnz, ← WithZero.exp_zero, WithZero.exp_le_exp] at hv
  apply Fin.ext
  simp only [ThetaDigitAverage.rowExponent, ThetaBranch.rowIndex, ThetaBranch.order,
    ThetaReflectionData.rowUnit, Units.val_mk0]
  omega

theorem local_average (m : ThetaReflectionData.Row R.A) (x : Fˣ) (p : RowPrime R m) :
    (∑ v : ThetaDigitAverage.Residue p.val,
      sexticFourierMask (ThetaBranch.residueCharacter R.A R.σ (exteriorRowPrime R m p))
        (Characters.psi R (exteriorRowPrime R m p)) (ThetaDigitAverage.rowExponent R.A m.val p.val) v *
      localDigitValue R C (exteriorRowPrime R m p) x ((ThetaDigitAverage.residueLifts _).lift p v)) =
    sexticReflectedDigitModel (ThetaBranch.residueCharacter R.A R.σ (exteriorRowPrime R m p))
      (Characters.psi R (exteriorRowPrime R m p)) (ThetaBranch.rowIndex R.A m p.val)
      (ThetaBranch.order p.val x + 2)
      (ThetaBranch.unitResidue p.val (ThetaBranch.localUnit R.A R.probe.allowed (exteriorRowPrime R m p) x)) := by
  have hj : ThetaDigitAverage.rowExponent R.A m.val p.val = ThetaBranch.rowIndex R.A m p.val :=
    rowExponent_eq R m (exteriorRowPrime R m p)
  rw [hj]
  let q := exteriorRowPrime R m p
  let L := ThetaDigitAverage.residueLifts (ThetaDigitAverage.rowPrimes R.A m.val m.property)
  have hL (v : ThetaDigitAverage.Residue p.val) : Ideal.Quotient.mk q.val.asIdeal (L.lift p v) = v :=
    L.residue_lift p v
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ThetaDigitAverage.Residue p.val))]
  rw [zero_localDigit R C q x (L.lift p 0) (hL 0)]
  have hn (v : ThetaDigitAverage.Residue p.val) (hv : v ∈ Finset.univ.erase (0 : ThetaDigitAverage.Residue p.val)) :
      localDigitValue R C q x (L.lift p v) =
      sexticSphericalCoefficient (ThetaBranch.residueCharacter R.A R.σ q) (Characters.psi R q)
        (ThetaBranch.order p.val x + 2) *
      ThetaBranch.symbol R.A R.σ q (ThetaBranch.localUnit R.A R.probe.allowed q x) ^
        (4 + 2 * (ThetaBranch.order p.val x + 2)) *
      ThetaBranch.residueCharacter R.A R.σ q v ^ (4 : ℕ) *
      (if ThetaBranch.order p.val x + 2 = 0 then
        Characters.psi R q
          (ThetaBranch.unitResidue p.val (ThetaBranch.localUnit R.A R.probe.allowed q x) / v) else 1) := by
    have hh := nonzero_localDigit R C q x (L.lift p v) (by rw [hL]; exact Finset.ne_of_mem_erase hv)
    rw [hL] at hh
    exact hh
  change (∑ v ∈ Finset.univ.erase (0 : ThetaDigitAverage.Residue p.val),
    sexticFourierMask (ThetaBranch.residueCharacter R.A R.σ q) (Characters.psi R q)
      (ThetaBranch.rowIndex R.A m p.val) v * localDigitValue R C q x (L.lift p v)) + _ = _
  rw [Finset.sum_congr rfl (fun v hv => congrArg
    (fun z => sexticFourierMask (ThetaBranch.residueCharacter R.A R.σ q) (Characters.psi R q)
      (ThetaBranch.rowIndex R.A m p.val) v * z) (hn v hv))]
  unfold sexticReflectedDigitModel sexticReflectedNonzeroDigits
  have hz : ThetaBranch.order p.val x + 2 - 2 = ThetaBranch.order p.val x := by omega
  rw [hz]
  unfold ThetaBranch.sphericalFactor ThetaBranch.symbol
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  ring

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.FiniteRowProducts
section






noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open MomentSources NumberField IsDedekindDomain ThetaExpansion
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.ThetaBranch renaming finite_split → finite_split
open _root_.DedekindZetaZeroFree.ThetaBranch renaming exteriorLocalFactor_finite → exteriorLocalFactor_finite
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem row_support (m : ThetaReflectionData.Row R.A)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed m) :
    ThetaDigitAverage.rowPrimes R.A m.val m.property = ThetaBranch.support D.rowIdeal.val := by
  ext p
  have hs : p ∈ ThetaBranch.support D.rowIdeal.val ↔
      idealPrimeExponent p.asIdeal D.rowIdeal.val ≠ 0 := by
    simp only [ThetaBranch.support, Finset.mem_preimage, idealPrimeSupport,
      idealPrimeExponent, Multiset.mem_toFinset, Multiset.count_ne_zero]
  rw [hs]
  by_cases hp : p ∈ R.A.Sf
  · have hz : idealPrimeExponent p.asIdeal D.rowIdeal.val = 0 := by
      by_contra hn
      exact ThetaBranch.support_outside R.A D.rowIdeal p (hs.mpr hn) hp
    simp [ThetaDigitAverage.rowPrimes, ThetaDigitAverage.RowPrimes, hp, hz]
  · simp only [ThetaDigitAverage.rowPrimes, Set.Finite.mem_toFinset,
      ThetaDigitAverage.RowPrimes, Set.mem_setOf_eq, hp, not_false_eq_true, true_and]
    rw [SIntegerLocalization.generator_valuation R.A.Sf D.rowIdeal.val
      D.rowIdeal.property.1 m.val D.row_generates.1 D.row_generates.2 p hp,
      ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega

def rowEmbedding (m : ThetaReflectionData.Row R.A) : RowPrime R m ↪ ThetaBranch.ExteriorPrime R.A where
  toFun := exteriorRowPrime R m
  inj' := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun z : ThetaBranch.ExteriorPrime R.A => z.val) h

def exteriorRows (m : ThetaReflectionData.Row R.A) : Finset (ThetaBranch.ExteriorPrime R.A) :=
  Finset.univ.map (rowEmbedding R m)

theorem mem_exteriorRows (m : ThetaReflectionData.Row R.A) (p : ThetaBranch.ExteriorPrime R.A) :
    p ∈ exteriorRows R m ↔ p.val ∈ ThetaDigitAverage.rowPrimes R.A m.val m.property := by
  simp only [exteriorRows, Finset.mem_map, Finset.mem_univ, true_and, rowEmbedding]
  constructor
  · rintro ⟨q, rfl⟩
    exact q.property
  · intro hp
    exact ⟨⟨p.val,hp⟩, Subtype.ext rfl⟩

theorem prod_exteriorRows {M : Type*} [CommMonoid M] (m : ThetaReflectionData.Row R.A)
    (f : ThetaBranch.ExteriorPrime R.A → M) :
    (∏ p ∈ exteriorRows R m, f p) = ∏ p : RowPrime R m, f (exteriorRowPrime R m p) := by
  rw [exteriorRows, Finset.prod_map]
  rfl

theorem split_product {P : Type*} [DecidableEq P] (s : Finset P) (f : P → ℂ)
    (hf : Function.HasFiniteMulSupport f) :
    (∏ᶠ p, f p) = (∏ p ∈ s, f p) * ∏ᶠ p, if p ∈ s then 1 else f p :=
  finite_split s f hf

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.ProductAverageCoefficients
section






noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open MomentSources NumberField IsDedekindDomain ThetaExpansion
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.ThetaBranch renaming exteriorLocalFactor_finite → exteriorLocalFactor_finite
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)

theorem actual_product_average (m : ThetaReflectionData.Row R.A) (x : Fˣ) :
    ThetaExpansion.SignedExpansion.exteriorDigitCoefficient R C m x =
    (∏ p : RowPrime R m, ∑ v : ThetaDigitAverage.Residue p.val,
      sexticFourierMask (ThetaBranch.residueCharacter R.A R.σ (exteriorRowPrime R m p))
        (Characters.psi R (exteriorRowPrime R m p)) (ThetaDigitAverage.rowExponent R.A m.val p.val) v *
      localDigitValue R C (exteriorRowPrime R m p) x ((ThetaDigitAverage.residueLifts _).lift p v)) *
    ∏ᶠ p : ThetaBranch.ExteriorPrime R.A, if p ∈ exteriorRows R m then 1 else
      ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p x := by
  let off := ∏ᶠ p : ThetaBranch.ExteriorPrime R.A, if p ∈ exteriorRows R m then 1 else
    ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p x
  have hs (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
      (∏ᶠ p : ThetaBranch.ExteriorPrime R.A, ThetaExpansion.SignedExpansion.exteriorDigitFactor R C m x d p) =
      (∏ p : RowPrime R m, localDigitValue R C (exteriorRowPrime R m p) x
        ((ThetaDigitAverage.residueLifts _).lift p (d p))) * off := by
    rw [split_product (exteriorRows R m) _ (finite_support R C m x d), prod_exteriorRows]
    congr 1
    · apply Finset.prod_congr rfl
      intro p _
      exact factor_at_row R C m x d p
    · apply finprod_congr
      intro p
      by_cases hp : p ∈ exteriorRows R m
      · simp [hp]
      · rw [if_neg hp, if_neg hp]
        exact offrow_value R C m x d p (fun h => hp ((mem_exteriorRows R m p).mpr h))
  unfold ThetaExpansion.SignedExpansion.exteriorDigitCoefficient
  simp_rw [hs, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp only [digitWeight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (p : RowPrime R m) (v : ThetaDigitAverage.Residue p.val) =>
    sexticFourierMask (ThetaBranch.residueCharacter R.A R.σ (exteriorRowPrime R m p))
      (Characters.psi R (exteriorRowPrime R m p)) (ThetaDigitAverage.rowExponent R.A m.val p.val) v *
      localDigitValue R C (exteriorRowPrime R m p) x ((ThetaDigitAverage.residueLifts _).lift p v))]

theorem coefficient_exact (m : ThetaReflectionData.Row R.A)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed m) (x : Fˣ) :
    ThetaExpansion.SignedExpansion.exteriorDigitCoefficient R C m x =
      ThetaBranch.exteriorCoefficient R.A R.probe.allowed R.σ (Characters.psi R) m D x := by
  rw [actual_product_average]
  simp_rw [local_average R C m x]
  unfold ThetaBranch.exteriorCoefficient
  rw [split_product (exteriorRows R m) _
    (exteriorLocalFactor_finite R.A R.probe.allowed R.σ (Characters.psi R) m D x), prod_exteriorRows]
  congr 1
  · apply Finset.prod_congr rfl
    intro p _
    unfold ThetaBranch.exteriorLocalFactor
    rw [← row_support R m D, if_pos p.property]
  · apply finprod_congr
    intro p
    by_cases hp : p ∈ exteriorRows R m
    · simp [hp]
    · rw [if_neg hp, if_neg hp]
      unfold ThetaBranch.exteriorLocalFactor
      rw [← row_support R m D, if_neg (fun h => hp ((mem_exteriorRows R m p).mpr h))]

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.SignedExteriorCoefficients
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion.SignedExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem exterior_digit_coefficient {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (m : ThetaReflectionData.Row R.A)
    (D : ThetaBranch.RowFactorization R.A R.probe.allowed m) (x : Fˣ) :
    (∀ d, Function.HasFiniteMulSupport (exteriorDigitFactor R C m x d)) ∧
    exteriorDigitCoefficient R C m x =
      ThetaBranch.exteriorCoefficient R.A R.probe.allowed R.σ (Characters.psi R) m D x := by
  exact ⟨fun d => DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits.finite_support R C m x d,
    DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits.coefficient_exact R C m D x⟩

end DedekindZetaZeroFree.ThetaExpansion.SignedExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ReflectedSheetClasses
section






set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma packet_branch_rational {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (x : Fˣ) :
    P.branch v (R.A.diagonal x) = Characters.L R v x := by
  rw [P.branch_global]
  have h := (Characters.compatible R).2 (R.probe.unitReps.representative v) x
  rw [R.probe.unitReps.represents] at h
  exact h.symm

lemma correction_pairing_eq (κ τ : R.A.V) :
    R.probe.correction.H κ τ = (R.A.H_S6 κ τ : Fˣ) := by
  induction κ using QuotientGroup.induction_on with
  | H x =>
    induction τ using QuotientGroup.induction_on with
    | H y =>
      exact (R.probe.correction.H_actual x y).trans
        (congrArg (fun z : rootsOfUnity 6 F => (z : Fˣ))
          (R.A.H_S6_on_representatives x y)).symm

lemma rational_gamma_class (γ : ThetaReflectionData.rationalGamma R.A) :
    QuotientGroup.mk' R.A.sixthPowers (R.A.diagonal γ.val) = 1 :=
  ThetaReflectionData.rationalGamma_le_class_ker R.A γ.property

lemma packet_branch_gamma {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (γ : ThetaReflectionData.rationalGamma R.A) :
    P.branch v (R.A.diagonal γ.val) = 1 := by
  rw [P.branch_global]
  have hunit : γ.val ∈ R.A.U := by
    obtain ⟨u, hu, he⟩ := Subgroup.mem_map.mp γ.property
    rw [← he]
    exact R.A.U.pow_mem hu 6
  have hθ := R.probe.correction.theta_unit ⟨γ.val, hunit⟩
  have hH : R.A.H_S (R.A.diagonal (R.probe.unitReps.representative v).val)
      (R.A.diagonal γ.val) = 1 := by
    rw [← R.A.H_S6_on_representatives, rational_gamma_class, map_one]
  simp only [SArithmeticData.correctionLS, hθ, hH, OneMemClass.coe_one,
    Units.val_one, map_one, Circle.coe_one, mul_one]

lemma packet_branch_ne_zero {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (y : R.A.G) : P.branch v y ≠ 0 := by
  have h : P.branch v y * P.branch v y⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  exact fun hz => by rw [hz, zero_mul] at h; exact zero_ne_one h

lemma frequencyClass_out (ξ : ThetaReflectionData.Frequency R.A) :
    ThetaReflectionData.rationalClass R.A (Quotient.out ξ) =
      ThetaReflectionData.frequencyClass R.A ξ := by
  simpa only [ThetaReflectionData.frequencyClass_mk] using
    congrArg (ThetaReflectionData.frequencyClass R.A) (Quotient.out_eq ξ)

lemma frequencyNorm_out (ξ : ThetaReflectionData.Frequency R.A) :
    R.A.norm (R.A.diagonal (Quotient.out ξ)) =
      ThetaReflectionData.frequencyNorm R.A ξ := by
  simpa only [ThetaReflectionData.frequencyNorm_mk] using
    congrArg (ThetaReflectionData.frequencyNorm R.A) (Quotient.out_eq ξ)

def reverseSheetWord {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (P : Packet R Q) (v : R.A.UnitQuotient) (x : Fˣ)
    (γ : ThetaReflectionData.rationalGamma R.A) (y : R.A.G) : ℂ :=
  (if QuotientGroup.mk' R.A.sixthPowers y ∈ R.probe.correction.B then 1 else 0) *
    (P.branch v y)⁻¹ *
    (R.σ ((R.probe.correction.H
      (QuotientGroup.mk' R.A.sixthPowers (R.A.diagonal (γ.val * x)))
      (QuotientGroup.mk' R.A.sixthPowers y⁻¹) : Fˣ) : F) ^ 2)⁻¹ *
    fourier R Q.dq (T.theta v)
      (diagonal R (R.A.diagonal (γ.val * x) / y) *
        KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)

theorem reverseSheetWord_eq {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (P : Packet R Q) (v : R.A.UnitQuotient) (x : Fˣ)
    (γ : ThetaReflectionData.rationalGamma R.A) (y : R.A.G) :
    reverseSheetWord R T P v x γ y = (Characters.L R v x)⁻¹ *
      T.sheetIntegrand P v (ThetaReflectionData.rationalClass R.A x)
        (R.A.diagonal (γ.val * x) / y) := by
  let k : R.A.G →* R.A.V := QuotientGroup.mk' R.A.sixthPowers
  let a := R.A.diagonal x
  let z := R.A.diagonal (γ.val * x) / y
  have hz : z = R.A.diagonal γ.val * a / y := by
    dsimp [z, a]; rw [map_mul]
  have hkγ : k (R.A.diagonal γ.val) = 1 := rational_gamma_class R γ
  have hkz : k z = k a / k y := by
    rw [hz, map_div, map_mul, hkγ]
    exact congrArg (fun b : R.A.V => b / k y) (one_mul (k a))
  have hka : k (R.A.diagonal (γ.val * x)) = k a := by
    rw [map_mul R.A.diagonal, map_mul k, hkγ]
    exact one_mul (k a)
  have hmask : (if k y ∈ R.probe.correction.B then (1 : ℂ) else 0) =
      (if k a * (k z)⁻¹ ∈ R.probe.correction.B then 1 else 0) := by
    have he : k a * (k z)⁻¹ = k y := by
      rw [hkz, inv_div (k a) (k y)]
      change k a * (k y / k a) = k y
      rw [div_eq_mul_inv, mul_left_comm (k a) (k y), mul_inv_cancel, mul_one]
    rw [he]
  have hpair : R.probe.correction.H (k (R.A.diagonal (γ.val * x))) (k y⁻¹) =
      R.probe.correction.H (k a) (k z) := by
    rw [hka, correction_pairing_eq, correction_pairing_eq, map_inv k, hkz,
      map_div, R.A.H_S6_alternating, one_div, map_inv]
  have hbranch : (P.branch v y)⁻¹ = (P.branch v a)⁻¹ * P.branch v z := by
    rw [hz, map_div, map_mul, packet_branch_gamma, one_mul, div_eq_mul_inv,
      ← mul_assoc, inv_mul_cancel₀ (packet_branch_ne_zero R P v a), one_mul]
  unfold reverseSheetWord Realization.sheetIntegrand
  change (if k y ∈ R.probe.correction.B then (1 : ℂ) else 0) * (P.branch v y)⁻¹ *
    (R.σ ((R.probe.correction.H (k (R.A.diagonal (γ.val * x))) (k y⁻¹) : Fˣ) : F) ^ 2)⁻¹ *
    fourier R Q.dq (T.theta v) (diagonal R z * _) = _
  rw [hmask, hpair, hbranch, show P.branch v a = Characters.L R v x from
    packet_branch_rational R P v x]
  change _ = (Characters.L R v x)⁻¹ *
    ((if k a * (k z)⁻¹ ∈ R.probe.correction.B then 1 else 0) *
      (R.σ ((R.probe.correction.H (k a) (k z) : Fˣ) : F) ^ 2)⁻¹ *
      P.branch v z * fourier R Q.dq (T.theta v) (diagonal R z * _))
  ring

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.FrequencyTerm
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion.SignedExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def actualReflectedTerm {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (Z : ℝ)
    (ξ : ThetaReflectionData.Frequency R.A) : ℂ :=
  exteriorDigitCoefficient R C m (Quotient.out ξ) *
    (Characters.L R v (Quotient.out ξ))⁻¹ *
      C.realization.H C.packet v (ThetaReflectionData.frequencyClass R.A ξ)
        (Z * ThetaReflectionData.frequencyNorm R.A ξ)

end DedekindZetaZeroFree.ThetaExpansion.SignedExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ReflectedOrbitSmoothing
section







set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def gammaEquiv : ThetaReflectionData.rationalGamma R.A ≃* R.A.Gamma1 :=
  MulEquiv.ofBijective
    ({ toFun := fun γ => ⟨⟨R.A.diagonal γ.val, R.A.Gamma_le_G1
          (Subgroup.mem_map.mpr ⟨γ.val, γ.property, rfl⟩)⟩,
          Subgroup.mem_map.mpr ⟨γ.val, γ.property, rfl⟩⟩
       map_one' := by apply Subtype.ext; apply Subtype.ext; exact map_one _
       map_mul' := by intro x y; apply Subtype.ext; apply Subtype.ext; exact map_mul _ _ _ } :
      ThetaReflectionData.rationalGamma R.A →* R.A.Gamma1)
    (by
      constructor
      · intro x y h
        apply Subtype.ext
        apply Units.ext
        let w : InfinitePlace F := Classical.choice inferInstance
        have hw := congrArg (fun γ : R.A.Gamma1 => (γ.val.val.1 w : w.Completion)) h
        exact (algebraMap F w.Completion).injective hw
      · intro γ
        obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp γ.property
        refine ⟨⟨a, ha⟩, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        exact he)

@[simp] lemma gammaEquiv_val (γ : ThetaReflectionData.rationalGamma R.A) :
    (gammaEquiv R γ).val.val = R.A.diagonal γ.val := rfl

lemma uniform_sheet_integrable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (κ : R.A.V) (x : PositiveAxis) :
    letI : MeasurableSpace R.A.G1 := borel _;
    Integrable (fun y : R.A.G1 => C.realization.sheetIntegrand C.packet v κ
      (y.val * R.A.radialSection x.val x.property)) R.probe.domain.measure := by
  letI : MeasurableSpace R.A.G1 := borel _
  have h := C.profiles.absolute_sheet_jets v κ 0 (by omega) x.val x.property
  simpa only [iteratedDeriv_zero, Real.exp_log x.property] using h

lemma complex_integrable_uniform_iff (N : TraceHaarTransport R) (w : InfinitePlace F)
    (x : PositiveAxis) (f : R.A.G → ℂ) :
    Integrable (fun z : R.A.G1 => f (normSection R.A w x * z.val)) (GaussianSmoothing.probeHaar R) ↔
      Integrable (fun z : R.A.G1 => f (z.val * R.A.radialSection x.val x.property))
        (GaussianSmoothing.probeHaar R) := by
  letI := GaussianSmoothing.probeHaar_isHaar R
  let q := GaussianSmoothing.sectionRatio R.A w x
  have h (z : R.A.G1) : normSection R.A w x * z.val =
      (q * z).val * R.A.radialSection x.val x.property := by
    change _ = (normSection R.A w x / R.A.radialSection x.val x.property * z.val) * _
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  simp_rw [h]
  exact (measurePreserving_mul_left (GaussianSmoothing.probeHaar R) q).integrable_comp_emb
    (Homeomorph.mulLeft q).measurableEmbedding
    (g := fun z : R.A.G1 => f (z.val * R.A.radialSection x.val x.property))

lemma complex_integral_uniform_eq (N : TraceHaarTransport R) (w : InfinitePlace F)
    (x : PositiveAxis) (f : R.A.G → ℂ)
    (hf : Integrable (fun z : R.A.G1 => f (z.val * R.A.radialSection x.val x.property))
      (GaussianSmoothing.probeHaar R)) :
    (∫ z : R.A.G1, f (normSection R.A w x * z.val) ∂GaussianSmoothing.probeHaar R) =
      ∫ z : R.A.G1, f (z.val * R.A.radialSection x.val x.property) ∂GaussianSmoothing.probeHaar R := by
  have he (z : R.A.G1) : normSection R.A w x * z.val =
      z.val * (GaussianSmoothing.sectionRatio R.A w x).val * R.A.radialSection x.val x.property := by
    change _ = z.val * (normSection R.A w x / R.A.radialSection x.val x.property) * _
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  simp_rw [he]
  rw [GaussianSmoothing.probeHaar_integral, GaussianSmoothing.probeHaar_integral]
  exact N.section_independent x (GaussianSmoothing.sectionRatio R.A w x) f
    ((GaussianSmoothing.probeHaar_integrable _).mp hf)

lemma selected_sheet_integrable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (κ : R.A.V) (x : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    Integrable (fun y : Sheet R.A x => C.realization.sheetIntegrand C.packet v κ y.val)
      (sheetHaar R.A C.packet.v₀ C.transport.groupHaar x) := by
  letI := C.transport.groupHaar_isHaar
  have hu := (GaussianSmoothing.probeHaar_integrable _).mpr (uniform_sheet_integrable R C v κ x)
  have ht := (complex_integrable_uniform_iff R C.transport C.packet.v₀ x _).mpr hu
  rw [sheetHaar, GaussianSmoothing.kernelHaar_eq_probe]
  exact (sheetTranslation R.A C.packet.v₀ x).toMeasurableEquiv.measurableEmbedding.integrable_map_iff.mpr ht

lemma selected_sheet_integral {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (κ : R.A.V) (x : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    (∫ y : Sheet R.A x, C.realization.sheetIntegrand C.packet v κ y.val
      ∂sheetHaar R.A C.packet.v₀ C.transport.groupHaar x) =
      C.realization.sheet C.packet v κ x := by
  letI := C.transport.groupHaar_isHaar
  rw [sheetHaar, GaussianSmoothing.kernelHaar_eq_probe,
    integral_map (sheetTranslation R.A C.packet.v₀ x).measurable.aemeasurable]
  · change (∫ z : R.A.G1, C.realization.sheetIntegrand C.packet v κ
      (normSection R.A C.packet.v₀ x * z.val) ∂GaussianSmoothing.probeHaar R) = _
    rw [complex_integral_uniform_eq R C.transport C.packet.v₀ x _
      ((GaussianSmoothing.probeHaar_integrable _).mpr (uniform_sheet_integrable R C v κ x)),
      GaussianSmoothing.probeHaar_integral]
    rfl
  · have h := (selected_sheet_integrable R C v κ x).aestronglyMeasurable
    simpa only [sheetHaar, GaussianSmoothing.kernelHaar_eq_probe] using h

theorem reverse_sheet_orbit {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (x : Fˣ) (l : PositiveAxis)
    (Ω : Set (Sheet R.A l))
    (hΩ : letI := C.transport.groupHaar_isHaar;
      IsFundamentalDomain R.A.Gamma1 Ω (sheetHaar R.A C.packet.v₀ C.transport.groupHaar l)) :
    letI := C.transport.groupHaar_isHaar;
    Summable (fun γ : ThetaReflectionData.rationalGamma R.A => ∫ y in Ω,
      ‖reverseSheetWord R C.realization C.packet v x γ y.val‖
        ∂sheetHaar R.A C.packet.v₀ C.transport.groupHaar l) ∧
    (∑' γ : ThetaReflectionData.rationalGamma R.A, ∫ y in Ω,
      reverseSheetWord R C.realization C.packet v x γ y.val
        ∂sheetHaar R.A C.packet.v₀ C.transport.groupHaar l) =
      (Characters.L R v x)⁻¹ * C.realization.sheet C.packet v
        (ThetaReflectionData.rationalClass R.A x) (q R.A x / l) := by
  letI := C.transport.groupHaar_isHaar
  let f : R.A.G → ℂ := fun z => (Characters.L R v x)⁻¹ *
    C.realization.sheetIntegrand C.packet v (ThetaReflectionData.rationalClass R.A x) z
  have hf : Integrable (fun y : Sheet R.A (q R.A x / l) => f y.val)
      (sheetHaar R.A C.packet.v₀ C.transport.groupHaar (q R.A x / l)) :=
    (selected_sheet_integrable R C v _ _).const_mul _
  have he (γ : ThetaReflectionData.rationalGamma R.A) (y : Sheet R.A l) :
      reverseSheetWord R C.realization C.packet v x γ y.val =
        f ((gammaEquiv R γ).val.val * R.A.diagonal x / y.val) := by
    rw [reverseSheetWord_eq, gammaEquiv_val, ← map_mul]
  have hi := integral_div_unfold R.A C.packet.v₀ C.transport.groupHaar x l Ω hΩ f hf
  have ha := integral_div_unfold R.A C.packet.v₀ C.transport.groupHaar x l Ω hΩ
    (fun y => (‖f y‖ : ℂ)) (Complex.ofRealCLM.integrable_comp hf.norm)
  have hn := ha.1.map Complex.reCLM Complex.reCLM.continuous
  simp only [integral_complex_ofReal, Function.comp_def, Complex.reCLM_apply,
    Complex.ofReal_re] at hn
  refine ⟨?_, ?_⟩
  · have h := hn.comp_injective (gammaEquiv R).injective
    simpa only [Function.comp_def, he] using h
  · simp_rw [he]
    have hsum := (gammaEquiv R).toEquiv.tsum_eq (fun γ : R.A.Gamma1 =>
      ∫ y in Ω, f (γ.val.val * R.A.diagonal x / y.val)
        ∂sheetHaar R.A C.packet.v₀ C.transport.groupHaar l)
    refine hsum.trans (hi.2.trans ?_)
    dsimp [f]
    rw [integral_const_mul, selected_sheet_integral]

theorem reverse_sheet_smoothing {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (ξ : ThetaReflectionData.Frequency R.A)
    (Z : ℝ) (hZ : 0 < Z) :
    Integrable (fun t : PositiveAxis => C.packet.kernel t.val *
      C.realization.sheet C.packet v (ThetaReflectionData.frequencyClass R.A ξ)
        ⟨Z * ThetaReflectionData.frequencyNorm R.A ξ / t.val,
          div_pos (mul_pos hZ (ThetaReflectionData.frequencyNorm_pos R.A ξ)) t.property⟩) positiveHaar ∧
    (∫ t : PositiveAxis, C.packet.kernel t.val *
      C.realization.sheet C.packet v (ThetaReflectionData.frequencyClass R.A ξ)
        ⟨Z * ThetaReflectionData.frequencyNorm R.A ξ / t.val,
          div_pos (mul_pos hZ (ThetaReflectionData.frequencyNorm_pos R.A ξ)) t.property⟩ ∂positiveHaar) =
      C.realization.H C.packet v (ThetaReflectionData.frequencyClass R.A ξ)
        (Z * ThetaReflectionData.frequencyNorm R.A ξ) := by
  have hx := mul_pos hZ (ThetaReflectionData.frequencyNorm_pos R.A ξ)
  have hi := C.profiles.absolute_smoothing_jets v (ThetaReflectionData.frequencyClass R.A ξ)
    0 (by omega) _ hx
  refine ⟨?_, ?_⟩
  · simpa only [iteratedDeriv_zero, Real.exp_log hx] using hi
  · rw [Realization.H, dif_pos hx]

theorem reverse_sheet_word_integrable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (x : Fˣ) (γ : ThetaReflectionData.rationalGamma R.A)
    (l : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    Integrable (fun y : Sheet R.A l => reverseSheetWord R C.realization C.packet v x γ y.val)
      (sheetHaar R.A C.packet.v₀ C.transport.groupHaar l) := by
  letI := C.transport.groupHaar_isHaar
  let a := γ.val * x
  let f : R.A.G → ℂ := fun z => (Characters.L R v x)⁻¹ *
    C.realization.sheetIntegrand C.packet v (ThetaReflectionData.rationalClass R.A x) z
  have hf : Integrable (fun y : Sheet R.A (q R.A a / l) => f y.val)
      (sheetHaar R.A C.packet.v₀ C.transport.groupHaar (q R.A a / l)) :=
    (selected_sheet_integrable R C v _ _).const_mul _
  have hp := sheetDiv_measurePreserving R.A C.packet.v₀ C.transport.groupHaar a l
  have hi := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  simpa only [Function.comp_def, sheetDiv_val, f, a, reverseSheetWord_eq] using hi

lemma reflected_scale (ξ : ThetaReflectionData.Frequency R.A) (Z : ℝ) (hZ : 0 < Z)
    (t : PositiveAxis) :
    q R.A (Quotient.out ξ) / ⟨t.val / Z, div_pos t.property hZ⟩ =
      (⟨Z * ThetaReflectionData.frequencyNorm R.A ξ / t.val,
        div_pos (mul_pos hZ (ThetaReflectionData.frequencyNorm_pos R.A ξ)) t.property⟩ : PositiveAxis) := by
  apply Subtype.ext
  change R.A.norm (R.A.diagonal (Quotient.out ξ)) / (t.val / Z) = _
  rw [frequencyNorm_out]
  field_simp

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.AbsoluteOrbitRegrouping
section








noncomputable section
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def groupedOrbitTerm {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (ξ : ThetaReflectionData.Frequency R.A) : ℂ :=
  ∑' γ : ThetaReflectionData.rationalGamma R.A, orbitTerm R C v m b Z hZ (ξ, γ)

theorem orbit_fiber_norm_summable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ) (hZ : 0 < Z)
    (ξ : ThetaReflectionData.Frequency R.A) :
    Summable (fun γ : ThetaReflectionData.rationalGamma R.A =>
      ‖orbitTerm R C v m b Z hZ (ξ, γ)‖) :=
  ((hx v m b Z hZ).2.2.1).prod_factor ξ

theorem groupedOrbitTerm_norm_summable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun ξ => ‖groupedOrbitTerm R C v m b Z hZ ξ‖) := by
  have hn := (hx v m b Z hZ).2.2.1
  have hg := hn.prod
  exact hg.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ξ =>
    norm_tsum_le_tsum_norm (orbit_fiber_norm_summable R C hx v m b Z hZ ξ))

theorem groupedOrbitTerm_hasSum {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ) (hZ : 0 < Z) :
    HasSum (groupedOrbitTerm R C v m b Z hZ)
      (∑' i : OrbitIndex R, orbitTerm R C v m b Z hZ i) := by
  have hn := (hx v m b Z hZ).2.2.1
  have hg := groupedOrbitTerm_norm_summable R C hx v m b Z hZ
  convert hg.of_norm.hasSum using 1
  exact hn.of_norm.tsum_prod

theorem reverse_orbit_evaluation_of_fiber_identity {N : TraceHaarTransport R}
    (C : JointUpperVanishingSources R N) (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (Z : ℝ) (hZ : 0 < Z)
    (heval : ∀ ξ, actualReflectedTerm R C v m Z ξ =
      groupedOrbitTerm R C v m false Z hZ ξ) :
    Summable (fun ξ => ‖actualReflectedTerm R C v m Z ξ‖) ∧
      HasSum (actualReflectedTerm R C v m Z)
        (∑' i : OrbitIndex R, orbitTerm R C v m false Z hZ i) := by
  have he : actualReflectedTerm R C v m Z = groupedOrbitTerm R C v m false Z hZ :=
    funext heval
  rw [he]
  exact ⟨groupedOrbitTerm_norm_summable R C hx v m false Z hZ,
    groupedOrbitTerm_hasSum R C hx v m false Z hZ⟩

theorem exterior_sheet_smoothing {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (ξ : ThetaReflectionData.Frequency R.A) (Z : ℝ) (hZ : 0 < Z) :
    Integrable (fun t : PositiveAxis => C.packet.kernel t.val *
      (exteriorDigitCoefficient R C m (Quotient.out ξ) * (Characters.L R v (Quotient.out ξ))⁻¹ *
        C.realization.sheet C.packet v (ThetaReflectionData.frequencyClass R.A ξ)
          (q R.A (Quotient.out ξ) / ⟨t.val / Z, div_pos t.property hZ⟩))) positiveHaar ∧
    (∫ t : PositiveAxis, C.packet.kernel t.val *
      (exteriorDigitCoefficient R C m (Quotient.out ξ) * (Characters.L R v (Quotient.out ξ))⁻¹ *
        C.realization.sheet C.packet v (ThetaReflectionData.frequencyClass R.A ξ)
          (q R.A (Quotient.out ξ) / ⟨t.val / Z, div_pos t.property hZ⟩)) ∂positiveHaar) =
      actualReflectedTerm R C v m Z ξ := by
  have hi := reverse_sheet_smoothing R C v ξ Z hZ
  have he (t : PositiveAxis) : C.packet.kernel t.val *
      (exteriorDigitCoefficient R C m (Quotient.out ξ) * (Characters.L R v (Quotient.out ξ))⁻¹ *
        C.realization.sheet C.packet v (ThetaReflectionData.frequencyClass R.A ξ)
          (q R.A (Quotient.out ξ) / ⟨t.val / Z, div_pos t.property hZ⟩)) =
      (exteriorDigitCoefficient R C m (Quotient.out ξ) * (Characters.L R v (Quotient.out ξ))⁻¹) *
        (C.packet.kernel t.val * C.realization.sheet C.packet v
          (ThetaReflectionData.frequencyClass R.A ξ)
          ⟨Z * ThetaReflectionData.frequencyNorm R.A ξ / t.val,
            div_pos (mul_pos hZ (ThetaReflectionData.frequencyNorm_pos R.A ξ)) t.property⟩) := by
    rw [reflected_scale R ξ Z hZ t]
    ring
  simp_rw [he]
  exact ⟨hi.1.const_mul _, by rw [integral_const_mul, hi.2]; rfl⟩

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.AbsoluteOrbitSmoothing
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma branch_norm {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (y : R.A.G) : ‖P.branch v y‖ = 1 := by
  rw [P.branch_global, norm_mul, Circle.norm_coe, one_mul]
  apply Complex.norm_eq_one_of_pow_eq_one (n := 6) _ (by decide)
  rw [← map_pow]
  have h := congrArg (fun u : Fˣ => (u : F))
    (R.A.H_S (R.A.diagonal (R.probe.unitReps.representative v).val) y).property
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, map_one] using congrArg R.σ h

lemma smoothing_orbitSheet_norm_le {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (i : OrbitIndex R) (l : PositiveAxis) (z : Sheet R.A l) (k : ℂ) :
    ‖k * orbitSheet R C v m b i l z‖ ≤
      ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
        ‖k * digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
          (signedArgument R m b z.val d)‖ := by
  unfold orbitSheet
  split_ifs
  · simp only [one_mul, norm_mul, norm_inv, branch_norm R C.packet, inv_one, one_mul]
    calc
      _ ≤ ‖k‖ * ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
          ‖digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
            (signedArgument R m b z.val d)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ = _ := by simp only [Finset.mul_sum, norm_mul, mul_assoc]
  · simp only [zero_mul, mul_zero, norm_zero]
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

def orbitMass {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (i : OrbitIndex R) (t : PositiveAxis) : ℝ := by
  letI := C.transport.groupHaar_isHaar
  exact ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
    ∫ z : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩,
      ‖C.packet.kernel t.val * digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
        (signedArgument R m b z.val d)‖
      ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar ⟨t.val / Z, div_pos t.property hZ⟩

lemma orbitMass_integrable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (i : OrbitIndex R) :
    Integrable (orbitMass R C v m b Z hZ i) positiveHaar := by
  letI := C.transport.groupHaar_isHaar
  exact integrable_finsetSum _ (fun d _ => C.absolute.orbit_smoothing_integrable v m b Z hZ i d)

lemma orbitMass_integral_summable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun i : OrbitIndex R => ∫ t, orbitMass R C v m b Z hZ i t ∂positiveHaar) := by
  letI := C.transport.groupHaar_isHaar
  have he (i : OrbitIndex R) : (∫ t, orbitMass R C v m b Z hZ i t ∂positiveHaar) =
      ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
        ∫ t : PositiveAxis, ∫ z : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩,
          ‖C.packet.kernel t.val * digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
            (signedArgument R m b z.val d)‖
          ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar ⟨t.val / Z, div_pos t.property hZ⟩
          ∂positiveHaar := by
    unfold orbitMass
    exact integral_finsetSum _ (fun d _ => C.absolute.orbit_smoothing_integrable v m b Z hZ i d)
  simp_rw [he]
  exact C.absolute.orbit_pregrouping v m b Z hZ

lemma smoothed_orbit_norm_le {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ) (hZ : 0 < Z)
    (i : OrbitIndex R) (t : PositiveAxis) :
    ‖C.packet.kernel t.val * orbitIntegral R C v m b i ⟨t.val / Z, div_pos t.property hZ⟩‖ ≤
      orbitMass R C v m b Z hZ i t := by
  letI := C.transport.groupHaar_isHaar
  let l : PositiveAxis := ⟨t.val / Z, div_pos t.property hZ⟩
  let μ := pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l
  have hi := ((hx v m b Z hZ).1 i l).const_mul (C.packet.kernel t.val)
  have hd (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
      Integrable (fun z : Sheet R.A l =>
        ‖C.packet.kernel t.val * digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
          (signedArgument R m b z.val d)‖) μ := by
    simpa only [norm_mul, mul_assoc] using
      (C.absolute.orbit_sheet_integrable v m b i d l).const_mul ‖C.packet.kernel t.val‖
  change ‖C.packet.kernel t.val * ∫ z, orbitSheet R C v m b i l z ∂μ‖ ≤ _
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm := integral_mono hi.norm (integrable_finsetSum _ (fun d _ => hd d))
    (fun z => smoothing_orbitSheet_norm_le R C v m b i l z (C.packet.kernel t.val))
  exact hm.trans_eq (integral_finsetSum _ (fun d _ => hd d))

theorem smoothed_orbit_integral_norm_summable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun i : OrbitIndex R => ∫ t : PositiveAxis,
      ‖C.packet.kernel t.val * orbitIntegral R C v m b i ⟨t.val / Z, div_pos t.property hZ⟩‖
      ∂positiveHaar) := by
  apply (orbitMass_integral_summable R C v m b Z hZ).of_nonneg_of_le
  · intro i
    exact integral_nonneg (fun _ => norm_nonneg _)
  · intro i
    exact integral_mono ((hx v m b Z hZ).2.1 i).norm
      (orbitMass_integrable R C v m b Z hZ i)
      (smoothed_orbit_norm_le R C hx v m b Z hZ i)

theorem groupedOrbitTerm_eq_integral {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ) (hZ : 0 < Z)
    (ξ : ThetaReflectionData.Frequency R.A) :
    groupedOrbitTerm R C v m b Z hZ ξ =
      ∫ t : PositiveAxis, C.packet.kernel t.val *
        (∑' γ : ThetaReflectionData.rationalGamma R.A,
          orbitIntegral R C v m b (ξ, γ) ⟨t.val / Z, div_pos t.property hZ⟩) ∂positiveHaar := by
  letI : Countable F := (Module.finBasis ℚ F).repr.injective.countable
  letI : Countable Fˣ := Units.val_injective.countable
  have hs := (smoothed_orbit_integral_norm_summable R C hx v m b Z hZ).prod_factor ξ
  have hi := integral_tsum_of_summable_integral_norm
    (fun γ => (hx v m b Z hZ).2.1 (ξ, γ)) hs
  change (∑' γ : ThetaReflectionData.rationalGamma R.A,
    ∫ t : PositiveAxis, C.packet.kernel t.val *
      orbitIntegral R C v m b (ξ, γ) ⟨t.val / Z, div_pos t.property hZ⟩ ∂positiveHaar) = _
  simpa only [tsum_mul_left] using hi

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ReflectedEvaluationFromExtraction
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem reverse_sheet_pregrouping {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (x : Fˣ) (l : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    Summable (fun γ : ThetaReflectionData.rationalGamma R.A =>
      ∫ y : Sheet R.A l, ‖reverseSheetWord R C.realization C.packet v x γ y.val‖
        ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l) ∧
    (∑' γ : ThetaReflectionData.rationalGamma R.A,
      ∫ y : Sheet R.A l, reverseSheetWord R C.realization C.packet v x γ y.val
        ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l) =
      (Characters.L R v x)⁻¹ * C.realization.sheet C.packet v
        (ThetaReflectionData.rationalClass R.A x) (q R.A x / l) := by
  letI := C.transport.groupHaar_isHaar
  exact reverse_sheet_orbit R C v x l (pregroupingSheet R.A C.packet.v₀ l)
    (pregroupingSheet_fundamental R.A C.packet.v₀ C.transport.groupHaar l)

theorem exterior_sheet_pregrouping {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (ξ : ThetaReflectionData.Frequency R.A) (l : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    (∀ γ : ThetaReflectionData.rationalGamma R.A, Integrable
      (fun y : Sheet R.A l => exteriorDigitCoefficient R C m (Quotient.out ξ) *
        reverseSheetWord R C.realization C.packet v (Quotient.out ξ) γ y.val)
      (pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l)) ∧
    Summable (fun γ : ThetaReflectionData.rationalGamma R.A =>
      ∫ y : Sheet R.A l, ‖exteriorDigitCoefficient R C m (Quotient.out ξ) *
        reverseSheetWord R C.realization C.packet v (Quotient.out ξ) γ y.val‖
        ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l) ∧
    (∑' γ : ThetaReflectionData.rationalGamma R.A,
      ∫ y : Sheet R.A l, exteriorDigitCoefficient R C m (Quotient.out ξ) *
        reverseSheetWord R C.realization C.packet v (Quotient.out ξ) γ y.val
        ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l) =
      exteriorDigitCoefficient R C m (Quotient.out ξ) * (Characters.L R v (Quotient.out ξ))⁻¹ *
        C.realization.sheet C.packet v (ThetaReflectionData.frequencyClass R.A ξ)
          (q R.A (Quotient.out ξ) / l) := by
  letI := C.transport.groupHaar_isHaar
  have h := reverse_sheet_pregrouping R C v (Quotient.out ξ) l
  refine ⟨?_, ?_, ?_⟩
  · intro γ
    exact ((reverse_sheet_word_integrable R C v (Quotient.out ξ) γ l).restrict).const_mul _
  · simp only [norm_mul, integral_const_mul]
    exact h.1.mul_left _
  · simp only [integral_const_mul, tsum_mul_left]
    rw [h.2, frequencyClass_out R ξ, mul_assoc]

theorem orbitIntegral_fiber_eq_of_extraction {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (Z : ℝ) (hZ : 0 < Z)
    (ξ : ThetaReflectionData.Frequency R.A) (l : PositiveAxis)
    (hextract : letI := C.transport.groupHaar_isHaar;
      ∀ γ : ThetaReflectionData.rationalGamma R.A,
        orbitSheet R C v m false (ξ, γ) l =ᵐ[
          pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l]
          (fun y => exteriorDigitCoefficient R C m (Quotient.out ξ) *
            reverseSheetWord R C.realization C.packet v (Quotient.out ξ) γ y.val)) :
    Summable (fun γ : ThetaReflectionData.rationalGamma R.A =>
      ‖orbitIntegral R C v m false (ξ, γ) l‖) ∧
    (∑' γ : ThetaReflectionData.rationalGamma R.A, orbitIntegral R C v m false (ξ, γ) l) =
      exteriorDigitCoefficient R C m (Quotient.out ξ) * (Characters.L R v (Quotient.out ξ))⁻¹ *
        C.realization.sheet C.packet v (ThetaReflectionData.frequencyClass R.A ξ)
          (q R.A (Quotient.out ξ) / l) := by
  letI := C.transport.groupHaar_isHaar
  have hs := exterior_sheet_pregrouping R C v m ξ l
  have he (γ : ThetaReflectionData.rationalGamma R.A) :
      orbitIntegral R C v m false (ξ, γ) l =
        ∫ y : Sheet R.A l, exteriorDigitCoefficient R C m (Quotient.out ξ) *
          reverseSheetWord R C.realization C.packet v (Quotient.out ξ) γ y.val
          ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l := by
    have hi := (hx v m false Z hZ).1 (ξ, γ) l
    have hj := hs.1 γ
    exact integral_congr_ae (hextract γ)
  simp_rw [he]
  exact ⟨hs.2.1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _),
    hs.2.2⟩

theorem reverse_orbit_evaluation_of_pointwise_extraction {N : TraceHaarTransport R}
    (C : JointUpperVanishingSources R N) (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (Z : ℝ) (hZ : 0 < Z)
    (hextract : letI := C.transport.groupHaar_isHaar;
      ∀ (ξ : ThetaReflectionData.Frequency R.A) (γ : ThetaReflectionData.rationalGamma R.A)
        (l : PositiveAxis), orbitSheet R C v m false (ξ, γ) l =ᵐ[
          pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l]
          (fun y => exteriorDigitCoefficient R C m (Quotient.out ξ) *
            reverseSheetWord R C.realization C.packet v (Quotient.out ξ) γ y.val)) :
    Summable (fun ξ => ‖actualReflectedTerm R C v m Z ξ‖) ∧
    HasSum (actualReflectedTerm R C v m Z)
      (∑' i : OrbitIndex R, orbitTerm R C v m false Z hZ i) := by
  apply reverse_orbit_evaluation_of_fiber_identity R C hx v m Z hZ
  intro ξ
  rw [groupedOrbitTerm_eq_integral R C hx v m false Z hZ ξ]
  have hs := exterior_sheet_smoothing R C v m ξ Z hZ
  refine hs.2.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with t
  rw [(orbitIntegral_fiber_eq_of_extraction R C hx v m Z hZ ξ
    ⟨t.val / Z, div_pos t.property hZ⟩ (fun γ => hextract ξ γ _)).2]

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.BoundaryPairings.FiniteSumBound
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance ResidualFiniteBoundaryBoundMeasurable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance ResidualFiniteBoundaryBoundBorel (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

open ResidualWeakEnergy KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge

theorem finiteBoundaryPair_bound (Vnew : Level F ζ hζ)
    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk]
    (f g : KPLiteralRaw.G F ζ hζ → ℂ) (A B : ℝ) (hA : 0 ≤ A)
    (hf : ∀j k, ‖f (KPMsGreenFlux.compactInsertion F ζ hζ k *
      (KPBoundedCuspFrames.actualFiniteRepresentative
        (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew) j).val)‖ ≤ A)
    (hg : ∀j k, ‖∫q : KPAdditiveQuotient F, g (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) *
      (KPMsGreenFlux.compactInsertion F ζ hζ k *
        (KPBoundedCuspFrames.actualFiniteRepresentative
          (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew) j).val))
      ∂KPWildKernelUpperBound.quotientHaar F‖ ≤ B) :
    ‖finiteBoundaryPair R HR HP Vnew dk f g‖ ≤ A * B *
      (nativeDisintegration F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew).beta.real Set.univ := by
  letI := (nativeDisintegration F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew).finite_beta
  unfold finiteBoundaryPair
  apply norm_integral_le_of_norm_le_const
  filter_upwards with ω
  have hi := norm_integral_le_of_norm_le_const (μ:=dk)
    (Filter.Eventually.of_forall (fun k =>
      (by
        rw [norm_mul,norm_star]
        exact mul_le_mul (hf ω.1 k) (hg ω.1 k) (norm_nonneg _) hA :
        ‖f (KPMsGreenFlux.compactInsertion F ζ hζ k *
          (KPBoundedCuspFrames.actualFiniteRepresentative
            (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew) ω.1).val) *
          star (∫q : KPAdditiveQuotient F, g (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) *
            (KPMsGreenFlux.compactInsertion F ζ hζ k *
              (KPBoundedCuspFrames.actualFiniteRepresentative
                (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew) ω.1).val))
            ∂KPWildKernelUpperBound.quotientHaar F)‖ ≤ A*B)))
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using hi

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Cusps.RestrictedSlotPairingBounds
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

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

include N in
theorem restrictedSlot_boundary_pair_bound
    (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
    (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)

    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
    (U : Level F ζ hζ)
    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] :
    ∃orders : Finset ℕ, ∃B : ℝ, 0 < B ∧ ∀v : complexCore,
      ‖LiteralSource.finiteBoundaryPair R HR HP U dk
        (LiteralSource.quotientCoreEvaluator R.A P C (restrictedSlotTensor R.A P C s x w hw v))
        (LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v))‖ ≤
        B * ((orders.sup coreSeminorm) v)^2 := by
  obtain ⟨K,hK,hlift⟩ := ResidualFiniteAnchor.exists_compact_raw_anchors F ζ hζ
    (fun j => (KPBoundedCuspFrames.actualFiniteRepresentative
      (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U) j).val)
  obtain ⟨os,Bs,hBs,hs⟩ := restrictedSlot_source_compact_bound R P C s x w hw K hK
  obtain ⟨ot,Bt,hBt,ht⟩ := restrictedSlot_upper_compact_bound R N P C  s x w hw K hK
  let orders := os ∪ ot
  let mass := (nativeDisintegration F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) U).beta.real Set.univ
  let coeff : ℝ := (Bs:ℝ)*(Bt:ℝ)*mass
  have hmass : 0 ≤ mass := ENNReal.toReal_nonneg
  have hc : 0 ≤ coeff := mul_nonneg (mul_nonneg Bs.coe_nonneg Bt.coe_nonneg) hmass
  refine ⟨orders,coeff+1,by positivity,?_⟩
  intro v
  have hps : (os.sup coreSeminorm) v ≤ (orders.sup coreSeminorm) v :=
    (Finset.sup_mono (f:=coreSeminorm) Finset.subset_union_left) v
  have hpt : (ot.sup coreSeminorm) v ≤ (orders.sup coreSeminorm) v :=
    (Finset.sup_mono (f:=coreSeminorm) Finset.subset_union_right) v
  have hb := LiteralSource.finiteBoundaryPair_bound R HR HP U dk
    (LiteralSource.quotientCoreEvaluator R.A P C (restrictedSlotTensor R.A P C s x w hw v))
    (LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v))
    ((Bs:ℝ)*(orders.sup coreSeminorm) v) ((Bt:ℝ)*(orders.sup coreSeminorm) v)
    (mul_nonneg Bs.coe_nonneg (apply_nonneg _ _))
    (by
      intro j k
      obtain ⟨a,ha,he⟩ := hlift j k
      have hh := hs v a ha
      change ‖LiteralSource.quotientCoreEvaluator R.A P C
        (restrictedSlotTensor R.A P C s x w hw v)
        (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ a))‖ ≤ _ at hh
      rw [he] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hps Bs.coe_nonneg))
    (by
      intro j k
      obtain ⟨a,ha,he⟩ := hlift j k
      have hh := ht v a ha
      rw [he] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hpt Bt.coe_nonneg))
  apply hb.trans
  change (Bs:ℝ)*(orders.sup coreSeminorm) v * ((Bt:ℝ)*(orders.sup coreSeminorm) v) * mass ≤
    (coeff+1)*((orders.sup coreSeminorm) v)^2
  dsimp only [coeff]
  nlinarith [sq_nonneg ((orders.sup coreSeminorm) v)]

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.UniformL2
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

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

include N in
theorem restrictedSlot_uniform_residue_l2
    (D : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (HR : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (HP : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (M : NativeMeasuredSource F ζ hζ HR HP)

    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val) :
    ∃J : Level F ζ hζ, ∃orders : Finset ℕ, ∃B : ℝ, 0<B ∧
      (∀(v : complexCore) g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
        LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) (g*u) =
        LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) g) ∧
      ∀v : complexCore, ∃f : ResidualWeakEnergy.smoothAllWordL2 HR,
        (∀g, f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
          LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) g) ∧
        lpNorm f.val 2 HR.quotientHaar ≤ B*(orders.sup coreSeminorm) v := by
  obtain ⟨J,hs,hx⟩ := restrictedSlot_uniform_source_residue_level R P C s x w hw
  obtain ⟨orders,B,hB,hbound⟩ := restrictedSlot_boundary_pair_bound R N P C HR HP  s x w hw J dk
  refine ⟨J,orders,Real.sqrt B,Real.sqrt_pos.mpr hB,hx,?_⟩
  intro v
  obtain ⟨f,hfx,hpair⟩ := LiteralSource.exists_core_norm_boundary_identity R P C D HR HP M
    N  J dk (restrictedSlotTensor R.A P C s x w hw v) (hs v) (hx v)
  refine ⟨f,hfx,?_⟩
  have hb := hbound v
  rw [←hpair] at hb
  exact ResidualScalarNorm.lpNorm_le_of_pairing_bound f.val (f.property []).2 B
    ((orders.sup coreSeminorm) v) hB.le (apply_nonneg _ _) hb

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.QuotientL2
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

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

include N in
theorem restrictedSlot_quotient_residue_l2
    (D : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (HR : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (HP : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (M : NativeMeasuredSource F ζ hζ HR HP)

    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val) :
    ∃J : Level F ζ hζ, ∃orders : Finset ℕ, ∃B : ℝ, 0<B ∧
      (∀(v : complexCore) g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
        LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) (g*u) =
        LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) g) ∧
      ∀v : complexCore,
        (LiteralSource.coreResidueQuotient R P C (restrictedSlotTensor R.A P C s x w hw v)
          ∈ ResidualWeakEnergy.smoothAllWordL2 HR) ∧
        (∀g, LiteralSource.coreResidueQuotient R P C (restrictedSlotTensor R.A P C s x w hw v)
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
          LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) g) ∧
        lpNorm (LiteralSource.coreResidueQuotient R P C (restrictedSlotTensor R.A P C s x w hw v))
          2 HR.quotientHaar ≤ B*(orders.sup coreSeminorm) v := by
  obtain ⟨J,orders,B,hB,hJ,h⟩ := restrictedSlot_uniform_residue_l2 R N P C D HR HP M  dk s x w hw
  refine ⟨J,orders,B,hB,hJ,?_⟩
  intro v
  obtain ⟨f,hfx,hf⟩ := h v
  have he := LiteralSource.coreResidueQuotient_eq_of_lift R P C _ f.val hfx
  rw [he]
  exact ⟨f.property,hfx,hf⟩

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothGerms.RightWordTaylorSeries
section






noncomputable section
open scoped Classical NumberField Topology ContDiff BigOperators
namespace DedekindZetaZeroFree.SharedSource
open KPGlobalResidualConstruction KPContSectorSmoothFramesSupport
open KPContActualCommonDiskRightHolomorphy
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_smul → smooth_smul

theorem coherentSectionWord_compact_taylor
    (W : ℂ → smoothSections F ζ hζ U R P H)
    (b : ℕ → smoothSections F ζ hζ U R P H) (c : ℂ) (ρ : ℝ)
    (hb : CoherentSeries F ζ hζ U R P H W b c ρ)
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
    (g : G F ζ hζ) (m : ℕ) (K : Set (ArchCoordinates F))
    (hK : IsCompact K) (hKd : K ⊆ archDomain F)
    (r : ℝ) (hr : 0 < r) (hrρ : r < ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M ≥ N, ∀ s : ℂ, ‖s-c‖ ≤ r → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (fun y =>
        KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w
          (lift F ζ hζ U R P H (W s).val) (g * archChart F ζ hζ y) -
        ∑ n ∈ Finset.range M, (s-c)^n *
          KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w
            (lift F ζ hζ U R P H (b n).val) (g * archChart F ζ hζ y)) x‖ < ε := by
  obtain ⟨N, hN⟩ := ActualCoherentSpatialSeries.coherentSeries_moving_jets
    F ζ hζ U R P H W b c ρ hb {g} isCompact_singleton K hK hKd [(1,w)] m
    r hr.le hrρ ε hε
  refine ⟨N, ?_⟩
  intro M hM s hs x hx
  have h := hN M hM s (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hs)
    g (Set.mem_singleton g) x hx
  let L := ActualSectionLift.scalarLift F ζ hζ U R P H
  have hlin : lift F ζ hζ U R P H
      ((∑ n ∈ Finset.range M, (s-c)^n • b n) - W s).val =
      (∑ n ∈ Finset.range M, (s-c)^n • lift F ζ hζ U R P H (b n).val) -
        lift F ζ hζ U R P H (W s).val := by
    change L _ = _
    simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
      map_sub, map_sum, map_smul]
    rfl
  have hsm (n : ℕ) := sectionLift_smooth U R P H (b n)
  have hsum := nativeSmooth_finset_sum (Finset.range M) _
    (fun n _ => smooth_smul F ζ hζ ((s-c)^n) _ (hsm n))
  have hneg := smooth_smul F ζ hζ (-1) _ (sectionLift_smooth U R P H (W s))
  have he : rightCombination F ζ hζ [(1,w)]
      (lift F ζ hζ U R P H ((∑ n ∈ Finset.range M, (s-c)^n • b n) - W s).val) =
      fun a => (∑ n ∈ Finset.range M, (s-c)^n *
        KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w
          (lift F ζ hζ U R P H (b n).val) a) -
        KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w
          (lift F ζ hζ U R P H (W s).val) a := by
    rw [hlin, sub_eq_add_neg, show -lift F ζ hζ U R P H (W s).val =
      (-1 : ℂ) • lift F ζ hζ U R P H (W s).val by simp]
    funext a
    simp only [rightCombination, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, one_mul, add_zero]
    rw [actualRightWord_add _ _ hsum hneg w,
      actualRightWord_finset_sum _ _ (fun n _ => smooth_smul F ζ hζ ((s-c)^n) _ (hsm n)) w]
    simp only [actualRightWord_smul _ _ (hsm _) w,
      actualRightWord_smul _ _ (sectionLift_smooth U R P H (W s)) w,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, neg_one_mul]
    rfl
  rw [he] at h
  have hfun : (fun y =>
      KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w
        (lift F ζ hζ U R P H (W s).val) (g * archChart F ζ hζ y) -
      ∑ n ∈ Finset.range M, (s-c)^n *
        KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w
          (lift F ζ hζ U R P H (b n).val) (g * archChart F ζ hζ y)) =
      -(fun y => (∑ n ∈ Finset.range M, (s-c)^n *
        KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w
          (lift F ζ hζ U R P H (b n).val) (g * archChart F ζ hζ y)) -
        KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w
          (lift F ζ hζ U R P H (W s).val) (g * archChart F ζ hζ y)) := by
    funext y
    simp only [Pi.neg_apply, neg_sub]
  rw [hfun, iteratedFDeriv_neg]
  simpa only [Pi.neg_apply, norm_neg] using h

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SphericalWordCoherentNumerator
section







noncomputable section
open scoped Classical NumberField Topology ContDiff BigOperators
namespace DedekindZetaZeroFree.SharedSource
open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
open KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_line_construction → scalar_line_construction
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_analytic_of_right_holomorphic → scalar_analytic_of_right_holomorphic
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy renaming actualRightWord_compact_holomorphy → actualRightWord_compact_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming scalar_eq_lift → scalar_eq_lift
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming word_zero → word_zero
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_zero → smooth_zero
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming finite_level_exists → finite_level_exists
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

include C R P H in

theorem sphericalWord_coherent_numerator
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (w : List (Fin (groupDimension F))) :
    ∃ A N : ℂ → KPLiteralRaw.Functions F ζ hζ,
      (∀ s, (1 / 3 : ℝ) < s.re → ∀ g,
        A s g = actualRightWord F ζ hζ w
          (fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * h)) g) ∧
      (∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (0 : ℂ) ρ ⊆ KPContinuation.spectralDomain ∧
        (∀ s ∈ Metric.ball (0 : ℂ) ρ, s ≠ 0 → N s = s • A s) ∧
        (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball (0 : ℂ) ρ)) ∧
        (∀ s, KPLiteralRaw.Smooth F ζ hζ (N s)) ∧
        ∃ b : ℕ → KPLiteralRaw.Functions F ζ hζ,
          (∀ n, KPLiteralRaw.Smooth F ζ hζ (b n)) ∧
          ∀ (g : G F ζ hζ) (m : ℕ) (K : Set (ArchCoordinates F)),
            IsCompact K → K ⊆ archDomain F → ∀ r : ℝ, 0 < r → r < ρ →
            ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ M ≥ k, ∀ s : ℂ, ‖s‖ ≤ r → ∀ x ∈ K,
              ‖iteratedFDeriv ℝ m (fun y => N s (g * archChart F ζ hζ y) -
                ∑ n ∈ Finset.range M, s ^ n * b n (g * archChart F ζ hζ y)) x‖ < ε := by
  by_cases hv : v = 0
  · subst v
    obtain ⟨V⟩ := finite_level_exists F ζ hζ
    have hz : KPLiteralRaw.Smooth F ζ hζ (fun _ => 0) := smooth_zero F ζ hζ V
    refine ⟨fun _ _ => 0, fun _ _ => 0, ?_, ?_, 1 / 6, by norm_num,
      KPContinuation.exceptionalBall_subset_spectralDomain, ?_, ?_,
      fun _ => hz, fun _ _ => 0, fun _ => hz, ?_⟩
    · intro s hs g
      have he : (KPContFlatSourceRecipe.flatR F ζ hζ s
          (0 : KPContActualSphericalFlatStage.Stage F ζ hζ U).val).val = fun _ => 0 := by
        funext h; simp
      rw [he]
      simp only [tsum_zero, word_zero]
    · exact fun _ _ _ => analyticAt_const.meromorphicAt
    · intro s hs hn; ext g; simp
    · exact fun _ _ _ => analyticAt_const
    · intro g m K hK hKd r hr hrρ ε hε
      exact ⟨0, fun M hM s hs x hx => by simpa using hε⟩
  · obtain ⟨Z, hZch, hlocal⟩ := scalar_line_construction F ζ hζ C R P H U v hv
    let A : ℂ → KPLiteralRaw.Functions F ζ hζ := fun s =>
      actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U (Z s))
    have hm (g : G F ζ hζ) : MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain := by
      intro c hc
      obtain ⟨r, hr, hb, W, hW, he⟩ := hlocal c hc
      let T : ℂ → KPLiteralRaw.Functions F ζ hζ := fun s =>
        actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U (W s))
      have ha : AnalyticOnNhd ℂ (fun s => T s g) (Metric.ball c r) :=
        scalar_analytic_of_right_holomorphic F ζ hζ C R P H U T _ Metric.isOpen_ball
          (fun D => actualRightWord_compact_holomorphy D _ _ (hW.right_holomorphic D) w) g
      have hq : MeromorphicAt (fun s => T s g / (s-c)) c :=
        (ha c (Metric.mem_ball_self hr)).meromorphicAt.div
          ((analyticAt_id.sub analyticAt_const).meromorphicAt)
      apply hq.congr
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hr)), self_mem_nhdsWithin] with s hs hn
      have hT : T s = (s-c) • A s := by
        dsimp [T, A]
        rw [he s hs hn, word_smul]
      rw [congrFun hT g]
      change (s-c) * A s g / (s-c) = A s g
      exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)
    obtain ⟨t, ht, htb, W, hW, hWe⟩ := hlocal 0 (by norm_num [KPContinuation.spectralDomain])
    let L : ℂ → KPLiteralRaw.Functions F ζ hζ := fun s =>
      actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U (W s))
    have hLa : ∀ g, AnalyticOnNhd ℂ (fun s => L s g) (Metric.ball (0 : ℂ) t) :=
      scalar_analytic_of_right_holomorphic F ζ hζ C R P H U L _ Metric.isOpen_ball
        (fun D => actualRightWord_compact_holomorphy D _ _ (hW.right_holomorphic D) w)
    let ρ := t / 2
    have hρ : 0 < ρ := half_pos ht
    have hρt : ρ < t := half_lt_self ht
    have hclosed : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) t :=
      Metric.closedBall_subset_ball hρt
    obtain ⟨b, hbseries, _⟩ := hW.disks 0 ρ hρ hclosed
    refine ⟨A, L, ?_, hm, ρ, hρ, (Metric.ball_subset_ball hρt.le).trans htb, ?_,
      fun g => (hLa g).mono (Metric.ball_subset_ball hρt.le), ?_,
      (fun n => actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U (b n))), ?_, ?_⟩
    · intro s hs g
      exact congrFun (congrArg (actualRightWord F ζ hζ w) (funext (hZch s hs))) g
    · intro s hs hn
      dsimp [L, A]
      rw [hWe s (Metric.ball_subset_ball hρt.le hs) hn, sub_zero, word_smul]
    · intro s
      dsimp [L]
      rw [scalar_eq_lift]
      exact actualRightWord_smooth _ (sectionLift_smooth _ R P H (W s)) w
    · intro n
      dsimp only
      rw [scalar_eq_lift]
      exact actualRightWord_smooth _ (sectionLift_smooth _ R P H (b n)) w
    · intro g m K hK hKd r₁ hr₁ hr₁ρ ε hε
      simp only [L, scalar_eq_lift]
      simpa only [sub_zero] using coherentSectionWord_compact_taylor _ R P H W b 0 ρ
        hbseries w g m K hK hKd r₁ hr₁ hr₁ρ ε hε

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SphericalWordMovingJetSeries
section







noncomputable section
open scoped Classical NumberField Topology ContDiff BigOperators
namespace DedekindZetaZeroFree.SharedSource
open KPGlobalResidualConstruction KPGlobalEisensteinData KPContActualSphericalRightFieldIdentification
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

include C R P H in

theorem sphericalWord_moving_series
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (w : List (Fin (groupDimension F))) :
    ∃ A : ℂ → KPLiteralRaw.Functions F ζ hζ,
      (∀ s, (1 / 3 : ℝ) < s.re → ∀ g,
        A s g = actualRightWord F ζ hζ w
          (fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * h)) g) ∧
      (∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (0 : ℂ) ρ ⊆ KPContinuation.spectralDomain ∧
        ∃ N : ℂ → nativeSmoothSpace F ζ hζ,
          (∀ s ∈ Metric.ball (0 : ℂ) ρ, s ≠ 0 → (N s).val = s • A s) ∧
          (∀ g, AnalyticOnNhd ℂ (fun s => (N s).val g) (Metric.ball (0 : ℂ) ρ)) ∧
          ∃ b : ℕ → nativeSmoothSpace F ζ hζ,
            SmoothPowerSeriesOn (movingJetMap F ζ hζ) 0 ρ b N := by
  obtain ⟨A, N, hch, hm, ρ, hρ, hb, he, ha, hs, b, hbs, ht⟩ :=
    sphericalWord_coherent_numerator F ζ hζ C R P H U v w
  let NN : ℂ → nativeSmoothSpace F ζ hζ := fun s => ⟨N s, hs s⟩
  let bb : ℕ → nativeSmoothSpace F ζ hζ := fun n => ⟨b n, hbs n⟩
  exact ⟨A, hch, hm, ρ, hρ, hb, NN, he, ha, bb,
    movingJet_powerSeries_of_compact_taylor F ζ hζ bb NN ρ hρ ht⟩

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.FlatFamilyMovingJetSeries
section







noncomputable section
open scoped Classical NumberField Topology ContDiff BigOperators NNReal
open Filter
namespace DedekindZetaZeroFree.SharedSource
open KPGlobalResidualConstruction KPGlobalEisensteinData KPContActualSphericalRightFieldIdentification
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming literal_finite_word_chamber → literal_finite_word_chamber
open _root_.DedekindZetaZeroFree.KPActualReflectionData.CanonicalStageCircle renaming powerSeries_finset_sum → powerSeries_finset_sum
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

include C R P H in

theorem literal_moving_series
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : KPLiteralRaw.IwasawaCompact F ζ hζ K)
    (f : KPLiteralRaw.Flat F ζ hζ K) :
    ∃ (q : ℂ → ℂ) (A : ℂ → KPLiteralRaw.Functions F ζ hζ) (ρ : ℝ),
      AnalyticOnNhd ℂ q KPContinuation.spectralDomain ∧ q 0 = 1 ∧
      (∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain) ∧
      (∀ s, (1 / 3 : ℝ) < s.re → ∀ g,
        A s g = q s * KPLiteralRaw.eisenstein F ζ hζ K f s g) ∧
      0 < ρ ∧ Metric.ball (0 : ℂ) ρ ⊆ KPContinuation.spectralDomain ∧
      (∀ s ∈ Metric.ball (0 : ℂ) ρ, q s ≠ 0) ∧
      ∃ N : ℂ → nativeSmoothSpace F ζ hζ,
        (∀ g, AnalyticOnNhd ℂ (fun s => (N s).val g) (Metric.ball (0 : ℂ) ρ)) ∧
        (∀ s ∈ Metric.ball (0 : ℂ) ρ, s ≠ 0 → (N s).val = s • A s) ∧
        ∃ b : ℕ → nativeSmoothSpace F ζ hζ,
          SmoothPowerSeriesOn (movingJetMap F ζ hζ) 0 ρ b N := by
  obtain ⟨n, U, m, v, w, q, B, hq, hq0, ⟨r₀, hr₀, hb₀, hne₀⟩, hB, hrec, hch⟩ :=
    literal_finite_word_chamber F ζ hζ K hK f
  choose A hAc hAm r hr hb N hclear hNa b ht using
    (fun (i : Fin n) (j : Fin (m i)) =>
      sphericalWord_moving_series F ζ hζ C R P H (U i) (v i j) (w i j))
  have hall : ∀ᶠ s in 𝓝 (0 : ℂ),
      s ∈ Metric.ball (0 : ℂ) r₀ ∧ ∀ i j, s ∈ Metric.ball (0 : ℂ) (r i j) := by
    apply Filter.Eventually.and (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr i j))
  obtain ⟨t, ht0, htsub⟩ := Metric.mem_nhds_iff.mp hall
  let ρ := t / 2
  have hρ : 0 < ρ := half_pos ht0
  have hclosed : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) t :=
    Metric.closedBall_subset_ball (half_lt_self ht0)
  have hρr (i : Fin n) (j : Fin (m i)) : ρ ≤ r i j := by
    have hz : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) t := by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hρ] using half_lt_self ht0
    have h := Metric.mem_ball.mp ((htsub hz).2 i j)
    have h' : ρ < r i j := by
      simpa only [dist_eq_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] using h
    exact h'.le
  have hΩ : Metric.closedBall (0 : ℂ) ρ ⊆ KPContinuation.spectralDomain :=
    fun s hs => hb₀ (htsub (hclosed hs)).1
  have hscalar (i : Fin n) (j : Fin (m i)) :
      HasFPowerSeriesOnBall (B i j) (cauchyPowerSeries (B i j) 0 ρ) 0 (ENNReal.ofReal ρ) := by
    have hp := ((hB i j).differentiableOn.mono hΩ).hasFPowerSeriesOnBall
      (R := ⟨ρ, hρ.le⟩) hρ
    convert hp using 1
    · rfl
    · exact ENNReal.ofReal_coe_nnreal (p := (⟨ρ, hρ.le⟩ : NNReal))
  let bb := fun i j => AnalyticScalarMultiplication.coefficientConvolution
    (cauchyPowerSeries (B i j) 0 ρ).coeff (b i j)
  have hprod (i : Fin n) (j : Fin (m i)) :
      SmoothPowerSeriesOn (movingJetMap F ζ hζ) 0 ρ (bb i j)
        (fun s => B i j s • N i j s) :=
    AnalyticScalarMultiplication.powerSeries_smul _ hρ (hscalar i j)
      (SmoothSeriesAlgebra.powerSeries_mono _ (ht i j) (hρr i j))
  let a : ℂ → KPLiteralRaw.Functions F ζ hζ := fun s g => ∑ i, ∑ j, B i j s * A i j s g
  let NN : ℂ → nativeSmoothSpace F ζ hζ := fun s => ∑ i, ∑ j, B i j s • N i j s
  let bbb : ℕ → nativeSmoothSpace F ζ hζ := fun k => ∑ i, ∑ j, bb i j k
  refine ⟨q, a, ρ, hq, hq0, ?_, ?_, hρ, ?_, ?_, NN, ?_, ?_, bbb, ?_⟩
  · intro g s hs
    apply MeromorphicAt.fun_sum
    intro i _
    apply MeromorphicAt.fun_sum
    intro j _
    exact ((hB i j) s hs).meromorphicAt.mul (hAm i j g s hs)
  · intro s hs g
    dsimp [a]
    simp_rw [hAc _ _ s hs]
    exact (hch s hs g).symm
  · exact Metric.ball_subset_closedBall.trans hΩ
  · intro s hs
    exact hne₀ s (htsub (hclosed (Metric.ball_subset_closedBall hs))).1
  · intro g s hs
    dsimp [NN]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    exact ((hB i j) s (hΩ (Metric.ball_subset_closedBall hs))).mul
      ((hNa i j g) s ((htsub (hclosed (Metric.ball_subset_closedBall hs))).2 i j))
  · intro s hs hn
    funext g
    dsimp [NN, a]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have he (i : Fin n) (j : Fin (m i)) : (N i j s).val g = s * A i j s g :=
      congrFun (hclear i j s ((htsub (hclosed (Metric.ball_subset_closedBall hs))).2 i j) hn) g
    simp_rw [he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · have hj (i : Fin n) : SmoothPowerSeriesOn (movingJetMap F ζ hζ) 0 ρ
        (fun k => ∑ j, bb i j k) (fun s => ∑ j, B i j s • N i j s) := by
      simpa only [one_smul] using powerSeries_finset_sum (movingJetMap F ζ hζ)
        Finset.univ (fun _ => 1) (bb i) (fun j s => B i j s • N i j s) 0 ρ (fun j _ => hprod i j)
    simpa only [one_smul] using powerSeries_finset_sum (movingJetMap F ζ hζ)
      Finset.univ (fun _ => 1) (fun i k => ∑ j, bb i j k)
      (fun i s => ∑ j, B i j s • N i j s) 0 ρ (fun i _ => hj i)

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothTaylorRepresentation
section








noncomputable section
open scoped Classical NumberField Topology ContDiff BigOperators NNReal
open Filter MeasureTheory
namespace DedekindZetaZeroFree.SharedSource
open MomentSources EisensteinSmoothGerms KPGlobalResidualConstruction KPGlobalEisensteinData
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
variable {C : ScalarContinuation R Q} {v : R.A.UnitQuotient}
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem literal_moving_series_exists
    (K : Subgroup (Group R))
    (hK : KPLiteralRaw.IwasawaCompact F R.A.zeta12 R.A.primitive_zeta12 K)
    (f : KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 K) :
    ∃ (q : ℂ → ℂ) (A : ℂ → Functions R) (ρ : ℝ),
      AnalyticOnNhd ℂ q KPContinuation.spectralDomain ∧ q 0 = 1 ∧
      (∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain) ∧
      (∀ s, (1 / 3 : ℝ) < s.re → ∀ g,
        A s g = q s * KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 K f s g) ∧
      0 < ρ ∧ Metric.ball (0 : ℂ) ρ ⊆ KPContinuation.spectralDomain ∧
      (∀ s ∈ Metric.ball (0 : ℂ) ρ, q s ≠ 0) ∧
      ∃ N : ℂ → nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12,
        (∀ g, AnalyticOnNhd ℂ (fun s => (N s).val g) (Metric.ball (0 : ℂ) ρ)) ∧
        (∀ s ∈ Metric.ball (0 : ℂ) ρ, s ≠ 0 → (N s).val = s • A s) ∧
        ∃ b : ℕ → nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12,
          SmoothPowerSeriesOn (movingJetMap F R.A.zeta12 R.A.primitive_zeta12) 0 ρ b N := by
  letI : T2Space (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).1
  letI : LocallyCompactSpace (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.1
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data
    F R.A.zeta12 R.A.primitive_zeta12
  obtain ⟨M, _⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists
    F R.A.zeta12 R.A.primitive_zeta12 L
  obtain ⟨μ, _, _, P, ⟨J⟩⟩ := kp_ms_fixed_haar_disintegration
    F R.A.zeta12 R.A.primitive_zeta12 (Measure.haar : Measure (Group R)) inferInstance
  exact literal_moving_series F R.A.zeta12 R.A.primitive_zeta12 M μ P J K hK f

theorem regularized_moving_numerator_pin (H : ScalarGerm C v)
    (q : ℂ → ℂ) (A : ℂ → Functions R)
    (hq : AnalyticOnNhd ℂ q KPContinuation.spectralDomain)
    (hA : ∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain)
    (hch : ∀ s, (1 / 3 : ℝ) < s.re → ∀ g,
      A s g = q s * KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s g)
    (N : ℂ → nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12)
    (t : ℝ) (hN : ∀ g, AnalyticOnNhd ℂ (fun s => (N s).val g) (Metric.ball (0 : ℂ) t))
    (hclear : ∀ s ∈ Metric.ball (0 : ℂ) t, s ≠ 0 → (N s).val = s • A s)
    (r : ℝ) (hrt : r ≤ t) (hrH : r ≤ H.radius)
    (hb : Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain) :
    ∀ s ∈ Metric.ball (0 : ℂ) r, (N s).val = q s • (H.cleared s : Functions R) := by
  intro s hs
  funext g
  apply KPMsClearedTruncationL2.ActualRaisingContinuationPin.cleared_identity_on_open
    (hA g) (hq.meromorphicOn.mul (C.meromorphic v g))
    KPContinuation.spectralDomain_isConnected.isPreconnected
    (isOpen_lt continuous_const Complex.continuous_re)
    KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩
    (fun z hz => by
      change A z g = q z * C.E v z g
      rw [hch z hz g, C.chamber v z hz g]) Metric.isOpen_ball hb
    ((hN g).continuousOn.mono (Metric.ball_subset_ball hrt))
    ((hq.continuousOn.mono hb).mul
      ((H.analytic g).continuousOn.mono (Metric.ball_subset_ball hrH))) _ _ hs
  · intro z hz hn
    exact congrFun (hclear z (Metric.ball_subset_ball hrt hz) hn) g
  · intro z hz hn
    change q z * H.cleared z g = z * (q z * C.E v z g)
    rw [congrFun (H.clears z (Metric.ball_subset_ball hrH hz) hn) g]
    change q z * (z * C.E v z g) = z * (q z * C.E v z g)
    ring

theorem scalarGerm_coherent_moving_series (H : ScalarGerm C v) :
    ∃ (r : ℝ) (N : ℂ → nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12)
      (b : ℕ → nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12),
      0 < r ∧ r ≤ H.radius ∧
      Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, (N s).val = (H.cleared s : Functions R)) ∧
      SmoothPowerSeriesOn (movingJetMap F R.A.zeta12 R.A.primitive_zeta12) 0 r b N := by
  obtain ⟨q, A, t, hq, hq0, hA, hch, ht, hb, hne, NN, hNa, hclear, bb, hseries⟩ :=
    literal_moving_series_exists Q.K Q.iwasawa (Q.flat v)
  let r := min (t / 2) H.radius
  have hr : 0 < r := lt_min (half_pos ht) H.radius_pos
  have hrt : r < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have hrH : r ≤ H.radius := min_le_right _ _
  have hsub : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) t := Metric.ball_subset_ball hrt.le
  have hclosed : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) t :=
    Metric.closedBall_subset_ball hrt
  have hi : AnalyticOnNhd ℂ (fun s => (q s)⁻¹) (Metric.ball (0 : ℂ) t) :=
    fun s hs => (hq s (hb hs)).inv (hne s hs)
  have hp : HasFPowerSeriesOnBall (fun s => (q s)⁻¹)
      (cauchyPowerSeries (fun s => (q s)⁻¹) 0 r) 0 (ENNReal.ofReal r) := by
    have hh := (hi.differentiableOn.mono hclosed).hasFPowerSeriesOnBall
      (R := ⟨r, hr.le⟩) hr
    convert hh using 1
    · rfl
    · exact ENNReal.ofReal_coe_nnreal (p := (⟨r, hr.le⟩ : NNReal))
  let N : ℂ → nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12 :=
    fun s => (q s)⁻¹ • NN s
  let b := AnalyticScalarMultiplication.coefficientConvolution
    (cauchyPowerSeries (fun s => (q s)⁻¹) 0 r).coeff bb
  refine ⟨r, N, b, hr, hrH, hsub.trans hb, ?_, ?_⟩
  · intro s hs
    have he := regularized_moving_numerator_pin H q A hq hA hch NN t hNa hclear
      r hrt.le hrH (hsub.trans hb) s hs
    change (q s)⁻¹ • (NN s).val = (H.cleared s : Functions R)
    rw [he, smul_smul, inv_mul_cancel₀ (hne s (hsub hs)), one_smul]
  · exact AnalyticScalarMultiplication.powerSeries_smul _ hr hp
      (SmoothSeriesAlgebra.powerSeries_mono _ hseries hrt.le)

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothGerms.CanonicalCauchyCoefficients
section








noncomputable section
open scoped Classical NumberField Topology ContDiff BigOperators
namespace DedekindZetaZeroFree.SharedSource
open MomentSources EisensteinSmoothGerms KPGlobalResidualConstruction KPGlobalEisensteinData
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CoherentTaylorCalculus renaming series_onBall → series_onBall
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CoherentTaylorCalculus renaming compactSeries → compactSeries
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
variable {C : ScalarContinuation R Q} {v : R.A.UnitQuotient}
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem moving_series_scalar
    (N : ℂ → nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12)
    (b : ℕ → nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12)
    (ρ : ℝ) (hρ : 0 < ρ)
    (ht : SmoothPowerSeriesOn (movingJetMap F R.A.zeta12 R.A.primitive_zeta12) 0 ρ b N)
    (g : Group R) :
    HasFPowerSeriesOnBall (fun s => (N s).val g)
      (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((b n).val g))
      0 (ENNReal.ofReal ρ) := by
  let x : archDomain F := ⟨archBase F, ActualDifferentialData.archBase_mem_domain F⟩
  let i : DifferentialCompact (archDomain F) (Group R × Jet F) :=
    ⟨{x}, isCompact_singleton, g, 0, Fin.elim0⟩
  letI : CompactSpace i.compact := isCompact_iff_compactSpace.mp i.isCompact
  let L : C(i.compact, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ ⟨x, rfl⟩
  have hp := L.comp_hasFPowerSeriesOnBall
    (series_onBall (movingJetMap F R.A.zeta12 R.A.primitive_zeta12) ht hρ i)
  have he (f : nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12) :
      L (derivativeRestriction (movingJetMap F R.A.zeta12 R.A.primitive_zeta12) i f) = f.val g := by
    change iteratedFDeriv ℝ 0
      (fun y => f.val (g * archChart F R.A.zeta12 R.A.primitive_zeta12 y)) (archBase F) Fin.elim0 = f.val g
    simp only [iteratedFDeriv_zero_apply, KPInterface.ResidueConstruction.Raw.archChart_base, mul_one]
  convert hp using 1
  · funext s
    exact (he (N s)).symm
  · ext n z
    simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      compactSeries, ContinuousMultilinearMap.mkPiRing_apply, map_smul, he]

theorem moving_coefficients_eq_scalar (H : ScalarGerm C v)
    (N : ℂ → nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12)
    (b : ℕ → nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12)
    (ρ : ℝ) (hρ : 0 < ρ) (hρH : ρ ≤ H.radius)
    (he : ∀ s ∈ Metric.ball (0 : ℂ) ρ, (N s).val = (H.cleared s : Functions R))
    (ht : SmoothPowerSeriesOn (movingJetMap F R.A.zeta12 R.A.primitive_zeta12) 0 ρ b N)
    (n : ℕ) : (b n).val = H.coefficients n := by
  funext g
  have hp := moving_series_scalar N b ρ hρ ht g
  have hsmall : HasFPowerSeriesOnBall (fun s => H.cleared s g)
      (cauchyPowerSeries (fun s => H.cleared s g) 0 (ρ / 2)) 0
      (ENNReal.ofReal (ρ / 2)) := by
    have hh := ((H.analytic g).differentiableOn.mono
      (Metric.closedBall_subset_ball ((half_lt_self hρ).trans_le hρH))).hasFPowerSeriesOnBall
      (R := ⟨ρ / 2, (half_pos hρ).le⟩) (half_pos hρ)
    convert hh using 1
    · rfl
    · exact ENNReal.ofReal_coe_nnreal (p := (⟨ρ / 2, (half_pos hρ).le⟩ : NNReal))
  have hg : (fun s => (N s).val g) =ᶠ[𝓝 (0 : ℂ)] (fun s => H.cleared s g) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with s hs
    exact congrFun (he s hs) g
  have hsame := hp.hasFPowerSeriesAt.congr hg
  have heq := hsame.eq_formalMultilinearSeries hsmall.hasFPowerSeriesAt
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) heq
  rw [H.coefficients_eq_circle (ρ/2) (half_pos hρ) ((half_lt_self hρ).trans_le hρH) n g]
  simpa only [FormalMultilinearSeries.coeff, ContinuousMultilinearMap.mkPiRing_apply,
    Pi.one_apply, Finset.prod_const_one, one_smul] using hc

theorem scalarGerm_coefficients_smooth_constructed (H : ScalarGerm C v) (n : ℕ) :
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 (H.coefficients n) := by
  obtain ⟨ρ, N, b, hρ, hρH, hb, he, ht⟩ := scalarGerm_coherent_moving_series H
  rw [← moving_coefficients_eq_scalar H N b ρ hρ hρH he ht n]
  exact (b n).property

theorem scalarGerm_upgrade_canonical (H : ScalarGerm C v) :
    ∃ G : IndividualSmoothGerm C v,
      G.radius ≤ H.radius ∧ G.cleared = (fun s => (H.cleared s : Functions R)) ∧
      G.coefficients = H.coefficients := by
  obtain ⟨ρ, N, b, hρ, hρH, hb, he, ht⟩ := scalarGerm_coherent_moving_series H
  have hc := moving_coefficients_eq_scalar H N b ρ hρ hρH he ht
  let G : IndividualSmoothGerm C v := {
    radius := ρ
    radius_pos := hρ
    cleared := fun s => H.cleared s
    clears := fun s hs hn => H.clears s (Metric.ball_subset_ball hρH hs) hn
    smooth := fun s hs => (he s hs) ▸ (N s).property
    analytic := fun g => (H.analytic g).mono (Metric.ball_subset_ball hρH)
    coefficients := H.coefficients
    coefficients_smooth := scalarGerm_coefficients_smooth_constructed H
    compact_smooth_taylor := by
      intro g m K hK hKd r hr hrρ ε hε
      obtain ⟨k, hk⟩ := compact_taylor_of_movingJet_powerSeries F R.A.zeta12 R.A.primitive_zeta12
        b N ρ ht g m K hK hKd r hr hrρ ε hε
      refine ⟨k, ?_⟩
      intro M hM s hs x hx
      have hsr : s ∈ Metric.ball (0 : ℂ) ρ := by
        simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hs.trans_lt hrρ
      have hh := hk M hM s hs x hx
      simpa only [he s hsr, hc] using hh }
  exact ⟨G, hρH, rfl, rfl⟩

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothGerms.UniformCompactTaylorRealization
section








noncomputable section
open scoped Classical NumberField Topology ContDiff BigOperators
namespace DedekindZetaZeroFree.SharedSource
open MomentSources EisensteinSmoothGerms
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
variable {C : ScalarContinuation R Q}

theorem scalar_family_realization_constructed (H : ∀ v, ScalarGerm C v) :
    ∃ T : Realization R Q, T.E = C.E ∧
      (∀ v, T.radius ≤ (H v).radius) ∧
      (∀ v s, T.cleared v s = ((H v).cleared s : Functions R)) ∧
      (∀ v n, T.coefficients v n = (H v).coefficients n) := by
  choose G hrad he hc using (fun v => scalarGerm_upgrade_canonical (H v))
  let T := EisensteinSmoothGerms.assemble C G
  have hb := (Classical.choose_spec (EisensteinSmoothGerms.common_radius G)).2.2
  refine ⟨T, rfl, ?_, ?_, ?_⟩
  · intro v
    exact (hb v).trans (hrad v)
  · intro v s
    exact congrFun (he v) s
  · intro v n
    exact congrFun (hc v) n

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothGermRealization
section







noncomputable section
namespace DedekindZetaZeroFree.SharedSource
open MomentSources EisensteinSmoothGerms
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem selected_realization_exists
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R}
    (B : JointRootAlignedSources R N) : Nonempty (Realization R B.sources) := by
  obtain ⟨C, ⟨H⟩⟩ := ThetaExpansion.selected_scalar_source_exists  R B
  obtain ⟨T, _⟩ := scalar_family_realization_constructed H
  exact ⟨T⟩

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Convolution.EntireFiniteDimensionalExpansion
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ActualSourceStage.ParameterStage
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance stageBorel (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance stageBorelSpace (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

 lemma targetH_eq_R : (KPSpatialSmoothing.P0 F ζ hζ).H = R F ζ hζ := by
  change (KPMsRationalCompactCrossPairing.targetPolarization F ζ hζ 0).H = _
  rw [KPMsRationalCompactCrossPairing.targetPolarization,
    KPMsRationalCompactCrossPairing.actual_weyl_fibre]
  rfl

def sourceH : (KPSpatialSmoothing.P0 F ζ hζ).H →* R F ζ hζ :=
  Subgroup.inclusion (le_of_eq (targetH_eq_R F ζ hζ))

open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming cToBorel → cToBorel

lemma sourceH_coordinate_hN (r : (KPSpatialSmoothing.P0 F ζ hζ).H) (x : KPAdeles F)
    (c : KPSpatialSmoothing.actualC F ζ hζ)
    (hc : c.val = r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) :
    KPSpatialSmoothing.actualHCoordinate F ζ hζ c = r := by
  have he : cToBorel F ζ hζ c = ActualBorelRetraction.torusInBorel F ζ hζ r.val *
      ActualBorelRetraction.rootInBorel F ζ hζ (Multiplicative.ofAdd x) := Subtype.ext hc
  apply Subtype.ext
  change ActualBorelRetraction.retraction F ζ hζ (cToBorel F ζ hζ c) = r.val
  rw [he, map_mul, ActualBorelRetraction.retraction_torus,
    ActualBorelRetraction.retraction_root, mul_one]

def sourceCharacter : KPSpatialSmoothing.actualC F ζ hζ →* ℂ :=
  (Units.coeHom ℂ).comp
    ((((KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ (1 / 2)).toMonoidHom.comp
      (R F ζ hζ).subtype * (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ).toMonoidHom).comp
      ((sourceH F ζ hζ).comp (KPSpatialSmoothing.actualHCoordinate F ζ hζ))))

lemma sourceCharacter_hN (r : (KPSpatialSmoothing.P0 F ζ hζ).H) (x : KPAdeles F)
    (c : KPSpatialSmoothing.actualC F ζ hζ)
    (hc : c.val = r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) :
    sourceCharacter F ζ hζ c =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1 / 2) *
          (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (sourceH F ζ hζ r) : ℂ) := by
  simp only [sourceCharacter, MonoidHom.comp_apply, MonoidHom.mul_apply,
    sourceH_coordinate_hN F ζ hζ r x c hc, Units.coeHom_apply, Units.val_mul]
  rfl

lemma source_covariant (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) (f : Flat F ζ hζ K) (a : G F ζ hζ) (s : ℂ) (h : C(K, ℂ))
    (c : KPSpatialSmoothing.actualC F ζ hζ) (g : G F ζ hζ) :
    source F ζ hζ K hK μ f a s h (c.val * g) =
      sourceCharacter F ζ hζ c * source F ζ hζ K hK μ f a s h g := by
  obtain ⟨r, x, hc⟩ := (KPSpatialSmoothing.mem_actualC_iff F ζ hζ c.val).mp c.property
  rw [sourceCharacter_hN F ζ hζ r x c hc, hc]
  exact source_covariance F ζ hζ K hK μ f a s h (sourceH F ζ hζ r) x g

def levelSource (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (J : Subgroup (G F ζ hζ))
    (hJ : ∀ (s : ℂ) (h : C(K, ℂ)) (g : G F ζ hζ) (j : J),
      source F ζ hζ K hK μ f a s h (g * j.val) = source F ζ hζ K hK μ f a s h g)
    (s : ℂ) : C(K, ℂ) →ₗ[ℂ]
      CovariantSampling.V_J (KPSpatialSmoothing.actualC F ζ hζ) J (sourceCharacter F ζ hζ) :=
  (sourceMap F ζ hζ K hK μ f a s).codRestrict _ (fun h =>
    ⟨source_covariant F ζ hζ K hK μ f a s h, fun j g => hJ s h g j⟩)

def levelIntertwiner (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (J : Subgroup (G F ζ hζ))
    (hn : ∀ (b : K) (j : J), b.val⁻¹ * j.val * b.val ∈ J)
    (hJ : ∀ (s : ℂ) (h : C(K, ℂ)) (g : G F ζ hζ) (j : J),
      source F ζ hζ K hK μ f a s h (g * j.val) = source F ζ hζ K hK μ f a s h g)
    (W : Submodule ℂ C(K, ℂ))
    (hi : ∀ b : K, ∀ h ∈ W, kernelTranslate F ζ hζ K b h ∈ W) (s : ℂ) :
    (kernelOn F ζ hζ K W hi).IntertwiningMap
      (CovariantSampling.rho_J (KPSpatialSmoothing.actualC F ζ hζ) K J (sourceCharacter F ζ hζ) hn) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((levelSource F ζ hζ K hK μ f a J hJ s).comp W.subtype) (by
      intro b w
      apply Subtype.ext
      exact source_intertwines F ζ hζ K hK μ f a s w.val b)

def evaluateIntertwiner {G₀ : Type*} [Group G₀] (C K J : Subgroup G₀) (chi : C →* ℂ)
    (hn : ∀ (b : K) (j : J), b.val⁻¹ * j.val * b.val ∈ J)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (tau : Representation ℂ K W) :
    tau.IntertwiningMap (CovariantSampling.rho_J C K J chi hn) →ₗ[ℂ]
      W →ₗ[ℂ] (G₀ → ℂ) where
  toFun T := (CovariantSampling.V_J C J chi).subtype.comp T.toLinearMap
  map_add' := by intros; ext; rfl
  map_smul' := by intros; ext; rfl

def sourceStage (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (W : Submodule ℂ C(K, ℂ)) : Submodule ℂ (Functions F ζ hζ) :=
  Submodule.span ℂ (Set.range (fun p : ℂ × W => source F ζ hζ K hK μ f a p.1 p.2.val))

lemma sourceStage_contains (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (W : Submodule ℂ C(K, ℂ)) (s : ℂ) (w : W) :
    source F ζ hζ K hK μ f a s w.val ∈ sourceStage F ζ hζ K hK μ f a W :=
  Submodule.subset_span ⟨(s,w), rfl⟩

lemma sourceStage_finite (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (J : Subgroup (G F ζ hζ))
    (hn : ∀ (b : K) (j : J), b.val⁻¹ * j.val * b.val ∈ J)
    (hJ : ∀ (s : ℂ) (h : C(K, ℂ)) (g : G F ζ hζ) (j : J),
      source F ζ hζ K hK μ f a s h (g * j.val) = source F ζ hζ K hK μ f a s h g)
    (n : ℕ) (r : Fin n → G F ζ hζ)
    (hc : ∀ g : G F ζ hζ, ∃ (i : Fin n) (c : KPSpatialSmoothing.actualC F ζ hζ)
      (b : K) (j : J), g = c.val * r i * b.val * j.val)
    (W : Submodule ℂ C(K, ℂ)) [Module.Finite ℂ W]
    (hi : ∀ b : K, ∀ h ∈ W, kernelTranslate F ζ hζ K b h ∈ W) :
    Module.Finite ℂ (sourceStage F ζ hζ K hK μ f a W) := by
  let tau := kernelOn F ζ hζ K W hi
  let C := KPSpatialSmoothing.actualC F ζ hζ
  let chi := sourceCharacter F ζ hζ
  letI : FiniteDimensional ℂ (tau.IntertwiningMap (CovariantSampling.rho_J C K J chi hn)) :=
    CovariantSampling.intertwiningMap_finiteDimensional C K J chi n r hc hn (W := W) tau
  let L := evaluateIntertwiner C K J chi hn (W := W) tau
  let M := Submodule.map₂ L ⊤ ⊤
  have hM : M.FG := Submodule.FG.map₂ L (Module.Finite.fg_top) (Module.Finite.fg_top)
  letI : Module.Finite ℂ M := Module.Finite.of_fg hM
  apply Module.Finite.of_injective
    (Submodule.inclusion (show sourceStage F ζ hζ K hK μ f a W ≤ M from ?_))
    (Submodule.inclusion_injective _)
  apply Submodule.span_le.mpr
  rintro v ⟨⟨s,w⟩, rfl⟩
  exact Submodule.apply_mem_map₂ L (show levelIntertwiner F ζ hζ K hK μ f a J hn hJ W hi s ∈ ⊤ from trivial)
    (show w ∈ ⊤ from trivial)

lemma sourceStage_continuous (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (W : Submodule ℂ C(K, ℂ)) (v : Functions F ζ hζ)
    (hv : v ∈ sourceStage F ζ hζ K hK μ f a W) : Continuous v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨⟨s,w⟩, rfl⟩ := hv
      exact source_continuous F ζ hζ K hK μ f a s w.val
  | zero => exact continuous_const
  | add v w _ _ hv hw => exact hv.add hw
  | smul c v _ hv => exact continuous_const.smul hv

lemma sourceStage_covariant (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (W : Submodule ℂ C(K, ℂ)) (v : Functions F ζ hζ)
    (hv : v ∈ sourceStage F ζ hζ K hK μ f a W)
    (c : KPSpatialSmoothing.actualC F ζ hζ) (g : G F ζ hζ) :
    v (c.val * g) = sourceCharacter F ζ hζ c * v g := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨⟨s,w⟩, rfl⟩ := hv
      exact source_covariant F ζ hζ K hK μ f a s w.val c g
  | zero => simp
  | add v w _ _ hv hw => simp only [Pi.add_apply, hv, hw, mul_add]
  | smul z v _ hv => simp only [Pi.smul_apply, smul_eq_mul, hv, mul_left_comm z]

lemma sourceStage_right_fixed (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (J : Subgroup (G F ζ hζ))
    (hJ : ∀ (s : ℂ) (h : C(K, ℂ)) (g : G F ζ hζ) (j : J),
      source F ζ hζ K hK μ f a s h (g * j.val) = source F ζ hζ K hK μ f a s h g)
    (W : Submodule ℂ C(K, ℂ)) (v : Functions F ζ hζ)
    (hv : v ∈ sourceStage F ζ hζ K hK μ f a W) (g : G F ζ hζ) (j : J) :
    v (g * j.val) = v g := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨⟨s,w⟩, rfl⟩ := hv; exact hJ s w.val g j
  | zero => rfl
  | add v w _ _ hv hw => simp only [Pi.add_apply, hv, hw]
  | smul c v _ hv => simp only [Pi.smul_apply, hv]

lemma sourceStage_invariant (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (W : Submodule ℂ C(K, ℂ))
    (hi : ∀ b : K, ∀ h ∈ W, kernelTranslate F ζ hζ K b h ∈ W)
    (b : K) (v : Functions F ζ hζ) (hv : v ∈ sourceStage F ζ hζ K hK μ f a W) :
    rightAction F ζ hζ b.val v ∈ sourceStage F ζ hζ K hK μ f a W := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨⟨s,w⟩, rfl⟩ := hv
      rw [← source_intertwines F ζ hζ K hK μ f a s w.val b]
      exact sourceStage_contains F ζ hζ K hK μ f a W s
        ⟨kernelTranslate F ζ hζ K b w.val, hi b w.val w.property⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw
  | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv

lemma actual_finite_parameter_stage
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (h : C(K, ℂ)) (hh : h ∈ TauCeti.representativeSubmodule ℂ K) :
    ∃ (W : Submodule ℂ C(K, ℂ)) (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ),
      Module.Finite ℂ W ∧ h ∈ W ∧
      Module.Finite ℂ (sourceStage F ζ hζ K hK μ f a W) ∧
      (∀ s, source F ζ hζ K hK μ f a s h ∈ sourceStage F ζ hζ K hK μ f a W) ∧
      (∀ (b : K) (v : Functions F ζ hζ), v ∈ sourceStage F ζ hζ K hK μ f a W →
        rightAction F ζ hζ b.val v ∈ sourceStage F ζ hζ K hK μ f a W) ∧
      (∀ (v : Functions F ζ hζ), v ∈ sourceStage F ζ hζ K hK μ f a W → Continuous v) ∧
      (∀ (v : Functions F ζ hζ), v ∈ sourceStage F ζ hζ K hK μ f a W →
        ∀ (c : KPSpatialSmoothing.actualC F ζ hζ) (g : G F ζ hζ),
          v (c.val * g) = sourceCharacter F ζ hζ c * v g) ∧
      (∀ (v : Functions F ζ hζ), v ∈ sourceStage F ζ hζ K hK μ f a W →
        ∀ g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J), v (g * j.val) = v g) := by
  obtain ⟨W, hW, hhW, hi⟩ := representative_kernelFinite F ζ hζ K h hh
  let := hW
  obtain ⟨U, hU⟩ := CommonLevel.source_uniform_level F ζ hζ K hK f a
  obtain ⟨J, n, r, hle, hn, hc, _⟩ := KPSpatialSmoothing.actual_covariant_finite_cover F ζ hζ
    (KPLiteralChamber.literalIwasawa F ζ hζ K hK) U
  have hJ (s : ℂ) (l : C(K, ℂ)) (g : G F ζ hζ)
      (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J) :
      source F ζ hζ K hK μ f a s l (g * j.val) = source F ζ hζ K hK μ f a s l g :=
    hU μ s l g j.val (hle j.property)
  have hcover (g : G F ζ hζ) : ∃ (i : Fin n) (c : KPSpatialSmoothing.actualC F ζ hζ)
      (b : K) (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
      g = c.val * (r i).val * b.val * j.val := by
    obtain ⟨i, t, x, b, j, hg⟩ := hc g
    exact ⟨i, ⟨t.val.val * KPGlobalTorusFunctionData.N F ζ hζ x,
      (KPSpatialSmoothing.mem_actualC_iff F ζ hζ _).mpr ⟨t,x,rfl⟩⟩, b, j, hg⟩
  refine ⟨W, J, hW, hhW,
    sourceStage_finite F ζ hζ K hK μ f a _ hn hJ n (fun i => (r i).val) hcover W hi,
    fun s => sourceStage_contains F ζ hζ K hK μ f a W s ⟨h,hhW⟩,
    sourceStage_invariant F ζ hζ K hK μ f a W hi,
    sourceStage_continuous F ζ hζ K hK μ f a W,
    sourceStage_covariant F ζ hζ K hK μ f a W,
    fun v hv g j => sourceStage_right_fixed F ζ hζ K hK μ f a _ hJ W v hv g j⟩

private lemma functional_mem_evaluations {X : Type*} (V : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ V] (L : V →ₗ[ℂ] ℂ) :
    L ∈ Submodule.span ℂ (Set.range (fun x : X => (LinearMap.proj x).domRestrict V)) := by
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro v hv
  have hz : v = 0 := by
    apply Subtype.ext
    funext x
    exact (Submodule.mem_iInf _).mp hv x
  rw [hz]
  exact LinearMap.mem_ker.mpr (map_zero L)

private lemma functional_entire {X : Type*} (V : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ V] (v : ℂ → V) (L : V →ₗ[ℂ] ℂ)
    (hv : ∀ x : X, Differentiable ℂ (fun s => (v s).val x)) :
    Differentiable ℂ (fun s => L (v s)) := by
  induction functional_mem_evaluations V L using Submodule.span_induction with
  | mem L hL => obtain ⟨x, rfl⟩ := hL; exact hv x
  | zero => exact differentiable_const _
  | add L M _ _ hL hM => exact hL.add hM
  | smul c L _ hL => exact hL.const_smul c

lemma sourceStage_entire_expansion
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (W : Submodule ℂ C(K, ℂ)) [Module.Finite ℂ (sourceStage F ζ hζ K hK μ f a W)]
    (h : C(K, ℂ)) (hh : h ∈ W) :
    ∃ (n : ℕ) (b : Fin n → sourceStage F ζ hζ K hK μ f a W)
      (c : Fin n → ℂ → ℂ),
      (∀ i, Differentiable ℂ (c i)) ∧
      ∀ s : ℂ, source F ζ hζ K hK μ f a s h = ∑ i, c i s • (b i).val := by
  let V := sourceStage F ζ hζ K hK μ f a W
  let v : ℂ → V := fun s => ⟨source F ζ hζ K hK μ f a s h,
    sourceStage_contains F ζ hζ K hK μ f a W s ⟨h,hh⟩⟩
  let b := Module.finBasis ℂ V
  refine ⟨Module.finrank ℂ V, b, fun i s => b.coord i (v s), ?_, ?_⟩
  · intro i
    exact functional_entire V v (b.coord i) (fun g => normalized_source_entire F ζ hζ K hK μ f a h g)
  · intro s
    have he := congrArg Subtype.val (b.sum_repr (v s))
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Module.Basis.coord_apply, v] using he.symm

lemma original_integral_finite_expansion
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (W : Submodule ℂ C(K, ℂ)) [Module.Finite ℂ (sourceStage F ζ hζ K hK μ f a W)]
    (h : C(K, ℂ)) (hh : h ∈ W) :
    ∃ (n : ℕ) (b : Fin n → sourceStage F ζ hζ K hK μ f a W)
      (c : Fin n → ℂ → ℂ),
      (∀ i, Differentiable ℂ (c i)) ∧
      ∀ s g, (∫ k : K, h k * f.val s (g * k.val * a) ∂μ) =
        ∑ i, c i s * (Complex.exp (s * alpha F ζ hζ K hK g) * (b i).val g) := by
  obtain ⟨n,b,c,hc,he⟩ := sourceStage_entire_expansion F ζ hζ K hK μ f a W h hh
  refine ⟨n,b,c,hc,?_⟩
  intro s g
  have hs := congrFun (he s) g
  simp only [source, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
  have he := congrArg (fun z : ℂ => Complex.exp (s * alpha F ζ hζ K hK g) * z) hs
  have hcanc : Complex.exp (s * alpha F ζ hζ K hK g) *
      Complex.exp (-s * alpha F ζ hζ K hK g) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [← mul_assoc, hcanc, one_mul, Finset.mul_sum] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def flatten (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (v : Functions F ζ hζ) : ℂ → Functions F ζ hζ :=
  fun s g => Complex.exp (s * alpha F ζ hζ K hK g) * v g

@[simp] lemma flatten_zero (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (v : Functions F ζ hζ) : flatten F ζ hζ K hK v 0 = v := by
  ext g
  simp [flatten]

lemma flatten_full_fiber (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (v : Functions F ζ hζ) (s : ℂ) (t : KPGlobalTorusFunctionData.E F ζ hζ) (k : K) :
    flatten F ζ hζ K hK v s (t.val * k.val) =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) s *
      flatten F ζ hζ K hK v 0 (t.val * k.val) := by
  have hn : KPGlobalTorusFunctionData.N F ζ hζ (0 : KPAdeles F) = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have ha : alpha F ζ hζ K hK (t.val * k.val) =
      (Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) : ℂ) := by
    unfold alpha
    rw [show t.val * k.val = (t.val * KPGlobalTorusFunctionData.N F ζ hζ 0) * k.val by rw [hn,mul_one],
      KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_formula F ζ hζ
        (KPLiteralChamber.literalIwasawa F ζ hζ K hK) t 0 k]
  simp only [flatten, ha, KPGlobalExceptionalParameter.realLogPower, zero_mul, Complex.exp_zero, one_mul]

lemma flatten_covariance (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (W : Submodule ℂ C(K, ℂ)) (v : Functions F ζ hζ)
    (hv : v ∈ sourceStage F ζ hζ K hK μ f a W)
    (s : ℂ) (r : R F ζ hζ) (x : KPAdeles F) (g : G F ζ hζ) :
    flatten F ζ hζ K hK v s ((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1 / 2 + s) *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) *
      flatten F ζ hζ K hK v s g := by
  let t : (KPSpatialSmoothing.P0 F ζ hζ).H := ⟨r.val, (targetH_eq_R F ζ hζ).symm ▸ r.property⟩
  let c : KPSpatialSmoothing.actualC F ζ hζ :=
    ⟨r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x,
      (KPSpatialSmoothing.mem_actualC_iff F ζ hζ _).mpr ⟨t,x,rfl⟩⟩
  have hc := sourceStage_covariant F ζ hζ K hK μ f a W v hv c g
  rw [sourceCharacter_hN F ζ hζ t x c rfl] at hc
  have ht : sourceH F ζ hζ t = r := rfl
  rw [ht] at hc
  change v ((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) = _ at hc
  simp only [flatten, alpha_borel, hc, KPGlobalExceptionalParameter.realLogPower]
  rw [add_mul, Complex.exp_add, mul_add, Complex.exp_add]
  ring

lemma flatten_continuous (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (W : Submodule ℂ C(K, ℂ)) (v : Functions F ζ hζ)
    (hv : v ∈ sourceStage F ζ hζ K hK μ f a W) (s : ℂ) :
    Continuous (flatten F ζ hζ K hK v s) := by
  have ha : Continuous (alpha F ζ hζ K hK) := Complex.continuous_ofReal.comp
    (KPLiteralChamber.JointProfile.literal_log_modulus_continuous F ζ hζ K hK)
  exact (continuous_const.mul ha).cexp.mul (sourceStage_continuous F ζ hζ K hK μ f a W v hv)

lemma flatten_common_level (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (W : Submodule ℂ C(K, ℂ)) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ (s : ℂ) (v : Functions F ζ hζ), v ∈ sourceStage F ζ hζ K hK μ f a W →
        ∀ g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
          flatten F ζ hζ K hK v s (g * j.val) = flatten F ζ hζ K hK v s g := by
  obtain ⟨U,hU⟩ := CommonLevel.source_uniform_level F ζ hζ K hK f a
  obtain ⟨V,hV⟩ :=
    KPGlobalResidualKernel.ResidualChamberConstruction.RegularSymmetrySteps.exists_iwasawaNorm_right_level
      (KPLiteralChamber.literalIwasawa F ζ hζ K hK)
  let J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
    ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup, U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩
  have hle (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J) :
      j.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U ∧
      j.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ V := by
    obtain ⟨u,hu,he⟩ := j.property
    exact ⟨⟨u,hu.1,he⟩,⟨u,hu.2,he⟩⟩
  refine ⟨J,?_⟩
  intro s v hv g j
  have hvJ : v (g * j.val) = v g := sourceStage_right_fixed F ζ hζ K hK μ f a _
    (fun s h g j => hU μ s h g j.val j.property) W v hv g ⟨j.val,(hle j).1⟩
  have ha : alpha F ζ hζ K hK (g * j.val) = alpha F ζ hζ K hK g := by
    unfold alpha
    rw [hV g ⟨j.val,(hle j).2⟩]
  simp only [flatten,ha,hvJ]

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ActualSourceStage.ParameterStage

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Convolution.ChamberExpansionAndSmoothness
section








section

noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ActualSourceStage.SmoothStage
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance smoothTopGroup : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance smoothBorel (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance smoothBorelSpace (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩
 def rawIwasawa (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) :
    KPGlobalTorusBorelNormTwistTransport.IwasawaData F ζ hζ where
  K := K
  compact := hK.1
  decomposition := hK.2.1
  overlap := KPLiteralChamber.compact_overlap F ζ hζ K hK.1

lemma weight_left_chart_smooth
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (s : ℂ) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => Complex.exp (s * alpha F ζ hζ K hK
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  exact KPGlobalTorusBorelNormTwistTransport.IwasawaTransport.DoubleAverage.genuine_weight_smooth
    F ζ hζ (rawIwasawa F ζ hζ K hK) s g

lemma weight_right_chart_smooth
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (s : ℂ) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => Complex.exp (s * alpha F ζ hζ K hK
        (g * KPGlobalResidualConstruction.archChart F ζ hζ x)))
      (KPGlobalResidualConstruction.archDomain F) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x₀ hx₀
  obtain ⟨O, q, hO, hxO, hq, hqO, heq⟩ :=
    KPLiteralChamber.literal_right_to_left_chart_local_transition F ζ hζ g x₀ hx₀
  refine ⟨O, hO, hxO, ?_⟩
  have hc := (weight_left_chart_smooth F ζ hζ K hK s
      (g * KPGlobalResidualConstruction.archChart F ζ hζ x₀)).comp hq hqO
  exact (hc.congr (fun x hx => congrArg
    (fun t => Complex.exp (s * alpha F ζ hζ K hK t)) (heq x hx))).mono
    Set.inter_subset_right

lemma translated_smooth
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (a : G F ζ hζ) (s : ℂ) :
    Smooth F ζ hζ (rightAction F ζ hζ a (f.val s)) := by
  obtain ⟨U, hU⟩ := CommonLevel.flat_uniform_level F ζ hζ K hK f
  obtain ⟨V, hV⟩ := compact_uniform_conjugated_finite_level F ζ hζ
    {a} isCompact_singleton U
  refine ⟨(f.property.1 s).1.1.comp (continuous_id.mul continuous_const),
    ?_, ⟨V, ?_⟩⟩
  · intro g
    exact ArchRegularity.right_translate_arch_slice_smooth F ζ hζ (f.val s)
      (f.property.1 s).1 g a
  · intro g u hu
    have hc := hV a (Set.mem_singleton a) u hu
    have he : (g * u) * a = (g * a) * (a⁻¹ * u * a) := by group
    change f.val s ((g * u) * a) = f.val s (g * a)
    rw [he, hU s (g*a) _ hc]

lemma original_integral_arch_smooth
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (h : C(K, ℂ))
    (f : Flat F ζ hζ K) (a : G F ζ hζ) (s : ℂ) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ∫ k : K, h k * f.val s
        ((g * KPGlobalResidualConstruction.archChart F ζ hζ x) * k.val * a) ∂μ)
      (KPGlobalResidualConstruction.archDomain F) := by
  have h := compact_convolution_arch_regular F ζ hζ K hK.1 μ h
    (rightAction F ζ hζ a (f.val s)) (translated_smooth F ζ hζ K hK f a s) g
  convert h using 1
  simp [compactConvolution, rightAction, mul_assoc]

lemma source_arch_smooth
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (s : ℂ) (h : C(K, ℂ)) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => source F ζ hζ K hK μ f a s h
        (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
      (KPGlobalResidualConstruction.archDomain F) :=
  (weight_right_chart_smooth F ζ hζ K hK (-s) g).mul
    (original_integral_arch_smooth F ζ hζ K hK μ h f a s g)

lemma stage_arch_smooth
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (W : Submodule ℂ C(K, ℂ)) (v : Functions F ζ hζ)
    (hv : v ∈ ParameterStage.sourceStage F ζ hζ K hK μ f a W) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => v (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
      (KPGlobalResidualConstruction.archDomain F) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨⟨s,h⟩,rfl⟩ := hv
      exact source_arch_smooth F ζ hζ K hK μ f a s h.val g
  | zero => exact contDiffOn_const
  | add v w _ _ hv hw => exact hv.add hw
  | smul c v _ hv => exact contDiffOn_const.mul hv

lemma flatten_smooth
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (W : Submodule ℂ C(K, ℂ)) (v : Functions F ζ hζ)
    (hv : v ∈ ParameterStage.sourceStage F ζ hζ K hK μ f a W) (s : ℂ) :
    Smooth F ζ hζ (ParameterStage.flatten F ζ hζ K hK v s) := by
  obtain ⟨J,hJ⟩ := ParameterStage.flatten_common_level F ζ hζ K hK μ f a W
  refine ⟨ParameterStage.flatten_continuous F ζ hζ K hK μ f a W v hv s,
    ?_, J, ?_⟩
  · intro g
    exact (weight_right_chart_smooth F ζ hζ K hK s g).mul
      (stage_arch_smooth F ζ hζ K hK μ f a W v hv g)
  · intro g j hj
    exact hJ s v hv g ⟨j,hj⟩

lemma representative_original_integral_flat_expansion
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (h : C(K, ℂ)) (hh : h ∈ TauCeti.representativeSubmodule ℂ K) :
    ∃ (n : ℕ) (b : Fin n → Flat F ζ hζ K) (c : Fin n → ℂ → ℂ),
      (∀ i, Differentiable ℂ (c i)) ∧
      ∀ s g, (∫ k : K, h k * f.val s (g * k.val * a) ∂μ) =
        ∑ i, c i s * (b i).val s g := by
  obtain ⟨W,J,hW,hhW,hS,hcontains,hi,hcont,hcov,hfixed⟩ :=
    ParameterStage.actual_finite_parameter_stage F ζ hζ K hK μ f a h hh
  let := hS
  obtain ⟨n,b,c,hc,he⟩ := ParameterStage.original_integral_finite_expansion
    F ζ hζ K hK μ f a W h hhW
  let B : Fin n → Flat F ζ hζ K := fun i =>
    ⟨ParameterStage.flatten F ζ hζ K hK (b i).val,
      (fun s => ⟨flatten_smooth F ζ hζ K hK μ f a W (b i).val (b i).property s,
        ParameterStage.flatten_covariance F ζ hζ K hK μ f a W (b i).val (b i).property s⟩),
      ParameterStage.flatten_full_fiber F ζ hζ K hK (b i).val,
      by
        rw [ParameterStage.flatten_zero]
        exact ⟨ParameterStage.sourceStage F ζ hζ K hK μ f a W, hS, (b i).property, hi⟩⟩
  exact ⟨n,B,c,hc,he⟩

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ActualSourceStage.SmoothStage

end

end

section

noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ChamberExchange
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance exchangeTopGroup : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance exchangeBorel (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance exchangeBorelSpace (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩
local instance fieldCountable : Countable F :=
  (Module.finBasis ℚ F).repr.injective.countable
local instance rationalQuotientCountable : Countable (KPChamberBruhatTwoCells.RationalQuotient F) :=
  ((Equiv.ofBijective _ (KPChamberBruhatTwoCells.cellIndex_bijective F)).symm.injective).countable

lemma chamber_integral_norm_summable
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsProbabilityMeasure μ] (h : C(K, ℂ))
    (f : Flat F ζ hζ K) (a g : G F ζ hζ) (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) :
    Summable (fun c : KPChamberBruhatTwoCells.RationalQuotient F =>
      ∫ k : K, ‖h k * f.val s ((rationalLift F ζ hζ (Quotient.out c) * g) * k.val * a)‖ ∂μ) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  let C : Set (G F ζ hζ) := (fun k : K => g * k.val * a) '' Set.univ
  have hC : IsCompact C := isCompact_univ.image
    ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  obtain ⟨b,hb,hbound⟩ := KPLiteralChamber.chamber_scalar_compact_majorants
    F ζ hζ K hK f {s} isCompact_singleton (by simpa using hs) C hC
  apply Summable.of_nonneg_of_le (fun c => integral_nonneg (fun k => norm_nonneg _)) _ (hb.mul_left ‖h‖)
  intro c
  have hbd (k : K) : ‖h k * f.val s ((rationalLift F ζ hζ (Quotient.out c) * g) * k.val * a)‖ ≤ ‖h‖ * b c := by
    rw [norm_mul]
    have hg : g * k.val * a ∈ C := ⟨k, Set.mem_univ _, rfl⟩
    have hf := hbound c s (Set.mem_singleton s) (g * k.val * a) hg
    simp only [mul_assoc] at hf ⊢
    exact mul_le_mul (h.norm_coe_le_norm k) hf (norm_nonneg _) (norm_nonneg _)
  have hi := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun k : K => ‖h k * f.val s ((rationalLift F ζ hζ (Quotient.out c) * g) * k.val * a)‖)
    (Filter.Eventually.of_forall (fun k => by simpa only [Real.norm_eq_abs, abs_norm] using hbd k))
  have hpos : 0 ≤ ∫ k : K, ‖h k * f.val s ((rationalLift F ζ hζ (Quotient.out c) * g) * k.val * a)‖ ∂μ :=
    integral_nonneg (fun k => norm_nonneg _)
  simpa only [probReal_univ, mul_one, Real.norm_eq_abs, abs_of_nonneg hpos] using hi

lemma chamber_summand_integrable
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsFiniteMeasure μ] (h : C(K, ℂ))
    (f : Flat F ζ hζ K) (a g : G F ζ hζ) (s : ℂ)
    (c : KPChamberBruhatTwoCells.RationalQuotient F) :
    Integrable (fun k : K => h k *
      f.val s ((rationalLift F ζ hζ (Quotient.out c) * g) * k.val * a)) μ :=
  ActualSourceStage.source_integrable F ζ hζ K hK μ f a s h
    (rationalLift F ζ hζ (Quotient.out c) * g)

lemma raw_chamber_compact_integral
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsProbabilityMeasure μ] (h : C(K, ℂ))
    (f : Flat F ζ hζ K) (a g : G F ζ hζ) (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) :
    (∫ k : K, h k * eisenstein F ζ hζ K f s (g * k.val * a) ∂μ) =
      ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
        ∫ k : K, h k *
          f.val s ((rationalLift F ζ hζ (Quotient.out c) * g) * k.val * a) ∂μ := by
  have he := integral_tsum_of_summable_integral_norm
    (chamber_summand_integrable F ζ hζ K hK μ h f a g s)
    (chamber_integral_norm_summable F ζ hζ K hK μ h f a g s hs)
  rw [he]
  apply integral_congr_ae
  filter_upwards with k
  simp only [eisenstein, mul_assoc, tsum_mul_left]

lemma representative_raw_chamber_expansion
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (h : C(K, ℂ)) (hh : h ∈ TauCeti.representativeSubmodule ℂ K) :
    ∃ (n : ℕ) (b : Fin n → Flat F ζ hζ K) (c : Fin n → ℂ → ℂ),
      (∀ i, Differentiable ℂ (c i)) ∧
      ∀ s, (1 : ℝ) / 3 < s.re → ∀ g,
        (∫ k : K, h k * eisenstein F ζ hζ K f s (g * k.val * a) ∂μ) =
          ∑ i, c i s * eisenstein F ζ hζ K (b i) s g := by
  obtain ⟨n,b,c,hc,he⟩ := ActualSourceStage.SmoothStage.representative_original_integral_flat_expansion
    F ζ hζ K hK μ f a h hh
  refine ⟨n,b,c,hc,?_⟩
  intro s hs g
  rw [raw_chamber_compact_integral F ζ hζ K hK μ h f a g s hs]
  simp_rw [he s]
  have hsum (i : Fin n) : Summable
      (fun q : KPChamberBruhatTwoCells.RationalQuotient F =>
        c i s * (b i).val s (rationalLift F ζ hζ (Quotient.out q) * g)) := by
    obtain ⟨B,hB,hbound⟩ := KPLiteralChamber.chamber_scalar_compact_majorants
      F ζ hζ K hK (b i) {s} isCompact_singleton (by simpa using hs) {g} isCompact_singleton
    exact (Summable.of_norm (Summable.of_nonneg_of_le (fun q => norm_nonneg _)
      (fun q => hbound q s (Set.mem_singleton s) g (Set.mem_singleton g)) hB)).mul_left _
  rw [Summable.tsum_finsetSum (fun i _ => hsum i)]
  simp only [eisenstein, tsum_mul_left]

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ChamberExchange

end

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.PositiveDepthLocalSums
section








section

open scoped NumberField Classical
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSums.DepthOneShell
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

open LocalFiniteSumCompatibility CanonicalLocalGaussTable
private theorem mask_unit_zpow (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (hn : n ≠ 0) (a : ℤ) (x : Residue C p n)
    (hx : IsUnit x) :
    maskedPower C p n a x = chi (σ := σ) p (reduction C p n hn x) ^ a := by
  rw [maskedPower_eq_reduction C p n hn]
  let u := (hx.map (reduction C p n hn)).unit
  have hu : (u : A.R ⧸ A.extendIdeal (primeIdeal p)) = reduction C p n hn x :=
    (hx.map (reduction C p n hn)).unit_spec
  rw [← hu, MulChar.pow_apply_coe]
  let v := (chi (σ := σ) p).toUnitHom u
  have hv : v ^ (6 : ℕ) = 1 := by
    apply Units.ext
    exact chi_unit_sixth (σ := σ) p u u.isUnit
  have h := zpow_eq_zpow_emod' a hv
  have he : (SArithmeticData.sexticExponent a : ℤ) = a % 6 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  change v ^ a = v ^ (a % 6) at h
  rw [← he, zpow_natCast] at h
  have hh := congrArg (fun z : ℂˣ => (z : ℂ)) h
  simpa [v] using hh.symm

private theorem psi_mk_global (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x : A.R) :
    psi C p n (residueMap C p n x) =
      (A.fieldTraceCharacter ((x : F) / (generator C p : F) ^ n) : ℂ) := by
  unfold psi
  rw [quotientTrace_mk, ← fieldTrace_eq_negative_localTrace]

private theorem reduction_lift (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (hn : n ≠ 0) (x : Residue C p n) :
    reduction C p n hn x = Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) ((lifts C p n).val x) := by
  conv_lhs => rw [← (lifts C p n).property x]
  rfl

private theorem phase_split (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t J : ℕ) (hJ : 1 ≤ J)
    (d : Residue C p 1) (v : Residue C p t) :
    psi C p (1 + t) (residueMap C p (1 + t)
      ((generator C p ^ J - generator C p ^ t * (lifts C p 1).val d) * (lifts C p t).val v)) =
    psi C p t (residueMap C p t (generator C p ^ (J - 1)) * v) *
      psi C p 1 (-(residueMap C p 1 ((lifts C p t).val v)) * d) := by
  have hd : residueMap C p 1 ((lifts C p 1).val d) = d := (lifts C p 1).property d
  have hv : residueMap C p t ((lifts C p t).val v) = v := (lifts C p t).property v
  conv_rhs => rw [← hv, ← hd, ← map_mul, ← map_neg, ← map_mul]
  rw [psi_mk_global, psi_mk_global, psi_mk_global]
  rw [hv]
  have hg : (generator C p : F) ≠ 0 := by
    exact_mod_cast (generator_generates C p).1
  have he : (((generator C p ^ J - generator C p ^ t * (lifts C p 1).val d) *
      (lifts C p t).val v : A.R) : F) / (generator C p : F) ^ (1 + t) =
      (((generator C p ^ (J - 1) * (lifts C p t).val v : A.R) : F) / (generator C p : F) ^ t) +
      (((-((lifts C p t).val v) * (lifts C p 1).val d : A.R) : F) / (generator C p : F) ^ 1) := by
    have hj : J = (J - 1) + 1 := by omega
    change (((generator C p : F) ^ J - (generator C p : F) ^ t * ((lifts C p 1).val d : F)) *
      ((lifts C p t).val v : F)) / (generator C p : F) ^ (1 + t) =
      (generator C p : F) ^ (J - 1) * ((lifts C p t).val v : F) / (generator C p : F) ^ t +
        (-((lifts C p t).val v : F) * ((lifts C p 1).val d : F)) / (generator C p : F) ^ 1
    generalize ((lifts C p 1).val d : F) = b
    generalize ((lifts C p t).val v : F) = c
    conv_lhs => rw [hj, pow_add, pow_one]
    rw [pow_add, pow_one]
    field_simp
    <;> ring
  rw [he, AddChar.map_add_eq_mul]
  simp

local instance (p : ExteriorPrime A) : Field (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
  Ideal.Quotient.field _

private theorem inner_transform (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t : ℕ) (ht : 0 < t) (v : Residue C p t) :
    maskedPower C p t t v * T C p 1 (-residueMap C p 1 ((lifts C p t).val v)) =
      tau C p 1 * maskedPower C p t ((t : ℤ) - 1) v := by
  by_cases hv : IsUnit v
  · let r := reduction C p t (Nat.ne_of_gt ht) v
    have hr : IsUnit r := hv.map (reduction C p t (Nat.ne_of_gt ht))
    have he : depthOneEquiv C p (-residueMap C p 1 ((lifts C p t).val v)) = -r := by
      rw [(depthOneEquiv C p).map_neg]
      change -Ideal.Quotient.mk _ ((lifts C p t).val v) = -r
      exact congrArg Neg.neg (reduction_lift C p t (Nat.ne_of_gt ht) v).symm
    have hy : -residueMap C p 1 ((lifts C p t).val v) ≠ 0 := by
      intro h
      have hh := congrArg (depthOneEquiv C p) h
      rw [he, map_zero, neg_eq_zero] at hh
      exact (isUnit_iff_ne_zero.mp hr) hh
    rw [T_ne_zero C p 1 _ hy, he]
    have hc : chi (σ := σ) p (-r) = chi (σ := σ) p r := by
      rw [neg_eq_neg_one_mul, map_mul, chi_neg_one, one_mul]
    rw [hc, zpow_one, mask_unit_zpow C p t (Nat.ne_of_gt ht) _ _ hv,
      mask_unit_zpow C p t (Nat.ne_of_gt ht) _ _ hv]
    have hn : chi (σ := σ) p r ≠ 0 := (hr.map (chi (σ := σ) p)).ne_zero
    rw [zpow_sub₀ hn, zpow_one, div_eq_mul_inv]
    dsimp [r]
    ring
  · rw [maskedPower_nonunit C p t (Nat.ne_of_gt ht) _ v hv,
      maskedPower_nonunit C p t (Nat.ne_of_gt ht) _ v hv]
    simp

private theorem generator_residue_zero (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (hn : 0 < n) :
    residueMap C p 1 (generator C p ^ n) = 0 := by
  have hg : residueMap C p 1 (generator C p) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {generator C p ^ 1}) (generator C p) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa using Ideal.subset_span (Set.mem_singleton (generator C p))
  rw [map_pow, hg, zero_pow (Nat.ne_of_gt hn)]

theorem regroup (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t J : ℕ) (ht : 0 < t) :
    Ctk C p t 1 J =
      if 1 ≤ J then
        tau C p 1 *
          ∑ v : Residue C p t, maskedPower C p t ((t : ℤ) - 1) v *
            psi C p t (residueMap C p t (generator C p ^ (J - 1)) * v)
      else 0 := by
  by_cases hJ : 1 ≤ J
  · rw [if_pos hJ]
    unfold Ctk
    have hcond (d : Residue C p 1) :
        residueMap C p 1 (generator C p ^ J) = residueMap C p 1 (generator C p ^ t) * d := by
      rw [generator_residue_zero C p J hJ, generator_residue_zero C p t ht, zero_mul]
    conv_lhs =>
      arg 2
      ext d
      rw [if_pos (hcond d)]
    simp_rw [phase_split C p t J hJ]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ v : Residue C p t,
          (maskedPower C p t t v * T C p 1 (-residueMap C p 1 ((lifts C p t).val v))) *
            psi C p t (residueMap C p t (generator C p ^ (J - 1)) * v) := by
        apply Finset.sum_congr rfl
        intro v _
        unfold T
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        norm_num only [Nat.cast_one]
        ring
      _ = _ := by
        simp_rw [inner_transform C p t ht]
        apply Finset.sum_congr rfl
        intro v _
        ring
  · rw [if_neg hJ]
    have hj : J = 0 := by omega
    subst J
    unfold Ctk
    have hne : (1 : Residue C p 1) ≠ 0 := by
      intro h
      have hh := congrArg (depthOneEquiv C p) h
      simpa using hh
    simp [generator_residue_zero C p t ht, hne]

end DedekindZetaZeroFree.LocalFiniteSums.DepthOneShell

end

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSums.HigherTranslationCancellation
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

open LocalFiniteSumCompatibility

private theorem map_deep_zero (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n m : ℕ) (hnm : n ≤ m) (r : A.R) :
    residueMap C p n (generator C p ^ m * r) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨generator C p ^ (m-n) * r, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hnm]
private theorem lift_difference (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x y : A.R)
    (h : residueMap C p n x = residueMap C p n y) :
    ∃ r : A.R, x - y = generator C p ^ n * r := by
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
private theorem generator_not_unit (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : ¬ IsUnit (generator C p) := by
  letI : Nontrivial (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
    (cftResidueEquiv p).toEquiv.nontrivial
  intro h
  have hz : Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (generator C p) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← (generator_generates C p).2]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hu := h.map (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)))
  rw [hz] at hu
  exact not_isUnit_zero hu
private theorem penultimate_ne_zero (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) :
    residueMap C p (n+1) (generator C p ^ n) ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have he : generator C p ^ n * 1 = generator C p ^ n * (generator C p * r) := by
    simpa [pow_succ, mul_assoc] using hr
  have hi : 1 = generator C p * r := mul_left_cancel₀ (pow_ne_zero _ (generator_generates C p).1) he
  apply generator_not_unit C p
  exact isUnit_iff_exists_inv.mpr ⟨r, hi.symm⟩
private theorem lifted_unit (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t n : ℕ) (ht : t ≠ 0) (hn : n ≠ 0)
    (v : Residue C p t) (hv : IsUnit v) :
    IsUnit (residueMap C p n ((lifts C p t).val v)) := by
  apply (reduction_isUnit C p n hn _).mp
  have he : reduction C p n hn (residueMap C p n ((lifts C p t).val v)) =
      reduction C p t ht v := by
    change Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) ((lifts C p t).val v) = _
    have hx : residueMap C p t ((lifts C p t).val v) = v := (lifts C p t).property v
    exact congrArg (reduction C p t ht) hx
  rw [he]
  exact hv.map (reduction C p t ht)
private theorem masked_translate (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (k : ℕ) (hk : 2 ≤ k) (b : ℤ)
    (d : Residue C p k) (r : A.R) :
    maskedPower C p k b (d + residueMap C p k (generator C p ^ (k-1) * r)) =
      maskedPower C p k b d := by
  rw [maskedPower_eq_reduction C p k (by omega), maskedPower_eq_reduction C p k (by omega)]
  apply congrArg (chi (σ := σ) p ^ SArithmeticData.sexticExponent b)
  rw [(reduction C p k (by omega)).map_add]
  have hz : reduction C p k (by omega) (residueMap C p k (generator C p ^ (k-1) * r)) = 0 := by
    change Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) _ = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← (generator_generates C p).2]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨generator C p ^ (k-2) * r, ?_⟩
    rw [← mul_assoc, ← pow_succ']
    congr 1
    congr 1
    omega
  rw [hz, add_zero]
private theorem phase_translate (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k : ℕ) (a r : A.R) (d : Residue C p k)
    (v : Residue C p t) :
    psi C p (k+t) (residueMap C p (k+t)
      ((a - generator C p ^ t * (lifts C p k).val
        (d + residueMap C p k (generator C p ^ (k-1) * r))) * (lifts C p t).val v)) =
    psi C p (k+t) (residueMap C p (k+t)
      ((a - generator C p ^ t * (lifts C p k).val d) * (lifts C p t).val v)) *
    psi C p (k+t) (residueMap C p (k+t)
      (-(generator C p ^ t * (generator C p ^ (k-1) * r) * (lifts C p t).val v))) := by
  obtain ⟨z, hz⟩ := lift_difference C p k
    ((lifts C p k).val (d + residueMap C p k (generator C p ^ (k-1) * r)))
    ((lifts C p k).val d + generator C p ^ (k-1) * r) (by
      rw [map_add]
      change (FiniteTransform.residueMap A.R.toSubring (generator C p ^ k))
        ((lifts C p k).val (d + residueMap C p k (generator C p ^ (k-1) * r))) =
        (FiniteTransform.residueMap A.R.toSubring (generator C p ^ k)) ((lifts C p k).val d) + _
      rw [(lifts C p k).property, (lifts C p k).property])
  have he := eq_add_of_sub_eq hz
  have hraw :
      (a - generator C p ^ t * (lifts C p k).val (d + residueMap C p k (generator C p ^ (k-1) * r))) * (lifts C p t).val v =
      ((a - generator C p ^ t * (lifts C p k).val d) * (lifts C p t).val v) +
      (-(generator C p ^ t * (generator C p ^ (k-1) * r) * (lifts C p t).val v)) -
      generator C p ^ (k+t) * (z * (lifts C p t).val v) := by
    rw [he, pow_add]
    ring
  rw [hraw, map_sub, map_add, map_deep_zero C p (k+t) (k+t) le_rfl, sub_zero]
  exact congrArg (fun z : Circle => (z : ℂ)) ((quotientTrace C p (k+t)).map_add_eq_mul _ _)
private theorem nontrivial_translation (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k : ℕ) (ht : 0 < t) (hk : 2 ≤ k)
    (v : Residue C p t) (hv : IsUnit v) :
    ∃ r : A.R, psi C p (k+t) (residueMap C p (k+t)
      (-(generator C p ^ t * (generator C p ^ (k-1) * r) * (lifts C p t).val v))) ≠ 1 := by
  let n := t + (k-1)
  have hn : n+1 = k+t := by dsimp [n]; omega
  have hx : residueMap C p (k+t)
      (generator C p ^ n * (lifts C p t).val v) ≠ 0 := by
    rw [map_mul]
    intro h
    have hu := lifted_unit C p t (k+t) (by omega) (by omega) v hv
    apply penultimate_ne_zero C p n
    rw [hn]
    exact hu.mul_right_cancel (by simpa using h)
  obtain ⟨y, hy⟩ := quotientTrace_primitive C p (k+t) _ hx
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨r, ?_⟩
  have he : -(generator C p ^ t * (generator C p ^ (k-1) * r) * (lifts C p t).val v) =
      -(generator C p ^ n * (lifts C p t).val v * r) := by
    dsimp [n]
    rw [pow_add]
    ring
  rw [he, map_neg, map_mul]
  unfold psi
  rw [AddChar.map_neg_eq_inv]
  intro h
  apply hy
  have hh : (quotientTrace C p (k+t)) (residueMap C p (k+t)
      (generator C p ^ n * (lifts C p t).val v) * residueMap C p (k+t) r) = 1 := by
    apply inv_eq_one.mp
    apply Circle.coe_injective
    exact h
  rw [← hr]
  exact hh

theorem unit_column_eq_zero (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k : ℕ) (ht : 0 < t) (hk : 2 ≤ k)
    (a : A.R) (b : ℤ) (v : Residue C p t) (hv : IsUnit v) :
    (∑ d : Residue C p k,
      if residueMap C p k a = residueMap C p k (generator C p ^ t) * d then
        maskedPower C p k b d *
          psi C p (k + t) (residueMap C p (k + t)
            ((a - generator C p ^ t * (lifts C p k).val d) * (lifts C p t).val v))
      else 0) = 0 := by
  obtain ⟨r, hr⟩ := nontrivial_translation C p t k ht hk v hv
  let δ := residueMap C p k (generator C p ^ (k-1) * r)
  let c := psi C p (k+t) (residueMap C p (k+t)
    (-(generator C p ^ t * (generator C p ^ (k-1) * r) * (lifts C p t).val v)))
  let f := fun d : Residue C p k =>
    if residueMap C p k a = residueMap C p k (generator C p ^ t) * d then
      maskedPower C p k b d * psi C p (k+t) (residueMap C p (k+t)
        ((a - generator C p ^ t * (lifts C p k).val d) * (lifts C p t).val v))
    else 0
  change (∑ d, f d) = 0
  have hδ : residueMap C p k (generator C p ^ t) * δ = 0 := by
    dsimp [δ]
    rw [← map_mul]
    have he : generator C p ^ t * (generator C p ^ (k-1) * r) = generator C p ^ (t+(k-1)) * r := by
      rw [pow_add, mul_assoc]
    rw [he]
    exact map_deep_zero C p k (t+(k-1)) (by omega) r
  have hf (d : Residue C p k) : f (d + δ) = f d * c := by
    have hc : residueMap C p k (generator C p ^ t) * (d + δ) =
        residueMap C p k (generator C p ^ t) * d := by rw [mul_add, hδ, add_zero]
    dsimp [f]
    rw [hc]
    split_ifs with hd
    · dsimp [δ, c]
      rw [masked_translate C p k hk b d r, phase_translate C p t k a r d v]
      ring
    · simp
  have hs : (∑ d, f d) = (∑ d, f d) * c := by
    calc
      (∑ d, f d) = ∑ d, f (d + δ) := (Fintype.sum_equiv (Equiv.addRight δ) _ _ (fun _ => rfl)).symm
      _ = ∑ d, f d * c := Finset.sum_congr rfl (fun d _ => hf d)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hz : (∑ d, f d) * (c-1) = 0 := by
    rw [mul_sub, mul_one, ← hs, sub_self]
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hr)

end DedekindZetaZeroFree.LocalFiniteSums.HigherTranslationCancellation

end

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSums.PrimePowerFourier
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

 noncomputable def fiberMap (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ) :
    Residue C p 1 × Residue C p n → Residue C p (n+1) :=
  fun v => residueMap C p (n+1) ((lifts C p 1).val v.1 + generator C p * (lifts C p n).val v.2)
private lemma difference (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (n : ℕ) (x y : A.R) (h : residueMap C p n x = residueMap C p n y) :
    ∃ r : A.R, x-y = generator C p ^ n * r := by
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
private theorem fiberMap_bijective (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) : Function.Bijective (fiberMap C p n) := by
  have hg := (generator_generates C p).1
  have hl (m : ℕ) (v : Residue C p m) : residueMap C p m ((lifts C p m).val v) = v :=
    (lifts C p m).property v
  constructor
  · intro v w h
    obtain ⟨r, hr⟩ := difference C p (n+1) _ _ h
    have hv : v.1 = w.1 := by
      have hv' : residueMap C p 1 ((lifts C p 1).val v.1) =
          residueMap C p 1 ((lifts C p 1).val w.1) := by
        apply Ideal.Quotient.eq.mpr
        apply Ideal.mem_span_singleton.mpr
        refine ⟨generator C p ^ n * r - (lifts C p n).val v.2 + (lifts C p n).val w.2, ?_⟩
        calc
          _ = generator C p ^ (n+1) * r - generator C p *
              ((lifts C p n).val v.2 - (lifts C p n).val w.2) := by linear_combination hr
          _ = _ := by rw [pow_succ]; ring
      simpa only [hl] using hv'
    apply Prod.ext hv
    have hh : (lifts C p 1).val v.1 = (lifts C p 1).val w.1 := congrArg _ hv
    have hj : (lifts C p n).val v.2 - (lifts C p n).val w.2 = generator C p ^ n * r := by
      apply mul_left_cancel₀ hg
      calc
        _ = generator C p ^ (n+1) * r := by linear_combination hr - hh
        _ = _ := by rw [pow_succ]; ring
    have he : residueMap C p n ((lifts C p n).val v.2) =
        residueMap C p n ((lifts C p n).val w.2) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨r, hj⟩)
    simpa only [hl] using he
  · intro m
    let x := (lifts C p (n+1)).val m
    let v := residueMap C p 1 x
    obtain ⟨j, hj⟩ := difference C p 1 x ((lifts C p 1).val v) (by rw [hl])
    refine ⟨(v, residueMap C p n j), ?_⟩
    change residueMap C p (n+1) ((lifts C p 1).val v + generator C p *
      (lifts C p n).val (residueMap C p n j)) = m
    rw [← hl (n+1) m]
    obtain ⟨r, hr⟩ := difference C p n ((lifts C p n).val (residueMap C p n j)) j (hl n _)
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨r, ?_⟩
    change (lifts C p 1).val v + generator C p *
      (lifts C p n).val (residueMap C p n j) - x = generator C p ^ (n+1) * r
    simp only [pow_one] at hj
    calc
      _ = generator C p * (generator C p ^ n * r) := by
        linear_combination generator C p * hr - hj
      _ = _ := by rw [pow_succ]; ring

private lemma unit_power_iff (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x : A.R) :
    IsUnit (residueMap C p (n+1) x) ↔ IsUnit (residueMap C p 1 x) := by
  change IsUnit (Ideal.Quotient.mk (Ideal.span {generator C p ^ (n+1)}) x) ↔
    IsUnit (Ideal.Quotient.mk (Ideal.span {generator C p ^ 1}) x)
  rw [pow_one, ← Ideal.span_singleton_pow]
  exact Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk _ (by omega)
private lemma fiber_mask (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (a : ℤ) (x : Residue C p 1) (y : Residue C p n) :
    maskedPower C p (n+1) a (fiberMap C p n (x,y)) = maskedPower C p 1 a x := by
  have hl (m : ℕ) (v : Residue C p m) : residueMap C p m ((lifts C p m).val v) = v :=
    (lifts C p m).property v
  have hg : residueMap C p 1 (generator C p) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {generator C p ^ 1}) _ = 0
    rw [pow_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hu : IsUnit (fiberMap C p n (x,y)) ↔ IsUnit x := by
    rw [fiberMap, unit_power_iff]
    simp only [map_add, map_mul, hg, zero_mul, add_zero, hl]
  have hred : reduction C p (n+1) (by omega) (fiberMap C p n (x,y)) =
      reduction C p 1 (by omega) x := by
    have hr (m : ℕ) (hm : m ≠ 0) (r : A.R) :
        reduction C p m hm (residueMap C p m r) =
          Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) r := rfl
    rw [fiberMap, hr]
    conv_rhs => rw [← hl 1 x, hr]
    change Ideal.Quotient.mk (A.extendIdeal (primeIdeal p))
      ((lifts C p 1).val x + generator C p * (lifts C p n).val y) =
      Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) ((lifts C p 1).val x)
    have hg' : Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (generator C p) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [← (generator_generates C p).2]
      exact Ideal.subset_span (by simp)
    simp only [map_add, map_mul, hg', zero_mul, add_zero]
  simp only [maskedPower, Nat.succ_ne_zero, dif_neg, hu, hred, one_ne_zero]

private lemma fiber_phase (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n J : ℕ) (x : Residue C p 1) (y : Residue C p n) :
    psi C p (n+1) (residueMap C p (n+1) (generator C p ^ J) * fiberMap C p n (x,y)) =
      psi C p (n+1) (residueMap C p (n+1)
        (generator C p ^ J * (lifts C p 1).val x)) *
      psi C p n (residueMap C p n (generator C p ^ J) * y) := by
  have hg : (generator C p : F) ≠ 0 := by exact_mod_cast (generator_generates C p).1
  have hl : residueMap C p n ((lifts C p n).val y) = y := (lifts C p n).property y
  rw [fiberMap, ← map_mul, psi_residueMap]
  conv_rhs => arg 2; rw [← hl, ← map_mul, psi_residueMap]
  rw [psi_residueMap]
  simp only [Prod.fst, Prod.snd]
  have heq : ((generator C p ^ J * ((lifts C p 1).val x + generator C p *
      (lifts C p n).val y) : A.R) : F) / (generator C p ^ (n+1) : A.R) =
      ((generator C p ^ J * (lifts C p 1).val x : A.R) : F) / (generator C p ^ (n+1) : A.R) +
      ((generator C p ^ J * (lifts C p n).val y : A.R) : F) / (generator C p ^ n : A.R) := by
    push_cast
    generalize ((lifts C p 1).val x : F) = X
    generalize ((lifts C p n).val y : F) = Y
    rw [pow_succ]
    field_simp
    <;> ring
  rw [heq, AddChar.map_add_eq_mul]
  rfl
private lemma phase_descend (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n J : ℕ) (hJ : n ≤ J) (x : Residue C p 1) :
    psi C p (n+1) (residueMap C p (n+1) (generator C p ^ J * (lifts C p 1).val x)) =
      psi C p 1 (residueMap C p 1 (generator C p ^ (J-n)) * x) := by
  have hl : residueMap C p 1 ((lifts C p 1).val x) = x := (lifts C p 1).property x
  have hg : (generator C p : F) ≠ 0 := by exact_mod_cast (generator_generates C p).1
  conv_rhs => rw [← hl, ← map_mul, psi_residueMap]
  rw [psi_residueMap]
  congr 2
  push_cast
  generalize ((lifts C p 1).val x : F) = X
  have he : (generator C p : F) ^ J = (generator C p : F) ^ (J-n) *
      (generator C p : F) ^ n := by rw [← pow_add, Nat.sub_add_cancel hJ]
  rw [he, pow_succ, pow_one]
  field_simp

private lemma generator_nonunit (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : ¬ IsUnit (generator C p) := by
  have hI : A.extendIdeal (primeIdeal p) ≠ ⊤ :=
    A.residue_extendIdeal_ne_top (primeIdeal p) p.val.isPrime.ne_top
  letI : Nontrivial (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
    Ideal.Quotient.nontrivial_iff.mpr hI
  intro hu
  have hh := hu.map (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)))
  have hg : Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (generator C p) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← (generator_generates C p).2]
    exact Ideal.subset_span (by simp)
  rw [hg] at hh
  exact not_isUnit_zero hh
private lemma residue_pow_zero (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n J : ℕ) :
    residueMap C p n (generator C p ^ J) = 0 ↔ n ≤ J := by
  change Ideal.Quotient.mk (Ideal.span {generator C p ^ n}) (generator C p ^ J) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow_iff (generator_generates C p).1 (generator_nonunit C p)
private lemma residue_card (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) :
    (Fintype.card (Residue C p n) : ℂ) = (Q p : ℂ) ^ n := by
  have hgen : A.Generates (powerIdeal p n) (generator C p ^ n) := by
    refine ⟨pow_ne_zero _ (generator_generates C p).1, ?_⟩
    rw [← Ideal.span_singleton_pow, (generator_generates C p).2]
    exact (Ideal.map_pow _ _ _).symm
  have he : Nat.card (Residue C p n) = Ideal.absNorm (p.val.asIdeal ^ n) := by
    change Nat.card (A.R ⧸ Ideal.span {generator C p ^ n}) = _
    rw [hgen.2]
    exact A.exteriorResidue_card (powerIdeal p n)
  rw [Nat.card_eq_fintype_card] at he
  rw [he]
  simp [Q, SArithmeticData.exteriorNorm, idealNorm, primeIdeal, map_pow]

theorem masked_fourier_prime_power (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n M : ℕ) (hn : 0 < n) (a : ℤ) :
    (∑ v : Residue C p n, maskedPower C p n a v *
      psi C p n (residueMap C p n (generator C p ^ M) * v)) =
      if n - 1 ≤ M then
        (Q p : ℂ) ^ (n - 1) * T C p a
          (residueMap C p 1 (generator C p ^ (M - (n - 1))))
      else 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [← Fintype.sum_bijective (fiberMap C p r) (fiberMap_bijective C p r)
    (fun z => maskedPower C p (r+1) a (fiberMap C p r z) *
      psi C p (r+1) (residueMap C p (r+1) (generator C p ^ M) * fiberMap C p r z))
    (fun v => maskedPower C p (r+1) a v *
      psi C p (r+1) (residueMap C p (r+1) (generator C p ^ M) * v)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [fiber_mask, fiber_phase, ← mul_assoc, ← Finset.mul_sum]
  have hs : (∑ y : Residue C p r, psi C p r (residueMap C p r (generator C p ^ M) * y)) =
      if r ≤ M then (Fintype.card (Residue C p r) : ℂ) else 0 := by
    simp_rw [mul_comm]
    rw [psi_sum_mul, residue_pow_zero]
    split_ifs <;> rfl
  simp_rw [hs]
  by_cases hM : r ≤ M
  · simp only [hM, if_true]
    simp_rw [phase_descend C p r M hM]
    rw [residue_card]
    unfold T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  · simp [hM]

end DedekindZetaZeroFree.LocalFiniteSums.PrimePowerFourier

end

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSums
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem norm_char_le {R : Type*} [CommRing R] [Finite R]
    (χ : MulChar R ℂ) (x : R) : ‖χ x‖ ≤ 1 := by
  classical
  letI := Fintype.ofFinite Rˣ
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have h := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)
    simpa only [MulChar.coe_equivToUnitHom] using h.le
  · simp [MulChar.map_nonunit χ hx]
private theorem norm_mask_le (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (a : ℤ) (x : Residue C p n) :
    ‖maskedPower C p n a x‖ ≤ 1 := by
  unfold maskedPower
  split_ifs with hn hx
  · simp
  · letI := A.exteriorResidue_finite (primeIdeal p)
    exact norm_char_le _ _
  · simp
private theorem card_residue (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) : (Fintype.card (Residue C p n) : ℝ) = Q p ^ n := by
  have hg : A.Generates (powerIdeal p n) (generator C p ^ n) := by
    refine ⟨pow_ne_zero _ (generator_generates C p).1, ?_⟩
    rw [← Ideal.span_singleton_pow, (generator_generates C p).2]
    exact (Ideal.map_pow _ _ _).symm
  have hc := A.exteriorResidue_card (powerIdeal p n)
  rw [← hg.2] at hc
  change Nat.card (Residue C p n) = _ at hc
  rw [Nat.card_eq_fintype_card] at hc
  rw [hc]
  simp [Q, SArithmeticData.exteriorNorm, powerIdeal, ExteriorIdealEuler.pow, idealNorm]

private theorem tau_norm_le (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : ‖tau C p 1‖ ≤ Real.sqrt (Q p) := by
  have h := NormalizedProbe.PrincipalData.norm_idealGauss_le_one A σ hS (primeIdeal p)
    (generator C p) (generator_generates C p) 1
  have hg : A.Generates (primeIdeal p) (generator C p) := generator_generates C p
  have he : powerIdeal p 1 = primeIdeal p := by apply Subtype.ext; simp [powerIdeal, ExteriorIdealEuler.pow]
  have hq : Ideal.span ({generator C p} : Set A.R) = A.extendIdeal (primeIdeal p) := hg.2
  let e : Residue C p 1 ≃+* (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
    Ideal.quotientEquivAlgOfEq ℤ (by
      change Ideal.span ({generator C p ^ 1} : Set A.R) = A.extendIdeal (primeIdeal p)
      simpa only [pow_one] using hq) |>.toRingEquiv
  letI := A.exteriorResidue_finite (primeIdeal p)
  letI := Fintype.ofFinite (A.R ⧸ A.extendIdeal (primeIdeal p))
  have hm (x : Residue C p 1) : maskedPower C p 1 1 x =
      A.sexticResiduePowerChar σ (primeIdeal p) 1 (e x) := by
    unfold maskedPower
    simp only [Nat.one_ne_zero, ↓reduceDIte]
    split_ifs with hx
    · congr 1
    · apply (MulChar.map_nonunit _ _).symm
      intro h
      apply hx
      have h' : IsUnit (e.symm (e x)) := h.map e.symm.toMonoidHom
      simpa only [e.symm_apply_apply] using h'
  have hp (x : Residue C p 1) : psi C p 1 x =
      (A.residueTraceCharacter hS (primeIdeal p) (generator C p) hg (e x) : ℂ) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change psi C p 1 (residueMap C p 1 x) = _
    have cast_mk (I J : Ideal A.R) (h : I = J)
        (h' : AddChar (A.R ⧸ I) Circle = AddChar (A.R ⧸ J) Circle)
        (ψ : AddChar (A.R ⧸ I) Circle) (r : A.R) :
        h'.mp ψ (Ideal.Quotient.mk J r) = ψ (Ideal.Quotient.mk I r) := by
      subst J
      rfl
    have hg1 : A.Generates (powerIdeal p 1) (generator C p ^ 1) := by
      simpa only [he, pow_one] using hg
    have hc : quotientTrace C p 1 (residueMap C p 1 x) =
        (A.residueTraceCharacter hS (powerIdeal p 1) (generator C p ^ 1) hg1)
          (Ideal.Quotient.mk _ x) := by
      unfold quotientTrace residueMap FiniteTransform.residueMap
      apply cast_mk _ _ hg1.2.symm
    have hl : quotientTrace C p 1 (residueMap C p 1 x) =
        A.fieldTraceCharacter ((x : F) / (generator C p : F) ^ 1) := by
      rw [hc, A.residueTraceCharacter_apply]
      simp
    change (quotientTrace C p 1 (residueMap C p 1 x) : ℂ) = _
    rw [hl]
    change _ = (A.residueTraceCharacter hS (primeIdeal p) (generator C p) hg
      (Ideal.Quotient.mk _ x) : ℂ)
    rw [A.residueTraceCharacter_apply]
    simp
  have hs : tau C p 1 = ∑ x : A.R ⧸ A.extendIdeal (primeIdeal p),
      A.sexticResiduePowerChar σ (primeIdeal p) 1 x *
        (A.residueTraceCharacter hS (primeIdeal p) (generator C p) hg x : ℂ) := by
    unfold tau T
    simp only [one_mul]
    exact Fintype.sum_equiv e.toEquiv _ _ (fun x => by rw [hm, hp]; rfl)
  rw [hs]
  unfold SArithmeticData.idealGauss at h
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hpos : 0 < Q p := by
    change 0 < (Ideal.absNorm (primeIdeal p).val : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (fun hz => (primeIdeal p).property.1 (Ideal.absNorm_eq_zero_iff.mp hz))
  have hh := (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hpos)).mp h
  simpa only [mul_one] using hh
private theorem norm_T_le_test (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (a : ℤ) (y : Residue C p 1) : ‖T C p a y‖ ≤ Q p := by
  unfold T
  calc
    _ ≤ ∑ x : Residue C p 1, ‖maskedPower C p 1 a x * psi C p 1 (y * x)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : Residue C p 1, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      simpa only [norm_mul, psi, Circle.norm_coe, mul_one] using norm_mask_le C p 1 a x
    _ = Q p := by simp [card_residue C p 1]

theorem Ctk_one (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t J : ℕ) (ht : 0 < t) :
    Ctk C p t 1 J =
      if t ≤ J then
        tau C p 1 * (Q p : ℂ) ^ (t - 1) *
          T C p ((t : ℤ) - 1)
            (residueMap C p 1 (generator C p ^ (J - t)))
      else 0 := by
  rw [DepthOneShell.regroup C p t J ht]
  by_cases hJ : 1 ≤ J
  · rw [if_pos hJ, PrimePowerFourier.masked_fourier_prime_power C p t (J - 1) ht]
    have hdepth : t - 1 ≤ J - 1 ↔ t ≤ J := by omega
    have hexp : J - 1 - (t - 1) = J - t := by omega
    simp only [hdepth, hexp]
    split_ifs
    · exact (mul_assoc _ _ _).symm
    · simp
  · have hnot : ¬t ≤ J := by omega
    rw [if_neg hJ, if_neg hnot]

theorem Ctk_eq_zero_of_two_le (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (ht : 0 < t) (hk : 2 ≤ k) :
    Ctk C p t k J = 0 := by
  classical
  unfold Ctk
  calc
    _ = ∑ d : Residue C p k, ∑ v : Residue C p t,
        maskedPower C p t t v *
          (if residueMap C p k (generator C p ^ J) =
              residueMap C p k (generator C p ^ t) * d then
            maskedPower C p k k d *
              psi C p (k + t) (residueMap C p (k + t)
                ((generator C p ^ J - generator C p ^ t * (lifts C p k).val d) *
                  (lifts C p t).val v))
          else 0) := by
      apply Finset.sum_congr rfl
      intro d hd
      split_ifs with hc
      · simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        ring
      · simp
    _ = ∑ v : Residue C p t, maskedPower C p t t v *
        ∑ d : Residue C p k,
          (if residueMap C p k (generator C p ^ J) =
              residueMap C p k (generator C p ^ t) * d then
            maskedPower C p k k d *
              psi C p (k + t) (residueMap C p (k + t)
                ((generator C p ^ J - generator C p ^ t * (lifts C p k).val d) *
                  (lifts C p t).val v))
          else 0) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      by_cases hu : IsUnit v
      · rw [HigherTranslationCancellation.unit_column_eq_zero C p t k ht hk
          (generator C p ^ J) k v hu, mul_zero]
      · have hm : maskedPower C p t t v = 0 := by
          simp [maskedPower, Nat.ne_of_gt ht, hu]
        rw [hm, zero_mul]

theorem norm_Ctk_zero_le (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t J : ℕ) (ht : 0 < t) :
    ‖Ctk C p t 0 J‖ ≤ Q p ^ t := by
  classical
  unfold Ctk
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d : Residue C p 0, (Q p ^ t) := by
      apply Finset.sum_le_sum
      intro d hd
      split_ifs
      · calc
          _ ≤ 1 * (∑ _v : Residue C p t, (1 : ℝ)) := by
            apply (norm_mul _ _).le.trans
            apply mul_le_mul (norm_mask_le C p 0 0 d) _ (norm_nonneg _) (by norm_num)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
            intro v hv
            calc
              _ = ‖maskedPower C p t t v‖ * 1 := by simp only [norm_mul, psi, Circle.norm_coe]
              _ ≤ 1 := by simpa using norm_mask_le C p t t v
          _ = Q p ^ t := by simp [card_residue C p t]
      · simp only [norm_zero]
        exact pow_nonneg (by simp [Q, SArithmeticData.exteriorNorm, idealNorm]) _
    _ = Q p ^ t := by simp [card_residue C p 0]

theorem norm_Ctk_one_le (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t J : ℕ) (ht : 0 < t) :
    ‖Ctk C p t 1 J‖ ≤ Real.rpow (Q p) ((t : ℝ) + 1 / 2) := by
  have hpos : 0 < Q p := by
    change 0 < (Ideal.absNorm (primeIdeal p).val : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (fun hz => (primeIdeal p).property.1 (Ideal.absNorm_eq_zero_iff.mp hz))
  rw [Ctk_one C p t J ht]
  split_ifs with hJ
  · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    calc
      _ ≤ Real.sqrt (Q p) * Q p ^ (t - 1) * Q p := by
        apply mul_le_mul _ (norm_T_le_test C p _ _) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right (tau_norm_le C p) (pow_nonneg hpos.le _)
      _ = Real.rpow (Q p) ((t : ℝ) + 1 / 2) := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel ht, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_add hpos]
        congr 1
        ring
  · simp only [norm_zero]
    exact Real.rpow_nonneg hpos.le _

end DedekindZetaZeroFree.LocalFiniteSums

end

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.GoodPrimeSeries
section








open scoped NumberField Classical

noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSums
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private lemma good_series_Q_gt_one (p : ExteriorPrime A) : 1 < Q p := by
  change 1 < (Ideal.absNorm p.val.asIdeal : ℝ)
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.val
private lemma good_series_Ctk_bound (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (t k J : ℕ) : ‖Ctk C p t k J‖ ≤ Q p ^ (t+k) := by
  have hQ := good_series_Q_gt_one p
  have hQ0 : 0 < Q p := lt_trans zero_lt_one hQ
  rcases t with _ | t
  · rcases k with _ | k
    · simp [Ctk_zero_zero]
    · rw [Ctk_zero_pos C p (k+1) J (by omega)]
      split_ifs <;> simp only [norm_one, norm_zero, zero_add]
      · exact one_le_pow₀ hQ.le
      · positivity
  · rcases k with _ | _ | k
    · simpa using norm_Ctk_zero_le C p (t+1) J (by omega)
    · refine (norm_Ctk_one_le C p (t+1) J (by omega)).trans ?_
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hQ.le
      push_cast
      linarith
    · rw [Ctk_eq_zero_of_two_le C p (t+1) (k+2) J (by omega) (by omega)]
      simp only [norm_zero]
      positivity
private lemma good_series_vartheta_norm (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) : ‖vartheta C p‖ = 1 := by
  exact Circle.norm_coe _
private lemma good_series_qPower_norm (p : ExteriorPrime A) (s : ℂ) :
    ‖qPower p s‖ = Real.exp (s.re * Real.log (Q p)) := by
  simp [qPower, Complex.norm_exp]
private lemma good_series_term_bound (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1}) (e : Fin 2) (l k m : ℕ) (ξ w z : ℂ) :
    ‖seriesTerm C p j θ e l k m ξ w z‖ ≤
      (‖gammaTwo C p‖ * Real.exp ((1/2 - ξ.re) * Real.log (Q p))) ^ e.val *
      (Real.exp ((2 - 3 * ξ.re) * Real.log (Q p))) ^ l *
      (Real.exp ((1 - w.re) * Real.log (Q p))) ^ k *
      (Real.exp ((-6 * z.re) * Real.log (Q p))) ^ m := by
  have hQ0 : 0 < Q p := lt_trans zero_lt_one (good_series_Q_gt_one p)
  have hc := good_series_Ctk_bound C p (e.val + 3*l) k (j.val+6*m)
  have hpow : Q p ^ (e.val+3*l+k) =
      Real.exp (((e.val+3*l+k : ℕ) : ℝ) * Real.log (Q p)) := by
    rw [Real.exp_nat_mul, Real.exp_log hQ0]
  unfold seriesTerm
  simp only [norm_mul, norm_pow, norm_zpow, θ.property, one_zpow, good_series_vartheta_norm,
    one_pow, mul_one, good_series_qPower_norm]
  calc
    _ ≤ ‖gammaTwo C p‖ ^ e.val * Q p ^ (e.val+3*l+k) *
        Real.exp ((-(e.val : ℂ) * (1/2+ξ) - (l : ℂ) * (1+3*ξ) -
          (k : ℂ)*w - 6*(m : ℂ)*z).re * Real.log (Q p)) := by
      gcongr
    _ = _ := by
      rw [hpow, mul_pow]
      simp only [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      simp
      push_cast
      ring

theorem good_euler_series_summable (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1})
    (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      ‖seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 ξ w z‖) := by
  let a := ‖gammaTwo C p‖ * Real.exp ((1/2 - ξ.re) * Real.log (Q p))
  let b := Real.exp ((2 - 3*ξ.re) * Real.log (Q p))
  let c := Real.exp ((1-w.re) * Real.log (Q p))
  let d := Real.exp ((-6*z.re) * Real.log (Q p))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hd : 0 ≤ d := (Real.exp_pos _).le
  have hlog : 0 < Real.log (Q p) := Real.log_pos (good_series_Q_gt_one p)
  have sb : Summable (fun l : ℕ => b^l) := by
    apply summable_geometric_of_lt_one hb
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (by linarith) hlog
  have sc : Summable (fun k : ℕ => c^k) := by
    apply summable_geometric_of_lt_one hc
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (by linarith) hlog
  have sd : Summable (fun m : ℕ => d^m) := by
    apply summable_geometric_of_lt_one hd
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (by linarith) hlog
  have sa : Summable (fun e : Fin 2 => a^e.val) := (hasSum_fintype _).summable
  have scd := sc.mul_of_nonneg sd (fun _ => pow_nonneg hc _) (fun _ => pow_nonneg hd _)
  have sbcd := sb.mul_of_nonneg scd (fun _ => pow_nonneg hb _) (by intro i; exact mul_nonneg (pow_nonneg hc _) (pow_nonneg hd _))
  have sall := sa.mul_of_nonneg sbcd (fun _ => pow_nonneg ha _) (by intro i; exact mul_nonneg (pow_nonneg hb _) (mul_nonneg (pow_nonneg hc _) (pow_nonneg hd _)))
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) sall
  simpa only [a, b, c, d, mul_assoc] using
    good_series_term_bound C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 ξ w z

theorem good_euler_geometric_shell_sum (V W D E q : ℂ) (hE : ‖E‖ < 1) :
    (∑' d : ℕ, (E ^ (d + 1) * ((1 - q⁻¹) / (1 - V) + W) -
      D * E ^ d * (1 + (q - 1) * W * V / (1 - V)))) =
      E / (1 - E) * ((1 - q⁻¹) / (1 - V) + W) -
      D / (1 - E) * (1 + (q - 1) * W * V / (1 - V)) := by
  have sE := summable_geometric_of_norm_lt_one hE
  have sEp : Summable (fun d : ℕ => E ^ (d + 1)) := by
    simpa only [pow_succ] using sE.mul_right E
  rw [(sEp.mul_right _).tsum_sub ((sE.mul_left D).mul_right _),
    tsum_mul_right, tsum_mul_right, tsum_mul_left]
  have hp : (∑' d : ℕ, E ^ (d + 1)) = E / (1 - E) := by
    simp only [pow_succ, tsum_mul_right, tsum_geometric_of_norm_lt_one hE, div_eq_mul_inv]
    ring
  rw [hp, tsum_geometric_of_norm_lt_one hE]
  simp only [div_eq_mul_inv]

open CanonicalLocalGaussTable CanonicalGaussInversePower

private lemma good_strict_tau_period (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (a b : ℤ) (h : a % 6 = b % 6) : tau C p a = tau C p b := by
  unfold tau
  rw [T_eq_finiteField, T_eq_finiteField]
  simp only [SArithmeticData.sexticExponent, h]
private lemma good_strict_shell_six_kzero (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (d m : ℕ) (hd : 0 < d) :
    Ctk C p (6*d) 0 (6*m) =
      if d ≤ m then (Q p : ℂ)^(6*d-1)*((Q p : ℂ)-1) else 0 := by
  rw [Ctk_pos_zero C p _ _ (by omega), T_generator_power]
  have hdvd : (6 : ℤ) ∣ (6*d : ℕ) := by exact ⟨(d : ℤ), by push_cast; ring⟩
  simp only [hdvd, if_true]
  have hle : 6*d-1 ≤ 6*m ↔ d ≤ m := by omega
  by_cases hdm : d ≤ m
  · have hne : 6*m-(6*d-1) ≠ 0 := by omega
    simp [hle, hdm, hne]
  · simp [hle, hdm]
private lemma good_strict_shell_six_kone (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (d m : ℕ) (hd : 0 < d) :
    Ctk C p (6*d) 1 (6*m) =
      if d = m then (Q p : ℂ)^(6*d) else 0 := by
  rw [Ctk_one C p _ _ (by omega), T_generator_power]
  have hndvd : ¬ (6 : ℤ) ∣ (6*d : ℕ) - 1 := by
    rw [Int.dvd_iff_emod_eq_zero]; push_cast; omega
  have htau : tau C p ((6*d : ℕ)-1) = tau C p 5 := by
    apply good_strict_tau_period; push_cast; omega
  simp only [hndvd, if_false, htau]
  by_cases hdm : d = m
  · subst m
    simp only [le_refl, if_true, Nat.sub_self]
    rw [mul_right_comm, tau_one_mul_tau_five, ← pow_succ']
    congr 1; omega
  · by_cases hle : 6*d ≤ 6*m
    · have hne : 6*m-6*d ≠ 0 := by omega
      simp [hdm, hle, hne]
    · simp [hdm, hle]
private lemma good_strict_shell_one_kzero (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (d m : ℕ) :
    Ctk C p (6*d+1) 0 (6*m) =
      if d = m then (Q p : ℂ)^(6*d)*tau C p 1 else 0 := by
  rw [Ctk_pos_zero C p _ _ (by omega), T_generator_power]
  have hndvd : ¬ (6 : ℤ) ∣ (6*d+1 : ℕ) := by
    rw [Int.dvd_iff_emod_eq_zero]; push_cast; omega
  have htau : tau C p (6*d+1 : ℕ) = tau C p 1 := by
    apply good_strict_tau_period; push_cast; omega
  simp only [Nat.add_sub_cancel, hndvd, if_false, htau]
  by_cases hdm : d = m
  · subst m; simp
  · by_cases hle : 6*d ≤ 6*m
    · have hne : 6*m-6*d ≠ 0 := by omega
      simp [hdm, hle, hne]
    · simp [hdm, hle]
private lemma good_strict_shell_one_kone (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (d m : ℕ) :
    Ctk C p (6*d+1) 1 (6*m) =
      if d < m then tau C p 1 * (Q p : ℂ)^(6*d)*((Q p : ℂ)-1) else 0 := by
  rw [Ctk_one C p _ _ (by omega), T_generator_power]
  have hdvd : (6 : ℤ) ∣ (6*d+1 : ℕ)-1 := by
    exact ⟨(d : ℤ), by push_cast; ring⟩
  have hle : 6*d+1 ≤ 6*m ↔ d < m := by omega
  simp only [Nat.add_sub_cancel, hdvd, if_true, hle]
  by_cases hdm : d < m
  · have hne : 6*m-(6*d+1) ≠ 0 := by omega
    simp [hdm, hne]
  · simp [hdm]
private lemma good_strict_shell_odd_zero (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (e : Fin 2) (d k m : ℕ) : Ctk C p (e.val+3*(2*d+1)) k (6*m) = 0 := by
  have ht : 0 < e.val+3*(2*d+1) := by omega
  have hndvd : ¬ (6 : ℤ) ∣ (e.val+3*(2*d+1) : ℕ) := by
    rw [Int.dvd_iff_emod_eq_zero]; push_cast; omega
  have hndvd' : ¬ (6 : ℤ) ∣ (e.val+3*(2*d+1) : ℕ)-1 := by
    rw [Int.dvd_iff_emod_eq_zero]; push_cast; omega
  push_cast at hndvd hndvd'
  rcases k with _ | _ | k
  · rw [Ctk_pos_zero C p _ _ ht, T_generator_power]
    by_cases hle : e.val+3*(2*d+1)-1 ≤ 6*m
    · have he := e.isLt
      have hne : 6*m-(e.val+3*(2*d+1)-1) ≠ 0 := by omega
      simp [hle, hne, hndvd]
    · simp [hle]
  · rw [Ctk_one C p _ _ ht, T_generator_power]
    by_cases hle : e.val+3*(2*d+1) ≤ 6*m
    · have hne : 6*m-(e.val+3*(2*d+1)) ≠ 0 := by omega
      simp [hle, hne, hndvd']
    · simp [hle]
  · exact Ctk_eq_zero_of_two_le C p _ _ _ ht (by omega)
private lemma good_strict_qp_add (p : ExteriorPrime A) (s t : ℂ) : qPower p (s+t) = qPower p s * qPower p t := by
  unfold qPower; rw [add_mul, Complex.exp_add]
private lemma good_strict_qp_nat_mul (p : ExteriorPrime A) (s : ℂ) (n : ℕ) : qPower p (n*s) = qPower p s ^ n := by
  unfold qPower; rw [mul_assoc, Complex.exp_nat_mul]
private lemma good_strict_qp_nat (p : ExteriorPrime A) (n : ℕ) : qPower p n = (Q p : ℂ)^n := by
  have hQ : 0 < Q p := by
    change 0 < (Ideal.absNorm p.val.asIdeal : ℝ)
    exact_mod_cast lt_trans (by decide : 0 < 1) (NumberField.HeightOneSpectrum.one_lt_absNorm p.val)
  rw [show (n : ℂ) = n*(1 : ℂ) by ring, good_strict_qp_nat_mul]
  simp [qPower, ← Complex.ofReal_exp, Real.exp_log hQ]
private lemma good_strict_weight_even (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (θ : {θ : ℂ // ‖θ‖ = 1}) (hθ6 : θ.val^6 = 1)
    (e : Fin 2) (d k m : ℕ) (ξ w z : ℂ) :
    seriesTerm C p 0 θ e (2*d) k m ξ w z =
      (gammaTwo C p * vartheta C p * θ.val⁻¹ * qPower p (-1/2-ξ))^e.val *
      (vartheta C p^6 * qPower p (-2-6*ξ))^d *
      (θ.val*qPower p (-w))^k * qPower p (-6*z)^m *
      Ctk C p (e.val+6*d) k (6*m) := by
  have hne : θ.val ≠ 0 := by intro h; have := θ.property; simp [h] at this
  have hpow : θ.val ^ ((k : ℤ)-(e.val : ℤ)-3*((2*d : ℕ) : ℤ)) = θ.val^k * (θ.val⁻¹)^e.val := by
    rw [show (k : ℤ)-(e.val : ℤ)-3*((2*d : ℕ) : ℤ) = (k : ℤ)-(e.val : ℤ)-(6:ℤ)*(d:ℤ) by push_cast; ring,
      zpow_sub₀ hne, zpow_sub₀ hne, zpow_natCast, zpow_natCast, zpow_mul,
      zpow_ofNat, hθ6, one_zpow, div_one, div_eq_mul_inv, inv_pow]
  have hq : qPower p (-(e.val : ℂ)*(1/2+ξ)-(2*d : ℕ)*(1+3*ξ)-(k : ℂ)*w-6*(m : ℂ)*z) =
      qPower p (-1/2-ξ)^e.val * qPower p (-2-6*ξ)^d * qPower p (-w)^k * qPower p (-6*z)^m := by
    rw [show -(e.val : ℂ)*(1/2+ξ)-(2*d : ℕ)*(1+3*ξ)-(k : ℂ)*w-6*(m : ℂ)*z =
      ((e.val : ℂ)*(-1/2-ξ)+(d : ℂ)*(-2-6*ξ)+(k : ℂ)*(-w))+(m : ℂ)*(-6*z) by push_cast; ring]
    simp only [good_strict_qp_add, good_strict_qp_nat_mul]
  unfold seriesTerm
  simp only [Fin.val_zero, zero_add, show 3*(2*d)=6*d by omega]
  rw [hpow, hq, pow_add, pow_mul]
  simp only [mul_pow]
  ring
private lemma good_strict_geom_tail (V : ℂ) (hV : ‖V‖ < 1) (d : ℕ) :
    (∑' m : ℕ, if d ≤ m then V^m else 0) = V^d/(1-V) := by
  have hi : Function.Injective (fun n : ℕ => n+d) := by intro a b h; dsimp at h; omega
  have hs : Function.support (fun m : ℕ => if d ≤ m then V^m else 0) ⊆
      Set.range (fun n : ℕ => n+d) := by
    intro m hm
    have hdm : d ≤ m := by by_contra h; simp [h] at hm
    exact ⟨m-d, by dsimp; omega⟩
  rw [← hi.tsum_eq hs]
  simp only [Nat.le_add_left, if_true, pow_add, tsum_mul_right,
    tsum_geometric_of_norm_lt_one hV, div_eq_mul_inv]
  ring
private lemma good_strict_geom_strict_tail (V : ℂ) (hV : ‖V‖ < 1) (d : ℕ) :
    (∑' m : ℕ, if d < m then V^m else 0) = V^(d+1)/(1-V) := by
  simpa only [Nat.succ_le_iff] using good_strict_geom_tail V hV (d+1)
private lemma good_strict_even_shell_sum_zero (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (B W V : ℂ) (hV : ‖V‖ < 1) (d : ℕ) (hd : 0 < d) :
    (∑' k : ℕ, ∑' m : ℕ, B^d*W^k*V^m*Ctk C p (6*d) k (6*m)) =
      (B*(Q p : ℂ)^6*V)^d * ((1-(Q p : ℂ)⁻¹)/(1-V)+W) := by
  have hk (k : ℕ) (hk : 2 ≤ k) :
      (∑' m : ℕ, B^d*W^k*V^m*Ctk C p (6*d) k (6*m)) = 0 := by
    simp_rw [Ctk_eq_zero_of_two_le C p (6*d) k _ (by omega) hk, mul_zero]
    exact tsum_zero
  have hsplit :
      (∑' k : ℕ, ∑' m : ℕ, B^d*W^k*V^m*Ctk C p (6*d) k (6*m)) =
      (∑' m : ℕ, B^d*V^m*Ctk C p (6*d) 0 (6*m)) +
      (∑' m : ℕ, B^d*W*V^m*Ctk C p (6*d) 1 (6*m)) := by
    rw [tsum_eq_sum (s := {0,1}) (by intro k h; apply hk; simp at h; omega)]
    simp
  rw [hsplit]
  simp_rw [good_strict_shell_six_kzero C p d _ hd, good_strict_shell_six_kone C p d _ hd]
  have heq : (∑' m : ℕ, B^d*W*V^m*(if d=m then (Q p : ℂ)^(6*d) else 0)) =
      B^d*W*V^d*(Q p : ℂ)^(6*d) := by
    simp_rw [mul_ite, mul_zero]
    exact tsum_ite_eq' d _
  rw [heq]
  have ht : (∑' m : ℕ, B^d*V^m*(if d ≤ m then (Q p : ℂ)^(6*d-1)*((Q p : ℂ)-1) else 0)) =
      B^d*(Q p : ℂ)^(6*d-1)*((Q p : ℂ)-1)*(V^d/(1-V)) := by
    calc
      _ = ∑' m : ℕ, (B^d*(Q p : ℂ)^(6*d-1)*((Q p : ℂ)-1))*(if d ≤ m then V^m else 0) := by
        congr 1; funext m; split_ifs <;> ring
      _ = _ := by rw [tsum_mul_left, good_strict_geom_tail V hV d]
  rw [ht]
  have hQ : (Q p : ℂ) ≠ 0 := by
    have : 1 < Q p := by
      change 1 < (Ideal.absNorm p.val.asIdeal : ℝ)
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.val
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hpow : (Q p : ℂ)^(6*d-1) = (Q p : ℂ)^(6*d) * (Q p : ℂ)⁻¹ := by
    rw [pow_sub₀ _ hQ (by omega), pow_one]
  rw [hpow]
  simp only [mul_pow, ← pow_mul]
  field_simp
  <;> ring
private lemma good_strict_even_shell_sum_one (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (H B W V : ℂ) (hV : ‖V‖ < 1) (d : ℕ) :
    (∑' k : ℕ, ∑' m : ℕ, H*B^d*W^k*V^m*Ctk C p (6*d+1) k (6*m)) =
      H*tau C p 1*(B*(Q p : ℂ)^6*V)^d * (1+((Q p : ℂ)-1)*W*V/(1-V)) := by
  have hk (k : ℕ) (hk : 2 ≤ k) :
      (∑' m : ℕ, H*B^d*W^k*V^m*Ctk C p (6*d+1) k (6*m)) = 0 := by
    simp_rw [Ctk_eq_zero_of_two_le C p (6*d+1) k _ (by omega) hk, mul_zero]
    exact tsum_zero
  rw [tsum_eq_sum (s := {0,1}) (by intro k h; apply hk; simp at h; omega)]
  simp only [Finset.sum_insert (by simp : (0 : ℕ) ∉ {1}), Finset.sum_singleton,
    pow_zero, pow_one, mul_one]
  simp_rw [good_strict_shell_one_kzero C p d _, good_strict_shell_one_kone C p d _]
  have heq : (∑' m : ℕ, H*B^d*V^m*(if d=m then (Q p : ℂ)^(6*d)*tau C p 1 else 0)) =
      H*B^d*V^d*(Q p : ℂ)^(6*d)*tau C p 1 := by
    simp_rw [mul_ite, mul_zero]
    simpa only [mul_assoc] using tsum_ite_eq' d (fun m => H*B^d*V^m*((Q p : ℂ)^(6*d)*tau C p 1))
  rw [heq]
  have ht : (∑' m : ℕ, H*B^d*W*V^m*(if d < m then tau C p 1*(Q p : ℂ)^(6*d)*((Q p : ℂ)-1) else 0)) =
      H*B^d*W*tau C p 1*(Q p : ℂ)^(6*d)*((Q p : ℂ)-1)*(V^(d+1)/(1-V)) := by
    calc
      _ = ∑' m : ℕ, (H*B^d*W*tau C p 1*(Q p : ℂ)^(6*d)*((Q p : ℂ)-1))*(if d < m then V^m else 0) := by
        congr 1; funext m; split_ifs <;> ring
      _ = _ := by rw [tsum_mul_left, good_strict_geom_strict_tail V hV d]
  rw [ht]
  simp only [mul_pow, ← pow_mul, pow_succ, div_eq_mul_inv]
  ring
private lemma good_strict_BQV (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (ξ z : ℂ) :
    (vartheta C p^6*qPower p (-2-6*ξ))*(Q p : ℂ)^6*qPower p (-6*z) =
      vartheta C p^6*qPower p (4-6*ξ)*qPower p (-6*z) := by
  rw [← good_strict_qp_nat p 6]
  rw [mul_assoc (vartheta C p^6), ← good_strict_qp_add]
  congr 2; congr 1; ring
private lemma good_strict_Htau (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (θ : {θ : ℂ // ‖θ‖ = 1}) (ξ : ℂ) :
    (gammaTwo C p*vartheta C p*θ.val⁻¹*qPower p (-1/2-ξ))*tau C p 1 =
      -(η p.val.asIdeal*star θ.val*qPower p (-ξ)) := by
  have hinv : θ.val⁻¹ = star θ.val := by
    apply inv_eq_of_mul_eq_one_right
    rw [RCLike.star_def, Complex.mul_conj', θ.property]
    norm_num
  rw [show (-1/2-ξ : ℂ) = -1/2+(-ξ) by ring, good_strict_qp_add]
  have hh := CanonicalGaussCorrection.gammaTwo_vartheta_tau_one C p
  calc
    _ = (gammaTwo C p*vartheta C p*tau C p 1*qPower p (-1/2))*θ.val⁻¹*qPower p (-ξ) := by ring
    _ = _ := by rw [hh, hinv]; ring
private lemma good_strict_even_shell_sum_origin (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (W V : ℂ) (hW : ‖W‖ < 1) (hV : ‖V‖ < 1) :
    (∑' k : ℕ, ∑' m : ℕ, W^k*V^m*Ctk C p 0 k (6*m)) = 1/(1-V)+W/(1-W) := by
  have hterm (k m : ℕ) : W^k*V^m*Ctk C p 0 k (6*m) =
      if k=0 then V^m else if m=0 then W^k else 0 := by
    by_cases hk : k=0
    · subst k; simp [Ctk_zero_zero]
    · rw [Ctk_zero_pos C p k _ (Nat.pos_of_ne_zero hk)]
      by_cases hm : m=0 <;> simp [hk, hm]
  have hinner (k : ℕ) : (∑' m : ℕ, W^k*V^m*Ctk C p 0 k (6*m)) =
      if k=0 then 1/(1-V) else W^k := by
    simp_rw [hterm]
    by_cases hk : k=0
    · simp [hk, tsum_geometric_of_norm_lt_one hV, div_eq_mul_inv]
    · simp [hk]
  simp_rw [hinner]
  have hs : Summable (fun k : ℕ => if k=0 then 1/(1-V) else W^k) := by
    exact (summable_geometric_of_norm_lt_one hW).congr_cofinite (by
      filter_upwards [Filter.eventually_cofinite_ne 0] with k hk
      simp [hk])
  rw [hs.tsum_eq_zero_add]
  simp only [if_true, Nat.succ_ne_zero, if_false, pow_succ,
    tsum_mul_right, tsum_geometric_of_norm_lt_one hW, div_eq_mul_inv]
  ring
private lemma good_strict_boundary_norms (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (θ : {θ : ℂ // ‖θ‖ = 1}) (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    ‖qPower p (-6*z)‖ < 1 ∧ ‖θ.val*qPower p (-w)‖ < 1 ∧
    ‖vartheta C p^6*qPower p (4-6*ξ)*qPower p (-6*z)‖ < 1 := by
  have hQ : 1 < Q p := by
    change 1 < (Ideal.absNorm p.val.asIdeal : ℝ)
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.val
  have hn (s : ℂ) : ‖qPower p s‖ = Real.exp (s.re*Real.log (Q p)) := by
    simp [qPower, Complex.norm_exp]
  have hv : ‖vartheta C p‖ = 1 := Circle.norm_coe _
  have hlog := Real.log_pos hQ
  constructor
  · rw [hn]; apply Real.exp_lt_one_iff.mpr
    apply mul_neg_of_neg_of_pos _ hlog; simp; linarith
  constructor
  · rw [norm_mul, θ.property, one_mul, hn]; apply Real.exp_lt_one_iff.mpr
    apply mul_neg_of_neg_of_pos _ hlog; simp; linarith
  · simp only [norm_mul, norm_pow, hv, one_pow, one_mul, hn, ← Real.exp_add]
    apply Real.exp_lt_one_iff.mpr
    simp; nlinarith
private lemma good_strict_ib_evaluation (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (u : A.R)
    (hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u))
    (θ : {θ : ℂ // ‖θ‖ = 1})
    (hθ : θ.val = chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u))
    (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    let V := qPower p (-6*z)
    let W := θ.val*qPower p (-w)
    let D := η p.val.asIdeal*star θ.val*qPower p (-ξ)
    let E := vartheta C p^6*qPower p (4-6*ξ)*V
    f C p 0 θ ξ w z = 1/(1-V)+W/(1-W)+
      E/(1-E)*((1-(Q p : ℂ)⁻¹)/(1-V)+W)-
      D/(1-E)*(1+((Q p : ℂ)-1)*W*V/(1-V)) := by
  let V := qPower p (-6*z)
  let W := θ.val*qPower p (-w)
  let D := η p.val.asIdeal*star θ.val*qPower p (-ξ)
  let E := vartheta C p^6*qPower p (4-6*ξ)*V
  let B := vartheta C p^6*qPower p (-2-6*ξ)
  let H := gammaTwo C p*vartheta C p*θ.val⁻¹*qPower p (-1/2-ξ)
  change f C p 0 θ ξ w z = 1/(1-V)+W/(1-W)+
    E/(1-E)*((1-(Q p : ℂ)⁻¹)/(1-V)+W)-D/(1-E)*(1+((Q p : ℂ)-1)*W*V/(1-V))
  obtain ⟨hV,hW,hE⟩ := good_strict_boundary_norms C p θ ξ w z hξ hw hz
  change ‖V‖ < 1 at hV
  change ‖W‖ < 1 at hW
  change ‖E‖ < 1 at hE
  have hθ6 : θ.val^6=1 := by rw [hθ]; exact chi_unit_sixth p _ hu
  have sall := (good_euler_series_summable C p 0 θ ξ w z hξ hw hz).of_norm
  let L (e : Fin 2) (l : ℕ) := ∑' i : ℕ × ℕ, seriesTerm C p 0 θ e l i.1 i.2 ξ w z
  have sL (e : Fin 2) : Summable (L e) := (sall.prod_factor e).prod
  have hprod (e : Fin 2) (l : ℕ) : L e l = ∑' k : ℕ, ∑' m : ℕ, seriesTerm C p 0 θ e l k m ξ w z :=
    ((sall.prod_factor e).prod_factor l).tsum_prod
  have hodd (e : Fin 2) (d : ℕ) : L e (2*d+1)=0 := by
    rw [hprod]
    have ht (k m : ℕ) : seriesTerm C p 0 θ e (2*d+1) k m ξ w z = 0 := by
      unfold seriesTerm
      simp only [Fin.val_zero, zero_add, good_strict_shell_odd_zero C p e d k m, mul_zero, zero_mul]
    simp_rw [ht, tsum_zero]
  have hi : Function.Injective (fun d : ℕ => 2*d) := by intro a b h; dsimp at h; omega
  have heven (e : Fin 2) : (∑' l, L e l) = ∑' d, L e (2*d) := by
    symm; apply hi.tsum_eq
    intro l hl
    change L e l ≠ 0 at hl
    have hmod : l % 2 = 0 := by
      by_contra hn
      have heq : l=2*(l/2)+1 := by omega
      rw [heq, hodd] at hl
      exact hl rfl
    exact ⟨l/2, by dsimp; omega⟩
  have h0 (d : ℕ) (hd : 0 < d) : L 0 (2*d) = E^d*((1-(Q p : ℂ)⁻¹)/(1-V)+W) := by
    rw [hprod]
    simp_rw [good_strict_weight_even C p θ hθ6]
    simp only [Fin.val_zero, pow_zero, one_mul, zero_add]
    rw [good_strict_even_shell_sum_zero C p B W V hV d hd]
    rw [show B*(Q p : ℂ)^6*V = E from good_strict_BQV C p ξ z]
  have h00 : L 0 0 = 1/(1-V)+W/(1-W) := by
    rw [show (0 : ℕ) = 2*0 by omega, hprod]
    simp_rw [good_strict_weight_even C p θ hθ6]
    simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_add]
    exact good_strict_even_shell_sum_origin C p W V hW hV
  have h1 (d : ℕ) : L 1 (2*d) = -D*E^d*(1+((Q p : ℂ)-1)*W*V/(1-V)) := by
    rw [hprod]
    simp_rw [good_strict_weight_even C p θ hθ6]
    simp only [Fin.val_one, pow_one]
    simp only [show 1+6*d=6*d+1 by omega]
    rw [good_strict_even_shell_sum_one C p H B W V hV d]
    rw [show B*(Q p : ℂ)^6*V = E from good_strict_BQV C p ξ z,
      show H*tau C p 1 = -D from good_strict_Htau C p θ ξ]
  have s0 : Summable (fun d : ℕ => L 0 (2*d)) := (sL 0).comp_injective hi
  unfold f
  rw [sall.tsum_prod, tsum_fintype, Fin.sum_univ_two]
  rw [(sall.prod_factor 0).tsum_prod, (sall.prod_factor 1).tsum_prod]
  change (∑' l, L 0 l)+(∑' l, L 1 l)=_
  rw [heven 0, heven 1, s0.tsum_eq_zero_add, h00]
  have h0' (d : ℕ) := h0 (d+1) (by omega)
  simp_rw [h0', h1]
  have sE := summable_geometric_of_norm_lt_one hE
  have sEp : Summable (fun d : ℕ => E^(d+1)) := by simpa only [pow_succ] using sE.mul_right E
  have sg := (sE.mul_left D).mul_right (1+((Q p : ℂ)-1)*W*V/(1-V))
  have sp := sEp.mul_right ((1-(Q p : ℂ)⁻¹)/(1-V)+W)
  have hg : (∑' d : ℕ, -D*E^d*(1+((Q p : ℂ)-1)*W*V/(1-V))) =
      -(∑' d : ℕ, D*E^d*(1+((Q p : ℂ)-1)*W*V/(1-V))) := by
    simp only [neg_mul, tsum_neg]
  rw [hg]
  rw [show (1/(1-V)+W/(1-W)+(∑' d : ℕ, E^(d+1)*((1-(Q p : ℂ)⁻¹)/(1-V)+W)))+
      -(∑' d : ℕ, D*E^d*(1+((Q p : ℂ)-1)*W*V/(1-V))) =
      1/(1-V)+W/(1-W)+((∑' d : ℕ, E^(d+1)*((1-(Q p : ℂ)⁻¹)/(1-V)+W))-
        (∑' d : ℕ, D*E^d*(1+((Q p : ℂ)-1)*W*V/(1-V)))) by ring]
  rw [← sp.tsum_sub sg, good_euler_geometric_shell_sum V W D E (Q p : ℂ) hE]
  ring

theorem good_euler_series (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (u : A.R)
    (hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u))
    (θ : {θ : ℂ // ‖θ‖ = 1})
    (hθ : θ.val = chi (σ := σ) p
      (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u))
    (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    let V := qPower p (-6 * z)
    let W := θ.val * qPower p (-w)
    let D := η p.val.asIdeal * star θ.val * qPower p (-ξ)
    let E := vartheta C p ^ 6 * qPower p (4 - 6 * ξ) * V
    Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      ‖seriesTerm C p 0 θ i.1 i.2.1 i.2.2.1 i.2.2.2 ξ w z‖) ∧
    f C p 0 θ ξ w z =
      1 / (1 - V) + W / (1 - W) +
        E / (1 - E) * ((1 - (Q p : ℂ)⁻¹) / (1 - V) + W) -
        D / (1 - E) * (1 + ((Q p : ℂ) - 1) * W * V / (1 - V)) := by
  dsimp only
  refine ⟨good_euler_series_summable C p 0 θ ξ w z hξ hw hz, ?_⟩
  exact good_strict_ib_evaluation C p u hu θ hθ ξ w z hξ hw hz

end DedekindZetaZeroFree.LocalFiniteSums

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Corrections.Definitions
section








open scoped NumberField Classical

noncomputable section
namespace DedekindZetaZeroFree.CorrectionFactors
set_option autoImplicit false

open LocalFiniteSums

abbrev Coordinates := ℂ × ℂ × ℂ

def omegaFirst : Set Coordinates :=
  {x | (499 / 500 : ℝ) - 1 / 100000 < x.1.re ∧
    (3 / 1000 : ℝ) - 1 / 100000 < x.2.1.re ∧
    (2 / 5 : ℝ) - 1 / 100000 < x.2.2.re}

def omegaSecond : Set Coordinates :=
  {x | (499 / 500 : ℝ) - 1 / 100000 < x.1.re ∧
    (19 / 20 : ℝ) - 1 / 100000 < x.2.1.re ∧
    (4 / 25 : ℝ) - 1 / 100000 < x.2.2.re}

def Omega : Set Coordinates := omegaFirst ∪ omegaSecond

theorem isOpen_Omega : IsOpen Omega := by
  exact (Contour.isOpen_box _ _ _).union (Contour.isOpen_box _ _ _)

def principalRegion : Set ℂ := {s | (2 / 3 : ℝ) < s.re}

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

structure Frequency (C : A.GeneralArithmeticContext σ η hS) where
  u : A.R
  ideal : A.Exterior
  generates : A.Generates ideal u
  allowed : A.IsAllowed C.correction.B
    (Units.mk0 (u : F) (by exact_mod_cast generates.1))
  sixthFree : ∀ p : ExteriorPrime A, idealPrimeExponent p.val.asIdeal ideal.val < 6

namespace Frequency

def j {C : A.GeneralArithmeticContext σ η hS} (U : Frequency C)
    (p : ExteriorPrime A) : Fin 6 :=
  ⟨idealPrimeExponent p.val.asIdeal U.ideal.val, U.sixthFree p⟩

theorem exists_unitPart {C : A.GeneralArithmeticContext σ η hS}
    (U : Frequency C) (p : ExteriorPrime A) :
    ∃ v : A.R, U.u = generator C p ^ (U.j p).val * v ∧
      IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) v) := by
  exact ValuationGenerator.exists_unitPart C U.ideal U.u U.generates p

def unitPart {C : A.GeneralArithmeticContext σ η hS} (U : Frequency C)
    (p : ExteriorPrime A) : A.R := Classical.choose (U.exists_unitPart p)

theorem unitPart_spec {C : A.GeneralArithmeticContext σ η hS}
    (U : Frequency C) (p : ExteriorPrime A) :
    U.u = generator C p ^ (U.j p).val * U.unitPart p ∧
      IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (U.unitPart p)) :=
  Classical.choose_spec (U.exists_unitPart p)

theorem unitPart_chi_norm {C : A.GeneralArithmeticContext σ η hS}
    (U : Frequency C) (p : ExteriorPrime A) :
    ‖chi (σ := σ) p
      (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (U.unitPart p))‖ = 1 := by
  exact LocalAlgebra.chi_norm p _ (U.unitPart_spec p).2

def theta {C : A.GeneralArithmeticContext σ η hS} (U : Frequency C)
    (p : ExteriorPrime A) : {θ : ℂ // ‖θ‖ = 1} :=
  ⟨chi (σ := σ) p
    (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (U.unitPart p)),
    U.unitPart_chi_norm p⟩

end Frequency

def V (p : ExteriorPrime A) (z : ℂ) : ℂ := qPower p (-6 * z)

def W (p : ExteriorPrime A) (u : A.R) (w : ℂ) : ℂ :=
  chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u) *
    qPower p (-w)

def D (p : ExteriorPrime A) (u : A.R) (ξ : ℂ) : ℂ :=
  η p.val.asIdeal *
    star (chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u)) *
    qPower p (-ξ)

def E (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (ξ z : ℂ) : ℂ := vartheta C p ^ 6 * qPower p (4 - 6 * ξ) * V p z

def goodRational (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (u : A.R) (ξ w z : ℂ) : ℂ :=
  let v := V p z
  let w₀ := W (σ := σ) p u w
  let d := D (σ := σ) (η := η) p u ξ
  let e := E C p ξ z
  1 / (1 - v) + w₀ / (1 - w₀) +
    e / (1 - e) * ((1 - (Q p : ℂ)⁻¹) / (1 - v) + w₀) -
    d / (1 - e) * (1 + ((Q p : ℂ) - 1) * w₀ * v / (1 - v))

def goodFactor (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (u : A.R) (ξ w z : ℂ) : ℂ :=
  (1 - V p z) * (1 - W (σ := σ) p u w) * goodRational C p u ξ w z /
    (1 - D (σ := σ) (η := η) p u ξ)

def badFactor (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1}) (ξ w z : ℂ) : ℂ :=
  (1 - V p z) * f C p j θ ξ w z

def localFactor (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C)
    (p : ExteriorPrime A) (ξ w z : ℂ) : ℂ :=
  if (U.j p).val = 0 then goodFactor C p U.u ξ w z
  else badFactor C p (U.j p) (U.theta p) ξ w z

theorem primitive_variables_zero (C : A.GeneralArithmeticContext σ η hS)
    (U : Frequency C) (p : ExteriorPrime A) (hp : (U.j p).val ≠ 0)
    (ξ w : ℂ) :
    W (σ := σ) p U.u w = 0 ∧ D (σ := σ) (η := η) p U.u ξ = 0 := by
  have hzero := ValuationGenerator.chi_eq_zero_of_decomposition C p U.u
    (U.unitPart p) (U.j p).val hp (U.unitPart_spec p).1
  simp [W, D, hzero]

def H_u (C : A.GeneralArithmeticContext σ η hS) (U : Frequency C)
    (ξ w z : ℂ) (_hm : Multipliable (fun p : ExteriorPrime A =>
      localFactor C U p ξ w z)) : ℂ :=
  ∏' p : ExteriorPrime A, localFactor C U p ξ w z

def h_p (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (s : ℂ) : ℂ :=
  (1 - qPower p (-2)) *
    (1 - (1 - qPower p (-1)) * η p.val.asIdeal * qPower p (-s) -
      vartheta C p ^ 6 * qPower p (2 - 6 * s)) /
    ((1 - vartheta C p ^ 6 * qPower p (3 - 6 * s)) *
      (1 - η p.val.asIdeal * qPower p (-s)))

def H_eta (C : A.GeneralArithmeticContext σ η hS) (s : ℂ) : ℂ :=
  ∏' p : ExteriorPrime A, h_p C p s

end DedekindZetaZeroFree.CorrectionFactors

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.LocalEuler.InitialBoundary
section






open scoped NumberField Classical

noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSums
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private lemma initial_boundary_Q_gt_one (p : ExteriorPrime A) : 1 < Q p := by
  change 1 < (Ideal.absNorm p.val.asIdeal : ℝ)
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.val
private lemma initial_boundary_Ctk_bound (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (t k J : ℕ) : ‖Ctk C p t k J‖ ≤ Q p ^ (t+k) := by
  have hQ := initial_boundary_Q_gt_one p
  have hQ0 : 0 < Q p := lt_trans zero_lt_one hQ
  rcases t with _ | t
  · rcases k with _ | k
    · simp [Ctk_zero_zero]
    · rw [Ctk_zero_pos C p (k+1) J (by omega)]
      split_ifs <;> simp only [norm_one, norm_zero, zero_add]
      · exact one_le_pow₀ hQ.le
      · positivity
  · rcases k with _ | _ | k
    · simpa using norm_Ctk_zero_le C p (t+1) J (by omega)
    · refine (norm_Ctk_one_le C p (t+1) J (by omega)).trans ?_
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hQ.le
      push_cast
      linarith
    · rw [Ctk_eq_zero_of_two_le C p (t+1) (k+2) J (by omega) (by omega)]
      simp only [norm_zero]
      positivity
private lemma initial_boundary_vartheta_norm (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) : ‖vartheta C p‖ = 1 := by
  exact Circle.norm_coe _
private lemma initial_boundary_qPower_norm (p : ExteriorPrime A) (s : ℂ) :
    ‖qPower p s‖ = Real.exp (s.re * Real.log (Q p)) := by
  simp [qPower, Complex.norm_exp]
private lemma initial_boundary_term_bound (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1}) (e : Fin 2) (l k m : ℕ) (ξ w z : ℂ) :
    ‖seriesTerm C p j θ e l k m ξ w z‖ ≤
      (‖gammaTwo C p‖ * Real.exp ((1/2 - ξ.re) * Real.log (Q p))) ^ e.val *
      (Real.exp ((2 - 3 * ξ.re) * Real.log (Q p))) ^ l *
      (Real.exp ((1 - w.re) * Real.log (Q p))) ^ k *
      (Real.exp ((-6 * z.re) * Real.log (Q p))) ^ m := by
  have hQ0 : 0 < Q p := lt_trans zero_lt_one (initial_boundary_Q_gt_one p)
  have hc := initial_boundary_Ctk_bound C p (e.val + 3*l) k (j.val+6*m)
  have hpow : Q p ^ (e.val+3*l+k) =
      Real.exp (((e.val+3*l+k : ℕ) : ℝ) * Real.log (Q p)) := by
    rw [Real.exp_nat_mul, Real.exp_log hQ0]
  unfold seriesTerm
  simp only [norm_mul, norm_pow, norm_zpow, θ.property, one_zpow, initial_boundary_vartheta_norm,
    one_pow, mul_one, initial_boundary_qPower_norm]
  calc
    _ ≤ ‖gammaTwo C p‖ ^ e.val * Q p ^ (e.val+3*l+k) *
        Real.exp ((-(e.val : ℂ) * (1/2+ξ) - (l : ℂ) * (1+3*ξ) -
          (k : ℂ)*w - 6*(m : ℂ)*z).re * Real.log (Q p)) := by
      gcongr
    _ = _ := by
      rw [hpow, mul_pow]
      simp only [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      simp
      push_cast
      ring

theorem good_euler_series_summable_initial_boundary (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1})
    (ξ w z : ℂ) (hξ : 4 ≤ ξ.re) (hw : 4 ≤ w.re) (hz : 2 ≤ z.re) :
    Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      ‖seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 ξ w z‖) := by
  let a := ‖gammaTwo C p‖ * Real.exp ((1/2 - ξ.re) * Real.log (Q p))
  let b := Real.exp ((2 - 3*ξ.re) * Real.log (Q p))
  let c := Real.exp ((1-w.re) * Real.log (Q p))
  let d := Real.exp ((-6*z.re) * Real.log (Q p))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hd : 0 ≤ d := (Real.exp_pos _).le
  have hlog : 0 < Real.log (Q p) := Real.log_pos (initial_boundary_Q_gt_one p)
  have sb : Summable (fun l : ℕ => b^l) := by
    apply summable_geometric_of_lt_one hb
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (by linarith) hlog
  have sc : Summable (fun k : ℕ => c^k) := by
    apply summable_geometric_of_lt_one hc
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (by linarith) hlog
  have sd : Summable (fun m : ℕ => d^m) := by
    apply summable_geometric_of_lt_one hd
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (by linarith) hlog
  have sa : Summable (fun e : Fin 2 => a^e.val) := (hasSum_fintype _).summable
  have scd := sc.mul_of_nonneg sd (fun _ => pow_nonneg hc _) (fun _ => pow_nonneg hd _)
  have sbcd := sb.mul_of_nonneg scd (fun _ => pow_nonneg hb _) (by intro i; exact mul_nonneg (pow_nonneg hc _) (pow_nonneg hd _))
  have sall := sa.mul_of_nonneg sbcd (fun _ => pow_nonneg ha _) (by intro i; exact mul_nonneg (pow_nonneg hb _) (mul_nonneg (pow_nonneg hc _) (pow_nonneg hd _)))
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) sall
  simpa only [a, b, c, d, mul_assoc] using
    initial_boundary_term_bound C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 ξ w z

open CanonicalLocalGaussTable CanonicalGaussInversePower

private lemma tau_period (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (a b : ℤ) (h : a % 6 = b % 6) : tau C p a = tau C p b := by
  unfold tau
  rw [T_eq_finiteField, T_eq_finiteField]
  simp only [SArithmeticData.sexticExponent, h]
private lemma shell_six_kzero (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (d m : ℕ) (hd : 0 < d) :
    Ctk C p (6*d) 0 (6*m) =
      if d ≤ m then (Q p : ℂ)^(6*d-1)*((Q p : ℂ)-1) else 0 := by
  rw [Ctk_pos_zero C p _ _ (by omega), T_generator_power]
  have hdvd : (6 : ℤ) ∣ (6*d : ℕ) := by exact ⟨(d : ℤ), by push_cast; ring⟩
  simp only [hdvd, if_true]
  have hle : 6*d-1 ≤ 6*m ↔ d ≤ m := by omega
  by_cases hdm : d ≤ m
  · have hne : 6*m-(6*d-1) ≠ 0 := by omega
    simp [hle, hdm, hne]
  · simp [hle, hdm]
private lemma shell_six_kone (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (d m : ℕ) (hd : 0 < d) :
    Ctk C p (6*d) 1 (6*m) =
      if d = m then (Q p : ℂ)^(6*d) else 0 := by
  rw [Ctk_one C p _ _ (by omega), T_generator_power]
  have hndvd : ¬ (6 : ℤ) ∣ (6*d : ℕ) - 1 := by
    rw [Int.dvd_iff_emod_eq_zero]; push_cast; omega
  have htau : tau C p ((6*d : ℕ)-1) = tau C p 5 := by
    apply tau_period; push_cast; omega
  simp only [hndvd, if_false, htau]
  by_cases hdm : d = m
  · subst m
    simp only [le_refl, if_true, Nat.sub_self]
    rw [mul_right_comm, tau_one_mul_tau_five, ← pow_succ']
    congr 1; omega
  · by_cases hle : 6*d ≤ 6*m
    · have hne : 6*m-6*d ≠ 0 := by omega
      simp [hdm, hle, hne]
    · simp [hdm, hle]
private lemma shell_one_kzero (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (d m : ℕ) :
    Ctk C p (6*d+1) 0 (6*m) =
      if d = m then (Q p : ℂ)^(6*d)*tau C p 1 else 0 := by
  rw [Ctk_pos_zero C p _ _ (by omega), T_generator_power]
  have hndvd : ¬ (6 : ℤ) ∣ (6*d+1 : ℕ) := by
    rw [Int.dvd_iff_emod_eq_zero]; push_cast; omega
  have htau : tau C p (6*d+1 : ℕ) = tau C p 1 := by
    apply tau_period; push_cast; omega
  simp only [Nat.add_sub_cancel, hndvd, if_false, htau]
  by_cases hdm : d = m
  · subst m; simp
  · by_cases hle : 6*d ≤ 6*m
    · have hne : 6*m-6*d ≠ 0 := by omega
      simp [hdm, hle, hne]
    · simp [hdm, hle]
private lemma shell_one_kone (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (d m : ℕ) :
    Ctk C p (6*d+1) 1 (6*m) =
      if d < m then tau C p 1 * (Q p : ℂ)^(6*d)*((Q p : ℂ)-1) else 0 := by
  rw [Ctk_one C p _ _ (by omega), T_generator_power]
  have hdvd : (6 : ℤ) ∣ (6*d+1 : ℕ)-1 := by
    exact ⟨(d : ℤ), by push_cast; ring⟩
  have hle : 6*d+1 ≤ 6*m ↔ d < m := by omega
  simp only [Nat.add_sub_cancel, hdvd, if_true, hle]
  by_cases hdm : d < m
  · have hne : 6*m-(6*d+1) ≠ 0 := by omega
    simp [hdm, hne]
  · simp [hdm]
private lemma shell_odd_zero (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (e : Fin 2) (d k m : ℕ) : Ctk C p (e.val+3*(2*d+1)) k (6*m) = 0 := by
  have ht : 0 < e.val+3*(2*d+1) := by omega
  have hndvd : ¬ (6 : ℤ) ∣ (e.val+3*(2*d+1) : ℕ) := by
    rw [Int.dvd_iff_emod_eq_zero]; push_cast; omega
  have hndvd' : ¬ (6 : ℤ) ∣ (e.val+3*(2*d+1) : ℕ)-1 := by
    rw [Int.dvd_iff_emod_eq_zero]; push_cast; omega
  push_cast at hndvd hndvd'
  rcases k with _ | _ | k
  · rw [Ctk_pos_zero C p _ _ ht, T_generator_power]
    by_cases hle : e.val+3*(2*d+1)-1 ≤ 6*m
    · have he := e.isLt
      have hne : 6*m-(e.val+3*(2*d+1)-1) ≠ 0 := by omega
      simp [hle, hne, hndvd]
    · simp [hle]
  · rw [Ctk_one C p _ _ ht, T_generator_power]
    by_cases hle : e.val+3*(2*d+1) ≤ 6*m
    · have hne : 6*m-(e.val+3*(2*d+1)) ≠ 0 := by omega
      simp [hle, hne, hndvd']
    · simp [hle]
  · exact Ctk_eq_zero_of_two_le C p _ _ _ ht (by omega)
private lemma qp_add (p : ExteriorPrime A) (s t : ℂ) : qPower p (s+t) = qPower p s * qPower p t := by
  unfold qPower; rw [add_mul, Complex.exp_add]
private lemma qp_nat_mul (p : ExteriorPrime A) (s : ℂ) (n : ℕ) : qPower p (n*s) = qPower p s ^ n := by
  unfold qPower; rw [mul_assoc, Complex.exp_nat_mul]
private lemma qp_nat (p : ExteriorPrime A) (n : ℕ) : qPower p n = (Q p : ℂ)^n := by
  have hQ : 0 < Q p := by
    change 0 < (Ideal.absNorm p.val.asIdeal : ℝ)
    exact_mod_cast lt_trans (by decide : 0 < 1) (NumberField.HeightOneSpectrum.one_lt_absNorm p.val)
  rw [show (n : ℂ) = n*(1 : ℂ) by ring, qp_nat_mul]
  simp [qPower, ← Complex.ofReal_exp, Real.exp_log hQ]
private lemma weight_even (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (θ : {θ : ℂ // ‖θ‖ = 1}) (hθ6 : θ.val^6 = 1)
    (e : Fin 2) (d k m : ℕ) (ξ w z : ℂ) :
    seriesTerm C p 0 θ e (2*d) k m ξ w z =
      (gammaTwo C p * vartheta C p * θ.val⁻¹ * qPower p (-1/2-ξ))^e.val *
      (vartheta C p^6 * qPower p (-2-6*ξ))^d *
      (θ.val*qPower p (-w))^k * qPower p (-6*z)^m *
      Ctk C p (e.val+6*d) k (6*m) := by
  have hne : θ.val ≠ 0 := by intro h; have := θ.property; simp [h] at this
  have hpow : θ.val ^ ((k : ℤ)-(e.val : ℤ)-3*((2*d : ℕ) : ℤ)) = θ.val^k * (θ.val⁻¹)^e.val := by
    rw [show (k : ℤ)-(e.val : ℤ)-3*((2*d : ℕ) : ℤ) = (k : ℤ)-(e.val : ℤ)-(6:ℤ)*(d:ℤ) by push_cast; ring,
      zpow_sub₀ hne, zpow_sub₀ hne, zpow_natCast, zpow_natCast, zpow_mul,
      zpow_ofNat, hθ6, one_zpow, div_one, div_eq_mul_inv, inv_pow]
  have hq : qPower p (-(e.val : ℂ)*(1/2+ξ)-(2*d : ℕ)*(1+3*ξ)-(k : ℂ)*w-6*(m : ℂ)*z) =
      qPower p (-1/2-ξ)^e.val * qPower p (-2-6*ξ)^d * qPower p (-w)^k * qPower p (-6*z)^m := by
    rw [show -(e.val : ℂ)*(1/2+ξ)-(2*d : ℕ)*(1+3*ξ)-(k : ℂ)*w-6*(m : ℂ)*z =
      ((e.val : ℂ)*(-1/2-ξ)+(d : ℂ)*(-2-6*ξ)+(k : ℂ)*(-w))+(m : ℂ)*(-6*z) by push_cast; ring]
    simp only [qp_add, qp_nat_mul]
  unfold seriesTerm
  simp only [Fin.val_zero, zero_add, show 3*(2*d)=6*d by omega]
  rw [hpow, hq, pow_add, pow_mul]
  simp only [mul_pow]
  ring
private lemma geom_tail (V : ℂ) (hV : ‖V‖ < 1) (d : ℕ) :
    (∑' m : ℕ, if d ≤ m then V^m else 0) = V^d/(1-V) := by
  have hi : Function.Injective (fun n : ℕ => n+d) := by intro a b h; dsimp at h; omega
  have hs : Function.support (fun m : ℕ => if d ≤ m then V^m else 0) ⊆
      Set.range (fun n : ℕ => n+d) := by
    intro m hm
    have hdm : d ≤ m := by by_contra h; simp [h] at hm
    exact ⟨m-d, by dsimp; omega⟩
  rw [← hi.tsum_eq hs]
  simp only [Nat.le_add_left, if_true, pow_add, tsum_mul_right,
    tsum_geometric_of_norm_lt_one hV, div_eq_mul_inv]
  ring
private lemma geom_strict_tail (V : ℂ) (hV : ‖V‖ < 1) (d : ℕ) :
    (∑' m : ℕ, if d < m then V^m else 0) = V^(d+1)/(1-V) := by
  simpa only [Nat.succ_le_iff] using geom_tail V hV (d+1)
private lemma even_shell_sum_zero (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (B W V : ℂ) (hV : ‖V‖ < 1) (d : ℕ) (hd : 0 < d) :
    (∑' k : ℕ, ∑' m : ℕ, B^d*W^k*V^m*Ctk C p (6*d) k (6*m)) =
      (B*(Q p : ℂ)^6*V)^d * ((1-(Q p : ℂ)⁻¹)/(1-V)+W) := by
  have hk (k : ℕ) (hk : 2 ≤ k) :
      (∑' m : ℕ, B^d*W^k*V^m*Ctk C p (6*d) k (6*m)) = 0 := by
    simp_rw [Ctk_eq_zero_of_two_le C p (6*d) k _ (by omega) hk, mul_zero]
    exact tsum_zero
  have hsplit :
      (∑' k : ℕ, ∑' m : ℕ, B^d*W^k*V^m*Ctk C p (6*d) k (6*m)) =
      (∑' m : ℕ, B^d*V^m*Ctk C p (6*d) 0 (6*m)) +
      (∑' m : ℕ, B^d*W*V^m*Ctk C p (6*d) 1 (6*m)) := by
    rw [tsum_eq_sum (s := {0,1}) (by intro k h; apply hk; simp at h; omega)]
    simp
  rw [hsplit]
  simp_rw [shell_six_kzero C p d _ hd, shell_six_kone C p d _ hd]
  have heq : (∑' m : ℕ, B^d*W*V^m*(if d=m then (Q p : ℂ)^(6*d) else 0)) =
      B^d*W*V^d*(Q p : ℂ)^(6*d) := by
    simp_rw [mul_ite, mul_zero]
    exact tsum_ite_eq' d _
  rw [heq]
  have ht : (∑' m : ℕ, B^d*V^m*(if d ≤ m then (Q p : ℂ)^(6*d-1)*((Q p : ℂ)-1) else 0)) =
      B^d*(Q p : ℂ)^(6*d-1)*((Q p : ℂ)-1)*(V^d/(1-V)) := by
    calc
      _ = ∑' m : ℕ, (B^d*(Q p : ℂ)^(6*d-1)*((Q p : ℂ)-1))*(if d ≤ m then V^m else 0) := by
        congr 1; funext m; split_ifs <;> ring
      _ = _ := by rw [tsum_mul_left, geom_tail V hV d]
  rw [ht]
  have hQ : (Q p : ℂ) ≠ 0 := by
    have : 1 < Q p := by
      change 1 < (Ideal.absNorm p.val.asIdeal : ℝ)
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.val
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hpow : (Q p : ℂ)^(6*d-1) = (Q p : ℂ)^(6*d) * (Q p : ℂ)⁻¹ := by
    rw [pow_sub₀ _ hQ (by omega), pow_one]
  rw [hpow]
  simp only [mul_pow, ← pow_mul]
  field_simp
  <;> ring
private lemma even_shell_sum_one (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (H B W V : ℂ) (hV : ‖V‖ < 1) (d : ℕ) :
    (∑' k : ℕ, ∑' m : ℕ, H*B^d*W^k*V^m*Ctk C p (6*d+1) k (6*m)) =
      H*tau C p 1*(B*(Q p : ℂ)^6*V)^d * (1+((Q p : ℂ)-1)*W*V/(1-V)) := by
  have hk (k : ℕ) (hk : 2 ≤ k) :
      (∑' m : ℕ, H*B^d*W^k*V^m*Ctk C p (6*d+1) k (6*m)) = 0 := by
    simp_rw [Ctk_eq_zero_of_two_le C p (6*d+1) k _ (by omega) hk, mul_zero]
    exact tsum_zero
  rw [tsum_eq_sum (s := {0,1}) (by intro k h; apply hk; simp at h; omega)]
  simp only [Finset.sum_insert (by simp : (0 : ℕ) ∉ {1}), Finset.sum_singleton,
    pow_zero, pow_one, mul_one]
  simp_rw [shell_one_kzero C p d _, shell_one_kone C p d _]
  have heq : (∑' m : ℕ, H*B^d*V^m*(if d=m then (Q p : ℂ)^(6*d)*tau C p 1 else 0)) =
      H*B^d*V^d*(Q p : ℂ)^(6*d)*tau C p 1 := by
    simp_rw [mul_ite, mul_zero]
    simpa only [mul_assoc] using tsum_ite_eq' d (fun m => H*B^d*V^m*((Q p : ℂ)^(6*d)*tau C p 1))
  rw [heq]
  have ht : (∑' m : ℕ, H*B^d*W*V^m*(if d < m then tau C p 1*(Q p : ℂ)^(6*d)*((Q p : ℂ)-1) else 0)) =
      H*B^d*W*tau C p 1*(Q p : ℂ)^(6*d)*((Q p : ℂ)-1)*(V^(d+1)/(1-V)) := by
    calc
      _ = ∑' m : ℕ, (H*B^d*W*tau C p 1*(Q p : ℂ)^(6*d)*((Q p : ℂ)-1))*(if d < m then V^m else 0) := by
        congr 1; funext m; split_ifs <;> ring
      _ = _ := by rw [tsum_mul_left, geom_strict_tail V hV d]
  rw [ht]
  simp only [mul_pow, ← pow_mul, pow_succ, div_eq_mul_inv]
  ring
private lemma BQV (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (ξ z : ℂ) :
    (vartheta C p^6*qPower p (-2-6*ξ))*(Q p : ℂ)^6*qPower p (-6*z) =
      vartheta C p^6*qPower p (4-6*ξ)*qPower p (-6*z) := by
  rw [← qp_nat p 6]
  rw [mul_assoc (vartheta C p^6), ← qp_add]
  congr 2; congr 1; ring
private lemma Htau (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (θ : {θ : ℂ // ‖θ‖ = 1}) (ξ : ℂ) :
    (gammaTwo C p*vartheta C p*θ.val⁻¹*qPower p (-1/2-ξ))*tau C p 1 =
      -(η p.val.asIdeal*star θ.val*qPower p (-ξ)) := by
  have hinv : θ.val⁻¹ = star θ.val := by
    apply inv_eq_of_mul_eq_one_right
    rw [RCLike.star_def, Complex.mul_conj', θ.property]
    norm_num
  rw [show (-1/2-ξ : ℂ) = -1/2+(-ξ) by ring, qp_add]
  have hh := CanonicalGaussCorrection.gammaTwo_vartheta_tau_one C p
  calc
    _ = (gammaTwo C p*vartheta C p*tau C p 1*qPower p (-1/2))*θ.val⁻¹*qPower p (-ξ) := by ring
    _ = _ := by rw [hh, hinv]; ring
private lemma even_shell_sum_origin (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (W V : ℂ) (hW : ‖W‖ < 1) (hV : ‖V‖ < 1) :
    (∑' k : ℕ, ∑' m : ℕ, W^k*V^m*Ctk C p 0 k (6*m)) = 1/(1-V)+W/(1-W) := by
  have hterm (k m : ℕ) : W^k*V^m*Ctk C p 0 k (6*m) =
      if k=0 then V^m else if m=0 then W^k else 0 := by
    by_cases hk : k=0
    · subst k; simp [Ctk_zero_zero]
    · rw [Ctk_zero_pos C p k _ (Nat.pos_of_ne_zero hk)]
      by_cases hm : m=0 <;> simp [hk, hm]
  have hinner (k : ℕ) : (∑' m : ℕ, W^k*V^m*Ctk C p 0 k (6*m)) =
      if k=0 then 1/(1-V) else W^k := by
    simp_rw [hterm]
    by_cases hk : k=0
    · simp [hk, tsum_geometric_of_norm_lt_one hV, div_eq_mul_inv]
    · simp [hk]
  simp_rw [hinner]
  have hs : Summable (fun k : ℕ => if k=0 then 1/(1-V) else W^k) := by
    exact (summable_geometric_of_norm_lt_one hW).congr_cofinite (by
      filter_upwards [Filter.eventually_cofinite_ne 0] with k hk
      simp [hk])
  rw [hs.tsum_eq_zero_add]
  simp only [if_true, Nat.succ_ne_zero, if_false, pow_succ,
    tsum_mul_right, tsum_geometric_of_norm_lt_one hW, div_eq_mul_inv]
  ring
private lemma boundary_norms (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (θ : {θ : ℂ // ‖θ‖ = 1}) (ξ w z : ℂ) (hξ : 4 ≤ ξ.re) (hw : 4 ≤ w.re) (hz : 2 ≤ z.re) :
    ‖qPower p (-6*z)‖ < 1 ∧ ‖θ.val*qPower p (-w)‖ < 1 ∧
    ‖vartheta C p^6*qPower p (4-6*ξ)*qPower p (-6*z)‖ < 1 := by
  have hQ : 1 < Q p := by
    change 1 < (Ideal.absNorm p.val.asIdeal : ℝ)
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.val
  have hn (s : ℂ) : ‖qPower p s‖ = Real.exp (s.re*Real.log (Q p)) := by
    simp [qPower, Complex.norm_exp]
  have hv : ‖vartheta C p‖ = 1 := Circle.norm_coe _
  have hlog := Real.log_pos hQ
  constructor
  · rw [hn]; apply Real.exp_lt_one_iff.mpr
    apply mul_neg_of_neg_of_pos _ hlog; simp; linarith
  constructor
  · rw [norm_mul, θ.property, one_mul, hn]; apply Real.exp_lt_one_iff.mpr
    apply mul_neg_of_neg_of_pos _ hlog; simp; linarith
  · simp only [norm_mul, norm_pow, hv, one_pow, one_mul, hn, ← Real.exp_add]
    apply Real.exp_lt_one_iff.mpr
    simp; nlinarith
private lemma ib_evaluation (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (u : A.R)
    (hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u))
    (θ : {θ : ℂ // ‖θ‖ = 1})
    (hθ : θ.val = chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u))
    (ξ w z : ℂ) (hξ : 4 ≤ ξ.re) (hw : 4 ≤ w.re) (hz : 2 ≤ z.re) :
    let V := qPower p (-6*z)
    let W := θ.val*qPower p (-w)
    let D := η p.val.asIdeal*star θ.val*qPower p (-ξ)
    let E := vartheta C p^6*qPower p (4-6*ξ)*V
    f C p 0 θ ξ w z = 1/(1-V)+W/(1-W)+
      E/(1-E)*((1-(Q p : ℂ)⁻¹)/(1-V)+W)-
      D/(1-E)*(1+((Q p : ℂ)-1)*W*V/(1-V)) := by
  let V := qPower p (-6*z)
  let W := θ.val*qPower p (-w)
  let D := η p.val.asIdeal*star θ.val*qPower p (-ξ)
  let E := vartheta C p^6*qPower p (4-6*ξ)*V
  let B := vartheta C p^6*qPower p (-2-6*ξ)
  let H := gammaTwo C p*vartheta C p*θ.val⁻¹*qPower p (-1/2-ξ)
  change f C p 0 θ ξ w z = 1/(1-V)+W/(1-W)+
    E/(1-E)*((1-(Q p : ℂ)⁻¹)/(1-V)+W)-D/(1-E)*(1+((Q p : ℂ)-1)*W*V/(1-V))
  obtain ⟨hV,hW,hE⟩ := boundary_norms C p θ ξ w z hξ hw hz
  change ‖V‖ < 1 at hV
  change ‖W‖ < 1 at hW
  change ‖E‖ < 1 at hE
  have hθ6 : θ.val^6=1 := by rw [hθ]; exact chi_unit_sixth p _ hu
  have sall := (good_euler_series_summable_initial_boundary C p 0 θ ξ w z hξ hw hz).of_norm
  let L (e : Fin 2) (l : ℕ) := ∑' i : ℕ × ℕ, seriesTerm C p 0 θ e l i.1 i.2 ξ w z
  have sL (e : Fin 2) : Summable (L e) := (sall.prod_factor e).prod
  have hprod (e : Fin 2) (l : ℕ) : L e l = ∑' k : ℕ, ∑' m : ℕ, seriesTerm C p 0 θ e l k m ξ w z :=
    ((sall.prod_factor e).prod_factor l).tsum_prod
  have hodd (e : Fin 2) (d : ℕ) : L e (2*d+1)=0 := by
    rw [hprod]
    have ht (k m : ℕ) : seriesTerm C p 0 θ e (2*d+1) k m ξ w z = 0 := by
      unfold seriesTerm
      simp only [Fin.val_zero, zero_add, shell_odd_zero C p e d k m, mul_zero, zero_mul]
    simp_rw [ht, tsum_zero]
  have hi : Function.Injective (fun d : ℕ => 2*d) := by intro a b h; dsimp at h; omega
  have heven (e : Fin 2) : (∑' l, L e l) = ∑' d, L e (2*d) := by
    symm; apply hi.tsum_eq
    intro l hl
    change L e l ≠ 0 at hl
    have hmod : l % 2 = 0 := by
      by_contra hn
      have heq : l=2*(l/2)+1 := by omega
      rw [heq, hodd] at hl
      exact hl rfl
    exact ⟨l/2, by dsimp; omega⟩
  have h0 (d : ℕ) (hd : 0 < d) : L 0 (2*d) = E^d*((1-(Q p : ℂ)⁻¹)/(1-V)+W) := by
    rw [hprod]
    simp_rw [weight_even C p θ hθ6]
    simp only [Fin.val_zero, pow_zero, one_mul, zero_add]
    rw [even_shell_sum_zero C p B W V hV d hd]
    rw [show B*(Q p : ℂ)^6*V = E from BQV C p ξ z]
  have h00 : L 0 0 = 1/(1-V)+W/(1-W) := by
    rw [show (0 : ℕ) = 2*0 by omega, hprod]
    simp_rw [weight_even C p θ hθ6]
    simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_add]
    exact even_shell_sum_origin C p W V hW hV
  have h1 (d : ℕ) : L 1 (2*d) = -D*E^d*(1+((Q p : ℂ)-1)*W*V/(1-V)) := by
    rw [hprod]
    simp_rw [weight_even C p θ hθ6]
    simp only [Fin.val_one, pow_one]
    simp only [show 1+6*d=6*d+1 by omega]
    rw [even_shell_sum_one C p H B W V hV d]
    rw [show B*(Q p : ℂ)^6*V = E from BQV C p ξ z,
      show H*tau C p 1 = -D from Htau C p θ ξ]
  have s0 : Summable (fun d : ℕ => L 0 (2*d)) := (sL 0).comp_injective hi
  unfold f
  rw [sall.tsum_prod, tsum_fintype, Fin.sum_univ_two]
  rw [(sall.prod_factor 0).tsum_prod, (sall.prod_factor 1).tsum_prod]
  change (∑' l, L 0 l)+(∑' l, L 1 l)=_
  rw [heven 0, heven 1, s0.tsum_eq_zero_add, h00]
  have h0' (d : ℕ) := h0 (d+1) (by omega)
  simp_rw [h0', h1]
  have sE := summable_geometric_of_norm_lt_one hE
  have sEp : Summable (fun d : ℕ => E^(d+1)) := by simpa only [pow_succ] using sE.mul_right E
  have sg := (sE.mul_left D).mul_right (1+((Q p : ℂ)-1)*W*V/(1-V))
  have sp := sEp.mul_right ((1-(Q p : ℂ)⁻¹)/(1-V)+W)
  have hg : (∑' d : ℕ, -D*E^d*(1+((Q p : ℂ)-1)*W*V/(1-V))) =
      -(∑' d : ℕ, D*E^d*(1+((Q p : ℂ)-1)*W*V/(1-V))) := by
    simp only [neg_mul, tsum_neg]
  rw [hg]
  rw [show (1/(1-V)+W/(1-W)+(∑' d : ℕ, E^(d+1)*((1-(Q p : ℂ)⁻¹)/(1-V)+W)))+
      -(∑' d : ℕ, D*E^d*(1+((Q p : ℂ)-1)*W*V/(1-V))) =
      1/(1-V)+W/(1-W)+((∑' d : ℕ, E^(d+1)*((1-(Q p : ℂ)⁻¹)/(1-V)+W))-
        (∑' d : ℕ, D*E^d*(1+((Q p : ℂ)-1)*W*V/(1-V)))) by ring]
  rw [← sp.tsum_sub sg, good_euler_geometric_shell_sum V W D E (Q p : ℂ) hE]
  ring

theorem good_euler_series_initial_boundary (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (u : A.R)
    (hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u))
    (θ : {θ : ℂ // ‖θ‖ = 1})
    (hθ : θ.val = chi (σ := σ) p
      (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u))
    (ξ w z : ℂ) (hξ : 4 ≤ ξ.re) (hw : 4 ≤ w.re) (hz : 2 ≤ z.re) :
    let V := qPower p (-6 * z)
    let W := θ.val * qPower p (-w)
    let D := η p.val.asIdeal * star θ.val * qPower p (-ξ)
    let E := vartheta C p ^ 6 * qPower p (4 - 6 * ξ) * V
    Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      ‖seriesTerm C p 0 θ i.1 i.2.1 i.2.2.1 i.2.2.2 ξ w z‖) ∧
    f C p 0 θ ξ w z =
      1 / (1 - V) + W / (1 - W) +
        E / (1 - E) * ((1 - (Q p : ℂ)⁻¹) / (1 - V) + W) -
        D / (1 - E) * (1 + ((Q p : ℂ) - 1) * W * V / (1 - V)) := by
  dsimp only
  refine ⟨good_euler_series_summable_initial_boundary C p 0 θ ξ w z hξ hw hz, ?_⟩
  exact ib_evaluation C p u hu θ hθ ξ w z hξ hw hz

end DedekindZetaZeroFree.LocalFiniteSums

end

end
