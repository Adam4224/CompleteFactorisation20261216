-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0501
public import DZ436.P0228
public import DedekindZetaZeroFree.LFunctions.Hecke.PrimeArtinValues
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.FiniteModulusIdealEncoding
public import DZ436.P0213
public import DZ436.P0336
public import DZ436.P0447
public import DZ436.P0483
public import DZ436.P0243
public import DZ436.P0394
public import DZ436.P0488
public import DZ436.P0362
public import DZ436.P0454
public import DZ436.P0475
public import DZ436.P0489
public import DZ436.P0492
public import DZ436.P0456

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.SquareRadicalCharacterInvariance
section







namespace DedekindZetaZeroFree.RMKummerSquareCharacter

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

private theorem prime_eq_lambda (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F))
    (hc : v.asIdeal ⊔ RMKummerConductor.m F h12 x = ⊤)
    (π : (v.adicCompletion F)ˣ)
    (hπ : HeightOneSpectrum.adicCompletion.valuation F v (π : v.adicCompletion F) =
      WithZero.exp (-1 : ℤ)) :
    RMKummerConductor.Xi F h12 x v.asIdeal =
      (RMKummerLocalNormCharacter.lambda F h12 x v π : ℂ) := by
  have hd : ¬ v.asIdeal ∣ RMKummerConductor.m F h12 x := by
    intro h
    rw [Ideal.dvd_iff_le] at h
    exact v.isPrime.ne_top ((sup_of_le_left h).symm.trans hc)
  have hs : v ∉ (M F (RMKummerConductor.m F h12 x)
      (RMKummerConductor.m_ne_bot F h12 x)).finitePart.support := by
    rw [Finsupp.notMem_support_iff, M_finitePart, idealPrimeExponent,
      Multiset.count_eq_zero, UniqueFactorizationMonoid.mem_normalizedFactors_iff
        (RMKummerConductor.m_ne_bot F h12 x)]
    exact fun h => hd h.2
  obtain ⟨Q, hQmax, hQover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := 𝓞 (RMKummerConductor.E F h12 x)) v.asIdeal
  letI : Q.LiesOver v.asIdeal := hQover
  let w : HeightOneSpectrum (𝓞 (RMKummerConductor.E F h12 x)) :=
    ⟨Q, hQmax.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  rw [RMKummerPrincipalPrime.prime_arithmeticFrobenius F h12 x v hs w hQover,
    RMKummerPrincipalPrime.arithmeticFrobenius_eq_lambda_uniformizer
      F h12 x v hs w hQover π hπ]

private theorem exists_uniformizer (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ π : (v.adicCompletion F)ˣ,
      HeightOneSpectrum.adicCompletion.valuation F v (π : v.adicCompletion F) =
        WithZero.exp (-1 : ℤ) := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v
    (WithZero.exp (-1 : ℤ))
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  exact ⟨Units.mk0 a ha0, ha⟩

theorem Xi_mul_sq (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x y : Fˣ)
    (I : Ideal (𝓞 F)) :
    RMKummerConductor.Xi F h12 (x * y ^ 2) I =
      RMKummerConductor.Xi F h12 x I := by
  have hm := RMKummerSquareConductor.m_mul_sq F h12 x y
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
      change RMKummerConductor.Xi F h12 (x * y ^ 2) ⊥ = RMKummerConductor.Xi F h12 x ⊥
      rw [(RMKummerConductor.Xi F h12 (x * y ^ 2)).eq_zero_iff' _ |>.mpr (Or.inl rfl),
        (RMKummerConductor.Xi F h12 x).eq_zero_iff' _ |>.mpr (Or.inl rfl)]
  | h₂ J hJ =>
      rw [Ideal.isUnit_iff.mp hJ]
      exact (RMKummerConductor.Xi F h12 (x * y ^ 2)).map_top'.trans
        (RMKummerConductor.Xi F h12 x).map_top'.symm
  | h₃ J P hJ hP ih =>
      rw [(RMKummerConductor.Xi F h12 (x * y ^ 2)).map_mul',
        (RMKummerConductor.Xi F h12 x).map_mul', ih]
      congr 1
      by_cases hc : P ⊔ RMKummerConductor.m F h12 x = ⊤
      · let v : HeightOneSpectrum (𝓞 F) := ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
        obtain ⟨π, hπ⟩ := exists_uniformizer F v
        have hc' : v.asIdeal ⊔ RMKummerConductor.m F h12 (x * y ^ 2) = ⊤ := by
          simpa only [hm] using hc
        rw [prime_eq_lambda F h12 (x * y ^ 2) v hc' π hπ,
          prime_eq_lambda F h12 x v hc π hπ,
          RMKummerLocalSquareLaws.lambda_mul_sq]
      · have hc' : P ⊔ RMKummerConductor.m F h12 (x * y ^ 2) ≠ ⊤ := by
          simpa only [hm] using hc
        rw [(RMKummerConductor.Xi F h12 (x * y ^ 2)).eq_zero_iff' _ |>.mpr (Or.inr hc'),
          (RMKummerConductor.Xi F h12 x).eq_zero_iff' _ |>.mpr (Or.inr hc)]

theorem Xi_cube (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (I : Ideal (𝓞 F)) :
    (RMKummerConductor.Xi F h12 x I) ^ 3 =
      RMKummerConductor.Xi F h12 x I := by
  by_cases h : I ≠ ⊥ ∧ I ⊔ RMKummerConductor.m F h12 x = ⊤
  · change frozenRayValue F _ _ _ I ^ 3 = frozenRayValue F _ _ _ I
    rw [frozenRayValue_of_primeTo F _ _ _ I h.1 h.2]
    have hs : (RMKummerConductor.rho F h12 x
        (frozenIntegralRayClass F _ _ I h.1 h.2)) ^ 2 = 1 := by
      unfold RMKummerConductor.rho RMKummerConductor.kappa
      exact rmKummerQuadraticRootsComplexMap_pow_two F h12 _ _
    have hs' : (RMKummerConductor.rho F h12 x
        (frozenIntegralRayClass F _ _ I h.1 h.2) : ℂ) ^ 2 = 1 :=
      congrArg (fun z : ℂˣ => (z : ℂ)) hs
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hs', one_mul]
  · have hz : RMKummerConductor.Xi F h12 x I = 0 :=
      (RMKummerConductor.Xi F h12 x).eq_zero_iff' I |>.mpr (by tauto)
    simp [hz]

theorem Xi_one (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (I : Ideal (𝓞 F)) :
    RMKummerConductor.Xi F h12 (1 : Fˣ) I =
      if I = ⊥ then (0 : ℂ) else 1 := by
  have hm := RMKummerSquareConductor.m_one F h12
  by_cases hb : I = ⊥
  · rw [if_pos hb]
    exact (RMKummerConductor.Xi F h12 1).eq_zero_iff' I |>.mpr (Or.inl hb)
  · rw [if_neg hb]
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hb rfl).elim
    | h₂ J hJ =>
        rw [Ideal.isUnit_iff.mp hJ]
        exact (RMKummerConductor.Xi F h12 1).map_top'
    | h₃ J P hJ hP ih =>
        rw [(RMKummerConductor.Xi F h12 1).map_mul', ih hJ, mul_one]
        let v : HeightOneSpectrum (𝓞 F) := ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
        obtain ⟨π, hπ⟩ := exists_uniformizer F v
        have hc : v.asIdeal ⊔ RMKummerConductor.m F h12 1 = ⊤ := by
          rw [hm, sup_top_eq]
        rw [prime_eq_lambda F h12 1 v hc π hπ,
          RMKummerLocalSquareLaws.lambda_one, Units.val_one]

end
end DedekindZetaZeroFree.RMKummerSquareCharacter

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.QuadraticRadicalCharacterLaws
section







namespace DedekindZetaZeroFree.RMKummerCharacterAPI

noncomputable section
open scoped NumberField Classical TensorProduct
open IsDedekindDomain

variable (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty)

abbrev E (x : Fˣ) : IntermediateField F (SeparableClosure F) :=
  RMKummerConductor.E F h12 x

abbrev m (x : Fˣ) : Ideal (𝓞 F) := RMKummerConductor.m F h12 x

abbrev lambda (x : Fˣ) (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletion F)ˣ →* ℂˣ := RMKummerLocalNormCharacter.lambda F h12 x v

theorem local_character (x : Fˣ) (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (lambda F h12 x v : (v.adicCompletion F)ˣ → ℂˣ) ∧
    (∀ t : (v.adicCompletion F)ˣ, lambda F h12 x v t ^ 2 = 1) ∧
    (lambda F h12 x v).ker =
      ClassFieldTheory.finitePlaceTensorNormSubgroup F (E F h12 x) v ∧
    (lambda F h12 x v).ker =
      (Units.map (Algebra.norm (v.adicCompletion F)
        (S := v.adicCompletion F ⊗[F] E F h12 x))).range := by
  exact ⟨RMKummerLocalNormCharacter.lambda_continuous F h12 x v,
    RMKummerLocalNormCharacter.lambda_pow_two F h12 x v,
    RMKummerLocalNormCharacter.lambda_ker F h12 x v,
    RMKummerLocalNormCharacter.lambda_ker_eq_norm_range F h12 x v⟩

theorem local_conductor (x : Fˣ) (v : HeightOneSpectrum (𝓞 F)) :
    IsLeast {n : ℕ | ClassFieldTheory.rayLocalHigherUnitGroup v n ≤
      (lambda F h12 x v).ker} (idealPrimeExponent v.asIdeal (m F h12 x)) := by
  simpa only [RMKummerLeastLocalExponent.finiteExponent_eq_ord] using
    RMKummerLeastLocalExponent.finiteExponent_isLeast F h12 x v

theorem local_trivial_on_conductor (x : Fˣ) (v : HeightOneSpectrum (𝓞 F))
    (t : (v.adicCompletion F)ˣ)
    (ht : t ∈ ClassFieldTheory.rayLocalHigherUnitGroup v
      (idealPrimeExponent v.asIdeal (m F h12 x))) :
    lambda F h12 x v t = 1 := by
  exact RMKummerLeastLocalExponent.lambda_trivial_on_conductor_units F h12 x v t ht

theorem higher_units_zero (v : HeightOneSpectrum (𝓞 F)) :
    ClassFieldTheory.rayLocalHigherUnitGroup v 0 =
      (v.adicCompletionIntegers F).units := by
  exact RMKummerLeastLocalExponent.higherUnitGroup_zero F v

end
end DedekindZetaZeroFree.RMKummerCharacterAPI

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.TameQuadraticConductorExponents
section






namespace DedekindZetaZeroFree.RMTameQuadraticExponent

noncomputable section
universe u v w
open scoped NumberField Classical ValuativeRel WithZero
open IsDedekindDomain ValuativeRel LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (F : Type) [Field F] [NumberField F]

def radicalOrder (v : HeightOneSpectrum (𝓞 F)) (x : Fˣ) : ℤ :=
  -WithZero.log (v.valuation F (x : F))

variable (q : HeightOneSpectrum (𝓞 F))
local instance : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
local instance : IsNonarchimedeanLocalField (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
 theorem ints_eq : (valuation (q.adicCompletion F)).integer = (q.adicCompletionIntegers F).toSubring := by
  letI : (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
  ext x
  change valuation (q.adicCompletion F) x ≤ 1 ↔ Valued.v x ≤ 1
  exact (ValuativeRel.isEquiv (valuation (q.adicCompletion F)) (Valued.v)).le_one_iff_le_one

private theorem iso_unique (e : WithZero (Multiplicative ℤ) ≃*o WithZero (Multiplicative ℤ)) : e = OrderMonoidIso.refl _ := by
  have hf : OrderMonoidIso.withZero.symm e = OrderMonoidIso.refl (Multiplicative ℤ) := Subsingleton.elim _ _
  have := congrArg OrderMonoidIso.withZero hf
  have hh : e = OrderMonoidIso.withZero (OrderMonoidIso.refl (Multiplicative ℤ)) := by simpa using this
  exact hh.trans (by ext x; cases x <;> rfl)
private theorem val_eq (x : q.adicCompletion F) :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (q.adicCompletion F) (valuation (q.adicCompletion F) x) = Valued.v x := by
  let ν : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  letI : ν.Compatible := Valuation.Compatible.ofValuation _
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
private theorem order_eq (x : Fˣ) :
    -(valuationMap (q.adicCompletion F) (Additive.ofMul (Units.map (algebraMap F (q.adicCompletion F)).toMonoidHom x))) = radicalOrder F q x := by
  rw [valuationMap_apply, v_apply, WithZero.toAdd_unzero_eq_log]
  change -WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (q.adicCompletion F)
    (valuation (q.adicCompletion F) (algebraMap F (q.adicCompletion F) (x : F)))) = _
  rw [val_eq]
  exact congrArg (fun a : WithZero (Multiplicative ℤ) => -WithZero.log a)
    (q.valuedAdicCompletion_eq_valuation' (K := F) (x : F))
 def intEquiv : (valuation (q.adicCompletion F)).integer ≃+* q.adicCompletionIntegers F :=
  RingEquiv.subringCongr (ints_eq F q)
private theorem tame (hodd : ringChar (IsLocalRing.ResidueField (q.adicCompletionIntegers F)) ≠ 2) :
    valuation (q.adicCompletion F) (2 : q.adicCompletion F) = 1 := by
  have hu : IsUnit (2 : q.adicCompletionIntegers F) := by
    apply isUnit_of_map_unit (IsLocalRing.residue (q.adicCompletionIntegers F)) (2 : q.adicCompletionIntegers F)
    rw [map_ofNat]
    exact isUnit_iff_ne_zero.mpr (CharP.cast_ne_zero_of_ne_of_prime
      (IsLocalRing.ResidueField (q.adicCompletionIntegers F)) Nat.prime_two hodd)
  have hu' : IsUnit (2 : (valuation (q.adicCompletion F)).integer) := by
    have hh := hu.map (intEquiv F q).symm.toRingHom
    rw [map_ofNat] at hh
    exact hh
  exact (Valuation.integer.integers (valuation (q.adicCompletion F))).isUnit_iff_valuation_eq_one.mp hu'

variable (h12 : (primitiveRoots 12 F).Nonempty)
private theorem lambda_tame (x : Fˣ)
    (hodd : ringChar (IsLocalRing.ResidueField (q.adicCompletionIntegers F)) ≠ 2)
    (u : (valuation (q.adicCompletion F)).integerˣ) :
    RMKummerCharacterAPI.lambda F h12 x q (integerUnitsToFieldUnits (q.adicCompletion F) u) =
      (rmKummerQuadraticRootsComplexMap F h12 (q.adicCompletion F)
        (KummerTheory.nthRootsSubgroupEquivRootsOfUnity (q.adicCompletion F) 2
          (LocalClassFieldTheory.Kummer.localTamePowerResidueSymbol (q.adicCompletion F) 2
            (tame F q hodd) (RMKummerLocalHilbertComparison.localPrimitiveTwo F h12 q) u))) ^
          (-radicalOrder F q x) := by
  rw [RMKummerLocalHilbertComparison.lambda_eq_inverse_localHilbertSymbol]
  unfold ClassFieldTheory.localHilbertSymbol
  have hh := LocalClassFieldTheory.Kummer.localHilbertSymbol_tame_formula (q.adicCompletion F) 2
    (tame F q hodd) (RMKummerLocalHilbertComparison.localPrimitiveTwo F h12 q) u
      (Units.map (algebraMap F (q.adicCompletion F)).toMonoidHom x)
  erw [hh]
  rw [order_eq F q x]
  simp only [map_zpow]
  erw [map_zpow]
  rw [zpow_neg]
  rfl

private theorem local_residue_odd
    (hodd : ringChar (IsLocalRing.ResidueField (q.adicCompletionIntegers F)) ≠ 2) :
    ringChar (IsLocalRing.ResidueField (valuation (q.adicCompletion F)).integer) ≠ 2 := by
  have hn : (2 : IsLocalRing.ResidueField (valuation (q.adicCompletion F)).integer) ≠ 0 := by
    intro hh
    have he := congrArg (IsLocalRing.ResidueField.mapEquiv (intEquiv F q)) hh
    simp only [map_ofNat, map_zero] at he
    exact CharP.cast_ne_zero_of_ne_of_prime
      (IsLocalRing.ResidueField (q.adicCompletionIntegers F)) Nat.prime_two hodd he
  intro he
  exact hn (by simpa only [he, Nat.cast_ofNat] using CharP.cast_eq_zero (IsLocalRing.ResidueField (valuation (q.adicCompletion F)).integer) (ringChar (IsLocalRing.ResidueField (valuation (q.adicCompletion F)).integer)))
private theorem even_units (x : Fˣ)
    (hodd : ringChar (IsLocalRing.ResidueField (q.adicCompletionIntegers F)) ≠ 2)
    (hev : Even (radicalOrder F q x))
    (u : (valuation (q.adicCompletion F)).integerˣ) :
    RMKummerCharacterAPI.lambda F h12 x q (integerUnitsToFieldUnits (q.adicCompletion F) u) = 1 := by
  rw [lambda_tame F q h12 x hodd u]
  obtain ⟨j, hj⟩ := hev
  have hj' : -radicalOrder F q x = 2 * (-j) := by omega
  rw [hj', zpow_mul]
  have hz := rmKummerQuadraticRootsComplexMap_pow_two F h12 (q.adicCompletion F)
    (KummerTheory.nthRootsSubgroupEquivRootsOfUnity (q.adicCompletion F) 2
      (LocalClassFieldTheory.Kummer.localTamePowerResidueSymbol (q.adicCompletion F) 2
        (tame F q hodd) (RMKummerLocalHilbertComparison.localPrimitiveTwo F h12 q) u))
  rw [zpow_ofNat, hz, one_zpow]

private theorem detecting_unit
    (hodd : ringChar (IsLocalRing.ResidueField (q.adicCompletionIntegers F)) ≠ 2) :
    ∃ u : (valuation (q.adicCompletion F)).integerˣ,
      LocalClassFieldTheory.Kummer.localTamePowerResidueSymbol (q.adicCompletion F) 2
        (tame F q hodd) (RMKummerLocalHilbertComparison.localPrimitiveTwo F h12 q) u ≠ 1 := by
  let K := q.adicCompletion F
  letI : Fintype (IsLocalRing.ResidueField (valuation K).integer) := Fintype.ofFinite _
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (local_residue_odd F q hodd)
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (IsSquare.zero)
  let b : (IsLocalRing.ResidueField (valuation K).integer)ˣ := Units.mk0 a ha0
  obtain ⟨u, hu⟩ := integerUnitsToResidueUnits_surjective K b
  refine ⟨u, ?_⟩
  intro hs
  have hr := LocalClassFieldTheory.Kummer.localNthRootsReductionEquiv_localTamePowerResidueSymbol K 2
    (tame F q hodd) (RMKummerLocalHilbertComparison.localPrimitiveTwo F h12 q) u
  rw [hs, map_one, hu] at hr
  obtain ⟨c, hc⟩ := (AlgebraicNumberTheory.PowerResidueSymbols.finiteFieldPowerResidueSymbol_eq_one_iff _ 2 _ b).mp hr.symm
  apply ha
  refine ⟨(c : IsLocalRing.ResidueField (valuation K).integer), ?_⟩
  have hh := congrArg Units.val hc
  change (c : IsLocalRing.ResidueField (valuation K).integer) ^ (2 : ℕ) = a at hh
  simpa only [pow_two] using hh.symm

private theorem odd_unit_nontrivial (x : Fˣ)
    (hodd : ringChar (IsLocalRing.ResidueField (q.adicCompletionIntegers F)) ≠ 2)
    (ho : Odd (radicalOrder F q x)) :
    ∃ u : (valuation (q.adicCompletion F)).integerˣ,
      RMKummerCharacterAPI.lambda F h12 x q (integerUnitsToFieldUnits (q.adicCompletion F) u) ≠ 1 := by
  obtain ⟨u, hu⟩ := detecting_unit F q h12 hodd
  refine ⟨u, ?_⟩
  rw [lambda_tame F q h12 x hodd u]
  let z := KummerTheory.nthRootsSubgroupEquivRootsOfUnity (q.adicCompletion F) 2
    (LocalClassFieldTheory.Kummer.localTamePowerResidueSymbol (q.adicCompletion F) 2
      (tame F q hodd) (RMKummerLocalHilbertComparison.localPrimitiveTwo F h12 q) u)
  let c := rmKummerQuadraticRootsComplexMap F h12 (q.adicCompletion F) z
  have hc : c ^ 2 = 1 := rmKummerQuadraticRootsComplexMap_pow_two F h12 _ z
  obtain ⟨j, hj⟩ := ho
  have hj' : -radicalOrder F q x = 2 * (-j - 1) + 1 := by omega
  change c ^ (-radicalOrder F q x) ≠ 1
  rw [hj', zpow_add, zpow_mul, zpow_ofNat, hc, one_zpow, zpow_one, one_mul]
  intro hh
  have hz : z = 1 := (rmKummerQuadraticRootsComplexMap_injective F h12 (q.adicCompletion F))
    (hh.trans (map_one _).symm)
  exact hu ((KummerTheory.nthRootsSubgroupEquivRootsOfUnity (q.adicCompletion F) 2).injective
    (hz.trans (map_one _).symm))
private theorem inclusion_mem (u : (valuation (q.adicCompletion F)).integerˣ) :
    integerUnitsToFieldUnits (q.adicCompletion F) u ∈ (q.adicCompletionIntegers F).units := by
  change (↑(integerUnitsToFieldUnits (q.adicCompletion F) u) : q.adicCompletion F) ∈ q.adicCompletionIntegers F ∧
    (↑((integerUnitsToFieldUnits (q.adicCompletion F) u)⁻¹) : q.adicCompletion F) ∈ q.adicCompletionIntegers F
  constructor
  · change (↑u : (valuation (q.adicCompletion F)).integer).val ∈ (q.adicCompletionIntegers F).toSubring
    rw [← ints_eq F q]
    exact (u : (valuation (q.adicCompletion F)).integer).property
  · change (↑(u⁻¹) : (valuation (q.adicCompletion F)).integer).val ∈ (q.adicCompletionIntegers F).toSubring
    rw [← ints_eq F q]
    exact ((u⁻¹ : (valuation (q.adicCompletion F)).integerˣ) : (valuation (q.adicCompletion F)).integer).property
private theorem exists_intunit (t : (q.adicCompletion F)ˣ) (ht : t ∈ (q.adicCompletionIntegers F).units) :
    ∃ u : (valuation (q.adicCompletion F)).integerˣ, integerUnitsToFieldUnits (q.adicCompletion F) u = t := by
  let w : (q.adicCompletionIntegers F).units := ⟨t, ht⟩
  let u := Units.map (intEquiv F q).symm.toRingHom.toMonoidHom
    ((q.adicCompletionIntegers F).toSubmonoid.unitsEquivUnitsType w)
  exact ⟨u, Units.ext rfl⟩
private theorem principal_trivial (x : Fˣ)
    (hodd : ringChar (IsLocalRing.ResidueField (q.adicCompletionIntegers F)) ≠ 2)
    (t : (q.adicCompletion F)ˣ) (ht : t ∈ ClassFieldTheory.rayLocalHigherUnitGroup q 1) :
    RMKummerCharacterAPI.lambda F h12 x q t = 1 := by
  obtain ⟨w, hw, hc⟩ := (ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff q 1 t).mp ht
  let u := Units.map (intEquiv F q).symm.toRingHom.toMonoidHom w
  have hu : integerUnitsToFieldUnits (q.adicCompletion F) u = t := by
    apply Units.ext
    exact congrArg Units.val hw
  have hc' : IsLocalRing.residue (q.adicCompletionIntegers F) (w : q.adicCompletionIntegers F) = 1 := by
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem (w : q.adicCompletionIntegers F)).mpr (by simpa only [pow_one] using hc)
  have hu' : integerUnitsToResidueUnits (q.adicCompletion F) u = 1 := by
    apply Units.ext
    change IsLocalRing.residue (valuation (q.adicCompletion F)).integer (u : (valuation (q.adicCompletion F)).integer) = 1
    apply (IsLocalRing.ResidueField.mapEquiv (intEquiv F q)).injective
    letI : IsLocalHom (intEquiv F q).toRingHom := IsLocalHom.of_surjective _ (intEquiv F q).surjective
    change IsLocalRing.ResidueField.map (intEquiv F q).toRingHom
      (IsLocalRing.residue (valuation (q.adicCompletion F)).integer ((intEquiv F q).symm (w : q.adicCompletionIntegers F))) = _
    rw [IsLocalRing.ResidueField.map_residue]
    change IsLocalRing.residue (q.adicCompletionIntegers F)
      ((intEquiv F q) ((intEquiv F q).symm (w : q.adicCompletionIntegers F))) = _
    rw [RingEquiv.apply_symm_apply, map_one]
    exact hc'
  rw [← hu, lambda_tame F q h12 x hodd u]
  have hs : LocalClassFieldTheory.Kummer.localTamePowerResidueSymbol (q.adicCompletion F) 2
      (tame F q hodd) (RMKummerLocalHilbertComparison.localPrimitiveTwo F h12 q) u = 1 := by
    apply (LocalClassFieldTheory.Kummer.localNthRootsReductionEquiv (q.adicCompletion F) 2
      (tame F q hodd) (RMKummerLocalHilbertComparison.localPrimitiveTwo F h12 q)).injective
    rw [map_one]
    have hr := LocalClassFieldTheory.Kummer.localNthRootsReductionEquiv_localTamePowerResidueSymbol (q.adicCompletion F) 2
      (tame F q hodd) (RMKummerLocalHilbertComparison.localPrimitiveTwo F h12 q) u
    rw [hu'] at hr
    erw [map_one] at hr
    exact hr
  rw [hs]
  erw [map_one]
  simp only [one_zpow]
private theorem conductor_proof (x : Fˣ)
    (hodd : ringChar (IsLocalRing.ResidueField (q.adicCompletionIntegers F)) ≠ 2) :
    idealPrimeExponent q.asIdeal (RMKummerCharacterAPI.m F h12 x) =
      if Odd (radicalOrder F q x) then (1 : ℕ) else 0 := by
  have hleast := RMKummerCharacterAPI.local_conductor F h12 x q
  have hU1 : ClassFieldTheory.rayLocalHigherUnitGroup q 1 ≤
      (RMKummerCharacterAPI.lambda F h12 x q).ker := by
    intro t ht
    exact MonoidHom.mem_ker.mpr (principal_trivial F q h12 x hodd t ht)
  have hle : idealPrimeExponent q.asIdeal (RMKummerCharacterAPI.m F h12 x) ≤ 1 := hleast.2 hU1
  by_cases ho : Odd (radicalOrder F q x)
  · rw [if_pos ho]
    have hn : idealPrimeExponent q.asIdeal (RMKummerCharacterAPI.m F h12 x) ≠ 0 := by
      intro he
      obtain ⟨u, hu⟩ := odd_unit_nontrivial F q h12 x hodd ho
      apply hu
      have ht : integerUnitsToFieldUnits (q.adicCompletion F) u ∈
          ClassFieldTheory.rayLocalHigherUnitGroup q (idealPrimeExponent q.asIdeal (RMKummerCharacterAPI.m F h12 x)) := by
        rw [he, RMKummerCharacterAPI.higher_units_zero]
        exact inclusion_mem F q u
      exact RMKummerLeastLocalExponent.lambda_trivial_on_conductor_units F h12 x q _ ht
    omega
  · rw [if_neg ho]
    apply Nat.le_zero.mp
    apply hleast.2
    change ClassFieldTheory.rayLocalHigherUnitGroup q 0 ≤ (RMKummerCharacterAPI.lambda F h12 x q).ker
    rw [RMKummerCharacterAPI.higher_units_zero]
    intro t ht
    obtain ⟨u, rfl⟩ := exists_intunit F q t ht
    exact MonoidHom.mem_ker.mpr (even_units F q h12 x hodd (Int.not_odd_iff_even.mp ho) u)

theorem conductor_exponent_eq_parity (x : Fˣ) (v : HeightOneSpectrum (𝓞 F))
    (hodd : ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) ≠ 2) :
    idealPrimeExponent v.asIdeal (RMKummerCharacterAPI.m F h12 x) =
      if Odd (radicalOrder F v x) then (1 : ℕ) else 0 := by
  exact conductor_proof F v h12 x hodd

theorem lambda_eq_one_of_local_square (x : Fˣ) (v : HeightOneSpectrum (𝓞 F))
    (hx : IsSquare (algebraMap F (v.adicCompletion F) (x : F)))
    (t : (v.adicCompletion F)ˣ) :
    RMKummerCharacterAPI.lambda F h12 x v t = 1 := by
  let K := v.adicCompletion F
  letI : ValuativeRel K := ClassFieldTheory.finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField K :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v
  have h2 : ((((2 : ℕ+) : ℕ)) : K) ≠ 0 :=
    RMKummerLocalHilbertComparison.localTwo_ne_zero F v
  have hmu : (primitiveRoots (((2 : ℕ+) : ℕ)) K).Nonempty :=
    RMKummerLocalHilbertComparison.localPrimitiveTwo F h12 v
  obtain ⟨y, hy⟩ := hx
  have hyne : y ≠ 0 := by
    intro h
    have h0 : (algebraMap F K) (x : F) = 0 := by rw [hy, h, mul_zero]
    exact x.ne_zero ((algebraMap F K).injective (by simpa using h0))
  let c : Kˣ := Units.mk0 y hyne
  have hb : Units.map (algebraMap F K).toMonoidHom x = c * c := by
    apply Units.ext
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0]
    exact hy
  have h1 : ClassFieldTheory.localHilbertSymbol K (2 : ℕ+) h2 hmu t
      (Units.map (algebraMap F K).toMonoidHom x) = 1 := by
    rw [hb, ClassFieldTheory.localHilbertSymbol_mul_right]
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_one, ← pow_two]
    exact (ClassFieldTheory.localHilbertSymbol K (2 : ℕ+) h2 hmu t c).property
  rw [RMKummerLocalHilbertComparison.lambda_eq_inverse_localHilbertSymbol F h12 x v t]
  rw [h1]
  rw [show (rmKummerQuadraticRootsComplexMap F h12 K) (1 : rootsOfUnity (((2 : ℕ+) : ℕ)) K) = 1
      from map_one (rmKummerQuadraticRootsComplexMap F h12 K)]
  exact inv_one

end
end DedekindZetaZeroFree.RMTameQuadraticExponent

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.QuadraticCharacterFamilyAndConductorShape
section









section

namespace DedekindZetaZeroFree.RMKummerConductorArithmetic
noncomputable section
open scoped NumberField Classical WithZero
open IsDedekindDomain UniqueFactorizationMonoid
variable {F : Type} [Field F] [NumberField F]

theorem generator_radicalOrder (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (c : Ideal (𝓞 F)) (hc : Squarefree c)
    (hcop : c ⊔ uniformSquareUnitModulus A.Sf = ⊤)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    RMTameQuadraticExponent.radicalOrder F v
      (KummerSquarefreeMembers.generator A σ η hS C c hc hcop) =
        (idealPrimeExponent v.asIdeal c : ℤ) := by
  let a := KummerSquarefreeMembers.chooseRepresentative A σ η hS C
    (KummerSquarefreeMembers.exteriorIndex A c hc hcop)
  have h := SIntegerLocalization.generator_valuation A.Sf c hc.ne_zero
    a.integral a.generates.1 a.generates.2 v hv
  change -WithZero.log (v.valuation F (a.radical : F)) = _
  rw [a.radical_eq, h, WithZero.log_exp, neg_neg]

theorem residue_odd_outside (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) ≠ 2 := by
  have htwo : (2 : 𝓞 F) ∉ v.asIdeal := by
    intro h
    apply hv (A.above_six v ?_)
    convert v.asIdeal.mul_mem_left 3 h using 1 <;> norm_num
  have hval : v.valuation F (2 : F) = 1 := by
    convert (v.valuation_eq_one_iff_notMem (K := F) (r := (2 : 𝓞 F))).2 htwo
      using 1 <;> norm_cast
  have hunit : IsUnit (2 : v.adicCompletionIntegers F) := by
    apply (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.valuationSubring.integers Valued.v)).mpr
    change Valued.v (2 : v.adicCompletion F) = 1
    rw [← map_ofNat (algebraMap F (v.adicCompletion F)) 2]
    exact (HeightOneSpectrum.adicCompletion.valued_coe F v (2 : F)).trans hval
  have hres : (2 : IsLocalRing.ResidueField (v.adicCompletionIntegers F)) ≠ 0 := by
    have h : IsUnit (2 : IsLocalRing.ResidueField (v.adicCompletionIntegers F)) := by
      convert hunit.map (IsLocalRing.residue (v.adicCompletionIntegers F)) using 1 <;> simp only [map_ofNat]
    exact h.ne_zero
  intro he
  apply hres
  simpa only [he, Nat.cast_ofNat] using CharP.cast_eq_zero
    (IsLocalRing.ResidueField (v.adicCompletionIntegers F))
    (ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers F)))

theorem conductor_shape_of_local_exponents (Sf : Finset (HeightOneSpectrum (𝓞 F)))
    (c f : Ideal (𝓞 F)) (hc : c ≠ ⊥) (hf : f ≠ ⊥)
    (hzero : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ Sf → idealPrimeExponent v.asIdeal c = 0)
    (hext : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ Sf →
      idealPrimeExponent v.asIdeal f = idealPrimeExponent v.asIdeal c)
    (hbound : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ Sf →
      idealPrimeExponent v.asIdeal f ≤ idealPrimeExponent v.asIdeal c + squareUnitDepth v) :
    ∃ s : Ideal (𝓞 F), s ∣ uniformSquareUnitModulus Sf ∧ f = c * s := by
  have hdvd : c ∣ f := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hc hf, Multiset.le_iff_count]
    intro p
    by_cases hp : p ∈ normalizedFactors c
    · obtain ⟨hpprime, hp0⟩ := (Ideal.mem_normalizedFactors_iff hc).mp hp
      let v : HeightOneSpectrum (𝓞 F) := ⟨p, hpprime, fun h => hc (le_bot_iff.mp (h ▸ hp0))⟩
      by_cases hv : v ∈ Sf
      · change idealPrimeExponent p c ≤ _
        rw [show idealPrimeExponent p c = 0 from hzero v hv]
        exact Nat.zero_le _
      · exact (hext v hv).ge
    · simp [Multiset.count_eq_zero.mpr hp]
  obtain ⟨s, hs⟩ := hdvd
  have hs0 : s ≠ ⊥ := right_ne_zero_of_mul (hs ▸ hf)
  refine ⟨s, ?_, hs⟩
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hs0 (uniformSquareUnitModulus_spec Sf).1,
    Multiset.le_iff_count]
  intro p
  by_cases hp : p ∈ normalizedFactors s
  · obtain ⟨hpprime, hp0⟩ := (Ideal.mem_normalizedFactors_iff hs0).mp hp
    let v : HeightOneSpectrum (𝓞 F) := ⟨p, hpprime, fun h => hs0 (le_bot_iff.mp (h ▸ hp0))⟩
    have hexp : idealPrimeExponent p f = idealPrimeExponent p c + idealPrimeExponent p s := by
      simp [idealPrimeExponent, hs, normalizedFactors_mul hc hs0]
    by_cases hv : v ∈ Sf
    · have hpow : v.asIdeal ^ squareUnitDepth v ∣ uniformSquareUnitModulus Sf :=
        Finset.dvd_prod_of_mem _ hv
      have hle : idealPrimeExponent p s ≤ squareUnitDepth v := by
        have hb := hbound v hv
        change idealPrimeExponent p f ≤ idealPrimeExponent p c + squareUnitDepth v at hb
        omega
      have hpcount : (normalizedFactors (v.asIdeal ^ squareUnitDepth v)).count p = squareUnitDepth v := by
        simp [v.irreducible.normalizedFactors_pow, v]
      have hfac := (dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero _ v.ne_bot) (uniformSquareUnitModulus_spec Sf).1).mp hpow
      exact hle.trans (hpcount ▸ (Multiset.le_iff_count.mp hfac p))
    · have he := hext v hv
      change idealPrimeExponent p f = idealPrimeExponent p c at he
      change idealPrimeExponent p s ≤ _
      have hz : idealPrimeExponent p s = 0 := by omega
      simp [hz]
  · simp [Multiset.count_eq_zero.mpr hp]

theorem squarefree_conductor_shape_of_depth_bound (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (c : Ideal (𝓞 F)) (hc : Squarefree c)
    (hcop : c ⊔ uniformSquareUnitModulus A.Sf = ⊤)
    (hbound : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ A.Sf →
      idealPrimeExponent v.asIdeal (RMKummerConductor.m F h12
        (KummerSquarefreeMembers.generator A σ η hS C c hc hcop)) ≤ squareUnitDepth v) :
    ∃ s : Ideal (𝓞 F), s ∣ uniformSquareUnitModulus A.Sf ∧
      RMKummerConductor.m F h12
        (KummerSquarefreeMembers.generator A σ η hS C c hc hcop) = c * s := by
  let x := KummerSquarefreeMembers.generator A σ η hS C c hc hcop
  have hzero (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ A.Sf) :
      idealPrimeExponent v.asIdeal c = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro hf
    have hc' := (Ideal.mem_normalizedFactors_iff hc.ne_zero).mp hf |>.2
    have hq := (uniformSquareUnitModulus_spec A.Sf).2.1 v |>.mpr hv
    exact v.isPrime.ne_top (top_le_iff.mp (hcop ▸ sup_le hc' hq))
  apply conductor_shape_of_local_exponents A.Sf c (RMKummerConductor.m F h12 x)
    hc.ne_zero (RMKummerConductor.m_ne_bot F h12 x) hzero
  · intro v hv
    have he := RMTameQuadraticExponent.conductor_exponent_eq_parity F h12 x v
      (residue_odd_outside A v hv)
    rw [generator_radicalOrder A σ η hS C c hc hcop v hv] at he
    have hn : idealPrimeExponent v.asIdeal c ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp
        ((squarefree_iff_nodup_normalizedFactors hc.ne_zero).mp hc) _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with hn | hn
    · rw [hn] at he ⊢
      simpa using he
    · rw [hn] at he ⊢
      simpa using he
  · intro v hv
    rw [hzero v hv, zero_add]
    exact hbound v hv

theorem higher_unit_one_add_four (v : HeightOneSpectrum (𝓞 F))
    (t : (v.adicCompletion F)ˣ)
    (ht : t ∈ ClassFieldTheory.rayLocalHigherUnitGroup v (squareUnitDepth v)) :
    ∃ b : v.adicCompletionIntegers F, b ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ∧
      (t : v.adicCompletion F) = ((1 + 4 * b : v.adicCompletionIntegers F) : v.adicCompletion F) := by
  let O := v.adicCompletionIntegers F
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, htwo⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (2 : O)) (by norm_num) hϖ
  have hn : squareUnitDepth v = 2 * n + 1 := by
    dsimp [squareUnitDepth, squareUnitOrdTwo]
    rw [IsDiscreteValuationRing.addVal_def (2 : O) u hϖ n htwo]
    simp
  have hfour : (4 : O) = (u * u : Oˣ) * ϖ ^ (2 * n) := by
    calc (4 : O) = (2 : O) * 2 := by norm_num
         _ = (u * u : Oˣ) * ϖ ^ (2 * n) := by rw [htwo]; simp [pow_mul]; ring
  have hspan : Ideal.span {(4 : O)} = IsLocalRing.maximalIdeal O ^ (2 * n) := by
    rw [hfour, Ideal.span_singleton_mul_left_unit (u * u).isUnit,
      hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  obtain ⟨a, ha, htval⟩ := (ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff_exists_one_add
    v (squareUnitDepth v) (squareUnitDepth_bounds v).1 t).mp ht
  have ha' : a ∈ Ideal.span {(4 : O)} * IsLocalRing.maximalIdeal O := by
    rw [hspan, ← pow_succ, ← hn]
    exact ha
  obtain ⟨b, hb, hab⟩ := Ideal.mem_span_singleton_mul.mp ha'
  refine ⟨b, hb, ?_⟩
  rw [htval, hab]

theorem conductor_depth_of_higher_unit_squares
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) (v : HeightOneSpectrum (𝓞 F))
    (hsq : ∀ t : (v.adicCompletion F)ˣ,
      t ∈ ClassFieldTheory.rayLocalHigherUnitGroup v (squareUnitDepth v) →
      IsSquare (t : v.adicCompletion F)) :
    idealPrimeExponent v.asIdeal (RMKummerConductor.m F h12 x) ≤ squareUnitDepth v := by
  apply (RMKummerCharacterAPI.local_conductor F h12 x v).2
  intro t ht
  apply MonoidHom.mem_ker.mpr
  obtain ⟨y, hy⟩ := hsq t ht
  let K := v.adicCompletion F
  letI : ValuativeRel K := ClassFieldTheory.finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField K :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v
  have hy0 : y ≠ 0 := by
    intro h
    apply t.ne_zero
    rw [hy, h, mul_zero]
  let c : Kˣ := Units.mk0 y hy0
  have ht' : t = c * c := by
    apply Units.ext
    exact hy
  have h2 := RMKummerLocalHilbertComparison.localTwo_ne_zero F v
  have hmu := RMKummerLocalHilbertComparison.localPrimitiveTwo F h12 v
  have hsym : ClassFieldTheory.localHilbertSymbol K (2 : ℕ+) h2 hmu t
      (Units.map (algebraMap F K).toMonoidHom x) = 1 := by
    rw [ht']
    erw [ClassFieldTheory.localHilbertSymbol_mul_left]
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_one, ← pow_two]
    exact (ClassFieldTheory.localHilbertSymbol K (2 : ℕ+) h2 hmu c
      (Units.map (algebraMap F K).toMonoidHom x)).property
  rw [RMKummerLocalHilbertComparison.lambda_eq_inverse_localHilbertSymbol F h12 x v t,
    hsym]
  erw [map_one]
  exact inv_one
private theorem squareOneAddFour {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    (b : R) (hb : b ∈ IsLocalRing.maximalIdeal R) : IsSquare (1 + 4*b) := by
  let f : Polynomial R := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C b
  have hf : f.Monic := by
    apply Polynomial.Monic.sub_of_left
    · exact Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) (by simp)
    · have hd : (Polynomial.X ^ 2 + Polynomial.X : Polynomial R).degree = 2 := by
        rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp
      rw [hd]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  obtain ⟨y, hy, -⟩ := HenselianRing.is_henselian
    (I := IsLocalRing.maximalIdeal R) f hf 0
    (by simpa [f] using (IsLocalRing.maximalIdeal R).neg_mem hb)
    (by simp [f])
  have hy' : y*y + y - b = 0 := by simpa [f, Polynomial.IsRoot, pow_two] using hy
  refine ⟨1 + 2*y, ?_⟩
  linear_combination -4 * hy'

theorem squareUnitDepth_higher_units_are_squares (v : HeightOneSpectrum (𝓞 F))
    (t : (v.adicCompletion F)ˣ)
    (ht : t ∈ ClassFieldTheory.rayLocalHigherUnitGroup v (squareUnitDepth v)) :
    IsSquare (t : v.adicCompletion F) := by
  let R := v.adicCompletionIntegers F
  letI : HenselianRing R (IsLocalRing.maximalIdeal R) :=
    ValuationTheory.DiscreteValuationField.Valuation.henselianRing
      (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)))
  obtain ⟨b, hb, ht'⟩ := higher_unit_one_add_four v t ht
  obtain ⟨y, hy⟩ := squareOneAddFour b hb
  refine ⟨(y : v.adicCompletion F), ?_⟩
  rw [ht']
  exact congrArg (fun x : R => (x : v.adicCompletion F)) hy

theorem squarefree_conductor_shape (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (c : Ideal (𝓞 F)) (hc : Squarefree c)
    (hcop : c ⊔ uniformSquareUnitModulus A.Sf = ⊤) :
    ∃ s : Ideal (𝓞 F), s ∣ uniformSquareUnitModulus A.Sf ∧
      RMKummerConductor.m F h12
        (KummerSquarefreeMembers.generator A σ η hS C c hc hcop) = c * s := by
  apply squarefree_conductor_shape_of_depth_bound h12 A σ η hS C c hc hcop
  intro v _
  exact conductor_depth_of_higher_unit_squares h12 _ v
    (squareUnitDepth_higher_units_are_squares v)

end
end DedekindZetaZeroFree.RMKummerConductorArithmetic

end

section

namespace DedekindZetaZeroFree.RMKummerConductorArithmetic
noncomputable section
open scoped NumberField Classical
open IsDedekindDomain UniqueFactorizationMonoid
variable {F : Type} [Field F] [NumberField F]

private theorem exp_mul (a b : Ideal (𝓞 F)) (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 F)) :
    idealPrimeExponent v.asIdeal (a * b) = idealPrimeExponent v.asIdeal a + idealPrimeExponent v.asIdeal b := by
  simp [idealPrimeExponent, normalizedFactors_mul ha hb]
private theorem exp_le_one (a : Ideal (𝓞 F)) (ha : Squarefree a)
    (v : HeightOneSpectrum (𝓞 F)) : idealPrimeExponent v.asIdeal a ≤ 1 := by
  exact Multiset.nodup_iff_count_le_one.mp ((squarefree_iff_nodup_normalizedFactors ha.ne_zero).mp ha) _
private theorem exp_zero (a : Ideal (𝓞 F)) (ha : a ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ a ≤ v.asIdeal) : idealPrimeExponent v.asIdeal a = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro h
  exact hv ((Ideal.mem_normalizedFactors_iff ha).mp h).2
private theorem coprime_exp (a b : Ideal (𝓞 F)) (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (hab : a ⊔ b = ⊤) (v : HeightOneSpectrum (𝓞 F)) :
    idealPrimeExponent v.asIdeal a = 0 ∨ idealPrimeExponent v.asIdeal b = 0 := by
  by_contra h
  push Not at h
  have hi : a ≤ v.asIdeal := ((Ideal.mem_normalizedFactors_iff ha).mp
    (Multiset.count_pos.mp (Nat.pos_of_ne_zero h.1))).2
  have hj : b ≤ v.asIdeal := ((Ideal.mem_normalizedFactors_iff hb).mp
    (Multiset.count_pos.mp (Nat.pos_of_ne_zero h.2))).2
  exact v.isPrime.ne_top (top_unique (hab ▸ sup_le hi hj))
private theorem odd_residue (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) ≠ 2 := by
  have htwo : (2 : 𝓞 F) ∉ v.asIdeal := by
    intro h
    apply hv
    apply A.above_six v
    have h6 := v.asIdeal.mul_mem_right (3 : 𝓞 F) h
    norm_num at h6 ⊢
    exact h6
  let e : (𝓞 F ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers F) :=
    (finitePlaceIdealResidueEquivCompletion v).trans
      (IsLocalRing.ResidueField.mapEquiv (finitePlaceCompletionIntegerRingEquiv v))
  intro hc
  have hz : (2 : IsLocalRing.ResidueField (v.adicCompletionIntegers F)) = 0 := by
    haveI : CharP (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) 2 := ringChar.of_eq hc
    exact CharP.cast_eq_zero _ 2
  have hq : (2 : 𝓞 F ⧸ v.asIdeal) = 0 := e.injective (by simpa only [map_ofNat, map_zero] using hz)
  exact htwo ((Ideal.Quotient.eq_zero_iff_mem).mp hq)

theorem equal_class_quotient_conductor (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (a b : Ideal (𝓞 F)) (ha : Squarefree a)
    (hqa : a ⊔ uniformSquareUnitModulus A.Sf = ⊤)
    (hb : Squarefree b) (hqb : b ⊔ uniformSquareUnitModulus A.Sf = ⊤)
    (hab : a ⊔ b = ⊤) (hcls : C.integralCls a = C.integralCls b) :
    RMKummerConductor.m F h12
      (KummerProductPrimitive.quotientRadical A σ η hS C a b ha hb hqa hqb) = a * b := by
  let ia := KummerSquarefreeMembers.exteriorIndex A a ha hqa
  let ib := KummerSquarefreeMembers.exteriorIndex A b hb hqb
  let ra := KummerSquarefreeMembers.chooseRepresentative A σ η hS C ia
  let rb := KummerSquarefreeMembers.chooseRepresentative A σ η hS C ib
  let x := KummerProductPrimitive.quotientRadical A σ η hS C a b ha hb hqa hqb
  have hx : x = ra.radical / rb.radical := rfl
  have hca : (C.cls (A.exteriorFractional ia)).val = A.finiteSquareClass (A.diagonal ra.radical) := by
    apply C.cls_allowed_generator
    rw [SArithmeticData.exteriorFractional_val]
    exact ra.isAllowedGenerator
  have hcb : (C.cls (A.exteriorFractional ib)).val = A.finiteSquareClass (A.diagonal rb.radical) := by
    apply C.cls_allowed_generator
    rw [SArithmeticData.exteriorFractional_val]
    exact rb.isAllowedGenerator
  have hcc : C.cls (A.exteriorFractional ia) = C.cls (A.exteriorFractional ib) := by
    rw [← C.integralCls_exterior ia, ← C.integralCls_exterior ib]
    exact hcls
  have hsquare : ∀ v : {v // v ∈ A.Sf}, IsSquare (algebraMap F (v.val.adicCompletion F) (x : F)) := by
    intro v
    have hc := congrFun (hca.symm.trans ((congrArg Subtype.val hcc).trans hcb)) v
    change ClassFieldTheory.powerClass _ 2 ((A.diagonal ra.radical).2 v) =
      ClassFieldTheory.powerClass _ 2 ((A.diagonal rb.radical).2 v) at hc
    obtain ⟨y, hy⟩ := (ClassFieldTheory.powerClass_eq_iff _ 2 _ _).mp hc
    refine ⟨(y : v.val.adicCompletion F), ?_⟩
    have hy' := congrArg Units.val hy
    simpa [hx, pow_two, SArithmeticData.diagonal] using hy'.symm
  have hord : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf →
      RMTameQuadraticExponent.radicalOrder F v x =
      (idealPrimeExponent v.asIdeal a : ℤ) - (idealPrimeExponent v.asIdeal b : ℤ) := by
    intro v hv
    have hva := ArithmeticContext.actual_generator_valuation A ia ra.integral ra.generates ra.radical ra.radical_eq v hv
    have hvb := ArithmeticContext.actual_generator_valuation A ib rb.integral rb.generates rb.radical rb.radical_eq v hv
    simp only [ia, ib, KummerSquarefreeMembers.exteriorIndex_val] at hva hvb
    rw [RMTameQuadraticExponent.radicalOrder, hx, Units.val_div_eq_div_val, map_div₀, hva, hvb,
      ← WithZero.exp_sub, WithZero.log_exp]
    ring
  have he : ∀ v : HeightOneSpectrum (𝓞 F), idealPrimeExponent v.asIdeal (RMKummerConductor.m F h12 x) = idealPrimeExponent v.asIdeal (a * b) := by
    intro v
    by_cases hv : v ∈ A.Sf
    · have htriv : ClassFieldTheory.rayLocalHigherUnitGroup v 0 ≤ (RMKummerCharacterAPI.lambda F h12 x v).ker := by
        intro t ht
        exact MonoidHom.mem_ker.mpr (RMTameQuadraticExponent.lambda_eq_one_of_local_square F h12 x v (hsquare ⟨v, hv⟩) t)
      have hzero := (RMKummerCharacterAPI.local_conductor F h12 x v).2 htriv
      have hna : ¬ a ≤ v.asIdeal := by
        intro h
        have hs : A.cS ≤ v.asIdeal := by
          exact (Ideal.prod_le_inf : (∏ w ∈ A.Sf, w.asIdeal) ≤ A.Sf.inf (fun w => w.asIdeal)).trans (Finset.inf_le hv)
        exact v.isPrime.ne_top (top_unique ((KummerSquarefreeMembers.exterior_iff A a).mp hqa ▸ sup_le h hs))
      have hnb : ¬ b ≤ v.asIdeal := by
        intro h
        have hs : A.cS ≤ v.asIdeal := by
          exact (Ideal.prod_le_inf : (∏ w ∈ A.Sf, w.asIdeal) ≤ A.Sf.inf (fun w => w.asIdeal)).trans (Finset.inf_le hv)
        exact v.isPrime.ne_top (top_unique ((KummerSquarefreeMembers.exterior_iff A b).mp hqb ▸ sup_le h hs))
      rw [exp_mul a b ha.ne_zero hb.ne_zero v, exp_zero a ha.ne_zero v hna, exp_zero b hb.ne_zero v hnb]
      exact Nat.eq_zero_of_le_zero hzero
    · rw [RMTameQuadraticExponent.conductor_exponent_eq_parity F h12 x v (odd_residue A v hv), hord v hv, exp_mul a b ha.ne_zero hb.ne_zero v]
      have hla := exp_le_one a ha v
      have hlb := exp_le_one b hb v
      have hc := coprime_exp a b ha.ne_zero hb.ne_zero hab v
      rcases hc with hc | hc <;> rw [hc] <;>
        interval_cases h : idealPrimeExponent v.asIdeal a <;>
        interval_cases h' : idealPrimeExponent v.asIdeal b <;> norm_num
  rw [← Ideal.iInf_maxPowDividing_eq (RMKummerConductor.m_ne_bot F h12 x),
    ← Ideal.iInf_maxPowDividing_eq (mul_ne_zero ha.ne_zero hb.ne_zero)]
  apply iInf_congr
  intro v
  rw [HeightOneSpectrum.maxPowDividing_eq_pow_multiset_count v (RMKummerConductor.m_ne_bot F h12 x),
    HeightOneSpectrum.maxPowDividing_eq_pow_multiset_count v (mul_ne_zero ha.ne_zero hb.ne_zero)]
  exact congrArg (fun n => v.asIdeal ^ n) (he v)

end
end DedekindZetaZeroFree.RMKummerConductorArithmetic

end

section

namespace DedekindZetaZeroFree.RMKummerConductorArithmetic
noncomputable section
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]

open IsDedekindDomain
open ClassFieldTheory
set_option backward.isDefEq.respectTransparency false

private theorem quadratic_value_ext {K : Type*} [Field K] (a b : K)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (h : a = 1 ↔ b = 1) : a = b := by
  rcases sq_eq_one_iff.mp ha with ha | ha
  · exact ha.trans (h.mp ha).symm
  · rcases sq_eq_one_iff.mp hb with hb | hb
    · exact (h.mpr hb).trans hb.symm
    · exact ha.trans hb.symm

theorem lambda_diagonal_eq_actual_two (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ) (x a : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    (RMKummerLocalNormCharacter.lambda F h12 x v
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) : ℂ) =
      σ ((A.actualLocalSymbol v 2 (Or.inl rfl)
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x)).val : F) := by
  letI : ValuativeRel (v.adicCompletion F) := finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    finitePlaceCompletionIsNonarchimedeanLocalField F v
  let au := Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a
  let xu := Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x
  let z := A.actualLocalSymbol v 2 (Or.inl rfl) au xu
  let H := localHilbertSymbol (v.adicCompletion F) 2
    (RMKummerLocalHilbertComparison.localTwo_ne_zero F v)
    (RMKummerLocalHilbertComparison.localPrimitiveTwo F h12 v) au xu
  have hz : (z.val : F) ^ 2 = 1 := congrArg Units.val z.property
  apply quadratic_value_ext
  · exact congrArg Units.val (RMKummerLocalNormCharacter.lambda_pow_two F h12 x v au)
  · simpa only [← map_pow, ← map_one σ] using congrArg σ hz
  · have hσ : σ (z.val : F) = 1 ↔ z = 1 := by
      rw [← map_one σ, σ.injective.eq_iff]
      exact ⟨fun h => Subtype.ext (Units.ext h), fun h => by rw [h]; rfl⟩
    have hlambda : (RMKummerLocalNormCharacter.lambda F h12 x v au : ℂ) = 1 ↔ H = 1 := by
      have hh := RMKummerLocalHilbertComparison.lambda_eq_inverse_localHilbertSymbol
        F h12 x v au
      rw [← Units.val_one, Units.val_inj, hh, inv_eq_one,
        ← map_one (rmKummerQuadraticRootsComplexMap F h12 (v.adicCompletion F))]
      erw [(rmKummerQuadraticRootsComplexMap_injective F h12 (v.adicCompletion F)).eq_iff]
    have hzH : z = 1 ↔ H = 1 := by
      have he := (A.finiteRootsEquiv v 2 (Or.inl rfl)).injective.eq_iff (a := z) (b := 1)
      rw [(A.finiteRootsEquiv v 2 (Or.inl rfl)).map_one] at he
      apply he.symm.trans
      change A.finiteRootsEquiv v 2 (Or.inl rfl)
        (A.actualLocalHilbert v 2 (Or.inl rfl) (powerClass _ 2 au) (powerClass _ 2 xu)) = 1 ↔ H = 1
      have hlocal := A.actualLocalHilbert_local_value v (2 : ℕ+) (Or.inl rfl)
        (powerClass _ 2 au) (powerClass _ 2 xu)
      apply (show _ ↔ _ from Iff.of_eq (congrArg (fun q => q = 1) hlocal)).trans
      rw [inv_eq_one]
      exact ((A.actualRawHilbert_isLocal 2 (Or.inl rfl) v).2.2.2 au xu).trans
        (localHilbertSymbol_eq_one_iff_isKummerNorm _ 2 _ _ au xu).symm
    exact hlambda.trans (hzH.symm.trans hσ.symm)

theorem lambda_diagonal_eq_actual_six_cube (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ) (x a : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    (RMKummerLocalNormCharacter.lambda F h12 x v
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) : ℂ) =
      σ ((A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x)).val : F) ^ 3 := by
  rw [lambda_diagonal_eq_actual_two h12 A σ]
  rw [← map_pow σ]
  apply congrArg σ
  apply (algebraMap F (v.adicCompletion F)).injective
  have hh := congrArg Units.val (A.actualLocalSymbol_two_six v
    (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
    (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x))
  simpa only [Units.val_pow_eq_pow_val, A.finiteRootsEquiv_apply, map_pow] using hh

theorem lambda_uniformizer_eq_cubic_residue (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hI : I.val = v.asIdeal)
    (hc : (Ideal.absNorm v.asIdeal).Coprime 6)
    (hv : v ∉ GlobalClassFieldTheory.Reciprocity.powerResidueExponentFinitePlaces F 6)
    (hvS : v ∉ A.Sf) (b : A.R) (x : Fˣ) (hx : (x : F) = (b : F))
    (hval : v.valuation F (x : F) = 1) (a : Fˣ)
    (ha : v.valuation F (a : F) = WithZero.exp (-1 : ℤ)) :
    (RMKummerLocalNormCharacter.lambda F h12 x v
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) : ℂ) =
      σ (A.sexticResidue I b) ^ 3 := by
  rw [lambda_diagonal_eq_actual_six_cube h12 A σ]
  have ht := ArithmeticContext.actual_sextic_local_sinteger_tame A I v hI
    hc hv hvS b x hx hval a
  have he : -GlobalClassFieldTheory.Reciprocity.finitePlaceNormalizedValuation F v a = 1 := by
    rw [ArithmeticContext.actual_cft_normalizedValuation_log, ha, WithZero.log_exp]
    rfl
  rw [he, zpow_one] at ht
  rw [ht]

theorem Xi_prime_eq_lambda_global_uniformizer (h12 : (primitiveRoots 12 F).Nonempty)
    (x a : Fˣ) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ (M F (RMKummerConductor.m F h12 x)
      (RMKummerConductor.m_ne_bot F h12 x)).finitePart.support)
    (ha : v.valuation F (a : F) = WithZero.exp (-1 : ℤ)) :
    RMKummerConductor.Xi F h12 x v.asIdeal =
      (RMKummerLocalNormCharacter.lambda F h12 x v
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) : ℂ) := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (RMKummerConductor.E F h12 x)) v.asIdeal
  letI : P.IsMaximal := hP
  letI : P.LiesOver v.asIdeal := hPv
  have hP0 : P ≠ ⊥ := by
    intro he
    apply v.ne_bot
    have hcom := (Ideal.over_def P v.asIdeal)
    rw [he] at hcom
    simpa using hcom
  let w : HeightOneSpectrum (𝓞 (RMKummerConductor.E F h12 x)) :=
    ⟨P, hP.isPrime, hP0⟩
  rw [RMKummerPrincipalPrime.prime_arithmeticFrobenius F h12 x v hv w hPv]
  apply congrArg Units.val
  apply RMKummerPrincipalPrime.arithmeticFrobenius_eq_lambda_uniformizer F h12 x v hv w hPv
  exact (HeightOneSpectrum.adicCompletion.valued_coe F v (a : F)).trans ha

theorem actual_cubic_sextic_prime_disjoint (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (c : Ideal (𝓞 F)) (hc : Squarefree c)
    (hcopc : c ⊔ uniformSquareUnitModulus A.Sf = ⊤)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hI : I.val = v.asIdeal)
    (hdisj : c ⊔ v.asIdeal = ⊤) :
    RMKummerConductor.Xi F h12
      (KummerSquarefreeMembers.generator A σ η hS C c hc hcopc) v.asIdeal =
      KummerExteriorValues.cubicSexticValue A σ η hS C
        (KummerSquarefreeMembers.exteriorIndex A c hc hcopc) I := by
  let rep := KummerSquarefreeMembers.chooseRepresentative A σ η hS C
    (KummerSquarefreeMembers.exteriorIndex A c hc hcopc)
  let x := KummerSquarefreeMembers.generator A σ η hS C c hc hcopc
  have hvS := ArithmeticContext.actual_exterior_prime_outside A I v hI
  obtain ⟨s, hs, hshape⟩ := squarefree_conductor_shape h12 A σ η hS C c hc hcopc
  have hscop : v.asIdeal ⊔ s = ⊤ := by
    have hh : v.asIdeal ⊔ uniformSquareUnitModulus A.Sf = ⊤ :=
      (KummerSquarefreeMembers.exterior_iff A v.asIdeal).mpr (hI ▸ I.property.2)
    apply top_unique
    rw [← hh]
    exact sup_le_sup_left (Ideal.dvd_iff_le.mp hs) _
  have hcop : v.asIdeal ⊔ RMKummerConductor.m F h12 x = ⊤ := by
    rw [hshape, Ideal.sup_mul_eq_of_coprime_left (sup_comm c v.asIdeal ▸ hdisj), hscop]
  have hgood : v ∉ (M F (RMKummerConductor.m F h12 x)
      (RMKummerConductor.m_ne_bot F h12 x)).finitePart.support := by
    rw [Finsupp.notMem_support_iff, M_finitePart, idealPrimeExponent, Multiset.count_eq_zero]
    intro hf
    have hle := (Ideal.mem_normalizedFactors_iff (RMKummerConductor.m_ne_bot F h12 x)).mp hf |>.2
    exact v.isPrime.ne_top (top_le_iff.mp (hcop ▸ sup_le le_rfl hle))
  obtain ⟨a, ha⟩ := v.valuation_exists_uniformizer F
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  let au := Units.mk0 a ha0
  rw [Xi_prime_eq_lambda_global_uniformizer h12 x au v hgood ha]
  apply lambda_uniformizer_eq_cubic_residue h12 A σ I v hI
    (ArithmeticContext.actual_outside_norm_coprime_six A v hvS)
    (ArithmeticContext.actual_outside_exponent_support A v hvS) hvS
    rep.integral x rep.radical_eq _ au ha
  have he : idealPrimeExponent v.asIdeal c = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro hf
    have hle := (Ideal.mem_normalizedFactors_iff hc.ne_zero).mp hf |>.2
    exact v.isPrime.ne_top (top_le_iff.mp (hdisj ▸ sup_le hle le_rfl))
  have hh := SIntegerLocalization.generator_valuation A.Sf c hc.ne_zero
    rep.integral rep.generates.1 rep.generates.2 v hvS
  rw [he, Nat.cast_zero, neg_zero, WithZero.exp_zero] at hh
  exact rep.radical_eq ▸ hh

theorem actual_cubic_sextic_prime (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (c : Ideal (𝓞 F)) (hc : Squarefree c)
    (hcopc : c ⊔ uniformSquareUnitModulus A.Sf = ⊤)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hI : I.val = v.asIdeal) :
    RMKummerConductor.Xi F h12
      (KummerSquarefreeMembers.generator A σ η hS C c hc hcopc) v.asIdeal =
      KummerExteriorValues.cubicSexticValue A σ η hS C
        (KummerSquarefreeMembers.exteriorIndex A c hc hcopc) I := by
  by_cases hh : c ⊔ v.asIdeal = ⊤
  · exact actual_cubic_sextic_prime_disjoint h12 A σ η hS C c hc hcopc I v hI hh
  · have hzero := KummerExteriorValues.cubicSexticValue_shared_zero A σ η hS C
      (KummerSquarefreeMembers.exteriorIndex A c hc hcopc) I (hI ▸ hh)
    rw [hzero.1]
    apply ((RMKummerConductor.Xi F h12 _).eq_zero_iff' v.asIdeal).mpr
    right
    obtain ⟨s, hs, hshape⟩ := squarefree_conductor_shape h12 A σ η hS C c hc hcopc
    rw [hshape]
    intro he
    apply hh
    apply top_unique
    rw [← he]
    exact sup_le le_sup_right (Ideal.mul_le_left.trans le_sup_left)

theorem actual_cubic_sextic_value (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (c : Ideal (𝓞 F)) (hc : Squarefree c)
    (hcopc : c ⊔ uniformSquareUnitModulus A.Sf = ⊤)
    (d : Ideal (𝓞 F)) (hd : d ≠ ⊥)
    (hcopd : d ⊔ uniformSquareUnitModulus A.Sf = ⊤) :
    RMKummerConductor.Xi F h12
      (KummerSquarefreeMembers.generator A σ η hS C c hc hcopc) d =
      KummerExteriorValues.cubicSexticValue A σ η hS C
        (KummerSquarefreeMembers.exteriorIndex A c hc hcopc)
        (KummerExteriorValues.exteriorIndex A d hd hcopd) := by
  let x := KummerSquarefreeMembers.generator A σ η hS C c hc hcopc
  let rep := KummerSquarefreeMembers.chooseRepresentative A σ η hS C
    (KummerSquarefreeMembers.exteriorIndex A c hc hcopc)
  have hall : ∀ (e : Ideal (𝓞 F)) (J : A.Exterior), J.val = e →
      RMKummerConductor.Xi F h12 x e = σ (A.sexticResidue J rep.integral) ^ 3 := by
    intro e
    induction e using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro J hJ
      exact (J.property.1 hJ).elim
    | h₂ e he =>
      intro J hJ
      have ht : J.val = ⊤ := hJ.trans (Ideal.isUnit_iff.mp he)
      rw [Ideal.isUnit_iff.mp he, (RMKummerConductor.Xi F h12 x).map_top',
        ArithmeticContext.actual_sextic_top A J ht, map_one, one_pow]
    | h₃ e p he hp ih =>
      intro J hJ
      have heS : e ⊔ A.cS = ⊤ := by
        apply top_unique
        rw [← J.property.2, hJ]
        exact sup_le_sup_right Ideal.mul_le_right _
      have hpS : p ⊔ A.cS = ⊤ := by
        apply top_unique
        rw [← J.property.2, hJ]
        exact sup_le_sup_right Ideal.mul_le_left _
      let Ie : A.Exterior := ⟨e, he, heS⟩
      let Ip : A.Exterior := ⟨p, hp.ne_zero, hpS⟩
      have hmul := A.sexticResidueFamily_normalized.2.2 Ip Ie J hJ rep.integral
      change A.sexticResidue J rep.integral =
        A.sexticResidue Ip rep.integral * A.sexticResidue Ie rep.integral at hmul
      have hprime := actual_cubic_sextic_prime h12 A σ η hS C c hc hcopc Ip
        (HeightOneSpectrum.ofPrime hp) rfl
      change RMKummerConductor.Xi F h12 x p = σ (A.sexticResidue Ip rep.integral) ^ 3 at hprime
      rw [(RMKummerConductor.Xi F h12 x).map_mul', ih Ie rfl, hprime,
        hmul, map_mul, mul_pow]
  exact hall d (KummerExteriorValues.exteriorIndex A d hd hcopd) rfl

end
end DedekindZetaZeroFree.RMKummerConductorArithmetic

end

section

namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

namespace RMKummerFamily
variable {F : Type} [Field F] [NumberField F]

def ExactOutput (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (ℱ : QuadraticHeckeFamily F (uniformSquareUnitModulus A.Sf)) : Prop :=
  ℱ.cond = KummerFamilyAssembly.totalConductor A σ η hS C
      (RMKummerConductor.m F h12) ∧
  (∀ c n : Ideal (𝓞 F), ℱ.χ c n =
    KummerFamilyAssembly.totalCharacter A σ η hS C
      (RMKummerConductor.m F h12) (RMKummerConductor.Xi F h12) c n) ∧
  ℱ.G = (A.B₂ C.correction.B) ∧
  HEq ℱ.instGroup (inferInstance : Group (A.B₂ C.correction.B)) ∧
  (∀ c : Ideal (𝓞 F), HEq (ℱ.cls c) (C.integralCls c)) ∧
  (∀ g h : ℱ.G, ℱ.C g h = 1) ∧
  (∀ (c : Ideal (𝓞 F)) (hc : Squarefree c)
      (hcop : c ⊔ uniformSquareUnitModulus A.Sf = ⊤),
    ∃ s : Ideal (𝓞 F), s ∣ uniformSquareUnitModulus A.Sf ∧
      ℱ.cond c = c * s) ∧
  (∀ (c : Ideal (𝓞 F)) (hc : Squarefree c)
      (hcopc : c ⊔ uniformSquareUnitModulus A.Sf = ⊤)
      (d : Ideal (𝓞 F)) (hd : d ≠ ⊥)
      (hcopd : d ⊔ uniformSquareUnitModulus A.Sf = ⊤),
    ℱ.χ c d = KummerExteriorValues.cubicSexticValue A σ η hS C
      (KummerSquarefreeMembers.exteriorIndex A c hc hcopc)
      (KummerExteriorValues.exteriorIndex A d hd hcopd)) ∧
  (∀ (c : Ideal (𝓞 F)) (hc : Squarefree c)
      (hcopc : c ⊔ uniformSquareUnitModulus A.Sf = ⊤)
      (d : Ideal (𝓞 F)) (hd : d ≠ ⊥)
      (hcopd : d ⊔ uniformSquareUnitModulus A.Sf = ⊤),
    c ⊔ d ≠ ⊤ → ℱ.χ c d = 0) ∧
  KummerProductPrimitive.ExactProductOutput A σ η hS C
    (RMKummerConductor.m F h12) (RMKummerConductor.Xi F h12) ∧
  ℱ.cond ⊤ = ⊤ ∧
  (∀ n : Ideal (𝓞 F), ℱ.χ ⊤ n = KummerFamilyAssembly.trivialTop n) ∧
  (∀ c : Ideal (𝓞 F), ¬ KummerFamilyAssembly.Constrained A c →
    ℱ.cond c = ⊤ ∧
      ∀ n : Ideal (𝓞 F), ℱ.χ c n = KummerFamilyAssembly.trivialTop n)

theorem totalConductor_top (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) :
    KummerFamilyAssembly.totalConductor A σ η hS C (RMKummerConductor.m F h12) ⊤ = ⊤ := by
  have hc : KummerFamilyAssembly.Constrained A ⊤ := ⟨by simpa only [Ideal.one_eq_top] using (squarefree_one : Squarefree (1 : Ideal (𝓞 F))), top_sup_eq _⟩
  rw [KummerFamilyAssembly.totalConductor_constrained _ _ _ _ _ _ _ hc]
  obtain ⟨y, hy⟩ := KummerSquarefreeMembers.representative_top_square
    (KummerSquarefreeMembers.chooseRepresentative A σ η hS C
      (KummerSquarefreeMembers.exteriorIndex A ⊤ hc.1 hc.2)) rfl
  change RMKummerConductor.m F h12
    (KummerSquarefreeMembers.chooseRepresentative A σ η hS C
      (KummerSquarefreeMembers.exteriorIndex A ⊤ hc.1 hc.2)).radical = ⊤
  rw [hy, ← one_mul (y ^ 2), RMKummerSquareConductor.m_mul_sq,
    RMKummerSquareConductor.m_one]

theorem totalCharacter_top_apply (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) (n : Ideal (𝓞 F)) :
    KummerFamilyAssembly.totalCharacter A σ η hS C
      (RMKummerConductor.m F h12) (RMKummerConductor.Xi F h12) ⊤ n =
        KummerFamilyAssembly.trivialTop n := by
  have hc : KummerFamilyAssembly.Constrained A ⊤ := ⟨by simpa only [Ideal.one_eq_top] using (squarefree_one : Squarefree (1 : Ideal (𝓞 F))), top_sup_eq _⟩
  rw [KummerFamilyAssembly.totalCharacter_constrained_apply _ _ _ _ _ _ _ _ hc]
  obtain ⟨y, hy⟩ := KummerSquarefreeMembers.representative_top_square
    (KummerSquarefreeMembers.chooseRepresentative A σ η hS C
      (KummerSquarefreeMembers.exteriorIndex A ⊤ hc.1 hc.2)) rfl
  change RMKummerConductor.Xi F h12
    (KummerSquarefreeMembers.chooseRepresentative A σ η hS C
      (KummerSquarefreeMembers.exteriorIndex A ⊤ hc.1 hc.2)).radical n = _
  rw [hy, ← one_mul (y ^ 2), RMKummerSquareCharacter.Xi_mul_sq,
    RMKummerSquareCharacter.Xi_one]
  rfl

private theorem crtHigherUnits_iff (v : HeightOneSpectrum (𝓞 F)) (k : ℕ)
    (u : (v.adicCompletion F)ˣ) :
    CRTLocalHigherUnits F v k u ↔ u ∈ ClassFieldTheory.rayLocalHigherUnitGroup v k := by
  rw [ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff]
  rfl

private theorem crtSupport_eq (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    CRTIdealSupport F m = (M F m hm).finitePart.support := by
  ext v
  simp only [CRTIdealSupport, Finset.mem_preimage, Finsupp.mem_support_iff,
    M_finitePart, idealPrimeExponent, idealPrimeSupport, Multiset.mem_toFinset,
    ne_eq, Multiset.count_eq_zero, not_not]

theorem actualCharacter_primitive (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    (RMKummerConductor.Xi F h12 x).IsPrimitive := by
  apply primitive_of_exact_local_exponents F
    (RMKummerConductor.totallyComplex F h12)
    (RMKummerConductor.m F h12 x) (RMKummerConductor.m_ne_bot F h12 x)
    (RMKummerConductor.Xi F h12 x)
    (fun v => RMKummerCharacterAPI.lambda F h12 x v.val)
  · intro v
    exact (RMKummerCharacterAPI.local_character F h12 x v.val).1
  · intro v u hu
    exact RMKummerCharacterAPI.local_trivial_on_conductor F h12 x v.val u
      ((crtHigherUnits_iff v.val _ u).mp hu)
  · intro v k hk
    obtain ⟨u, hu, hn⟩ := RMKummerLeastLocalExponent.lambda_nontrivial_below_conductor
      F h12 x v.val k hk
    exact ⟨u, (crtHigherUnits_iff v.val k u).mpr hu, hn⟩
  · intro α hα hcop
    rw [RMKummerPrincipalPrime.principal_product F h12 x α hα hcop]
    rw [← crtSupport_eq]
    simp only [← Finset.prod_inv_distrib, ← Units.val_inv_eq_inv_val, ← Units.coe_prod]
    congr 1
    change (∏ i ∈ CRTIdealSupport F (RMKummerConductor.m F h12 x),
      (RMKummerCharacterAPI.lambda F h12 x i (CRTIntegralLocalUnit F i α hα))⁻¹) = _
    exact (Finset.prod_coe_sort _ _).symm

open UniqueFactorizationMonoid

theorem quotient_unramified (h12 : (primitiveRoots 12 F).Nonempty) (x y : Fˣ)
    (v : HeightOneSpectrum (𝓞 F))
    (hv : ¬ v.asIdeal ∣ RMKummerConductor.m F h12 x * RMKummerConductor.m F h12 y) :
    ¬ v.asIdeal ∣ RMKummerConductor.m F h12 (x / y) := by
  have hx : idealPrimeExponent v.asIdeal (RMKummerConductor.m F h12 x) = 0 := by
    rw [idealPrimeExponent, Multiset.count_eq_zero,
      mem_normalizedFactors_iff (RMKummerConductor.m_ne_bot F h12 x)]
    exact fun h => hv (dvd_mul_of_dvd_left h.2 _)
  have hy : idealPrimeExponent v.asIdeal (RMKummerConductor.m F h12 y) = 0 := by
    rw [idealPrimeExponent, Multiset.count_eq_zero,
      mem_normalizedFactors_iff (RMKummerConductor.m_ne_bot F h12 y)]
    exact fun h => hv (dvd_mul_of_dvd_right h.2 _)
  have hz : idealPrimeExponent v.asIdeal (RMKummerConductor.m F h12 (x / y)) = 0 := by
    apply Nat.le_zero.mp
    apply (RMKummerCharacterAPI.local_conductor F h12 (x / y) v).2
    intro u hu
    apply MonoidHom.mem_ker.mpr
    rw [RMKummerLocalSquareLaws.lambda_div,
      RMKummerLeastLocalExponent.lambda_trivial_on_conductor_units F h12 x v u
        (by rwa [hx]),
      RMKummerLeastLocalExponent.lambda_trivial_on_conductor_units F h12 y v u
        (by rwa [hy]), inv_one, mul_one]
  intro hd
  have hmem := (mem_normalizedFactors_iff
    (RMKummerConductor.m_ne_bot F h12 (x / y))).mpr ⟨v.prime, hd⟩
  exact (Multiset.count_eq_zero.mp hz) hmem

theorem quotient_values (h12 : (primitiveRoots 12 F).Nonempty) (x y : Fˣ) :
    ∀ n : Ideal (𝓞 F), n ⊔
      (RMKummerConductor.m F h12 x * RMKummerConductor.m F h12 y) = ⊤ →
      RMKummerConductor.Xi F h12 (x / y) n =
        RMKummerConductor.Xi F h12 x n *
          (starRingEnd ℂ) (RMKummerConductor.Xi F h12 y n) := by
  intro n
  induction n using induction_on_prime with
  | h₁ => intro hn; simp
  | h₂ n hn =>
    have ht : n = ⊤ := Ideal.isUnit_iff.mp hn
    subst n
    intro hn
    simp only [RayClassCharacter.map_top', map_one, mul_one]
  | h₃ n p hn hp ih =>
    intro hcop
    have hncop : n ⊔
      (RMKummerConductor.m F h12 x * RMKummerConductor.m F h12 y) = ⊤ := by
      apply top_le_iff.mp
      rw [← hcop]
      exact sup_le_sup_right Ideal.mul_le_right _
    have hpcop : p ⊔
      (RMKummerConductor.m F h12 x * RMKummerConductor.m F h12 y) = ⊤ := by
      apply top_le_iff.mp
      rw [← hcop]
      exact sup_le_sup_right Ideal.mul_le_left _
    have hp0 : p ≠ ⊥ := hp.ne_zero
    let v : HeightOneSpectrum (𝓞 F) := ⟨p, Ideal.isPrime_of_prime hp, hp0⟩
    have hnot : ¬ v.asIdeal ∣
        RMKummerConductor.m F h12 x * RMKummerConductor.m F h12 y := by
      intro hd
      have hle : RMKummerConductor.m F h12 x * RMKummerConductor.m F h12 y ≤ p :=
        Ideal.dvd_iff_le.mp hd
      have ht : p = ⊤ := by rw [← hpcop, sup_eq_left.mpr hle]
      exact (Ideal.isPrime_of_prime hp).ne_top ht
    have hprime := RMKummerQuotientPrime.quotient_prime F h12 x y v
      (by rw [hp.dvd_mul]; exact not_or.mpr ⟨hnot, quotient_unramified h12 x y v hnot⟩)
    rw [(RMKummerConductor.Xi F h12 (x / y)).map_mul',
      (RMKummerConductor.Xi F h12 x).map_mul',
      (RMKummerConductor.Xi F h12 y).map_mul', map_mul, ih hncop]
    change RMKummerConductor.Xi F h12 (x / y) v.asIdeal * _ = _
    rw [hprime]
    change RMKummerConductor.Xi F h12 x p * (starRingEnd ℂ) (RMKummerConductor.Xi F h12 y p) * _ = _
    ring

theorem exteriorValues_of_formula
    (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (hformula : ∀ (c : Ideal (𝓞 F)) (hc : Squarefree c)
      (hcopc : c ⊔ uniformSquareUnitModulus A.Sf = ⊤)
      (d : Ideal (𝓞 F)) (hd : d ≠ ⊥)
      (hcopd : d ⊔ uniformSquareUnitModulus A.Sf = ⊤),
      RMKummerConductor.Xi F h12 (KummerSquarefreeMembers.generator A σ η hS C c hc hcopc) d =
        KummerExteriorValues.cubicSexticValue A σ η hS C
          (KummerSquarefreeMembers.exteriorIndex A c hc hcopc)
          (KummerExteriorValues.exteriorIndex A d hd hcopd)) :
    KummerExteriorValues.ExteriorValuesSpec A σ η hS C
      (fun x n => RMKummerConductor.Xi F h12 x n) := by
  refine ⟨hformula, ?_, ?_⟩
  · intro c hc hcopc d hd hcopd hcd
    have hz := (KummerExteriorValues.cubicSexticValue_shared_zero A σ η hS C
      (KummerSquarefreeMembers.exteriorIndex A c hc hcopc)
      (KummerExteriorValues.exteriorIndex A d hd hcopd) hcd).1
    exact ⟨(hformula c hc hcopc d hd hcopd).trans hz, hz⟩
  · intro c d hc hd hcopc hcopd hcd
    dsimp only
    rw [hformula c hc hcopc d (KummerSquarefreeMembers.exteriorIndex A d hd hcopd).property.1 hcopd,
      hformula d hd hcopd c (KummerSquarefreeMembers.exteriorIndex A c hc hcopc).property.1 hcopc]
    exact KummerExteriorValues.cubicSexticValue_symmetry A σ η hS C
      (KummerSquarefreeMembers.exteriorIndex A c hc hcopc)
      (KummerSquarefreeMembers.exteriorIndex A d hd hcopd) hcd

theorem productOutput_of_conductor
    (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (hcond : ∀ (a b : Ideal (𝓞 F)) (ha : Squarefree a)
      (hqa : a ⊔ uniformSquareUnitModulus A.Sf = ⊤)
      (hb : Squarefree b) (hqb : b ⊔ uniformSquareUnitModulus A.Sf = ⊤),
      a ⊔ b = ⊤ → C.integralCls a = C.integralCls b →
        RMKummerConductor.m F h12
          (KummerProductPrimitive.quotientRadical A σ η hS C a b ha hb hqa hqb) = a * b) :
    KummerProductPrimitive.ExactProductOutput A σ η hS C
      (RMKummerConductor.m F h12) (RMKummerConductor.Xi F h12) := by
  intro a b ha hqa hb hqb hab hcls
  refine ⟨hcond a b ha hqa hb hqb hab hcls, ?_, ?_⟩
  · exact KummerProductPrimitive.transport_primitive _ _ (actualCharacter_primitive h12 _)
  · intro n hn
    rw [KummerProductPrimitive.transport_apply]
    exact quotient_values h12 _ _ n hn

theorem exists_exactOutput_of_arithmetic_realizations (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (hprimitive : ∀ (c : Ideal (𝓞 F)) (hc : Squarefree c)
      (hcop : c ⊔ uniformSquareUnitModulus A.Sf = ⊤),
      (RMKummerConductor.Xi F h12
        (KummerSquarefreeMembers.generator A σ η hS C c hc hcop)).IsPrimitive)
    (hshape : ∀ (c : Ideal (𝓞 F)) (hc : Squarefree c)
      (hcop : c ⊔ uniformSquareUnitModulus A.Sf = ⊤),
      ∃ s : Ideal (𝓞 F), s ∣ uniformSquareUnitModulus A.Sf ∧
        RMKummerConductor.m F h12
          (KummerSquarefreeMembers.generator A σ η hS C c hc hcop) = c * s)
    (hvalues : KummerExteriorValues.ExteriorValuesSpec A σ η hS C
      (fun x n => RMKummerConductor.Xi F h12 x n))
    (hproduct : KummerProductPrimitive.ExactProductOutput A σ η hS C
      (RMKummerConductor.m F h12) (RMKummerConductor.Xi F h12)) :
    ∃ ℱ : QuadraticHeckeFamily F (uniformSquareUnitModulus A.Sf),
      ExactOutput h12 A σ η hS C ℱ := by
  let ℱ : QuadraticHeckeFamily F (uniformSquareUnitModulus A.Sf) := {
    cond := KummerFamilyAssembly.totalConductor A σ η hS C (RMKummerConductor.m F h12)
    χ := KummerFamilyAssembly.totalCharacter A σ η hS C
      (RMKummerConductor.m F h12) (RMKummerConductor.Xi F h12)
    primitive := by
      intro c hc hcop
      have h : KummerFamilyAssembly.Constrained A c := ⟨hc, hcop⟩
      constructor
      · rw [KummerFamilyAssembly.totalConductor_constrained _ _ _ _ _ _ _ h]
        exact RMKummerConductor.m_ne_bot F h12 _
      · simp only [KummerFamilyAssembly.totalCharacter, dif_pos h]
        exact KummerProductPrimitive.transport_primitive _ _ (hprimitive c hc hcop)
    quadratic := by
      intro c n hc hcop
      rw [KummerFamilyAssembly.totalCharacter_constrained_apply _ _ _ _ _ _ _ _ ⟨hc, hcop⟩]
      exact RMKummerSquareCharacter.Xi_cube F h12 _ n
    G := A.B₂ C.correction.B
    instGroup := inferInstance
    instFinite := A.B₂_finite C.correction.B
    cls := C.integralCls
    cls_top := C.integralCls_top
    cls_mul := C.integralCls_mul_uniform
    C := fun _ _ => 1
    C_sq := by intros; simp
    reciprocity := by
      intro a b ha hqa hb hqb hab
      rw [KummerFamilyAssembly.totalCharacter_constrained_apply _ _ _ _ _ _ _ _ ⟨ha, hqa⟩,
        KummerFamilyAssembly.totalCharacter_constrained_apply _ _ _ _ _ _ _ _ ⟨hb, hqb⟩,
        mul_one]
      exact hvalues.2.2 a b ha hb hqa hqb hab
    product_primitive := by
      intro a b ha hqa hb hqb hab hcls
      obtain ⟨hcond, hp, hv⟩ := hproduct a b ha hqa hb hqb hab hcls
      refine ⟨KummerProductPrimitive.transport hcond
        (RMKummerConductor.Xi F h12
          (KummerProductPrimitive.quotientRadical A σ η hS C a b ha hb hqa hqb)), hp, ?_⟩
      intro n hn
      rw [KummerFamilyAssembly.totalConductor_constrained _ _ _ _ _ _ _ ⟨ha, hqa⟩,
        KummerFamilyAssembly.totalConductor_constrained _ _ _ _ _ _ _ ⟨hb, hqb⟩] at hn
      rw [KummerFamilyAssembly.totalCharacter_constrained_apply _ _ _ _ _ _ _ _ ⟨ha, hqa⟩,
        KummerFamilyAssembly.totalCharacter_constrained_apply _ _ _ _ _ _ _ _ ⟨hb, hqb⟩]
      exact hv n hn }
  refine ⟨ℱ, rfl, ?_, rfl, HEq.rfl, ?_, ?_, ?_, ?_, ?_, hproduct, ?_, ?_, ?_⟩
  · intro c n; rfl
  · intro c; rfl
  · intro g h; rfl
  · intro c hc hcop
    obtain ⟨s, hs, heq⟩ := hshape c hc hcop
    refine ⟨s, hs, ?_⟩
    exact (KummerFamilyAssembly.totalConductor_constrained _ _ _ _ _ _ _ ⟨hc, hcop⟩).trans heq
  · intro c hc hcop d hd hcopd
    change KummerFamilyAssembly.totalCharacter _ _ _ _ _ _ _ _ _ = _
    rw [KummerFamilyAssembly.totalCharacter_constrained_apply _ _ _ _ _ _ _ _ ⟨hc, hcop⟩]
    exact hvalues.1 c hc hcop d hd hcopd
  · intro c hc hcop d hd hcopd hcd
    change KummerFamilyAssembly.totalCharacter _ _ _ _ _ _ _ _ _ = _
    rw [KummerFamilyAssembly.totalCharacter_constrained_apply _ _ _ _ _ _ _ _ ⟨hc, hcop⟩]
    exact (hvalues.2.1 c hc hcop d hd hcopd hcd).1
  · exact totalConductor_top h12 A σ η hS C
  · exact totalCharacter_top_apply h12 A σ η hS C
  · intro c hc
    exact ⟨KummerFamilyAssembly.totalConductor_unconstrained _ _ _ _ _ _ _ hc,
      fun n => KummerFamilyAssembly.totalCharacter_unconstrained_apply _ _ _ _ _ _ _ _ hc n⟩

theorem exists_actualKummerFamily (h12 : (primitiveRoots 12 F).Nonempty)
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) :
    uniformSquareUnitModulus A.Sf ≠ ⊥ ∧
    (∀ v : HeightOneSpectrum (𝓞 F),
      uniformSquareUnitModulus A.Sf ≤ v.asIdeal ↔ v ∈ A.Sf) ∧
    ∃ ℱ : QuadraticHeckeFamily F (uniformSquareUnitModulus A.Sf),
      ExactOutput h12 A σ η hS C ℱ := by
  obtain ⟨hne, hsupport, _⟩ := uniformSquareUnitModulus_spec A.Sf
  refine ⟨hne, hsupport, ?_⟩
  apply exists_exactOutput_of_arithmetic_realizations h12 A σ η hS C
  · intro c hc hcop
    exact actualCharacter_primitive h12 _
  · exact RMKummerConductorArithmetic.squarefree_conductor_shape h12 A σ η hS C
  · apply exteriorValues_of_formula h12 A σ η hS C
    exact RMKummerConductorArithmetic.actual_cubic_sextic_value h12 A σ η hS C
  · apply productOutput_of_conductor h12 A σ η hS C
    exact RMKummerConductorArithmetic.equal_class_quotient_conductor h12 A σ η hS C

end RMKummerFamily
end
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.UnramifiedInertiaCriterion
section






namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField
open IsDedekindDomain

theorem unramifiedIffInertiaBot
    {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsAbelianGalois K E]
    (p : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E))
    (hw : w.asIdeal.LiesOver p.asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal ↔
      Ideal.inertia (E ≃ₐ[K] E) w.asIdeal = ⊥ := by

  haveI : Ring.HasFiniteQuotients (𝓞 K) := Ring.HasFiniteQuotients.of_module_finite ℤ (𝓞 K)
  haveI : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) := inferInstance
  haveI : w.asIdeal.LiesOver p.asIdeal := hw

  have hcard : Nat.card (Ideal.inertia (E ≃ₐ[K] E) w.asIdeal) =
      w.asIdeal.ramificationIdx (𝓞 K) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) p.asIdeal w.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal w.asIdeal Gal(E/K)]

  rw [Subgroup.eq_bot_iff_card, hcard]

  exact Ideal.ramificationIdx_eq_one_iff.symm

theorem unramifiedAtAllPrimesAboveIff
    {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsAbelianGalois K E]
    (p : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E))
    (hw : w.asIdeal.LiesOver p.asIdeal) :
    (∀ w' : HeightOneSpectrum (𝓞 E), w'.asIdeal.LiesOver p.asIdeal →
      Algebra.IsUnramifiedAt (𝓞 K) w'.asIdeal) ↔
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  haveI : Ring.HasFiniteQuotients (𝓞 K) := Ring.HasFiniteQuotients.of_module_finite ℤ (𝓞 K)
  haveI : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) := inferInstance
  haveI : w.asIdeal.LiesOver p.asIdeal := hw
  constructor
  · intro h; exact h w hw
  · intro h w' hw'
    haveI : w'.asIdeal.LiesOver p.asIdeal := hw'

    have key : w'.asIdeal.ramificationIdx (𝓞 K) = w.asIdeal.ramificationIdx (𝓞 K) := by
      rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal w'.asIdeal Gal(E/K),
        ← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal w.asIdeal Gal(E/K)]
    rw [← Ideal.ramificationIdx_eq_one_iff, key, Ideal.ramificationIdx_eq_one_iff]
    exact h

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.ArithmeticFrobeniusRestriction
section






namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField
open IsDedekindDomain

theorem isArithFrobAt_arithmeticFrobeniusRestrictIntermediate
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K))
    (wE : HeightOneSpectrum (𝓞 ↥E)) (wL : HeightOneSpectrum (𝓞 L))
    (hwE : wE.asIdeal.LiesOver p.asIdeal)
    (hwL : wL.asIdeal.LiesOver wE.asIdeal) :
    IsArithFrobAt (𝓞 K)
      (AlgEquiv.restrictNormalHom ↥E (ClassFieldTheory.arithmeticFrobeniusAt (K := K) wL))
      wE.asIdeal := by
  letI := hwE
  letI := hwL
  haveI : wL.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.trans wL.asIdeal wE.asIdeal p.asIdeal
  have hL := IsArithFrobAt.arithFrobAt (𝓞 K) (L ≃ₐ[K] L) wL.asIdeal
  intro x
  apply (Ideal.mem_of_liesOver wL.asIdeal wE.asIdeal _).mpr
  rw [map_sub, map_pow]
  have hcomm : algebraMap (𝓞 ↥E) (𝓞 L)
      ((AlgEquiv.restrictNormalHom ↥E (ClassFieldTheory.arithmeticFrobeniusAt (K := K) wL)) • x) =
      ClassFieldTheory.arithmeticFrobeniusAt (K := K) wL • (algebraMap (𝓞 ↥E) (𝓞 L) x) := by
    apply Subtype.ext
    exact AlgEquiv.restrictNormal_commutes (ClassFieldTheory.arithmeticFrobeniusAt (K := K) wL) ↥E (x : ↥E)
  change algebraMap (𝓞 ↥E) (𝓞 L)
      ((AlgEquiv.restrictNormalHom ↥E (ClassFieldTheory.arithmeticFrobeniusAt (K := K) wL)) • x) -
      algebraMap (𝓞 ↥E) (𝓞 L) x ^ Nat.card ((𝓞 K) ⧸ wE.asIdeal.under (𝓞 K)) ∈ wL.asIdeal
  rw [hcomm, ← Ideal.over_def wE.asIdeal p.asIdeal, Ideal.over_def wL.asIdeal p.asIdeal]
  exact hL _

theorem arithmeticFrobeniusRestrictUnramifiedBottom
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (E : IntermediateField K L)
    (p : HeightOneSpectrum (𝓞 K))
    (wE : HeightOneSpectrum (𝓞 ↥E)) (wL : HeightOneSpectrum (𝓞 L))
    (hwE : wE.asIdeal.LiesOver p.asIdeal)
    (hwL : wL.asIdeal.LiesOver wE.asIdeal)
    (hE : Algebra.IsUnramifiedAt (𝓞 K) wE.asIdeal) :
    AlgEquiv.restrictNormalHom ↥E (ClassFieldTheory.arithmeticFrobeniusAt (K := K) wL) =
      ClassFieldTheory.arithmeticFrobeniusAt (K := K) wE := by
  have hrestrict := isArithFrobAt_arithmeticFrobeniusRestrictIntermediate E p wE wL hwE hwL
  have hchosen : IsArithFrobAt (𝓞 K)
      (ClassFieldTheory.arithmeticFrobeniusAt (K := K) wE) wE.asIdeal :=
    IsArithFrobAt.arithFrobAt (𝓞 K) (↥E ≃ₐ[K] ↥E) wE.asIdeal
  have hratio := hrestrict.mul_inv_mem_inertia hchosen
  rw [(unramifiedIffInertiaBot p wE hwE).mp hE, Subgroup.mem_bot] at hratio
  exact mul_inv_eq_one.mp hratio

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.NormConductorFiniteSupport
section







noncomputable section

open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.AbelianQuotient

theorem normConductorRayClassModulus_infinitePart
    (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsAbelianGalois K E] :
    (ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus K E).infinitePart =
      Finset.univ := by
  rfl

theorem normConductorFiniteSupport
    (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsAbelianGalois K E]
    (p : HeightOneSpectrum (𝓞 K)) :
    (ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus K E).finitePart p = 0 ↔
      ∀ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver p.asIdeal →
        Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  change
    (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormNarrowFiniteConductor
        (K := K) (L := E)) p = 0 ↔
      ∀ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver p.asIdeal →
        Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal
  have hmem :
      (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormNarrowFiniteConductor
          (K := K) (L := E)) p = 0 ↔
        p ∉ (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormNarrowFiniteConductor
          (K := K) (L := E)).support := by
    rw [Finsupp.mem_support_iff]
    exact not_not.symm
  rw [hmem,
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNorm_narrowFiniteConductor_support_eq_ramifiedBaseFinitePlaces,
    mem_ramifiedBaseFinitePlaces_iff]
  simp only [not_exists, not_and, not_not]

theorem narrowIdealModulus_normConductor
    (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsAbelianGalois K E] :
    let c := ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus K E
    let m := finiteRayModulusIdeal K c.finitePart
    let hm := finiteRayModulusIdeal_ne_bot K c.finitePart
    narrowIdealModulus K m hm = c := by
  intro c m hm
  exact narrowIdealModulus_finiteRayModulusIdeal K c
    (normConductorRayClassModulus_infinitePart K E)

theorem normConductorIdeal_coprime
    (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsAbelianGalois K E]
    (p : HeightOneSpectrum (𝓞 K)) :
    let c := ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus K E
    let m := finiteRayModulusIdeal K c.finitePart
    p.asIdeal ⊔ m = ⊤ ↔
      ∀ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver p.asIdeal →
        Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  intro c m
  rw [finiteRayModulusIdeal_coprime]
  exact normConductorFiniteSupport K E p

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.GaloisCharacterAtFieldConductor
section








noncomputable section

open scoped NumberField
open IsDedekindDomain

namespace DedekindZetaZeroFree.AbelianQuotient

 def rayClassGroupCast
    {K : Type} [Field K] [NumberField K]
    {m₁ m₂ : ClassFieldTheory.RayClassModulus K} (h : m₁ = m₂) :
    ClassFieldTheory.RayClassGroup m₁ ≃* ClassFieldTheory.RayClassGroup m₂ := by
  cases h
  exact MulEquiv.refl _

private theorem rayClassGroupCast_prime
    {K : Type} [Field K] [NumberField K]
    {m₁ m₂ : ClassFieldTheory.RayClassModulus K} (h : m₁ = m₂)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ m₁.finitePart.support) :
    rayClassGroupCast h (ClassFieldTheory.rayClassOfFinitePrime m₁ v hv) =
      ClassFieldTheory.rayClassOfFinitePrime m₂ v (by rw [← h]; exact hv) := by
  cases h
  rfl

theorem faithfulConductorRayCharacter
    (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsAbelianGalois K E]
    (σ : ComplexDual (E ≃ₐ[K] E)) (hσ : σ ≠ 1) :
    let c := ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus K E
    let m := finiteRayModulusIdeal K c.finitePart
    ∃ χ : DedekindZetaZeroFree.RayClassCharacter K m,
      ¬χ.IsPrincipal ∧
        ∀ p : HeightOneSpectrum (𝓞 K), ∀ w : HeightOneSpectrum (𝓞 E),
          w.asIdeal.LiesOver p.asIdeal → p.asIdeal ⊔ m = ⊤ →
            χ p.asIdeal = (σ (ClassFieldTheory.arithmeticFrobeniusAt (K := K) w) : ℂ) := by
  classical
  dsimp only
  set c := ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus K E
    with hcdef
  set m : Ideal (𝓞 K) := finiteRayModulusIdeal K c.finitePart with hmdef
  have hm : m ≠ ⊥ := finiteRayModulusIdeal_ne_bot K c.finitePart
  have h : narrowIdealModulus K m hm = c := narrowIdealModulus_normConductor K E
  let e : RayIdealClass K m hm ≃* ClassFieldTheory.RayClassGroup c := rayClassGroupCast h
  let artin : RayIdealClass K m hm →* (E ≃ₐ[K] E) :=
    (ClassFieldTheory.GlobalClassFieldComparison.normConductorArtin K E).comp e.toMonoidHom
  let ψ : RayIdealClass K m hm →* ℂˣ := σ.comp artin
  refine ⟨rayCharacterOfGroupCharacter K m hm ψ, ?_, ?_⟩
  · rw [rayCharacterOfGroupCharacter_isPrincipal_iff K m hm ψ]
    intro hψ
    have hg : ∃ g : E ≃ₐ[K] E, σ g ≠ 1 := by
      by_contra hcon
      exact hσ (MonoidHom.ext fun x => by simpa using not_exists.mp hcon x)
    obtain ⟨g, hg⟩ := hg
    have hsurj : Function.Surjective artin :=
      (ClassFieldTheory.GlobalClassFieldComparison.normConductorArtin_surjective K E).comp
        e.surjective
    obtain ⟨x, hx⟩ := hsurj g
    have h1 : ψ x = 1 := by rw [hψ]; rfl
    change σ (artin x) = 1 at h1
    rw [hx] at h1
    exact hg h1
  · intro p w hw hcop
    have hcount : c.finitePart p = 0 :=
      (finiteRayModulusIdeal_coprime K c.finitePart p).mp hcop
    have hp : p ∉ (narrowIdealModulus K m hm).finitePart.support := by
      simp only [Finsupp.mem_support_iff, not_not, narrowIdealModulus_finitePart, hmdef,
        finiteRayModulusIdeal_count]
      exact hcount
    have hp' : p ∉ c.finitePart.support := by rw [← h]; exact hp
    have hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
      (normConductorIdeal_coprime K E p).mp hcop w hw
    have hprim : ClassFieldTheory.GlobalClassFieldComparison.normConductorArtin K E
        (ClassFieldTheory.rayClassOfFinitePrime c p hp') =
        ClassFieldTheory.arithmeticFrobeniusAt (K := K) w := by
      rw [ClassFieldTheory.GlobalClassFieldComparison.normConductorArtin_prime K E p hp']
      exact ClassFieldTheory.GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
        (K := K) (L := E) p w hw hunram
    have hcast : e (ClassFieldTheory.rayClassOfFinitePrime (narrowIdealModulus K m hm) p hp)
        = ClassFieldTheory.rayClassOfFinitePrime c p hp' := rayClassGroupCast_prime h p hp
    rw [rayCharacterOfGroupCharacter_finitePrime K m hm ψ p hp]
    have hval : ψ (ClassFieldTheory.rayClassOfFinitePrime (narrowIdealModulus K m hm) p hp)
        = σ (ClassFieldTheory.arithmeticFrobeniusAt (K := K) w) := by
      change σ ((ClassFieldTheory.GlobalClassFieldComparison.normConductorArtin K E)
        (e (ClassFieldTheory.rayClassOfFinitePrime (narrowIdealModulus K m hm) p hp)))
        = σ (ClassFieldTheory.arithmeticFrobeniusAt (K := K) w)
      rw [hcast]
      change σ (ClassFieldTheory.GlobalClassFieldComparison.normConductorArtin K E
        (ClassFieldTheory.rayClassOfFinitePrime c p hp')) = _
      rw [hprim]
    rw [hval]

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.InertiaRestriction
section






namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField
open IsDedekindDomain

theorem inertiaRestrictIntermediate
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    (E : IntermediateField K L)
    (wE : HeightOneSpectrum (𝓞 ↥E)) (wL : HeightOneSpectrum (𝓞 L))
    (hwL : wL.asIdeal.LiesOver wE.asIdeal) :
    (Ideal.inertia (L ≃ₐ[K] L) wL.asIdeal).map (AlgEquiv.restrictNormalHom ↥E) =
      Ideal.inertia (↥E ≃ₐ[K] ↥E) wE.asIdeal := by
  let H := fixingSubgroup (L ≃ₐ[K] L) (E : Set L)
  letI : wL.asIdeal.LiesOver wE.asIdeal := hwL
  haveI : IsGaloisGroup H E L := by dsimp [H]; infer_instance
  haveI : IsGaloisGroup H (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing H (𝓞 E) (𝓞 L) E L
  haveI : Algebra.IsInvariant (𝓞 E) (𝓞 L) H := inferInstance
  apply Ideal.map_inertia_of_surjective (AlgEquiv.restrictNormalHom ↥E) H
    wE.asIdeal wL.asIdeal
    (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := ↥E) L)
  · intro g hg
    change g.restrictNormal E = 1
    exact (AlgEquiv.restrictNormal_eq_one_iff E g).mpr
      ((mem_fixingSubgroup_iff (L ≃ₐ[K] L)).mp hg)
  · intro g x
    apply NumberField.RingOfIntegers.ext
    change algebraMap E L ((g.restrictNormal E) (x : E)) =
      g (algebraMap E L (x : E))
    exact AlgEquiv.restrictNormal_commutes g E (x : E)

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.NormalizedProbeArithmeticData
section







namespace DedekindZetaZeroFree.PrincipalMellin

noncomputable section
open scoped NumberField Classical
open MeasureTheory

variable {F : Type} [Field F] [NumberField F]

structure ActualRecipe (S : SArithmeticData F)
    (η : RayClassCharacter F S.modulus) where
  A : SArithmeticData F
  containsOriginal : S.Sf ⊆ A.Sf
  sameModulus : A.modulus = S.modulus
  sameRoot : A.zeta12 = S.zeta12
  classKilled : Subsingleton (ClassGroup A.R)
  σ : F →+* ℂ
  traceBad : A.ContainsTraceBadPlaces
  probe : NormalizedProbe.PrincipalData A σ (sameModulus.symm ▸ η) traceBad
  normalization : NormalizedProbe.MellinNormalizationData A σ
    (sameModulus.symm ▸ η) traceBad probe
  continuation : PrincipalRayHeckeData F A.modulus (sameModulus.symm ▸ η)

namespace ActualRecipe

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

abbrev target (R : ActualRecipe S η) : RayClassCharacter F R.A.modulus :=
  R.sameModulus.symm ▸ η

def L (R : ActualRecipe S η) : ℂ → ℂ :=
  comparisonPrincipalIncompleteL F R.A R.target R.probe.principal R.continuation

def I (R : ActualRecipe S η) (Z : ℝ) : ℂ :=
  NormalizedProbe.probe R.A R.probe.coefficients R.probe.domain R.probe.W0 R.probe.W1
    (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z

def W (R : ActualRecipe S η) : ComparisonMellinWeights :=
  NormalizedProbe.principalMellinWeights R.A R.σ R.target R.traceBad R.probe

def localCorrection (R : ActualRecipe S η)
    (p : ExteriorIdealEuler.PrimeIndex R.A.cS) (s : ℂ) : ℂ :=
  Audit.Euler.principalCorrection (idealNorm p.val.val : ℂ)⁻¹
    (R.target p.val.val * comparisonRealPower (idealNorm p.val.val) (-s))
    (R.probe.coefficients.theta (R.probe.coefficients.generator p.val) ^ 6 *
      comparisonRealPower (idealNorm p.val.val) (3 - 6 * s))

def H (R : ActualRecipe S η) (s : ℂ) : ℂ :=
  ∏' p : ExteriorIdealEuler.PrimeIndex R.A.cS, R.localCorrection p s

def N (R : ActualRecipe S η) (s : ℂ) : ℂ :=
  Complex.exp ((s - 5 / 6) ^ 2) * R.H s

def G (R : ActualRecipe S η) (s : ℂ) : ℂ := R.N s / R.L s

def f (R : ActualRecipe S η) : ℝ → ℂ :=
  comparisonPrincipalSpectralTransform F R.A R.target R.probe.principal
    R.continuation R.H

def c (R : ActualRecipe S η) : ℂ :=
  comparisonPrincipalConstant F R.A R.target R.probe.principal R.continuation R.W

end ActualRecipe

end
end DedekindZetaZeroFree.PrincipalMellin

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.InitialFrequencyDecomposition
section






namespace DedekindZetaZeroFree.PrincipalMellinComparison

noncomputable section
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

abbrev Frequency (R : PrincipalMellin.ActualRecipe S η) :=
  {u // u ∈ R.probe.frequencies.reps}

def principalFrequency (R : PrincipalMellin.ActualRecipe S η) : Frequency R :=
  ⟨⟨1, one_ne_zero⟩, R.probe.frequencies.containsOne⟩

def frequencyNorm (R : PrincipalMellin.ActualRecipe S η) (u : Frequency R) : ℝ :=
  (FiniteTransform.exteriorNorm R.A.R.toSubring u.val.val : ℝ)

def separatedSeries (R : PrincipalMellin.ActualRecipe S η)
    (u : Frequency R) (ξ w z : ℂ) : ℂ :=
  NormalizedProbe.principalSeparatedMellinSeries R.A R.σ R.target R.traceBad
    R.probe u ξ w z

def initialFrequencyIntegral (R : PrincipalMellin.ActualRecipe S η)
    (u : Frequency R) (Z : ℝ) : ℂ :=
  comparisonFrequencyIntegral (frequencyNorm R) R.W.M R.W.W1Hat
    (separatedSeries R) {u} Z 4 4 2

def principalInitialIntegral (R : PrincipalMellin.ActualRecipe S η)
    (Z : ℝ) : ℂ :=
  initialFrequencyIntegral R (principalFrequency R) Z

def nonprincipalInitialIntegral (R : PrincipalMellin.ActualRecipe S η)
    (Z : ℝ) : ℂ :=
  ∑' u : {u : Frequency R // u ≠ principalFrequency R},
    initialFrequencyIntegral R u.val Z

open MeasureTheory

private lemma weight_eq (R : PrincipalMellin.ActualRecipe S η) (Z : ℝ) (hZ : 0 < Z)
    (ξ w z : ℂ) :
    NormalizedProbe.tripleMellinWeight R.probe (Z ^ (9 / 10 : ℝ))
      (Z ^ (133 / 1000 : ℝ)) Z ξ w z =
    comparisonRealPower Z ((comparisonA : ℂ) / 2 + ξ - 1 +
      (comparisonH₀ : ℂ) * z + (comparisonB : ℂ) * (w - 1)) *
      Complex.exp ((ξ + z - 1)^2) * R.W.M z * R.W.W1Hat w := by
  simp only [NormalizedProbe.tripleMellinWeight, PrincipalMellin.ActualRecipe.W,
    NormalizedProbe.principalMellinWeights, comparisonMellinWeightsFromProbe]
  unfold comparisonRealPower
  rw [Real.log_rpow hZ, Real.log_rpow hZ]
  simp only [Complex.ofReal_mul]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 4
  norm_num [comparisonA, comparisonH₀, comparisonB]
  ring
private lemma exterior_countable (R : PrincipalMellin.ActualRecipe S η) :
    Countable R.A.Exterior := by
  have he := (ProbeExteriorIdealCount.ideal_norm_summable F R.A.cS 2 (by norm_num)).countable_support
  have hall : Function.support (fun I : R.A.Exterior => (idealNorm I.val) ^ (-(2 : ℝ))) =
      Set.univ := by
    ext I
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (Real.rpow_pos_of_pos (R.A.exteriorNorm_pos I) _).ne'
  rw [hall] at he
  exact Set.countable_univ_iff.mp he

private lemma integral_three {f : (ℝ × ℝ × ℝ) → ℂ} (hf : Integrable f) :
    (∫ t : ℝ × ℝ × ℝ, f t) =
      ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, f (x, y, z) := by
  rw [MeasureTheory.Measure.volume_eq_prod] at hf
  rw [MeasureTheory.Measure.volume_eq_prod, integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  rw [MeasureTheory.Measure.volume_eq_prod] at hx
  exact integral_prod _ hx

theorem initial_frequency_decomposition (R : PrincipalMellin.ActualRecipe S η)
    (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun u : {u : Frequency R // u ≠ principalFrequency R} =>
      ‖initialFrequencyIntegral R u.val Z‖) ∧
    R.I Z = principalInitialIntegral R Z + nonprincipalInitialIntegral R Z := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable R.A.Exterior := exterior_countable R
  letI : Countable (ExteriorSquarefreeIdeal R.A.cS) := by
    change Countable {I : R.A.Exterior // Squarefree I.val}
    infer_instance
  let X := Z ^ (9 / 10 : ℝ)
  let Y := Z ^ (133 / 1000 : ℝ)
  have hX : 0 < X := Real.rpow_pos_of_pos hZ _
  have hY : 0 < Y := Real.rpow_pos_of_pos hZ _
  let f := NormalizedProbe.initialTripleMellinSummand R.probe X Y Z
  obtain ⟨_, hint, hsum⟩ :=
    NormalizedProbe.tripleMellin_integrable_majorant R.probe X Y Z hX hY hZ
  obtain ⟨hwhole, hinter⟩ :=
    NormalizedProbe.tripleMellin_sum_integral_interchange R.probe X Y Z hX hY hZ
  have hsint : Summable (fun i : NormalizedProbe.MellinSeriesIndex R.probe =>
      ∫ t : ℝ × ℝ × ℝ, f i t) :=
    hsum.of_norm_bounded (fun i => norm_integral_le_integral_norm _)
  have hrow (u : Frequency R) (t : ℝ × ℝ × ℝ) :
      (∑' a, f (u, a) t) =
        comparisonFrequencyKernel (frequencyNorm R) R.W.M R.W.W1Hat
          (separatedSeries R) Z u (NormalizedProbe.initialMellinPoint t).1
          (NormalizedProbe.initialMellinPoint t).2.1
          (NormalizedProbe.initialMellinPoint t).2.2 := by
    dsimp [f, NormalizedProbe.initialTripleMellinSummand]
    simp only [NormalizedProbe.weightedSeparatedSummand, tsum_mul_left]
    rw [weight_eq R Z hZ]
    simp only [comparisonFrequencyKernel, frequencyNorm, separatedSeries,
      NormalizedProbe.principalSeparatedMellinSeries, NormalizedProbe.separatedMellinSeries,
      comparisonEulerPoissonSeries, tsum_mul_left, mul_assoc]
  have hrowint (u : Frequency R) : initialFrequencyIntegral R u Z =
      (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∑' a, ∫ t : ℝ × ℝ × ℝ, f (u, a) t := by
    simp only [initialFrequencyIntegral, comparisonFrequencyIntegral, Finset.sum_singleton,
      comparisonTripleVerticalIntegral]
    congr 1
    change (∫ t : ℝ × ℝ × ℝ,
      comparisonFrequencyKernel (frequencyNorm R) R.W.M R.W.W1Hat
        (separatedSeries R) Z u (NormalizedProbe.initialMellinPoint t).1
        (NormalizedProbe.initialMellinPoint t).2.1
        (NormalizedProbe.initialMellinPoint t).2.2) = _
    simp_rw [← hrow]
    exact (integral_tsum_of_summable_integral_norm
      (fun a => hint (u, a)) (hsum.prod_factor u)).symm
  have hsrows : Summable (fun u : Frequency R => initialFrequencyIntegral R u Z) := by
    simp_rw [hrowint]
    exact hsint.prod.mul_left _
  refine ⟨hsrows.norm.subtype (fun u => u ≠ principalFrequency R), ?_⟩
  have hpoint (t : ℝ × ℝ × ℝ) :
      (∑' i : NormalizedProbe.MellinSeriesIndex R.probe, f i t) =
        NormalizedProbe.principalTripleMellinKernel R.A R.σ R.target R.traceBad
          R.probe X Y Z (NormalizedProbe.initialMellinPoint t).1
          (NormalizedProbe.initialMellinPoint t).2.1
          (NormalizedProbe.initialMellinPoint t).2.2 := by
    dsimp [f, NormalizedProbe.initialTripleMellinSummand]
    rw [tsum_mul_left, NormalizedProbe.separatedSeries_eq_grouped R.probe]
    · rfl
    all_goals norm_num [NormalizedProbe.initialMellinPoint, Complex.mul_re]
  have hI : R.I Z = ∑' u : Frequency R, initialFrequencyIntegral R u Z := by
    have hexact := NormalizedProbe.ExactTripleMellin.initial_order R.A R.σ R.target
      R.traceBad R.probe (NormalizedProbe.probe_exact_triple_mellin R.A R.σ R.target
        R.traceBad R.probe R.normalization) ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩
    change R.I Z = _ at hexact
    rw [hexact]
    simp_rw [hrowint]
    rw [tsum_mul_left, ← hsint.tsum_prod' (fun u => hsint.prod_factor u), ← hinter]
    have hi := integral_three hwhole
    rw [hi]
    congr 1
    · simp [NormalizedProbe.tripleMellinNormalization]
    · change _ = ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ,
        ∑' i : NormalizedProbe.MellinSeriesIndex R.probe, f i (x, y, z)
      simp_rw [hpoint]
      rfl
  rw [hI]
  symm
  have heq : (fun u : Frequency R => u ∉ ({principalFrequency R} : Finset (Frequency R))) =
      (fun u => u ≠ principalFrequency R) := by
    funext u
    simp
  have hsplit := hsrows.sum_add_tsum_subtype_compl {principalFrequency R}
  simp only [Finset.sum_singleton] at hsplit
  rw [heq] at hsplit
  exact hsplit

end
end DedekindZetaZeroFree.PrincipalMellinComparison

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.CompatibleCharactersAndSquarefreeReciprocity
section






section

namespace DedekindZetaZeroFree.PrincipalMellinSource
open scoped NumberField Classical
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]

private theorem support_symbol_eq_residue (A : SArithmeticData F)
    (G : ThetaBranch.AllowedRecipe A) (σ : F →+* ℂ)
    (d c : A.Exterior) (hd : Squarefree d.val)
    (r : A.R) (hr : (G.generator c : F) = (r : F)) :
    ThetaPhaseSeparation.idealSymbol A σ d (G.generator c) = σ (A.sexticResidue d r) := by
  have hr0 : r ≠ 0 := by
    intro h
    exact (G.generator c).ne_zero (hr.trans (by simp [h]))
  have he : ThetaReflectionData.rowUnit A ⟨r, hr0⟩ = G.generator c := Units.ext hr.symm
  have hchar : A.sexticResiduePowerChar σ d 1
      (Ideal.Quotient.mk (A.extendIdeal d) r) = σ (A.sexticResidue d r) := by
    simp only [SArithmeticData.sexticResiduePowerChar,
      show SArithmeticData.sexticExponent (1 : ℤ) = 1 from by decide, pow_one]
    by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal d) r)
    · change _ = σ (MulChar.ofUnitHom (A.sexticResidueFamily d) _)
      rw [← hx.unit_spec, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
      rfl
    · rw [MulChar.map_nonunit _ hx]
      change 0 = σ (MulChar.ofUnitHom (A.sexticResidueFamily d) _)
      rw [MulChar.map_nonunit _ hx, map_zero]
  have h := (NormalizedProbe.exteriorSexticRowCharacter_eq_sexticResiduePowerChar A σ d r).trans hchar
  rw [NormalizedProbe.exteriorSexticRowCharacter, dif_neg hr0, he] at h
  rw [← h]
  unfold ThetaPhaseSeparation.idealSymbol
  apply Finset.prod_congr rfl
  intro p hp
  have hexp : idealPrimeExponent p.val.asIdeal d.val = 1 := by
    apply Multiset.count_eq_one_of_mem
      ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors d.property.1).mp hd)
    simpa only [ThetaBranch.support, Finset.mem_preimage, idealPrimeSupport,
      Multiset.mem_toFinset] using p.property
  rw [hexp, pow_one]
  rfl

theorem squarefree_source_generator_reciprocity
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η)
    (d c : R.A.Exterior) (hd : Squarefree d.val) (hc : Squarefree c.val)
    (hcop : d.val ⊔ c.val = ⊤) :
    ThetaPhaseSeparation.idealSymbol R.A R.σ d (R.probe.allowed.generator c) =
      ThetaPhaseSeparation.idealSymbol R.A R.σ c (R.probe.allowed.generator d) := by
  obtain ⟨a, ha, hea⟩ := R.probe.allowed.generates d
  obtain ⟨b, hb, heb⟩ := R.probe.allowed.generates c
  rw [support_symbol_eq_residue R.A R.probe.allowed R.σ d c hd b heb,
    support_symbol_eq_residue R.A R.probe.allowed R.σ c d hc a hea]
  apply congrArg R.σ
  have hdallow : R.A.IsAllowed R.probe.correction.B (R.probe.allowed.generator d) := by
    change R.A.sClass (R.probe.allowed.generator d) ∈ R.probe.correction.B
    rw [← R.probe.sameComplement]
    exact R.probe.allowed.allowed d
  have hcallow : R.A.IsAllowed R.probe.correction.B (R.probe.allowed.generator c) := by
    change R.A.sClass (R.probe.allowed.generator c) ∈ R.probe.correction.B
    rw [← R.probe.sameComplement]
    exact R.probe.allowed.allowed c
  exact (ArithmeticContext.actual_hilbert_sextic_reciprocity R.A
    R.probe.correction.H R.probe.correction.B R.probe.correction.H_actual
    R.probe.correction.B_complement).1 d c a b
      (R.probe.allowed.generator d) (R.probe.allowed.generator c)
      ha hb hea heb hdallow hcallow hcop

end DedekindZetaZeroFree.PrincipalMellinSource

end

section

namespace DedekindZetaZeroFree.PrincipalMellinSource

open scoped NumberField Classical
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private theorem archPhase_eq_trace (A : SArithmeticData F) (x : InfiniteAdeleRing F) :
    ProbeAdditive.archPhase F x = ∏ w, (archTraceCharacter w (x w) : ℂ) := by
  simp only [archTraceCharacter_of_isComplex _ (A.complex_place _), Circle.coe_exp,
    InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
  rw [ProbeAdditive.archPhase, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_ofNat]
  apply Finset.sum_congr rfl
  intro w hw
  ring

private theorem phase_eq_eS (A : SArithmeticData F) (y : SLocalProduct F A.Sf) :
    ProbeAdditive.phase F A.Sf (fun v => ResidueTrace.localTraceCharacter v.val) y =
      (A.eS y : ℂ) := by
  have key : (A.eS y : ℂ) = (∏ w, (archTraceCharacter w (y.1 w) : ℂ)) *
      ∏ v : A.Sf, (ResidueTrace.localTraceCharacter v.val (y.2 v) : ℂ) := by
    change Circle.coeHom (A.eS y) = _
    rw [SArithmeticData.eS, AddChar.coe_mk, map_mul, map_prod, map_prod]
    rfl
  rw [ProbeAdditive.phase, archPhase_eq_trace A, key]

theorem additiveCharacter_eq_eS
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) (x : F) :
    R.probe.coefficients.additiveCharacter x =
      (R.A.eS (sLocalDiagonal F R.A.Sf x) : ℂ) := by
  rw [R.probe.sameTrace]
  have hft : R.probe.finiteTrace =
      (fun v : ↥R.A.Sf => ResidueTrace.localTraceCharacter v.val) :=
    funext fun v => NormalizedProbe.PrincipalData.finiteTrace_eq_localTraceCharacter
      R.A R.σ R.target R.traceBad R.probe v
  rw [hft]
  exact phase_eq_eS R.A _

theorem additiveCharacter_eq_fieldTrace
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) (x : F) :
    R.probe.coefficients.additiveCharacter x = (R.A.fieldTraceCharacter x : ℂ) := by
  rw [additiveCharacter_eq_eS R x]
  rfl

def SourceCharacterCompatibility
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η)
    (ψ : ∀ p : ThetaBranch.ExteriorPrime R.A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : R.A.UnitQuotient → Fˣ →* ℂ) : Prop :=
  (∀ (p : ThetaBranch.ExteriorPrime R.A) (t : 𝓞 F),
    ψ p (Ideal.Quotient.mk p.val.asIdeal t) =
      R.probe.coefficients.additiveCharacter
        ((t : F) / (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F))) ∧
  ∀ (ε : R.A.U) (x : Fˣ),
    L (QuotientGroup.mk ε) x =
      (R.A.correctionLS R.probe.correction.Λ R.probe.correction.G
        R.probe.correction.η_id (R.A.diagonal x) : ℂ) *
      R.σ ((R.A.H_S (R.A.diagonal ε.val) (R.A.diagonal x) : Fˣ) : F)

 noncomputable def representativeSourceCharacter
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) (ε : R.A.U) : Fˣ →* ℂ where
  toFun x :=
    (R.A.correctionLS R.probe.correction.Λ R.probe.correction.G
      R.probe.correction.η_id (R.A.diagonal x) : ℂ) *
      R.σ ((R.A.H_S (R.A.diagonal ε.val) (R.A.diagonal x) : Fˣ) : F)
  map_mul' x y := by
    have hLS : R.A.correctionLS R.probe.correction.Λ R.probe.correction.G
        R.probe.correction.η_id (R.A.diagonal (x * y)) =
        R.A.correctionLS R.probe.correction.Λ R.probe.correction.G
          R.probe.correction.η_id (R.A.diagonal x) *
        R.A.correctionLS R.probe.correction.Λ R.probe.correction.G
          R.probe.correction.η_id (R.A.diagonal y) := by
      simp only [map_mul, SArithmeticData.correctionLS, SArithmeticData.ideleSInverseProduct,
        Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, mul_inv,
        Finset.prod_mul_distrib]
      ac_rfl
    rw [hLS]
    simp only [map_mul, Circle.coe_mul, R.A.H_S_mul_right,
      Subgroup.coe_mul, Units.val_mul]
    ring
  map_one' := by
    have hH : R.A.H_S (R.A.diagonal ε.val) 1 = 1 := by
      have h := R.A.H_S_mul_right (R.A.diagonal ε.val) 1 1
      exact mul_left_cancel (show R.A.H_S (R.A.diagonal ε.val) 1 *
        R.A.H_S (R.A.diagonal ε.val) 1 = R.A.H_S (R.A.diagonal ε.val) 1 * 1 by
          simpa using h.symm)
    simp [SArithmeticData.correctionLS, SArithmeticData.ideleSInverseProduct, hH]

private theorem representativeSourceCharacter_eq
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) (ε δ : R.A.U)
    (h : (QuotientGroup.mk ε : R.A.UnitQuotient) = QuotientGroup.mk δ) :
    representativeSourceCharacter R ε = representativeSourceCharacter R δ := by
  have hc := congrArg R.A.unitQuotientClass h
  change R.A.sClass ε.val = R.A.sClass δ.val at hc
  apply MonoidHom.ext
  intro x
  change _ * R.σ ((R.A.H_S (R.A.diagonal ε.val) (R.A.diagonal x) : Fˣ) : F) =
    _ * R.σ ((R.A.H_S (R.A.diagonal δ.val) (R.A.diagonal x) : Fˣ) : F)
  rw [← R.probe.correction.H_actual, ← R.probe.correction.H_actual]
  change _ * R.σ (R.probe.correction.H (R.A.sClass ε.val) _ : F) =
    _ * R.σ (R.probe.correction.H (R.A.sClass δ.val) _ : F)
  rw [hc]

theorem exists_rational_source_characters
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) :
    ∃ L : R.A.UnitQuotient → Fˣ →* ℂ,
      (∀ v x, ‖L v x‖ = 1) ∧
      ∀ (ε : R.A.U) (x : Fˣ),
        L (QuotientGroup.mk ε) x =
          (R.A.correctionLS R.probe.correction.Λ R.probe.correction.G
            R.probe.correction.η_id (R.A.diagonal x) : ℂ) *
            R.σ ((R.A.H_S (R.A.diagonal ε.val) (R.A.diagonal x) : Fˣ) : F) := by
  classical
  let rep : R.A.UnitQuotient → R.A.U := fun v =>
    Classical.choose (QuotientGroup.mk'_surjective R.A.unitSixthPowers v)
  have hrep (v : R.A.UnitQuotient) : (QuotientGroup.mk (rep v) : R.A.UnitQuotient) = v :=
    Classical.choose_spec (QuotientGroup.mk'_surjective R.A.unitSixthPowers v)
  refine ⟨fun v => representativeSourceCharacter R (rep v), ?_, ?_⟩
  · intro v x
    have hp : R.σ ((R.A.H_S (R.A.diagonal (rep v).val)
        (R.A.diagonal x) : Fˣ) : F) ^ 6 = 1 := by
      rw [← map_pow]
      have hr := (R.A.H_S (R.A.diagonal (rep v).val) (R.A.diagonal x)).property
      simpa only [mem_rootsOfUnity, Units.val_pow_eq_pow_val, Units.val_one, map_one] using
        congrArg (fun u : Fˣ => R.σ (u : F)) hr
    have hn : ‖R.σ ((R.A.H_S (R.A.diagonal (rep v).val)
        (R.A.diagonal x) : Fˣ) : F)‖ = 1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 6 ≠ 0)).mp
      rw [← norm_pow, hp, norm_one]
    change ‖_ * R.σ ((R.A.H_S (R.A.diagonal (rep v).val)
      (R.A.diagonal x) : Fˣ) : F)‖ = 1
    rw [norm_mul, Circle.norm_coe, hn, mul_one]
  · intro ε x
    exact (DFunLike.congr_fun
      (representativeSourceCharacter_eq R (rep (QuotientGroup.mk ε)) ε (hrep _)) x)

theorem exists_primitive_source_characters
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) :
    ∃ ψ : ∀ p : ThetaBranch.ExteriorPrime R.A,
        AddChar (DHCubic.Residue F p.val) ℂ,
      (∀ p, (ψ p).IsPrimitive) ∧
      ∀ (p : ThetaBranch.ExteriorPrime R.A) (t : 𝓞 F),
        ψ p (Ideal.Quotient.mk p.val.asIdeal t) =
          R.probe.coefficients.additiveCharacter
            ((t : F) / (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)) := by
  classical
  have hp (p : ThetaBranch.ExteriorPrime R.A) :
      ∃ ψ : AddChar (DHCubic.Residue F p.val) ℂ,
        ψ.IsPrimitive ∧ ∀ t : 𝓞 F,
          ψ (Ideal.Quotient.mk p.val.asIdeal t) =
            R.probe.coefficients.additiveCharacter
              ((t : F) / (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)) := by
    let I := ThetaBranch.primeIdeal R.A p
    obtain ⟨r, hr, he⟩ := R.probe.allowed.generates I
    let e := ArithGaussCRT.exteriorQuotientEquiv R.A I
    let χ := R.A.residueTraceCharacter R.traceBad I r hr
    let φ : AddChar (DHCubic.Residue F p.val) Circle := χ.compAddMonoidHom e.toAddMonoidHom
    have hχ : χ.IsPrimitive := R.A.residueTraceCharacter_squarefree_primitive
      R.traceBad R.probe.allowed.B I p.val.prime.squarefree r hr
      (R.probe.allowed.generator I) he (R.probe.allowed.allowed I)
    have hφ : φ.IsPrimitive := SArithmeticData.traceCharacter_isPrimitive_of_equiv e φ χ hχ (fun x => rfl)
    refine ⟨Circle.coeHom.compAddChar φ,
      hφ.compMulHom_of_isPrimitive Subtype.val_injective, ?_⟩
    intro t
    change (R.A.residueTraceCharacter R.traceBad I r hr
      (ArithGaussCRT.exteriorQuotientEquiv R.A I (Ideal.Quotient.mk I.val t)) : ℂ) = _
    rw [ArithGaussCRT.exteriorQuotientEquiv_mk R.A I t,
      R.A.residueTraceCharacter_apply, additiveCharacter_eq_fieldTrace R]
    congr 2
    rw [he]
    rfl
  choose ψ hprim htrace using hp
  exact ⟨ψ, hprim, htrace⟩

end DedekindZetaZeroFree.PrincipalMellinSource

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.MixedPhaseQuadraticHeckeFamily
section







namespace DedekindZetaZeroFree.PrincipalMellinGrowth

open scoped NumberField Classical nonZeroDivisors
open ThetaBranch ThetaPhaseSeparation

variable {F : Type} [Field F] [NumberField F]

 noncomputable def recipeContext
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) :
    R.A.GeneralArithmeticContext R.σ R.target R.traceBad := by
  let A := R.A
  let D := R.probe.correction
  letI := R.classKilled
  obtain ⟨hE, htwo, hthree⟩ :=
    ArithmeticContext.actual_hilbert_lagrangian_properties
      A R.classKilled D.H D.B D.H_actual D.B_complement
  exact {
    principal := A.principalIdealRing_of_classGroup_subsingleton R.classKilled
    classGroup_trivial := R.classKilled
    fractional_principal := fun I hI => exists_unit_of_isPrincipal I
      (ClassGroup.isPrincipal_coeSubmodule_of_isUnit I hI) hI.ne_zero
    unit_injective := A.unitQuotientClass_injective R.classKilled
    unit_image := A.unitQuotientClass_range
    correction := D
    units_lagrangian := hE
    primary_two := htwo
    primary_three := hthree
    reciprocity := ArithmeticContext.actual_hilbert_sextic_reciprocity
      A D.H D.B D.H_actual D.B_complement
    allowed_integral := fun I =>
      A.exists_allowed_integral_generator R.classKilled D.H D.B D.B_complement I
    allowed_unique := fun I a b ha hb =>
      A.allowed_generator_unique_mod_sixth R.classKilled D.H D.B D.B_complement I a b ha hb
    normOne_compact := ArithmeticContext.normOne_sixth_unit_quotient_compact A
    prime_target := fun I v hIv p hp a ha hap x hx =>
      D.prime_theta I v hIv p hp a ha hap x hx }

 def exteriorFamily (A : SArithmeticData F)
    (𝓕 : QuadraticHeckeFamily F (uniformSquareUnitModulus A.Sf)) :
    QuadraticHeckeFamily F A.cS where
  cond := 𝓕.cond
  χ := 𝓕.χ
  primitive := fun c hc hcop => 𝓕.primitive c hc ((KummerSquarefreeMembers.exterior_iff A c).mpr hcop)
  quadratic := fun c d hc hcop => 𝓕.quadratic c d hc ((KummerSquarefreeMembers.exterior_iff A c).mpr hcop)
  G := 𝓕.G
  instGroup := 𝓕.instGroup
  instFinite := 𝓕.instFinite
  cls := 𝓕.cls
  cls_top := 𝓕.cls_top
  cls_mul := fun c d hc hd => 𝓕.cls_mul c d
    ((KummerSquarefreeMembers.exterior_iff A c).mpr hc)
    ((KummerSquarefreeMembers.exterior_iff A d).mpr hd)
  C := 𝓕.C
  C_sq := 𝓕.C_sq
  reciprocity := fun c d hc hcopc hd hcopd => 𝓕.reciprocity c d hc
    ((KummerSquarefreeMembers.exterior_iff A c).mpr hcopc) hd
    ((KummerSquarefreeMembers.exterior_iff A d).mpr hcopd)
  product_primitive := fun c d hc hcopc hd hcopd => 𝓕.product_primitive c d hc
    ((KummerSquarefreeMembers.exterior_iff A c).mpr hcopc) hd
    ((KummerSquarefreeMembers.exterior_iff A d).mpr hcopd)

private theorem char_one (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (t : A.R) :
    A.sexticResiduePowerChar σ I 1 (Ideal.Quotient.mk (A.extendIdeal I) t) =
      σ (A.sexticResidue I t) := by
  have hp : SArithmeticData.sexticExponent (1 : ℤ) = 1 := by decide
  simp only [SArithmeticData.sexticResiduePowerChar, hp, pow_one]
  by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) t)
  · change _ = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [← hx.unit_spec, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    rfl
  · rw [MulChar.map_nonunit _ hx]
    change 0 = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [MulChar.map_nonunit _ hx, map_zero]

private theorem idealSymbol_eq_residue (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (d c : A.Exterior) (hd : Squarefree d.val)
    (r : A.R) (hr : (G.generator c : F) = (r : F)) :
    idealSymbol A σ d (G.generator c) = σ (A.sexticResidue d r) := by
  have hr0 : r ≠ 0 := by
    intro h
    exact (G.generator c).ne_zero (hr.trans (by simp [h]))
  have he : ThetaReflectionData.rowUnit A ⟨r, hr0⟩ = G.generator c :=
    Units.ext hr.symm
  have h := (NormalizedProbe.exteriorSexticRowCharacter_eq_sexticResiduePowerChar A σ d r).trans
    (char_one A σ d r)
  rw [NormalizedProbe.exteriorSexticRowCharacter, dif_neg hr0, he] at h
  rw [← h]
  unfold idealSymbol
  apply Finset.prod_congr rfl
  intro p hp
  have hexp : idealPrimeExponent p.val.asIdeal d.val = 1 := by
    apply Multiset.count_eq_one_of_mem
      ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors d.property.1).mp hd)
    simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using p.property
  rw [hexp, pow_one]
  rfl

private theorem chosen_residue_eq
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) (c d : R.A.Exterior)
    (r : R.A.R) (hgen : R.A.Generates c r)
    (hr : (R.probe.allowed.generator c : F) = (r : F)) :
    KummerExteriorValues.sexticValue R.A R.σ R.target R.traceBad (recipeContext R) c d =
      R.σ (R.A.sexticResidue d r) := by
  let C := recipeContext R
  let a := KummerSquarefreeMembers.chooseRepresentative R.A R.σ R.target R.traceBad C c
  have hallow : R.A.IsAllowed C.correction.B (R.probe.allowed.generator c) := by
    change R.A.sClass (R.probe.allowed.generator c) ∈ R.probe.correction.B
    rw [← R.probe.sameComplement]
    exact R.probe.allowed.allowed c
  have hG : R.A.IsAllowedGenerator C.correction.B
      (R.A.extendIdeal c : FractionalIdeal R.A.R⁰ F) (R.probe.allowed.generator c) := by
    refine ⟨?_, hallow⟩
    rw [← hgen.2, FractionalIdeal.coeIdeal_span_singleton]
    change FractionalIdeal.spanSingleton R.A.R⁰ (r : F) = _
    rw [← hr]
  obtain ⟨u, hu, he⟩ := C.allowed_unique _ _ _ a.isAllowedGenerator hG
  change u ^ 6 = a.radical / R.probe.allowed.generator c at he
  have heq : a.integral = r * (R.A.unitEquiv ⟨u, hu⟩ : R.A.R) ^ 6 := by
    apply Subtype.ext
    change (a.integral : F) = (r : F) * ((R.A.unitEquiv ⟨u, hu⟩ : R.A.R) : F) ^ 6
    have hf : a.radical = R.probe.allowed.generator c * u ^ 6 := by
      rw [he, mul_div_cancel]
    have huF : ((R.A.unitEquiv ⟨u, hu⟩ : R.A.R) : F) = (u : F) := rfl
    rw [huF, ← a.radical_eq, ← hr, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hf]
  change R.σ (R.A.sexticResidue d a.integral) = _
  rw [heq, R.A.sexticResidue_sixth_unit_translate]

theorem actual_quadratic_family_exists
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) :
    ∃ 𝓕 : QuadraticHeckeFamily F R.A.cS,
      RMRetainedAggregation.QuadraticFamilyCompatibility
        R.A R.probe.allowed R.σ 𝓕 := by
  classical
  have h12 : (primitiveRoots 12 F).Nonempty :=
    ⟨R.A.zeta12, (mem_primitiveRoots (by norm_num)).mpr R.A.primitive_zeta12⟩
  obtain ⟨_, _, 𝓕, h𝓕⟩ := RMKummerFamily.exists_actualKummerFamily
    h12 R.A R.σ R.target R.traceBad (recipeContext R)
  refine ⟨exteriorFamily R.A 𝓕, ?_⟩
  intro d c
  have hc : c.val.val ⊔ uniformSquareUnitModulus R.A.Sf = ⊤ :=
    (KummerSquarefreeMembers.exterior_iff R.A c.val.val).mpr c.val.property.2
  have hd : d.val.val ⊔ uniformSquareUnitModulus R.A.Sf = ⊤ :=
    (KummerSquarefreeMembers.exterior_iff R.A d.val.val).mpr d.val.property.2
  have hvalue := h𝓕.2.2.2.2.2.2.2.1 c.val.val c.property hc
    d.val.val d.val.property.1 hd
  change 𝓕.χ c.val.val d.val.val = _
  have hic : KummerSquarefreeMembers.exteriorIndex R.A c.val.val c.property hc = c.val :=
    Subtype.ext rfl
  have hid : KummerExteriorValues.exteriorIndex R.A d.val.val d.val.property.1 hd = d.val :=
    Subtype.ext rfl
  rw [hic, hid] at hvalue
  rw [hvalue]
  by_cases hcop : d.val.val ⊔ c.val.val = ⊤
  · obtain ⟨r, hgen, hr⟩ := R.probe.allowed.generates c.val
    rw [KummerExteriorValues.cubicSexticValue,
      chosen_residue_eq R c.val d.val r hgen hr,
      quadraticPairing, if_pos hcop,
      idealSymbol_eq_residue R.A R.probe.allowed R.σ d.val c.val d.property r hr]
  · have hzero := KummerExteriorValues.cubicSexticValue_shared_zero
      R.A R.σ R.target R.traceBad (recipeContext R) d.val c.val hcop
    rw [hzero.2, quadraticPairing, if_neg hcop]

end DedekindZetaZeroFree.PrincipalMellinGrowth

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.DyadicMomentSource
section









namespace DedekindZetaZeroFree.MomentSources
open PrincipalMellin
open Filter Asymptotics
variable {F : Type} [Field F] [NumberField F]

structure SelectedMomentSource
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) where
  Ur : Finset R.A.Rˣ
  units : ActualRowTransfer.UnitRepresentatives R.A Ur
  psi : ∀ p : ThetaBranch.ExteriorPrime R.A, AddChar (DHCubic.Residue F p.val) ℂ
  primitive : ∀ p, (psi p).IsPrimitive
  L : R.A.UnitQuotient → Fˣ →* ℂ
  norm_one : ∀ v x, ‖L v x‖ = 1
  characters_compatible : PrincipalMellinSource.SourceCharacterCompatibility R psi L
  H : R.A.UnitQuotient → R.A.V → ℝ → ℂ
  profiles : RMSeparatedExpansion.FiniteProfileFamily R.A H
  reflected_domination : ∀ u ∈ Ur, ∀ h d : R.A.Exterior,
    Powerful h.val → Squarefree d.val → h.val ⊔ d.val = ⊤ →
    ∀ Z : ℝ, 0 < Z → ∃ v : R.A.UnitQuotient,
      ‖ThetaReflectionData.forwardB R.A R.probe.coefficients
        (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) Z‖ ^ 2 ≤
      ‖RMSeparatedExpansion.expansion R.A R.probe.allowed R.probe.unitReps
        R.σ psi (L v) (H v) h d Z‖ ^ 2

private theorem actual_allowed_section
    (S : SArithmeticData F) (η : RayClassCharacter F S.modulus)
    (R : ActualRecipe S η) :
    ActualRowTransfer.AllowedSection R.A R.probe.coefficients R.probe.correction.B := by
  intro I
  have he : R.probe.allowed.generator I = ThetaReflectionData.rowUnit R.A
      ⟨R.probe.coefficients.generator I, (R.probe.coefficients.generates I).1⟩ := by
    apply Units.ext
    exact R.probe.sameGenerator I
  have h := R.probe.allowed.allowed I
  rw [R.probe.sameComplement, he] at h
  exact h

theorem reflectedMoment_of_dyadic
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (U : Finset R.A.Rˣ)
    (hU : ActualRowTransfer.UnitRepresentatives R.A U)
    (hdyadic : ∀ Cstar : ℝ, 0 < Cstar →
      ActualRowTransfer.DyadicBound R.A R.probe.coefficients U
        (1033 / 1000 : ℝ) Cstar) :
    PoissonProbe.BalancedReflectedMomentConclusion R.A R.probe.coefficients := by
  intro Kshape hKshape Cstar hCstar δ hδ
  obtain ⟨K, hK, hbound⟩ := ActualRowTransfer.balancedRowMass_bound_of_dyadic
    R.A R.probe.coefficients R.classKilled R.probe.correction.H
    R.probe.correction.B R.probe.correction.B_complement
    (actual_allowed_section S η R) R.probe.sixthUnitCharacters U hU
    Kshape hKshape (1033 / 1000 : ℝ) Cstar δ (by norm_num) hCstar hδ
    (hdyadic Cstar hCstar)
  refine ⟨K, hK.le, ?_⟩
  intro Z hZ rows hrows
  exact hbound Z (by linarith) rows hrows

noncomputable section
open scoped Classical NumberField

private theorem mask_reindex (A : SArithmeticData F) (P Q : ℝ)
    (f : A.Exterior → A.Exterior → ℝ) :
    (∑' h : A.Exterior, ∑' d : A.Exterior,
      if Powerful h.val ∧ Squarefree d.val ∧ h.val ⊔ d.val = ⊤ ∧
        P ≤ A.exteriorNorm h ∧ A.exteriorNorm h < 2 * P ∧
        Q ≤ A.exteriorNorm d ∧ A.exteriorNorm d < 2 * Q then f h d else 0) =
    ∑' h : exteriorPowerfulDyad A.cS P,
      ∑' d : RMRetainedAggregation.rowDyad A h.val Q, f h.val d.val.val := by
  change _ = ∑' h : exteriorPowerfulDyad A.cS P,
    (fun h : A.Exterior => ∑' d : RMRetainedAggregation.rowDyad A h Q, f h d.val.val) h.val
  rw [tsum_subtype (exteriorPowerfulDyad A.cS P)
    (fun h : A.Exterior => ∑' d : RMRetainedAggregation.rowDyad A h Q, f h d.val.val)]
  apply tsum_congr
  intro h
  by_cases hh : h ∈ exteriorPowerfulDyad A.cS P
  · rw [Set.indicator_of_mem hh]
    rw [tsum_subtype (RMRetainedAggregation.rowDyad A h Q)
      (fun d : ExteriorSquarefreeIdeal A.cS => f h d.val)]
    simp only [RMRetainedAggregation.rowDyad, Set.indicator_apply, Set.mem_setOf_eq]
    change _ = ∑' d : {d : A.Exterior | Squarefree d.val},
      (fun d : A.Exterior =>
        if Q ≤ A.exteriorNorm d ∧ A.exteriorNorm d < 2 * Q ∧ d.val ⊔ h.val = ⊤
        then f h d else 0) d.val
    rw [tsum_subtype {d : A.Exterior | Squarefree d.val}
      (fun d : A.Exterior =>
        if Q ≤ A.exteriorNorm d ∧ A.exteriorNorm d < 2 * Q ∧ d.val ⊔ h.val = ⊤
        then f h d else 0)]
    apply tsum_congr
    intro d
    by_cases hd : Squarefree d.val
    · rw [Set.indicator_of_mem hd]
      have hhh : Powerful h.val ∧ P ≤ A.exteriorNorm h ∧
          A.exteriorNorm h < 2 * P := hh
      simp only [hhh.1, hhh.2.1, hhh.2.2, hd, true_and, and_true]
      congr 1
      simp [sup_comm, and_comm, and_left_comm, and_assoc]
    · rw [Set.indicator_of_notMem hd]
      simp [hd]
  · rw [Set.indicator_of_notMem hh]
    have hz : ∀ d : A.Exterior,
        (if Powerful h.val ∧ Squarefree d.val ∧ h.val ⊔ d.val = ⊤ ∧
          P ≤ A.exteriorNorm h ∧ A.exteriorNorm h < 2 * P ∧
          Q ≤ A.exteriorNorm d ∧ A.exteriorNorm d < 2 * Q then f h d else 0) = 0 := by
      intro d
      have hhh : ¬ (Powerful h.val ∧ P ≤ A.exteriorNorm h ∧
          A.exteriorNorm h < 2 * P) := hh
      split_ifs with hm
      · exact False.elim (hhh ⟨hm.1, hm.2.2.2.1, hm.2.2.2.2.1⟩)
      · rfl
    simp only [hz, tsum_zero]

theorem dyadicBound_of_source
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (M : SelectedMomentSource R)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    ActualRowTransfer.DyadicBound R.A R.probe.coefficients M.Ur
      (1033 / 1000 : ℝ) Cstar := by
  obtain ⟨𝓕, h𝓕⟩ := PrincipalMellinGrowth.actual_quadratic_family_exists R
  letI := RMTailCutoff.Reindex.unit_finite R.A
  letI := Fintype.ofFinite R.A.UnitQuotient
  intro δ hδ
  obtain ⟨K, hK, hb⟩ := ReflectedMoment.separated_mean_square_bound
    R.A R.probe.allowed R.probe.unitReps R.σ M.psi M.primitive M.L M.norm_one M.H M.profiles 𝓕 h𝓕
    (1033 / 1000 : ℝ) Cstar δ (by norm_num) hCstar hδ
  refine ⟨(Fintype.card R.A.UnitQuotient + 1) * K, by positivity, ?_⟩
  intro Z P Q hZ hP hQ hPQ u hu
  rw [mask_reindex]
  letI := (exteriorPowerfulDyad_finite R.A.cS P).fintype
  letI (h : exteriorPowerfulDyad R.A.cS P) :=
    (RMRetainedAggregation.rowDyad_finite R.A h.val Q).fintype
  simp only [tsum_fintype]
  calc
    _ ≤ ∑ h : exteriorPowerfulDyad R.A.cS P,
        ∑ d : RMRetainedAggregation.rowDyad R.A h.val Q,
          ∑ v : R.A.UnitQuotient,
            ‖RMSeparatedExpansion.expansion R.A R.probe.allowed R.probe.unitReps
              R.σ M.psi (M.L v) (M.H v) h.val d.val.val Z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro h _
      apply Finset.sum_le_sum
      intro d _
      obtain ⟨v, hv⟩ := M.reflected_domination u hu h.val d.val.val h.property.1
        d.val.property (by simpa only [sup_comm] using d.property.2.2) Z (by linarith)
      exact hv.trans (Finset.single_le_sum (fun (w : R.A.UnitQuotient) _ =>
        sq_nonneg ‖RMSeparatedExpansion.expansion R.A R.probe.allowed R.probe.unitReps
          R.σ M.psi (M.L w) (M.H w) h.val d.val.val Z‖) (Finset.mem_univ v))
    _ = ∑ v : R.A.UnitQuotient,
        ReflectedMoment.separatedSquareMass R.A R.probe.allowed R.probe.unitReps
          R.σ M.psi (M.L v) (M.H v) Z P Q := by
      simp only [ReflectedMoment.separatedSquareMass, tsum_fintype]
      calc
        _ = ∑ h : exteriorPowerfulDyad R.A.cS P, ∑ v : R.A.UnitQuotient,
            ∑ d : RMRetainedAggregation.rowDyad R.A h.val Q,
              ‖RMSeparatedExpansion.expansion R.A R.probe.allowed R.probe.unitReps
                R.σ M.psi (M.L v) (M.H v) h.val d.val.val Z‖ ^ 2 :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ ≤ ∑ _v : R.A.UnitQuotient,
        K * Z ^ δ * Real.sqrt P * (Q + Q ^ 2 * P / Z) := by
      exact Finset.sum_le_sum (fun v _ => hb v Z P Q hZ hP hQ hPQ)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hscale : 0 ≤ K * Z ^ δ * Real.sqrt P * (Q + Q ^ 2 * P / Z) := by
        positivity
      nlinarith

theorem moment_of_source
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (M : SelectedMomentSource R) :
    PoissonProbe.BalancedReflectedMomentConclusion R.A R.probe.coefficients :=
  reflectedMoment_of_dyadic R M.Ur M.units (dyadicBound_of_source R M)

end
end DedekindZetaZeroFree.MomentSources

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.SixthRootAlignment
section







noncomputable section
open scoped NumberField Classical
open Polynomial NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.MomentSources
variable {F : Type} [Field F] [NumberField F]

theorem aligned_embedding_exists (S : SArithmeticData F) :
    ∃ σ : F →+* ℂ, ∀ z : rootsOfUnity 6 F,
      σ ((z : Fˣ) : F) =
        (KPLocalCover.coefficientEmbedding F S.zeta12 S.primitive_zeta12 z : ℂ) := by
  let w : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 12)
  have hw : IsPrimitiveRoot w 12 := Complex.isPrimitiveRoot_exp 12 (by norm_num)
  have hw2 : w ^ 2 = (KPLocalCover.complexSixthGenerator : ℂ) := by
    calc Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 12) ^ 2
        = Complex.exp ((2:ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 12)) := by
          rw [Complex.exp_nat_mul]
      _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 6) := by congr 1; ring
  have hmin : minpoly ℚ S.zeta12 = cyclotomic 12 ℚ :=
    (cyclotomic_eq_minpoly_rat S.primitive_zeta12 (by norm_num)).symm
  have hroot : aeval w (minpoly ℚ S.zeta12) = 0 := by
    rw [hmin, aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
    exact hw
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_adjoin_splits_of_aeval
    (F := ℚ) (E := F) (K := ℂ) (S := Set.univ) (x := S.zeta12) (y := w)
    (fun s _ => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩)
    (IntermediateField.adjoin_univ ℚ F) hroot
  refine ⟨φ.toRingHom, fun z => ?_⟩
  have hz : (S.zeta12 ^ 2) ^ KPLocalCover.sixthExponent F S.zeta12 S.primitive_zeta12 z =
      ((z : Fˣ) : F) :=
    (Classical.choose_spec (KPLocalCover.exists_sixthExponent F S.zeta12 S.primitive_zeta12 z)).2
  have hval : φ.toRingHom ((z : Fˣ) : F) =
      (KPLocalCover.complexSixthGenerator : ℂ) ^
        KPLocalCover.sixthExponent F S.zeta12 S.primitive_zeta12 z := by
    rw [← hz, map_pow]
    have : φ.toRingHom (S.zeta12 ^ 2) = (KPLocalCover.complexSixthGenerator : ℂ) := by
      rw [map_pow, show φ.toRingHom S.zeta12 = w from hφ, hw2]
    rw [this]
  have hcoe : (KPLocalCover.coefficientEmbedding F S.zeta12 S.primitive_zeta12 z : ℂ) =
      (KPLocalCover.complexSixthGenerator : ℂ) ^
        KPLocalCover.sixthExponent F S.zeta12 S.primitive_zeta12 z := by
    show ((KPLocalCover.complexSixthGenerator ^
      KPLocalCover.sixthExponent F S.zeta12 S.primitive_zeta12 z : ℂˣ) : ℂ) = _
    rw [Units.val_pow_eq_pow_val]
  rw [hval, hcoe]

theorem aligned_recipe_exists
     (S : SArithmeticData F)
    (η : RayClassCharacter F S.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F S.modulus η) :
    ∃ R : PrincipalMellin.ActualRecipe S η,
      ∀ z : rootsOfUnity 6 F, R.σ ((z : Fˣ) : F) =
        (KPLocalCover.coefficientEmbedding F S.zeta12 S.primitive_zeta12 z : ℂ) := by
  obtain ⟨σ, hσ⟩ := aligned_embedding_exists S
  obtain ⟨A, hsub, hroot, hmod, hS, hdiff, C, hprincipal⟩ :=
    PrincipalProbeConstruction.exists_enlarged_principal_context S σ η hη
  have hηA : (hmod.symm ▸ η).IsPrincipal := by
    generalize hm : S.modulus = m at η hη hmod ⊢
    cases hmod
    exact hη
  obtain ⟨probe, _, _, N, _, _⟩ :=
    PrincipalProbeConstruction.exists_shared_principal_probe A σ (hmod.symm ▸ η) hS C
      hηA hprincipal hdiff
  have transport : ∀ (m n : Ideal (𝓞 F)) (e : m = n)
      (χ : RayClassCharacter F n), PrincipalRayHeckeData F n χ →
        PrincipalRayHeckeData F m (e.symm ▸ χ) := by
    intro m n e
    subst n
    exact fun _ p => p
  exact ⟨{
    A := A
    containsOriginal := hsub
    sameModulus := hmod
    sameRoot := hroot
    classKilled := C.classGroup_trivial
    σ := σ
    traceBad := hS
    probe := probe
    normalization := N
    continuation := transport _ _ hmod η P }, hσ⟩

def RootAligned {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) : Prop :=
  ∀ z : rootsOfUnity 6 F, R.σ ((z : Fˣ) : F) =
    (KPLocalCover.coefficientEmbedding F S.zeta12 S.primitive_zeta12 z : ℂ)

namespace Characters
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def psi (p : ThetaBranch.ExteriorPrime R.A) : AddChar (DHCubic.Residue F p.val) ℂ :=
  (PrincipalMellinSource.exists_primitive_source_characters R).choose p

theorem primitive (p : ThetaBranch.ExteriorPrime R.A) : (psi R p).IsPrimitive :=
  (PrincipalMellinSource.exists_primitive_source_characters R).choose_spec.1 p

theorem psi_apply (p : ThetaBranch.ExteriorPrime R.A) (t : 𝓞 F) :
    psi R p (Ideal.Quotient.mk p.val.asIdeal t) = R.probe.coefficients.additiveCharacter
      ((t : F) / (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)) :=
  (PrincipalMellinSource.exists_primitive_source_characters R).choose_spec.2 p t

def L : R.A.UnitQuotient → Fˣ →* ℂ :=
  (PrincipalMellinSource.exists_rational_source_characters R).choose

theorem norm_one (v : R.A.UnitQuotient) (x : Fˣ) : ‖L R v x‖ = 1 :=
  (PrincipalMellinSource.exists_rational_source_characters R).choose_spec.1 v x

theorem compatible : PrincipalMellinSource.SourceCharacterCompatibility R (psi R) (L R) :=
  ⟨psi_apply R, (PrincipalMellinSource.exists_rational_source_characters R).choose_spec.2⟩
end Characters
end DedekindZetaZeroFree.MomentSources

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.ForwardSeriesUniformMajorant
section







namespace DedekindZetaZeroFree.MomentSources
noncomputable section
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]

theorem forward_weight_norm_le_one
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η)
    (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior) :
    ‖ThetaReflectionData.forwardArithmeticWeight R.A R.probe.coefficients c n‖ ≤ 1 := by
  have ht : ‖R.probe.coefficients.theta
      (ThetaReflectionData.forwardModulus R.A R.probe.coefficients c n)‖ = 1 := by
    let m' : ThetaReflectionData.Row R.A :=
      ⟨ThetaReflectionData.forwardModulus R.A R.probe.coefficients c n,
        mul_ne_zero (R.probe.coefficients.generates c.val).1
          (pow_ne_zero _ (R.probe.coefficients.generates n).1)⟩
    exact (congrArg norm (R.probe.theta_principal m')).trans (Circle.norm_coe _)
  rw [ThetaReflectionData.forwardArithmeticWeight, norm_mul, ht, mul_one]
  exact NormalizedProbe.PrincipalData.norm_gammaTwo_le_one
    R.A R.σ R.target R.traceBad R.probe c

theorem forward_summand_norm_summable
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η)
    (m : ThetaReflectionData.Row R.A) (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun i : ExteriorSquarefreeIdeal R.A.cS × R.A.Exterior =>
      ‖ThetaReflectionData.forwardSummand R.A R.probe.coefficients m Z i.1 i.2‖) :=
  PoissonProbeDyadicMomentTransfer.ActualDyadicMomentSource.forwardSummand_norm_summable_of_weight
    R.A R.probe.coefficients (forward_weight_norm_le_one R) m Z hZ

theorem forward_hasSum
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η)
    (m : ThetaReflectionData.Row R.A) (Z : ℝ) (hZ : 0 < Z) :
    HasSum (fun i : ExteriorSquarefreeIdeal R.A.cS × R.A.Exterior =>
      ThetaReflectionData.forwardSummand R.A R.probe.coefficients m Z i.1 i.2)
      (ThetaReflectionData.forwardB R.A R.probe.coefficients m Z) :=
  (forward_summand_norm_summable R m Z hZ).of_norm.hasSum

end
end DedekindZetaZeroFree.MomentSources

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.IdelicDilation
section








noncomputable section
namespace DedekindZetaZeroFree.MomentSources
open scoped NumberField Classical Topology
open NumberField MeasureTheory
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

abbrev Group (R : PrincipalMellin.ActualRecipe S η) :=
  KPGlobalTorusFunctionData.G F R.A.zeta12 R.A.primitive_zeta12
abbrev Functions (R : PrincipalMellin.ActualRecipe S η) := Group R → ℂ

def localIdele (R : PrincipalMellin.ActualRecipe S η) (y : R.A.G) :
    KPAdelicCoverRestrictedProduct.Ideles F :=
  (∏ w : InfinitePlace F, KPRationalAdelicSplitting.localIdele F (Sum.inl w) (y.1 w)) *
    ∏ p : R.A.Sf, KPRationalAdelicSplitting.localIdele F (Sum.inr p.val) (y.2 p)
def diagonal (R : PrincipalMellin.ActualRecipe S η) (y : R.A.G) : Group R :=
  KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12 (localIdele R y)
def fourier (R : PrincipalMellin.ActualRecipe S η)
    (dq : Measure (KPAdditiveQuotient F)) (theta : Functions R) (g : Group R) : ℂ :=
  ∫ q, theta (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
    (Quotient.out q) * g) * star (adelicTraceQuotientCharacter F q : ℂ) ∂dq
def upper (R : PrincipalMellin.ActualRecipe S η)
    (dq : Measure (KPAdditiveQuotient F)) (theta : Functions R) (g : Group R) : ℂ :=
  ∫ q, theta (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
    (Quotient.out q) * g) ∂dq

def upperLieDirection (R : PrincipalMellin.ActualRecipe S η)
    (w : InfinitePlace F) (imaginary : Bool) : w.Completion :=
  if imaginary then
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm Complex.I
  else 1

def upperLieDerivative (R : PrincipalMellin.ActualRecipe S η)
    (w : InfinitePlace F) (imaginary : Bool) (f : Functions R) : Functions R := fun g =>
  deriv (fun t : ℝ => f (g * KPRationalAdelicSplitting.pglN F R.A.zeta12 R.A.primitive_zeta12
    (KPRationalAdelicSplitting.localAdele F (Sum.inl w)
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm (t : ℂ) *
        upperLieDirection R w imaginary)))) 0

inductive FlatOperation (R : PrincipalMellin.ActualRecipe S η)
    (K : Subgroup (Group R)) (seed : R.A.UnitQuotient → KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 K) :
    (ℂ → Functions R) → Prop
  | seed (v) : FlatOperation R K seed (seed v).val
  | add {f h} : FlatOperation R K seed f → FlatOperation R K seed h →
      FlatOperation R K seed (fun s => f s + h s)
  | smul (c : ℂ) {f} : FlatOperation R K seed f → FlatOperation R K seed (fun s => c • f s)
  | finite_translate (q : R.A.Sf)
      (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val)) {f} :
      FlatOperation R K seed f → FlatOperation R K seed (fun s =>
        KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
            (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) a)) (f s))
  | complex_derivative (w : InfinitePlace F) (imaginary : Bool) {f} :
      FlatOperation R K seed f → FlatOperation R K seed (fun s => upperLieDerivative R w imaginary (f s))

structure AdmissibleFlatSources (R : PrincipalMellin.ActualRecipe S η) where
  K : Subgroup (Group R)
  iwasawa : KPLiteralRaw.IwasawaCompact F R.A.zeta12 R.A.primitive_zeta12 K
  flat : R.A.UnitQuotient → KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 K
  finite_companions : Finite R.A.UnitQuotient
  level : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12
  common_level : ∀ v s g u, u ∈ KPGlobalTorusFunctionData.globalLevel
    F R.A.zeta12 R.A.primitive_zeta12 level → (flat v).val s (g * u) = (flat v).val s g
  ordinary : ∀ v s ε g,
    (flat v).val s (KPAdelicCoverRestrictedProduct.pglCentralInjection
      F R.A.zeta12 R.A.primitive_zeta12 ε * g) =
      (KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12 ε : ℂ) *
        (flat v).val s g
  exterior_spherical : ∀ v s (p : KPFinitePlace F), p ∉ R.A.Sf →
    ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
    k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
    ∀ g, (flat v).val s (g * KPAdelicCoverRestrictedProduct.scalarQuotient F
      R.A.zeta12 R.A.primitive_zeta12 (KPAdelicCoverRestrictedProduct.localInjection
        F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) = (flat v).val s g
  dq : Measure (KPAdditiveQuotient F)
  quotientHaar : dq.IsAddHaarMeasure
  probability : dq Set.univ = 1

structure Realization (R : PrincipalMellin.ActualRecipe S η)
    (Q : AdmissibleFlatSources R) where
  E : R.A.UnitQuotient → ℂ → C(Group R, ℂ)
  meromorphic : ∀ v g, MeromorphicOn (fun s => E v s g) KPContinuation.spectralDomain
  chamber : ∀ v s, (1 / 3 : ℝ) < s.re → ∀ g,
    E v s g = KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s g
  radius : ℝ
  radius_pos : 0 < radius
  disc_domain : Metric.ball (0 : ℂ) radius ⊆ KPContinuation.spectralDomain
  cleared : R.A.UnitQuotient → ℂ → Functions R
  clears : ∀ v s, s ∈ Metric.ball (0 : ℂ) radius → s ≠ 0 → cleared v s = s • (E v s : Functions R)
  smooth : ∀ v s, s ∈ Metric.ball (0 : ℂ) radius →
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 (cleared v s)
  common_cleared_level : ∀ v s, s ∈ Metric.ball (0 : ℂ) radius → ∀ g u,
    u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 Q.level →
      cleared v s (g * u) = cleared v s g
  analytic : ∀ v g, AnalyticOnNhd ℂ (fun s => cleared v s g) (Metric.ball (0 : ℂ) radius)
  coefficients : R.A.UnitQuotient → ℕ → Functions R
  coefficients_smooth : ∀ v n, KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 (coefficients v n)
  compact_smooth_taylor : ∀ v g (m : ℕ) (C : Set (KPGlobalResidualConstruction.ArchCoordinates F)),
    IsCompact C → C ⊆ KPGlobalResidualConstruction.archDomain F →
    ∀ r : ℝ, 0 < r → r < radius → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ M : ℕ, N ≤ M → ∀ s : ℂ, ‖s‖ ≤ r → ∀ x ∈ C,
      ‖iteratedFDeriv ℝ m (fun x =>
        cleared v s (g * KPGlobalResidualConstruction.archChart F R.A.zeta12 R.A.primitive_zeta12 x) -
        ∑ n ∈ Finset.range M, s ^ n * coefficients v n
          (g * KPGlobalResidualConstruction.archChart F R.A.zeta12 R.A.primitive_zeta12 x)) x‖ < ε
  automorphic : ∀ v, KPLiteralRaw.Automorphic F R.A.zeta12 R.A.primitive_zeta12 (cleared v 0)

namespace Realization
def theta {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient) : Functions R := T.cleared v 0
end Realization

structure Packet (R : PrincipalMellin.ActualRecipe S η) (Q : AdmissibleFlatSources R) where
  seed : R.A.UnitQuotient → KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 Q.K
  seed_spherical : ∀ v s (p : KPFinitePlace F), p ∉ R.A.Sf →
    ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
    k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
    ∀ g, (seed v).val s (g * KPAdelicCoverRestrictedProduct.scalarQuotient F
      R.A.zeta12 R.A.primitive_zeta12 (KPAdelicCoverRestrictedProduct.localInjection
        F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) = (seed v).val s g
  operations : ∀ v, FlatOperation R Q.K seed (Q.flat v).val
  v₀ : InfinitePlace F
  cutoff : ∀ p : R.A.Sf, Subgroup (p.val.adicCompletion F)ˣ
  cutoff_open : ∀ p, IsOpen (cutoff p : Set (p.val.adicCompletion F)ˣ)
  cutoff_compact : ∀ p, IsCompact (cutoff p : Set (p.val.adicCompletion F)ˣ)
  cutoff_sixth : ∀ p z, z ∈ cutoff p → ∃ t : (p.val.adicCompletion F)ˣ, t ^ 6 = z
  exponents : R.A.UnitQuotient → InfinitePlace F → ℤ
  first_root : ∀ v w, exponents v w = 1 ∨ exponents v w = -1
  branch : R.A.UnitQuotient → R.A.G →* ℂ
  branch_global : ∀ v y, branch v y =
    (R.A.correctionLS R.probe.correction.Λ R.probe.correction.G R.probe.correction.η_id y : ℂ) *
      R.σ ((R.A.H_S (R.A.diagonal (R.probe.unitReps.representative v).val) y : Fˣ) : F)
  branch_exact : ∀ v y, (∀ p : R.A.Sf, y.2 p ∈ cutoff p) → branch v y =
    ∏ w : InfinitePlace F,
      DHCubic.angular (InfinitePlace.Completion.extensionEmbedding w (y.1 w : w.Completion)) ^ exponents v w
  cutoff_kernel : ∀ v y, (∀ w, y.1 w = 1) →
    (∀ p : R.A.Sf, y.2 p ∈ cutoff p) → branch v y = 1

namespace Packet
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
def scale (_P : Packet R Q) (_w : InfinitePlace F) : ℝ := 4 * Real.pi
theorem scale_pos (P : Packet R Q) (w : InfinitePlace F) : 0 < P.scale w := by
  dsimp [scale]; positivity
def forwardProfile (P : Packet R Q) (v : R.A.UnitQuotient) (y : R.A.G) : ℂ :=
  (if ∀ p : R.A.Sf, y.2 p ∈ P.cutoff p then 1 else 0) *
    ∏ w : InfinitePlace F, ((‖(y.1 w : w.Completion)‖ ^ 2 : ℝ) : ℂ) *
      DHCubic.angular (InfinitePlace.Completion.extensionEmbedding w (y.1 w : w.Completion)) ^ P.exponents v w *
      (KThird (P.scale w * Real.sqrt (‖(y.1 w : w.Completion)‖ ^ 2)) : ℂ)
def positiveSheet (P : Packet R Q) (x : ThetaProfileHaarSheets.PositiveAxis) : ℝ := by
  letI : MeasurableSpace R.A.G1 := borel _
  exact MeasureTheory.integral R.probe.domain.measure (fun z : R.A.G1 =>
    let y := z.val * R.A.radialSection x.val x.property
    (if ∀ p : R.A.Sf, y.2 p ∈ P.cutoff p then 1 else 0) *
      ∏ w : InfinitePlace F, ‖(y.1 w : w.Completion)‖ ^ 2 *
        KThird (P.scale w * Real.sqrt (‖(y.1 w : w.Completion)‖ ^ 2)))
def A₀ (P : Packet R Q) : ℝ := ∏ w : InfinitePlace F, (4 / P.scale w ^ 2)

theorem A₀_pos (P : Packet R Q) : 0 < P.A₀ := by
  unfold A₀
  exact Finset.prod_pos (fun w _ => div_pos (by norm_num) (sq_pos_of_pos (P.scale_pos w)))

def C₀ (P : Packet R Q) : ℝ :=
  (∫ x : ThetaProfileHaarSheets.PositiveAxis, P.positiveSheet x ∂ThetaProfileHaarSheets.positiveHaar) /
    (Real.Gamma (5 / 6) * Real.Gamma (7 / 6)) ^ Fintype.card (InfinitePlace F)
def kernel (P : Packet R Q) (x : ℝ) : ℂ :=
  thetaProfileGaussianKernel P.C₀ P.A₀ (Fintype.card (InfinitePlace F)) x

theorem forwardProfile_one_ne_zero (P : Packet R Q) (v : R.A.UnitQuotient) :
    P.forwardProfile v 1 ≠ 0 := by
  unfold forwardProfile
  have hcut : ∀ p : R.A.Sf, (1 : R.A.G).2 p ∈ P.cutoff p := fun p => (P.cutoff p).one_mem
  rw [if_pos hcut]
  apply mul_ne_zero one_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro w _
  have he : InfinitePlace.Completion.extensionEmbedding w ((1 : R.A.G).1 w : w.Completion) = 1 := by simp
  have hn : ‖((1 : R.A.G).1 w : w.Completion)‖ = 1 := by simp
  rw [he, hn]
  simp only [one_pow, Real.sqrt_one, mul_one, Complex.ofReal_one]
  apply mul_ne_zero
  · apply mul_ne_zero one_ne_zero
    apply zpow_ne_zero
    simp [DHCubic.angular]
  · exact Complex.ofReal_ne_zero.mpr (KThird_pos _ (P.scale_pos w)).ne'
end Packet

namespace Realization
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
def sheetIntegrand (T : Realization R Q) (P : Packet R Q)
    (v : R.A.UnitQuotient) (κ : R.A.V) (y : R.A.G) : ℂ :=
  (if κ * (QuotientGroup.mk' R.A.sixthPowers y)⁻¹ ∈ R.probe.correction.B then 1 else 0) *
    (R.σ ((R.probe.correction.H κ (QuotientGroup.mk' R.A.sixthPowers y) : Fˣ) : F) ^ 2)⁻¹ *
    P.branch v y * fourier R Q.dq (T.theta v)
      (diagonal R y * KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12)
def sheet (T : Realization R Q) (P : Packet R Q)
    (v : R.A.UnitQuotient) (κ : R.A.V) (x : ThetaProfileHaarSheets.PositiveAxis) : ℂ := by
  letI : MeasurableSpace R.A.G1 := borel _
  exact MeasureTheory.integral R.probe.domain.measure (fun y : R.A.G1 =>
    T.sheetIntegrand P v κ (y.val * R.A.radialSection x.val x.property))
def H (T : Realization R Q) (P : Packet R Q) (v : R.A.UnitQuotient) (κ : R.A.V) (x : ℝ) : ℂ :=
  if hx : 0 < x then ∫ t : ThetaProfileHaarSheets.PositiveAxis,
    P.kernel t.val * T.sheet P v κ ⟨x / t.val, div_pos hx t.property⟩ ∂ThetaProfileHaarSheets.positiveHaar else 0
end Realization
end DedekindZetaZeroFree.MomentSources

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.SignedUniformizerTransport
section






noncomputable section
namespace DedekindZetaZeroFree.MomentSources
open scoped NumberField Classical
open NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
structure SignedUniformizerTransport (R : PrincipalMellin.ActualRecipe S η) where
  uniformizer : ∀ p : ThetaBranch.ExteriorPrime R.A, (p.val.adicCompletion F)ˣ
  uniformizer_norm : ∀ p, ‖(uniformizer p : p.val.adicCompletion F)‖ = (R.A.exteriorNorm (ThetaBranch.primeIdeal R.A p))⁻¹
  witnessPsi : ∀ p : ThetaBranch.ExteriorPrime R.A, AddChar (DHCubic.Residue F p.val) ℂ
  witnessPsi_trace : ∀ p (t : 𝓞 F), witnessPsi p (Ideal.Quotient.mk p.val.asIdeal t) =
    (ResidueTrace.localTraceCharacter p.val
      (algebraMap (𝓞 F) (p.val.adicCompletion F) t / (uniformizer p : p.val.adicCompletion F)) : ℂ)
  delta : ∀ p : ThetaBranch.ExteriorPrime R.A, (DHCubic.Residue F p.val)ˣ
  delta_actual : ∀ p (t : 𝓞 F), Ideal.Quotient.mk p.val.asIdeal t = (delta p : DHCubic.Residue F p.val) →
    ‖algebraMap (𝓞 F) (p.val.adicCompletion F) t +
      (uniformizer p : p.val.adicCompletion F) /
        algebraMap F (p.val.adicCompletion F)
          (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)‖ < 1
  signed_shift : ∀ p, Characters.psi R p = (witnessPsi p).mulShift (delta p)

end DedekindZetaZeroFree.MomentSources

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.AbsoluteSeriesRowDecay
section






namespace DedekindZetaZeroFree.MomentSources
noncomputable section
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]

theorem separated_summand_norm_summable
    (A : SArithmeticData F) (G : ThetaBranch.AllowedRecipe A)
    (U : ThetaBranch.UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ThetaBranch.ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x, ‖L x‖ = 1)
    (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (hH : RMSeparatedExpansion.FiniteProfileFamily A H)
    (u : A.UnitQuotient) (h d : A.Exterior) (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun i : RMSeparatedExpansion.Index A h =>
      ‖RMSeparatedExpansion.summand A G U σ ψ L (H u) i.1.val d i.2 Z‖) := by
  obtain ⟨K, hK, hbound⟩ :=
    RMParameterAbsorption.finiteProfileFamily_reciprocal_bound A H hH
  let W : RMParameterAbsorption.CompactMajorantIndex A h → ℝ := fun k =>
    A.exteriorNorm k.1.val.val ^ 2 * positiveRowWeight k.1.val 1 k.2.2
  let c : ℝ := K * A.exteriorNorm d ^ 2 / Z
  let e := RMParameterAbsorption.compactMajorantIndexMap A h
  have hW : Summable W := RMParameterAbsorption.compactWeightedMajorant_summable A h
  have he : Function.Injective e :=
    RMParameterAbsorption.compactMajorantIndexMap_injective A h
  have hs := (hW.comp_injective he).mul_left c
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro i
  have hi := RMParameterAbsorption.summand_positiveRowWeight_bound
    A G U σ ψ hψ L hL (H u) K hK (hbound u) i.1.val d i.2 Z hZ
  convert hi using 1 <;>
    dsimp [c, W, e, RMParameterAbsorption.compactMajorantIndexMap,
      RMSeparatedExpansion.activeSupport] <;> ring

end
end DedekindZetaZeroFree.MomentSources

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.RootAlignedPrincipalization
section






namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources

theorem root_aligned_recipe_exists {F : Type} [Field F] [NumberField F]
     (S : SArithmeticData F)
    (η : RayClassCharacter F S.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F S.modulus η) :
    ∃ R : PrincipalMellin.ActualRecipe S η, RootAligned R :=
  aligned_recipe_exists S η hη P
end DedekindZetaZeroFree.ThetaExpansion

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.ResidualLieWordSpan
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {Q : AdmissibleFlatSources R}

def regularResidualFunctions (R : PrincipalMellin.ActualRecipe S η) :
    Submodule ℂ (Functions R) where
  carrier := {f | Continuous f ∧
    (∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g) ∧
    ∀ ε g, f (KPAdelicCoverRestrictedProduct.pglCentralInjection
      F R.A.zeta12 R.A.primitive_zeta12 ε * g) =
      (KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12 ε : ℂ) * f g}
  zero_mem' := by exact ⟨continuous_const, by intros; rfl, by intros; simp⟩
  add_mem' := by
    rintro f h ⟨fc, fr, fo⟩ ⟨hc, hr, ho⟩
    exact ⟨fc.add hc, by intros; simp only [Pi.add_apply, fr, hr],
      by intros; simp only [Pi.add_apply, fo, ho, mul_add]⟩
  smul_mem' := by
    rintro c f ⟨fc, fr, fo⟩
    refine ⟨continuous_const.smul fc, ?_, ?_⟩
    · intros; simp only [Pi.smul_apply, fr]
    · intros; simp only [Pi.smul_apply, smul_eq_mul, fo]; ring

def hcHeckeSpan (T : Realization R Q) : Submodule ℂ (Functions R) :=
  Submodule.span ℂ {f | ∃ (v : R.A.UnitQuotient) (a : Group R)
    (word : List (Fin (AdelicRightLieWords.groupDimension F))),
    f = KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a
      (AdelicRightLieWords.actualRightWord
        F R.A.zeta12 R.A.primitive_zeta12 word (T.theta v))}

def sameResidueModule (T : Realization R Q) : Submodule ℂ (Functions R) :=
  hcHeckeSpan T ⊓ regularResidualFunctions R

end DedekindZetaZeroFree.MomentSources

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.LocalImageFactors
section






noncomputable section
namespace DedekindZetaZeroFree.MomentSources
open scoped NumberField Classical
open NumberField MeasureTheory ValuativeRel
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
structure LocalImageData (q : KPFinitePlace F) where
  inducing : KPLocalExceptionalConstruction.CanonicalFiniteInducingData F R.A.zeta12 R.A.primitive_zeta12 q
  haar : Measure (q.adicCompletion F)
  [haar_add : haar.IsAddHaarMeasure]
  haar_integer : haar ((valuation (q.adicCompletion F)).integer : Set (q.adicCompletion F)) = 1
attribute [instance] LocalImageData.haar_add
abbrev actualLocal (M : ∀ q, LocalImageData R q) : KPHilbert.Place F → Type
  | Sum.inl _ => KPGlobalResidualConstruction.complexCore
  | Sum.inr q => KPRankOneShellRepair.actualCanonicalImageModule F R.A.zeta12 R.A.primitive_zeta12
      q (M q).inducing (M q).inducing.polarization (M q).haar (M q).haar_integer
instance actualLocalAdd (M : ∀ q, LocalImageData R q)
    (p : KPHilbert.Place F) : AddCommGroup (actualLocal R M p) := by
  cases p with
  | inl w => exact inferInstanceAs (AddCommGroup KPGlobalResidualConstruction.complexCore)
  | inr q => exact inferInstance
instance actualLocalModule (M : ∀ q, LocalImageData R q)
    (p : KPHilbert.Place F) : Module ℂ (actualLocal R M p) := by
  cases p with
  | inl w => exact inferInstanceAs (Module ℂ KPGlobalResidualConstruction.complexCore)
  | inr q => exact inferInstance
end DedekindZetaZeroFree.MomentSources

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.CompactPeriod.QuotientDescent
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.CompactPeriod
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {Q : AdmissibleFlatSources R}

theorem cleared_rational (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius)
    (γ : Matrix.ProjGenLinGroup (Fin 2) F) (g : Group R) :
    T.cleared v s (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) =
      T.cleared v s g := by
  let a := KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g
  have hopen : IsOpen {z : ℂ | (1 : ℝ) / 3 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1 : ℂ) ∈ {z : ℂ | (1 : ℝ) / 3 < z.re} := by norm_num
  have hnear : (fun z => T.E v z a) =ᶠ[𝓝[≠] (1 : ℂ)] (fun z => T.E v z g) := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h1)] with z hz
    rw [T.chamber v z hz a, T.chamber v z hz g]
    exact KPLiteralExceptionalResidue.ResidueAutomorphy.eisenstein_rational
      F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) z hz γ g
  have htop : meromorphicOrderAt (fun z => T.E v z a - T.E v z g) 1 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hnear] with z hz
    exact sub_eq_zero.mpr hz
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) T.radius := Metric.mem_ball_self T.radius_pos
  have htop0 := ((T.meromorphic v a).sub (T.meromorphic v g)).meromorphicOrderAt_eq_top_of_isPreconnected
    KPContinuation.spectralDomain_isConnected.isPreconnected
    (KPContinuation.convergenceHalfPlane_subset_spectralDomain h1) (T.disc_domain hz) htop
  have hcleared : (fun z => T.cleared v z a) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => T.cleared v z g) := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop0,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) T.radius_pos), self_mem_nhdsWithin]
      with z he hz hz0
    have ha := congrFun (T.clears v z hz hz0) a
    have hb := congrFun (T.clears v z hz hz0) g
    simp only [Pi.smul_apply, smul_eq_mul] at ha hb
    change T.E v z a - T.E v z g = 0 at he
    rw [ha, hb, sub_eq_zero.mp he]
  have ha := T.analytic v a
  have hb := T.analytic v g
  have he := ((ha 0 hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hb 0 hz).continuousAt).mp hcleared
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball (0 : ℂ) T.radius).isPreconnected
    hz he hs

theorem cleared_integrand_mk (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) (x : KPAdeles F) (g : Group R) :
    T.cleared v s (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (Quotient.out (QuotientAddGroup.mk x : KPAdditiveQuotient F)) * g) =
    T.cleared v s (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_out_eq_add
    (AdeleRing.principalSubgroup (𝓞 F) F) x
  obtain ⟨t, ht⟩ := r.property
  rw [hr, ← ht, add_comm, KPGlobalTorusFunctionData.N_add, mul_assoc,
    ← KPLiteralExceptionalResidue.rationalLift_unipotent]
  exact cleared_rational T v s hs _ _

theorem cleared_integrand_continuous (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) (g : Group R) :
    Continuous (fun q : KPAdditiveQuotient F => T.cleared v s
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) := by
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  apply (QuotientAddGroup.isQuotientMap_mk
    (AdeleRing.principalSubgroup (𝓞 F) F)).continuous_iff.mpr
  simpa only [Function.comp_def, cleared_integrand_mk T v s hs, Pi.mul_apply] using
    (T.smooth v s hs).1.comp
      ((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
        F R.A.zeta12 R.A.primitive_zeta12).mul continuous_const)

theorem cleared_integrable (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) (g : Group R) :
    Integrable (fun q : KPAdditiveQuotient F => T.cleared v s
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) Q.dq := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  simpa using (cleared_integrand_continuous T v s hs g).continuousOn.integrableOn_compact'
    isCompact_univ MeasurableSet.univ

end DedekindZetaZeroFree.CompactPeriodAnalyticity.CompactPeriod

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSectors.CompactCutoffDifferentialBounds
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorMultiplier

open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContActualCotangentCountableShrinking KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContActualCotangentPieceHilbertSum
open KPContCotangentActualGenuineTwistIsotropy
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem continuous_labeledA_self :
    Continuous (labeledA (placeEquiv F ζ hζ) : KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) := by
  apply continuous_pi
  intro k
  exact (continuous_apply (placeEquiv F ζ hζ |>.symm k)).comp
    (CotangentLogCoframe.A (d F)).continuous
private theorem isOpen_omega (a : ActualChart (U := U) (H := H)) : IsOpen (omega a) :=
  a.domain_open.preimage continuous_labeledA_self
private theorem continuous_q (a : ActualChart (U := U) (H := H)) : Continuous (q a) := by
  have hp : Continuous (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)) :=
    continuous_quotient_mk'
  have hc : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative a.component)) := by
    have hh := (H.atlas U).components.continuous.comp (continuous_sigmaMk (i := a.component))
    simpa only [Function.comp_def, (H.atlas U).components_formula] using hh
  exact hc.comp (hp.comp continuous_labeledA_self)
private lemma q_coordinates (a : ActualChart (U := U) (H := H)) (y : a.domain) :
    q a (coordinates a y).val = a.toBase y := by
  have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    intro z; funext k; simp [labeledA, labeledAInv]
  simp only [ShrunkChart.toBase, KPContCotangentOverlapRationalBranches.q, coordinates]
  rw [hi]
 def zext (a : ActualChart (U := U) (H := H)) (f : omega a → ℂ) : KPContCotangentActualOverlap.M F → ℂ :=
  fun x => if hx : x ∈ omega a then f ⟨x, hx⟩ else 0

private theorem smooth_zext {a : ActualChart (U := U) (H := H)} {f : omega a → ℂ}
    (hf : SmoothOnLift a f) : ContDiffOn ℝ (⊤ : ℕ∞) (zext a f) (omega a) := by
  obtain ⟨g, hg, he⟩ := hf
  refine hg.congr (f₁ := zext a f) ?_
  intro x hx
  simpa [zext, hx] using (he ⟨x, hx⟩).symm

private theorem smooth_differential {a : ActualChart (U := U) (H := H)} {f : omega a → ℂ}
    (hf : SmoothOnLift a f) : SmoothOnLift a (fun x => CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (zext a f) x.val)) := by
  refine ⟨fun x => CotangentLogCoframe.j (d F)
    (HyperbolicChart.differential (d F) (zext a f) x), ?_, fun _ => rfl⟩
  rw [contDiffOn_piLp]
  rintro ⟨i, k⟩
  have hd := (smooth_zext hf).fderiv_of_isOpen (isOpen_omega a) (m := (⊤ : ℕ∞)) (by simp)
  have hcd (k : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞)
      (HyperbolicChart.coordinateDerivative (d F) i k (zext a f)) (omega a) :=
    hd.clm_apply contDiffOn_const
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : KPContCotangentActualOverlap.M F => (Real.exp (x (i, 2)) : ℂ)) (omega a) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.exp.contDiffOn)
  fin_cases k
  · simpa [CotangentLogCoframe.j, HyperbolicChart.differential] using hcd 2
  · simpa [CotangentLogCoframe.j, HyperbolicChart.differential] using hexp.mul (hcd 0)
  · simpa [CotangentLogCoframe.j, HyperbolicChart.differential] using hexp.mul (hcd 1)

private theorem differential_frame (f : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (k : Fin (d F) × Fin 3) :
    (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) k =
      fderiv ℝ f x (CotangentLogCoframe.H (d F) x
        (EuclideanSpace.basisFun _ ℝ k)) := by
  rcases k with ⟨i, k⟩
  fin_cases k
  · have hh : CotangentLogCoframe.H (d F) x (EuclideanSpace.basisFun _ ℝ (i, (0 : Fin 3))) =
        HyperbolicChart.coordinateVector (d F) i 2 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
    change (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) (i, (0 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H (d F) x
        (EuclideanSpace.basisFun _ ℝ (i, (0 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative]
  · have hh : CotangentLogCoframe.H (d F) x (EuclideanSpace.basisFun _ ℝ (i, (1 : Fin 3))) =
        Real.exp (x (i, 2)) • HyperbolicChart.coordinateVector (d F) i 0 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
      split_ifs with h <;> simp_all
    change (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) (i, (1 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H (d F) x
        (EuclideanSpace.basisFun _ ℝ (i, (1 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, RCLike.real_smul_eq_coe_mul]
  · have hh : CotangentLogCoframe.H (d F) x (EuclideanSpace.basisFun _ ℝ (i, (2 : Fin 3))) =
        Real.exp (x (i, 2)) • HyperbolicChart.coordinateVector (d F) i 1 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
      split_ifs with h <;> simp_all
    change (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) (i, (2 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H (d F) x
        (EuclideanSpace.basisFun _ ℝ (i, (2 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, RCLike.real_smul_eq_coe_mul]

private theorem differential_frame_sum (f : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (v : V F) :
    fderiv ℝ f x (CotangentLogCoframe.H (d F) x v) =
      ∑ k, (v k : ℂ) *
        (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) k := by
  conv_lhs => rw [← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun _ ℝ) v]
  simp only [EuclideanSpace.basisFun_repr, map_sum, map_smul, differential_frame,
    RCLike.real_smul_eq_coe_mul]
  rfl

private theorem differential_arrow_const {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) i}
    (e : Arrow a b) (c : ℂ) (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.domain)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (e.psi x))
    (he : (fun y => g (e.psi y)) =ᶠ[𝓝 x] c • f) :
    CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) g (e.psi x)) =
      c • KPContCotangentRealOrthogonalComplexification.operatorComplexification _ (Q e x)
        (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) := by
  have hψ : DifferentiableAt ℝ e.psi x :=
    ((smooth_metric e).1.differentiableOn (by simp) x hx).differentiableAt
      (e.isOpen_domain.mem_nhds hx)
  have hd : (fderiv ℝ g (e.psi x)).comp (fderiv ℝ e.psi x) = c • fderiv ℝ f x := by
    rw [← fderiv_comp x hg hψ]
    change fderiv ℝ (fun y => g (e.psi y)) x = _
    rw [he.fderiv_eq, fderiv_const_smul hf]
  ext k
  rw [differential_frame]
  let v := (KPContCotangentActualGenuineTwistIsotropy.q e x hx).symm
    (EuclideanSpace.basisFun _ ℝ k)
  have hh : fderiv ℝ e.psi x (CotangentLogCoframe.H (d F) x v) =
      CotangentLogCoframe.H (d F) (e.psi x) (EuclideanSpace.basisFun _ ℝ k) := by
    apply (CotangentLogCoframe.C (d F) (e.psi x)).injective
    change Q e x v = _
    change KPContCotangentActualGenuineTwistIsotropy.q e x hx v = _
    simp [v, CotangentLogCoframe.H]
  rw [← hh]
  have hdv := congrArg (fun A : KPContCotangentActualOverlap.M F →L[ℝ] ℂ => A (CotangentLogCoframe.H (d F) x v)) hd
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    differential_frame_sum] at hdv
  rw [hdv]
  change _ = c *
    (KPContCotangentRealOrthogonalComplexification.operatorComplexification _ (Q e x)
      (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x))) k
  rw [KPContCotangentRealOrthogonalComplexification.operatorComplexification_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hv : v l = Q e x (EuclideanSpace.basisFun _ ℝ l) k := by
    have hi := (KPContCotangentActualGenuineTwistIsotropy.q e x hx).inner_map_map
      v (EuclideanSpace.basisFun _ ℝ l)
    have hvq : KPContCotangentActualGenuineTwistIsotropy.q e x hx v =
        EuclideanSpace.basisFun _ ℝ k := by simp [v]
    rw [hvq] at hi
    change inner ℝ (EuclideanSpace.basisFun _ ℝ k)
      (Q e x (EuclideanSpace.basisFun _ ℝ l)) =
      inner ℝ v (EuclideanSpace.basisFun _ ℝ l) at hi
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      EuclideanSpace.basisFun_apply, Pi.single_apply] using hi.symm
  rw [hv]

private theorem smooth_ofReal {a : ActualChart (U := U) (H := H)} {f : omega a → ℝ}
    (hf : SmoothOnLift a f) : SmoothOnLift a (fun x => (f x : ℂ)) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn hg,
    fun x => by dsimp; rw [he x]⟩

private theorem differentiable_zext {a : ActualChart (U := U) (H := H)}
    {f : omega a → ℂ} (hf : SmoothOnLift a f) (x : omega a) :
    DifferentiableAt ℝ (zext a f) x.val :=
  ((smooth_zext hf).differentiableOn (by simp) x.val x.property).differentiableAt
    ((isOpen_omega a).mem_nhds x.property)

private theorem la (x : KPCuspGenuineMonodromy.SymmetricSpace F) :
    labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) x) = x := by
  funext k
  simp [labeledA, labeledAInv]
private theorem al (x : KPContCotangentActualOverlap.M F) :
    labeledAInv (placeEquiv F ζ hζ) (labeledA (placeEquiv F ζ hζ) x) = x := by
  simp [labeledA, labeledAInv]
 def coord (g : KPCuspArithmetic.PGL2 F) (x : KPContCotangentActualOverlap.M F) :=
  labeledAInv (placeEquiv F ζ hζ) (g • labeledA (placeEquiv F ζ hζ) x)
local notation "cmap" => coord (ζ:=ζ) (hζ:=hζ)

 theorem coord_continuous (g : KPCuspArithmetic.PGL2 F) : Continuous (coord (ζ:=ζ) (hζ:=hζ) g) := by
  apply (CotangentLogCoframe.A (d F)).symm.continuous.comp
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp ((KPCuspSiegel.continuous_action F g).comp (by
    apply continuous_pi
    intro k
    exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous))
 theorem chart_coord (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    coordinateMap (isotropyChart a) (targetChart a b h) g = cmap g.val := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  funext x
  simp [coordinateMap, isotropyChart, targetChart, ChartKind.representative, coord]
 theorem chart_omega (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) :
    (targetChart a b h).omega = (isotropyChart b).omega := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  rfl
 theorem omega_open (a : ShrunkChart F ζ hζ U R P H) : IsOpen (omega a) := by
  apply a.domain_open.preimage
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
 theorem omega_subset (a : ShrunkChart F ζ hζ U R P H) :
    omega a ⊆ (isotropyChart a).omega := by
  intro x hx
  exact a.closure_subset (subset_closure hx)
 def make (a b : ShrunkChart F ζ hζ U R P H) (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    ActualBranch a b := by
  let he := KPCuspGenuineMonodromy.finiteComparison_exists F ζ hζ U _ g
  let r := he.choose
  let u := he.choose_spec.choose
  have hu := he.choose_spec.choose_spec
  have ht : Set.MapsTo (coordinateMap (isotropyChart a) (targetChart a b h) g)
      (omega a ∩ cmap g.val ⁻¹' omega b) (isotropyChart b).omega := by
    rw [chart_coord a b h g]
    exact fun _ hx => omega_subset b hx.2
  exact {
    component_eq := h
    arrow := {
      gamma := g, root := r⁻¹, levelLift := u,
      finite_comparison := by simpa only [inv_inv] using hu
      domain := omega a ∩ cmap g.val ⁻¹' omega b
      isOpen_domain := (omega_open a).inter ((omega_open b).preimage (coord_continuous g.val))
      source := fun _ hx => omega_subset a hx.1
      target := by rw [chart_omega a b h]; exact ht }
    source_shrinking := fun _ hx => hx.1
    target_shrinking := by
      change Set.MapsTo (coordinateMap (isotropyChart a) (targetChart a b h) g)
        (omega a ∩ cmap g.val ⁻¹' omega b) (omega b)
      rw [chart_coord a b h g]
      exact fun _ hx => hx.2
    target_larger := ht }
private theorem q_coord (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component))
    (x : KPContCotangentActualOverlap.M F) : q b (cmap g.val x) = q a x := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i))
  simp only [coord, la]
  apply Quotient.sound
  exact ⟨g, rfl⟩

private theorem q_branch {a b : ActualChart (U := U) (H := H)} (e : ActualBranch a b)
    (x : KPContCotangentActualOverlap.M F) : q b (e.arrow.psi x) = q a x := by
  rw [show e.arrow.psi = cmap e.arrow.gamma.val from chart_coord a b e.component_eq e.arrow.gamma]
  exact q_coord a b e.component_eq e.arrow.gamma x

private theorem cutoff_norm_branch (η : RealSmoothCutoff F ζ hζ U R P H)
    {a b : ActualChart (U := U) (H := H)} (e : ActualBranch a b)
    (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.arrow.domain) :
    ‖cutoffDifferential η b ⟨e.arrow.psi x, e.target_shrinking hx⟩‖ =
      ‖cutoffDifferential η a ⟨x, e.source_shrinking hx⟩‖ := by
  have hu (a : ActualChart (U := U) (H := H)) : SmoothOnLift a (cutoffLift η a) :=
    smooth_ofReal (η.smooth a)
  have he : (fun y => zext b (cutoffLift η b) (e.arrow.psi y)) =ᶠ[𝓝 x]
      (1:ℂ) • zext a (cutoffLift η a) := by
    filter_upwards [e.arrow.isOpen_domain.mem_nhds hx] with y hy
    simp [zext, e.source_shrinking hy, e.target_shrinking hy,
      cutoffLift, q_branch e y]
  have hd := differential_arrow_const e.arrow 1
    (zext a (cutoffLift η a)) (zext b (cutoffLift η b)) x hx
    (differentiable_zext (hu a) ⟨x,e.source_shrinking hx⟩)
    (differentiable_zext (hu b) ⟨_,e.target_shrinking hx⟩) he
  rw [one_smul] at hd
  change ‖CotangentLogCoframe.j (d F)
    (HyperbolicChart.differential (d F) (zext b (cutoffLift η b)) (e.arrow.psi x))‖ = _
  rw [hd]
  exact (KPContCotangentRealOrthogonalComplexification.orthogonalComplexification _
    (KPContCotangentActualGenuineTwistIsotropy.q e.arrow x hx)).norm_map _

private theorem cutoff_norm_fiber (η : RealSmoothCutoff F ζ hζ U R P H)
    (a b : ActualChart (U := U) (H := H)) (x : omega a) (y : omega b)
    (hxy : q a x.val = q b y.val) :
    ‖cutoffDifferential η a x‖ = ‖cutoffDifferential η b y‖ := by
  have hc : a.component = b.component := by
    have he : (H.atlas U).components
        ⟨a.component, KPCuspSiegel.projection F _ (labeledA (placeEquiv F ζ hζ) x.val)⟩ =
      (H.atlas U).components
        ⟨b.component, KPCuspSiegel.projection F _ (labeledA (placeEquiv F ζ hζ) y.val)⟩ := by
      simpa only [(H.atlas U).components_formula, KPContCotangentOverlapRationalBranches.q] using hxy
    exact congrArg Sigma.fst ((H.atlas U).components.injective he)
  suffices he : ∃ (e : ActualBranch a b) (hx : x.val ∈ e.arrow.domain), e.arrow.psi x.val = y.val by
    obtain ⟨e,hx,he⟩ := he
    simpa [he] using (cutoff_norm_branch η e x.val hx).symm
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at hc
  subst j
  have hi : Function.Injective (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative i)) := by
    intro u v huv
    have he : (H.atlas U).components ⟨i,u⟩ = (H.atlas U).components ⟨i,v⟩ := by
      simpa only [(H.atlas U).components_formula] using huv
    exact eq_of_heq (Sigma.mk.inj ((H.atlas U).components.injective he)).2
  obtain ⟨g,hg⟩ := Quotient.exact (hi hxy)
  change g.val • labeledA (placeEquiv F ζ hζ) y.val = labeledA (placeEquiv F ζ hζ) x.val at hg
  let a : ActualChart (U := U) (H := H) := ⟨i,ca,oa,da,dao,dac,das,dai⟩
  let b : ActualChart (U := U) (H := H) := ⟨i,cb,ob,db,dbo,dbc,dbs,dbi⟩
  have he : cmap g.val⁻¹ x.val = y.val := by
    rw [coord, ← hg, inv_smul_smul, al]
  refine ⟨make a b rfl g⁻¹, ⟨x.property, ?_⟩, ?_⟩
  · change cmap (g⁻¹).val x.val ∈ omega b
    simpa only [Subgroup.coe_inv, he] using y.property
  · change coordinateMap (isotropyChart a) (targetChart a b rfl) g⁻¹ x.val = y.val
    rw [chart_coord, Subgroup.coe_inv, he]

private theorem cutoff_norm_continuous (η : RealSmoothCutoff F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) : Continuous (fun x : omega a => ‖cutoffDifferential η a x‖ ^ 2) := by
  obtain ⟨g,hg,he⟩ := smooth_differential (smooth_ofReal (η.smooth a))
  have h : (fun x : omega a => cutoffDifferential η a x) = (omega a).domRestrict g := by
    funext x; exact (he x).symm
  rw [show (fun x : omega a => ‖cutoffDifferential η a x‖ ^ 2) =
    (fun x : omega a => ‖g x.val‖ ^ 2) from congrArg (fun f => fun x => ‖f x‖ ^ 2) h]
  exact hg.continuousOn.restrict.norm.pow 2

private theorem exists_chart_point (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (a : ActualChart (U := U) (H := H)) (y : omega a), q a y.val = x := by
  obtain ⟨cov⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hx : x ∈ ⋃ n, (cov.chart n).baseDomain := by rw [cov.covers]; trivial
  obtain ⟨n,y,hy⟩ := Set.mem_iUnion.mp hx
  refine ⟨cov.chart n, coordinates (cov.chart n) y, ?_⟩
  change KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative (cov.chart n).component)
    (KPCuspSiegel.projection F _ (labeledA (placeEquiv F ζ hζ)
      (labeledAInv (placeEquiv F ζ hζ) y.val))) = x
  rw [la]; exact hy

private theorem continuous_iff_isQuotientMap {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {q : X → Y} (hq : IsQuotientMap q)
    (f : Y → Z) : Continuous f ↔ Continuous (f ∘ q) := by
  refine ⟨fun h => h.comp hq.continuous, fun h => ?_⟩
  exact Continuous.mk fun s hs => by
    rw [← hq.isOpen_preimage]
    exact h.isOpen_preimage s hs
private theorem continuous_of_all_lifts (f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hf : ∀ a : ActualChart (U := U) (H := H), Continuous (fun y : omega a => f (q a y.val))) :
    Continuous f := by
  obtain ⟨cover⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  refine continuous_of_cover_nhds (s := fun n => (cover.chart n).baseDomain) ?_ ?_
  · intro x
    have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact ⟨n, (cover.properties n).base_open.mem_nhds hn⟩
  · intro n
    let a := cover.chart n
    have hloc : Continuous ((fun z : a.baseDomain => f z.val) ∘ a.quotientMap) := by
      convert (hf a).comp (coordinates_continuous a) using 1
      funext y
      exact congrArg f (q_coordinates a y).symm
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_iff_isQuotientMap (cover.properties n).quotient _).mpr hloc
private theorem cutoff_continuous (η : RealSmoothCutoff F ζ hζ U R P H) : Continuous η.val := by
  apply continuous_of_all_lifts
  intro a
  obtain ⟨g,hg,he⟩ := η.smooth a
  convert hg.continuousOn.domRestrict using 1
  exact funext (fun y => (he y).symm)
private theorem cutoffDifferential_zero (η : RealSmoothCutoff F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (y : omega a)
    (hy : q a y.val ∉ tsupport η.val) : cutoffDifferential η a y = 0 := by
  have hz : η.val =ᶠ[𝓝 (q a y.val)] 0 := by
    filter_upwards [(isClosed_tsupport η.val).isOpen_compl.mem_nhds hy] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have hcomp := hz.comp_tendsto (continuous_q a).continuousAt
  have hext : liftExtension a (cutoffLift η a) =ᶠ[𝓝 y.val] 0 := by
    filter_upwards [hcomp, (isOpen_omega a).mem_nhds y.property] with x hx hmem
    have hh : η.val (q a x) = 0 := hx
    simp only [liftExtension, dite_eq_left hmem, cutoffLift, hh, Complex.ofReal_zero, Pi.zero_apply]
  ext ⟨i,k⟩
  fin_cases k <;> simp [cutoffDifferential, chartDifferential, CotangentLogCoframe.j,
    HyperbolicChart.differential, HyperbolicChart.coordinateDerivative, hext.fderiv_eq]

private theorem cutoffNorm_descends (η : RealSmoothCutoff F ζ hζ U R P H) :
    ∃ f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ, Continuous f ∧
      ∀ (a : ActualChart (U := U) (H := H)) (y : omega a),
        f (q a y.val) = ‖cutoffDifferential η a y‖ ^ 2 := by
  choose chart point hpoint using (exists_chart_point (R := R) (P := P) (H := H))
  let f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ := fun x => ‖cutoffDifferential η (chart x) (point x)‖ ^ 2
  have hf (a : ActualChart (U := U) (H := H)) (y : omega a) :
      f (q a y.val) = ‖cutoffDifferential η a y‖ ^ 2 := by
    dsimp only [f]
    rw [cutoff_norm_fiber η (chart (q a y.val)) a (point (q a y.val)) y (hpoint _)]
  refine ⟨f, ?_, hf⟩
  apply continuous_of_all_lifts
  intro a
  convert cutoff_norm_continuous η a using 1
  exact funext (hf a)

private theorem compactBounds (η : RealSmoothCutoff F ζ hζ U R P H) (hcompact : HasCompactSupport η.val) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ (∀ x, |η.val x| ≤ B) ∧
      ∀ (a : ActualChart (U := U) (H := H)) (y : omega a), ‖cutoffDifferential η a y‖ ≤ D := by
  obtain ⟨f,hf,hchart⟩ := cutoffNorm_descends η
  have hsupport : tsupport f ⊆ tsupport η.val := by
    apply closure_minimal ?_ (isClosed_tsupport η.val)
    intro x hx
    by_contra hn
    obtain ⟨a,y,hy⟩ := exists_chart_point (R := R) (P := P) (H := H) x
    have hd := cutoffDifferential_zero η a y (hy ▸ hn)
    have hz : f x = 0 := by rw [← hy, hchart,hd,norm_zero,zero_pow (by decide)]
    exact hx hz
  have hcompactf : HasCompactSupport f :=
    hcompact.of_isClosed_subset (isClosed_tsupport f) hsupport
  obtain ⟨B,hB⟩ := hcompact.isCompact.exists_bound_of_continuousOn (cutoff_continuous η).continuousOn
  obtain ⟨D,hD⟩ := hcompactf.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, Real.sqrt (max D 0), le_max_right _ _, Real.sqrt_nonneg _, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport η.val
    · have hh : |η.val x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x hx
      exact hh.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]
      exact le_max_right _ _
  · intro a y
    have hnonneg : 0 ≤ f (q a y.val) := by rw [hchart]; positivity
    have hs : f (q a y.val) ≤ max D 0 := by
      by_cases hx : q a y.val ∈ tsupport f
      · have hh : |f (q a y.val)| ≤ D := by simpa only [Real.norm_eq_abs] using hD _ hx
        exact (le_abs_self _).trans (hh.trans (le_max_left _ _))
      · rw [image_eq_zero_of_notMem_tsupport hx]; exact le_max_right _ _
    rw [hchart] at hs
    exact (Real.le_sqrt (norm_nonneg _) (le_max_right _ _)).mpr hs

theorem compactCutoff_bounds
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (η : KPContActualSectorTestDifferentialDescent.RealSmoothCutoff F ζ hζ U R P H)
    (hcompact : HasCompactSupport η.val) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ (∀ x, |η.val x| ≤ B) ∧
      ∀ (a : KPContActualSectorSmoothTestModules.ActualChart (U := U) (H := H))
        (y : KPContCotangentOverlapRationalBranches.omega a),
        ‖KPContActualSectorTestDifferentialDescent.cutoffDifferential η a y‖ ≤ D := by
  exact compactBounds η hcompact

end DedekindZetaZeroFree.KPContActualSectorMultiplier

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSector.WeakGradientLocalization
section










noncomputable section
open scoped Classical NumberField ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorFormWeakLocalization

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContActualCotangentMeasurableFamilies KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContActualCotangentChartRestriction
open KPContActualSectorChartEquivariantInputs KPContSectorLineL2Isometry
open KPContLocalNorm
open KPContActualCotangentCountableShrinking KPContActualCotangentPieceHilbertSum

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

def coordinateDomain (a : ActualChart (U := U) (H := H)) : Set (Space (3 * d F)) :=
  (baseReindex (F := F)).symm ⁻¹' omega a

def InteriorBall (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F)) : Prop :=
  IsCompact (closure B.carrier) ∧ closure B.carrier ⊆ coordinateDomain a

private theorem base_direction (j : Fin (3*d F)) :
    (baseReindex (F:=F)).symm (EuclideanSpace.single j 1) =
      HyperbolicChart.coordinateVector (d F) ((coefficientIndex (F:=F)).symm j).1
        ((coefficientIndex (F:=F)).symm j).2 := by
  ext ik
  simp only [baseReindex, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.symm_symm, HyperbolicChart.coordinateVector,
    WithLp.ofLp_toLp]
  simp [PiLp.single_apply, Pi.single_apply, ← Equiv.apply_eq_iff_eq_symm_apply]
private theorem decoder_differential (a : ActualChart (U:=U) (H:=H)) (f : omega a → ℂ)
    (x : Space (3*d F)) (hx : x ∈ coordinateDomain a) (j : Fin (3*d F)) :
    (let p := (baseReindex (F:=F)).symm x
     let ik := (coefficientIndex (F:=F)).symm j
     let v := chartDifferential a f ⟨p,hx⟩
     ![(Real.exp (-p (ik.1,2)):ℂ) * v (ik.1,1),
       (Real.exp (-p (ik.1,2)):ℂ) * v (ik.1,2), v (ik.1,0)] ik.2) =
    HyperbolicChart.coordinateDerivative (d F) ((coefficientIndex (F:=F)).symm j).1
      ((coefficientIndex (F:=F)).symm j).2 (liftExtension a f) ((baseReindex (F:=F)).symm x) := by
  generalize hi : (coefficientIndex (F:=F)).symm j = ik
  obtain ⟨i,k⟩ := ik
  fin_cases k <;> simp [chartDifferential, CotangentLogCoframe.j_apply,
    HyperbolicChart.differential, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    ← Complex.exp_add]

private theorem flattened_differential (a : ActualChart (U := U) (H := H))
    (f : omega a → ℂ) (x : Space (3 * d F)) (hx : x ∈ coordinateDomain a)
    (hf : DifferentiableAt ℝ (liftExtension a f) ((baseReindex (F := F)).symm x))
    (j : Fin (3 * d F)) :
    fderiv ℝ (fun y => liftExtension a f ((baseReindex (F := F)).symm y)) x
      (EuclideanSpace.single j 1) =
    HyperbolicChart.coordinateDerivative (d F) ((coefficientIndex (F := F)).symm j).1
      ((coefficientIndex (F := F)).symm j).2 (liftExtension a f)
        ((baseReindex (F := F)).symm x) := by
  have hd := hf.hasFDerivAt.comp x
    ((baseReindex (F := F)).symm.toContinuousLinearEquiv.hasFDerivAt)
  change HasFDerivAt (fun y => liftExtension a f ((baseReindex (F := F)).symm y)) _ x at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  rw [base_direction]
  rfl

private theorem coordinateDomain_isOpen (a : ActualChart (U := U) (H := H)) :
    IsOpen (coordinateDomain a) := by
  change IsOpen ((toActual (F := F) (ζ := ζ) (hζ := hζ)) ⁻¹' a.domain)
  apply a.domain_open.preimage
  unfold toActual labeledA
  fun_prop

private theorem smooth_liftExtension (a : ActualChart (U := U) (H := H))
    (f : omega a → ℂ) (hf : SmoothOnLift a f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (liftExtension a f) (omega a) := by
  obtain ⟨g, hg, he⟩ := hf
  apply hg.congr
  intro x hx
  simpa only [liftExtension, dif_pos hx] using (he ⟨x, hx⟩).symm

private theorem smooth_flattened (a : ActualChart (U := U) (H := H))
    (f : omega a → ℂ) (hf : SmoothOnLift a f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => liftExtension a f ((baseReindex (F := F)).symm x))
      (coordinateDomain a) :=
  (smooth_liftExtension a f hf).comp (baseReindex (F := F)).symm.contDiff.contDiffOn
    (fun _ hx => hx)

private theorem smooth_coordinate_sobolev (a : ActualChart (U := U) (H := H))
    (B : LocalBall (3 * d F)) (hB : InteriorBall a B)
    (f : omega a → ℂ) (hf : SmoothOnLift a f) :
    ∃ h : IntegerSobolev B 1, ∀ α,
      (fun x => h.derivatives α x) =ᵐ[volume.restrict B.carrier]
        coordinateDerivative α (fun x => liftExtension a f ((baseReindex (F := F)).symm x)) := by
  let u := fun x => liftExtension a f ((baseReindex (F := F)).symm x)
  have hu := smooth_flattened a f hf
  have hclosed : Metric.closedBall B.center B.radius ⊆ coordinateDomain a := by
    rw [← closure_ball B.center (ne_of_gt B.radius_pos)]
    exact hB.2
  have hL2 := fun α : MultiIndex (3 * d F) 1 =>
    KPContLocalEnergy.SobolevEnergyEstimates.coordinateDerivative_memLp_of_closedBall B
      (coordinateDomain_isOpen a) hclosed hu α
  obtain ⟨h, hh⟩ := smooth_has_integerSobolev_data B u
    (hu.mono (subset_closure.trans hB.2)) hL2
  exact ⟨h, fun α => (hh α).symm ▸ (hL2 α).coeFn_toLp⟩

def scalarCoordinate (s : BorelL2Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : Space (3 * d F)) : ℂ :=
  liftExtension a (sectionFields s.val a) ((baseReindex (F := F)).symm x)

def covariantCoordinate (W : Family (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (x : Space (3 * d F))
    (j : Fin (3 * d F)) : ℂ :=
  let p := (baseReindex (F := F)).symm x
  let ik := (coefficientIndex (F := F)).symm j
  let v := liftExtension a (coefficient W a) p
  ![(Real.exp (-p (ik.1, 2)) : ℂ) * v (ik.1, 1),
    (Real.exp (-p (ik.1, 2)) : ℂ) * v (ik.1, 2), v (ik.1, 0)] ik.2

def zeroIndex (n : ℕ) : MultiIndex n 1 := ⟨fun _ => 0, by simp⟩

def WeakChartData (s : BorelL2Sections F ζ hζ U R P H)
    (W : Family (U := U) (H := H)) : Prop :=
  ∀ (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F)),
    InteriorBall a B → ∀ ε : rootsOfUnity 3 F,
    ∃ h : IntegerSobolev B 1,
      (fun x => h.derivatives (zeroIndex (3 * d F)) x) =ᵐ[volume.restrict B.carrier]
        (fun x => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * scalarCoordinate s a x) ∧
      ∀ (α : MultiIndex (3 * d F) 1) (j : Fin (3 * d F)), (α.val j).val = 1 →
        (fun x => h.derivatives α x) =ᵐ[volume.restrict B.carrier]
          (fun x => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
            covariantCoordinate W a x j)

def ActualWeakH1Loc (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) : Prop :=
  ∃ (s : BorelL2Sections F ζ hζ U R P H) (W : Family (U := U) (H := H)),
    sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s ∧ WeakChartData s W

def IsActualWeakGradient (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (v : KPContActualSectorCotangentL2.V F ζ hζ U R P H) : Prop :=
  ∃ (s : BorelL2Sections F ζ hζ U R P H) (r : SquareFiniteFamily (U := U) (H := H)),
    sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s ∧
    KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r = v ∧ WeakChartData s r.val

 def firstIndex {n : ℕ} (j : Fin n) : MultiIndex n 1 :=
  ⟨Pi.single j 1, by simp [Pi.single_apply, apply_ite Fin.val]⟩

private theorem firstIndex_eq_raw {n : ℕ} (j : Fin n) :
    firstIndex j = KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j := by
  apply Subtype.ext
  funext k
  simp only [firstIndex, KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex, Pi.single_apply]

private theorem firstIndex_directions {n : ℕ} (j : Fin n) : (firstIndex j).directions = [j] := by
  rw [firstIndex_eq_raw]
  exact KPContLocalEnergy.SobolevEnergyEstimates.firstIndex_directions j

private theorem index_one_eq_first {n : ℕ} (α : MultiIndex n 1) (j : Fin n)
    (hj : (α.val j).val = 1) : α = firstIndex j := by
  have hs := Finset.sum_le_one_iff.mp α.property
  apply Subtype.ext
  funext k
  apply Fin.ext
  by_cases hkj : k = j
  · subst k
    simpa [firstIndex] using hj
  · have hk : (α.val k).val = 0 := by
      by_contra hk
      exact hkj (hs k j (Finset.mem_univ _) (Finset.mem_univ _) hk (by omega)).1
    simpa [firstIndex, Pi.single_apply, hkj] using hk

private theorem test_smooth_local_data (f : S_U F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F)) (hB : InteriorBall a B) :
    ∃ h : IntegerSobolev B 1,
      (fun x => h.derivatives (zeroIndex (3 * d F)) x) =ᵐ[volume.restrict B.carrier]
        (fun x => liftExtension a (f.val a) ((baseReindex (F := F)).symm x)) ∧
      ∀ (α : MultiIndex (3 * d F) 1) (j : Fin (3 * d F)), (α.val j).val = 1 →
        (fun x => h.derivatives α x) =ᵐ[volume.restrict B.carrier]
          (fun x => covariantCoordinate (D_U f).val a x j) := by
  obtain ⟨h, hh⟩ := smooth_coordinate_sobolev a B hB (f.val a) (f.property.1 a)
  refine ⟨h, ?_, ?_⟩
  · change (fun x => h.derivatives (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex (3 * d F) 1) x) =ᵐ[_] _
    simpa only [KPContLocalEnergy.SobolevEnergyEstimates.coordinateDerivative_zeroIndex] using
      hh (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex (3 * d F) 1)
  · intro α j hj
    have heq := index_one_eq_first α j hj
    rw [heq]
    apply (hh (firstIndex j)).trans
    filter_upwards [ae_restrict_mem B.toOpens.isOpen.measurableSet] with x hx
    have hx' : x ∈ coordinateDomain a := hB.2 (subset_closure hx)
    have hp := (smooth_liftExtension a (f.val a) (f.property.1 a)).differentiableOn
      (by simp) ((baseReindex (F := F)).symm x) hx'
    have hopen : IsOpen (omega a) := by
      change IsOpen (labeledA (KPContCotangentActualOverlap.placeEquiv F ζ hζ) ⁻¹' a.domain)
      apply a.domain_open.preimage
      unfold labeledA
      fun_prop
    have hp' := hp.differentiableAt (hopen.mem_nhds hx')
    rw [coordinateDerivative, firstIndex_directions]
    change fderiv ℝ (fun y => liftExtension a (f.val a) ((baseReindex (F := F)).symm y)) x
      (EuclideanSpace.single j 1) = _
    rw [flattened_differential a (f.val a) x hx' hp' j]
    have hdecoder := decoder_differential a (f.val a) x hx' j
    unfold covariantCoordinate
    have hxomega : (baseReindex (F := F)).symm x ∈ omega a := hx'
    simp only [liftExtension, dif_pos hxomega]
    exact hdecoder.symm

private theorem scalarBall_test (a : ActualChart (U := U) (H := H))
    (B : LocalBall (3 * d F)) (hB : InteriorBall a B) (f : S_U F ζ hζ U R P H) :
    (fun x => KPContActualSectorBallRestriction.scalarBall a B hB
      (KPContActualSectorTestEmbeddings.iota f) x) =ᵐ[volume.restrict B.carrier]
        (fun x => liftExtension a (f.val a) ((baseReindex (F := F)).symm x)) := by
  have hspec := (Classical.choose_spec (scalar_gluing f)).1
  have hcont : Continuous (scalarCovered f).val := by
    exact (continuous_iff F ζ hζ U R P H (scalarSections f)).mp
      (fun i => (hspec.1 i).continuous)
  let b : BorelL2Scalars F ζ hζ U R := ⟨scalarCovered f, hcont.measurable,
    KPContActualSectorTestEmbeddings.scalar_memLp f⟩
  have hb := sectorLineIsometry_representative F ζ hζ U R P H
    (KPContActualSectorTestEmbeddings.iota f) b (by rfl)
  have hae := KPContActualSectorBallRestriction.scalarBall_ae a B hB _
    (borelS F ζ hζ U R P H b) hb
  have hval : (borelS F ζ hζ U R P H b).val = scalarSections f := by
    change KPContSectorScalarLineAlgebra.S F ζ hζ U R P H (scalarCovered f) = _
    change KPContSectorScalarLineAlgebra.S F ζ hζ U R P H
      ((KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).symm (scalarSections f)) = _
    exact (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply _
  have hfields : sectionFields (scalarSections f) = f.val := hspec.2.2
  simpa only [KPContActualSectorCoordinateNullEquivalence.scalar, hval, hfields] using hae

private theorem index_cases {n : ℕ} (α : MultiIndex n 1) :
    α = zeroIndex n ∨ ∃ j, α = firstIndex j := by
  by_cases hz : ∀ j, (α.val j).val = 0
  · left
    apply Subtype.ext
    funext j
    exact Fin.ext (hz j)
  · obtain ⟨j, hj⟩ := not_forall.mp hz
    have hj1 : (α.val j).val = 1 := by
      have := (α.val j).isLt
      omega
    exact Or.inr ⟨j, index_one_eq_first α j hj1⟩

private theorem first_ne_zero {n : ℕ} (j : Fin n) : firstIndex j ≠ zeroIndex n := by
  intro he
  have h := congrArg (fun α : MultiIndex n 1 => (α.val j).val) he
  simp [firstIndex, zeroIndex] at h

private theorem first_injective {n : ℕ} : Function.Injective (firstIndex (n := n)) := by
  intro i j hij
  by_contra h
  have he := congrArg (fun α : MultiIndex n 1 => (α.val i).val) hij
  simp [firstIndex, Pi.single_apply, h] at he

 def ballDerivative (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F))
    (hB : InteriorBall a B) (α : MultiIndex (3 * d F) 1) :
    (KPContSectorClosedLpSubspace.H F ζ hζ R U × KPContActualSectorCotangentL2.V F ζ hζ U R P H)
      →L[ℂ] BallL2 B :=
  if h : ∃ j, α = firstIndex j then
    (KPContActualSectorBallRestriction.coordinateBall a B hB h.choose).comp
      (ContinuousLinearMap.snd ℂ _ _) else
    (KPContActualSectorBallRestriction.scalarBall a B hB).comp
      (ContinuousLinearMap.fst ℂ _ _)

private theorem ballDerivative_zero (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F))
    (hB : InteriorBall a B) (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (v : KPContActualSectorCotangentL2.V F ζ hζ U R P H) :
    ballDerivative a B hB (zeroIndex (3 * d F)) (u,v) =
      KPContActualSectorBallRestriction.scalarBall a B hB u := by
  have hn : ¬∃ j, zeroIndex (3 * d F) = firstIndex j := by
    rintro ⟨j,hj⟩
    exact first_ne_zero j hj.symm
  simp [ballDerivative, hn]

private theorem ballDerivative_first (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F))
    (hB : InteriorBall a B) (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (v : KPContActualSectorCotangentL2.V F ζ hζ U R P H) (j : Fin (3 * d F)) :
    ballDerivative a B hB (firstIndex j) (u,v) =
      KPContActualSectorBallRestriction.coordinateBall a B hB j v := by
  have he : ∃ i, firstIndex j = firstIndex i := ⟨j,rfl⟩
  simp only [ballDerivative, dif_pos he, ContinuousLinearMap.comp_apply]
  rw [← first_injective he.choose_spec]
  rfl

 theorem ballDerivative_test_weak (a : ActualChart (U := U) (H := H))
    (B : LocalBall (3 * d F)) (hB : InteriorBall a B) (f : S_U F ζ hζ U R P H)
    (α : MultiIndex (3 * d F) 1) :
    IsWeakDerivative B α
      (ballDerivative a B hB (zeroIndex (3 * d F))
        (KPContActualSectorTestEmbeddings.iota f, KPContActualSectorTestEmbeddings.j (D_U f)))
      (ballDerivative a B hB α
        (KPContActualSectorTestEmbeddings.iota f, KPContActualSectorTestEmbeddings.j (D_U f))) := by
  obtain ⟨h, hh0, hh1⟩ := test_smooth_local_data f a B hB
  have h0 : h.derivatives (zeroIndex (3 * d F)) =
      ballDerivative a B hB (zeroIndex (3 * d F))
        (KPContActualSectorTestEmbeddings.iota f, KPContActualSectorTestEmbeddings.j (D_U f)) := by
    rw [ballDerivative_zero]
    apply Lp.ext
    exact hh0.trans (scalarBall_test a B hB f).symm
  have ha : h.derivatives α = ballDerivative a B hB α
      (KPContActualSectorTestEmbeddings.iota f, KPContActualSectorTestEmbeddings.j (D_U f)) := by
    rcases index_cases α with rfl | ⟨j,rfl⟩
    · exact h0
    · rw [ballDerivative_first]
      apply Lp.ext
      exact (hh1 _ j (by simp [firstIndex])).trans
        (KPContActualSectorBallRestriction.coordinateBall_ae a B hB j _
          (KPContActualSectorTestEmbeddings.cotangentSquareFamily (D_U f)) rfl).symm
  have hw := h.weak_derivatives α
  change IsWeakDerivative B α (h.derivatives (zeroIndex (3 * d F))) (h.derivatives α) at hw
  rwa [h0, ha] at hw

private theorem base_point (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (a : ActualChart (U := U) (H := H)) (y : omega a), q a y.val = x := by
  let C := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  have hx : x ∈ ⋃ n, (C.chart n).baseDomain := by rw [C.covers]; trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨y, hy⟩ := hn
  refine ⟨C.chart n, coordinates (C.chart n) y, ?_⟩
  have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    intro z; funext k; simp [labeledA, labeledAInv]
  rw [← hy]
  simp only [q, coordinates, ShrunkChart.toBase]
  rw [hi]

private theorem masked_norm_sq (W W' : Family (U := U) (H := H)) (i : Fin (d F))
    (hW : ∀ (a : ActualChart (U := U) (H := H)) (x : omega a) (j : Fin (d F)) (k : Fin 3),
      coefficient W' a x (j,k) = if j=i then coefficient W a x (j,k) else 0)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    ‖coefficient W' a x‖ ^ 2 = ∑ k : Fin 3, ‖coefficient W a x (i,k)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [hW, apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_irrel]
  simp

private theorem descent_of_projection (W W' : Family (U := U) (H := H)) (i : Fin (d F))
    (hW : ∀ (a : ActualChart (U := U) (H := H)) (x : omega a) (j : Fin (d F)) (k : Fin 3),
      coefficient W' a x (j,k) = if j=i then coefficient W a x (j,k) else 0) :
    ∃! f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ,
      Measurable f ∧ ∀ (a : ActualChart (U := U) (H := H)) (x : omega a),
        f (q a x.val) = ∑ k : Fin 3, ‖coefficient W a x (i, k)‖ ^ 2 := by
  refine ⟨fun x => (normSquare W' x : ℝ), ⟨(measurable_normSquare W').coe_nnreal_real, ?_⟩, ?_⟩
  · intro a x
    change (normSquare W' (q a x.val) : ℝ) = _
    rw [normSquare_chart]
    exact masked_norm_sq W W' i hW a x
  · intro f hf
    funext x
    obtain ⟨a, y, hy⟩ := base_point x
    rw [← hy, hf.2 a y, normSquare_chart]
    exact (masked_norm_sq W W' i hW a y).symm

theorem placeSquare_descends (W : Family (U := U) (H := H)) (i : Fin (d F)) :
    ∃! f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ,
      Measurable f ∧ ∀ (a : ActualChart (U := U) (H := H)) (x : omega a),
        f (q a x.val) = ∑ k : Fin 3, ‖coefficient W a x (i, k)‖ ^ 2 := by
  exact descent_of_projection W (KPContActualCotangentPlaceProjection.project i W) i
    (KPContActualCotangentPlaceProjection.coefficient_project i W)

def placeSquare (W : Family (U := U) (H := H)) (i : Fin (d F)) :
    KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ := Classical.choose (placeSquare_descends W i)

private theorem place_square_nonneg (W : Family (U:=U) (H:=H)) (i : Fin (d F)) (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) : 0 ≤ placeSquare W i x := by
  obtain ⟨a,y,hy⟩ := base_point x
  rw [← hy, show placeSquare W i (q a y.val) = ∑ k : Fin 3, ‖coefficient W a y (i,k)‖ ^ 2 from
    (Classical.choose_spec (placeSquare_descends W i)).1.2 a y]
  positivity
private theorem place_square_sum (W : Family (U:=U) (H:=H)) (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    (∑ i, placeSquare W i x) = (normSquare W x : ℝ) := by
  obtain ⟨a,y,hy⟩ := base_point x
  rw [← hy, normSquare_chart]
  change _ = ‖coefficient W a y‖ ^ 2
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  exact (Classical.choose_spec (placeSquare_descends W i)).1.2 a y
private theorem place_square_integrable (r : SquareFiniteFamily (U:=U) (H:=H)) (i : Fin (d F)) :
    Integrable (placeSquare r.val i) (KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
  apply (KPContActualCotangentIntrinsicHilbertIntegral.integrable_normSquare r).mono_nonneg
    ((Classical.choose_spec (placeSquare_descends r.val i)).1.1.aestronglyMeasurable)
    (Filter.Eventually.of_forall (place_square_nonneg r.val i))
  apply Filter.Eventually.of_forall
  intro x
  rw [← place_square_sum]
  exact Finset.single_le_sum (fun j hj => place_square_nonneg r.val j x) (Finset.mem_univ i)

 def iteratedDerivativeTest {n : ℕ} {B : LocalBall n}
    (l : List (Fin n)) (φ : TestFunction B.toOpens ℂ ⊤) :
    TestFunction B.toOpens ℂ ⊤ :=
  match l with
  | [] => φ
  | i :: l => TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1)
      (iteratedDerivativeTest l φ)

private theorem iteratedDerivativeTest_apply {n : ℕ} {B : LocalBall n}
    (l : List (Fin n)) (φ : TestFunction B.toOpens ℂ ⊤) :
    (fun x => iteratedDerivativeTest l φ x) = coordinateDerivativeList l (fun x => φ x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [iteratedDerivativeTest, coordinateDerivativeList]
    rw [TestFunction.lineDerivCLM_eq_fderivCLM]
    rw [TestFunction.fderivCLM_apply_of_le _ (by simp)]
    change fderiv ℝ (fun y => iteratedDerivativeTest l φ y) x _ = _
    rw [ih]

 def pairTest {n : ℕ} (B : LocalBall n) (φ : TestFunction B.toOpens ℂ ⊤) :
    BallL2 B →L[ℂ] ℂ :=
  ((ContinuousLinearMap.mul ℂ ℂ).lpPairing (volume.restrict B.carrier) 2 2).flip
    ((φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).toLp φ)
private theorem pairTest_eq {n : ℕ} (B : LocalBall n) (φ : TestFunction B.toOpens ℂ ⊤)
    (u : BallL2 B) : pairTest B φ u = ∫ x in B.carrier, u x * φ x := by
  rw [pairTest, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).coeFn_toLp]
    with x hx
  simp only [ContinuousLinearMap.mul_apply', hx]

private theorem weakDerivative_isClosed {n k : ℕ} (B : LocalBall n) (α : MultiIndex n k) :
    IsClosed {uv : BallL2 B × BallL2 B | IsWeakDerivative B α uv.1 uv.2} := by
  have heq : {uv : BallL2 B × BallL2 B | IsWeakDerivative B α uv.1 uv.2} =
      ⋂ φ : TestFunction B.toOpens ℂ ⊤,
        {uv | pairTest B (iteratedDerivativeTest α.directions φ) uv.1 =
          (-1 : ℂ) ^ α.degree * pairTest B φ uv.2} := by
    ext uv
    simp only [Set.mem_setOf_eq, Set.mem_iInter, IsWeakDerivative, pairTest_eq,
      iteratedDerivativeTest_apply, coordinateDerivative]
  rw [heq]
  apply isClosed_iInter
  intro φ
  exact isClosed_eq ((pairTest B _).continuous.comp continuous_fst)
    (continuous_const.mul ((pairTest B φ).continuous.comp continuous_snd))

 theorem weakDerivative_of_tendsto {n k : ℕ} (B : LocalBall n) (α : MultiIndex n k)
    (us ds : ℕ → BallL2 B) (u d : BallL2 B)
    (hu : Filter.Tendsto us Filter.atTop (𝓝 u))
    (hd : Filter.Tendsto ds Filter.atTop (𝓝 d))
    (hweak : ∀ m, IsWeakDerivative B α (us m) (ds m)) :
    IsWeakDerivative B α u d := by
  exact (weakDerivative_isClosed B α).mem_of_tendsto (hu.prodMk_nhds hd)
    (Filter.Eventually.of_forall hweak)

private theorem lp_mul_test_integrable {n : ℕ} {B : LocalBall n}
    (u : BallL2 B) (φ : TestFunction B.toOpens ℂ ⊤) :
    Integrable (fun x => u x * φ x) (volume.restrict B.carrier) :=
  (Lp.memLp u).integrable_mul
    (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)

private theorem lp_mul_derivative_test_integrable {n k : ℕ} {B : LocalBall n}
    (u : BallL2 B) (α : MultiIndex n k) (φ : TestFunction B.toOpens ℂ ⊤) :
    Integrable (fun x => u x * coordinateDerivative α (fun x => φ x) x)
      (volume.restrict B.carrier) := by
  simpa only [iteratedDerivativeTest_apply, coordinateDerivative] using
    lp_mul_test_integrable u (iteratedDerivativeTest α.directions φ)

 theorem weak_derivative_sub {n k : ℕ} (B : LocalBall n) (α : MultiIndex n k)
    (u₁ u₂ d₁ d₂ : BallL2 B)
    (h₁ : IsWeakDerivative B α u₁ d₁) (h₂ : IsWeakDerivative B α u₂ d₂) :
    IsWeakDerivative B α (u₁ - u₂) (d₁ - d₂) := by
  intro φ
  have hleft : (∫ x in B.carrier, (u₁ - u₂) x *
      coordinateDerivative α (fun y => φ y) x) =
      (∫ x in B.carrier, u₁ x * coordinateDerivative α (fun y => φ y) x) -
      (∫ x in B.carrier, u₂ x * coordinateDerivative α (fun y => φ y) x) := by
    rw [← integral_sub (lp_mul_derivative_test_integrable u₁ α φ)
      (lp_mul_derivative_test_integrable u₂ α φ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u₁ u₂] with x hx
    simp only [hx, Pi.sub_apply, sub_mul]
  have hright : (∫ x in B.carrier, (d₁ - d₂) x * φ x) =
      (∫ x in B.carrier, d₁ x * φ x) - (∫ x in B.carrier, d₂ x * φ x) := by
    rw [← integral_sub (lp_mul_test_integrable d₁ φ) (lp_mul_test_integrable d₂ φ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub d₁ d₂] with x hx
    simp only [hx, Pi.sub_apply, sub_mul]
  change _ = (-1 : ℂ) ^ α.degree * _
  rw [hleft, hright, h₁ φ, h₂ φ, mul_sub]

 theorem weak_derivative_smul {n k : ℕ} (B : LocalBall n) (α : MultiIndex n k)
    (c : ℂ) (u d : BallL2 B) (h : IsWeakDerivative B α u d) :
    IsWeakDerivative B α (c • u) (c • d) := by
  intro φ
  have hleft : (∫ x in B.carrier, (c • u) x *
      coordinateDerivative α (fun y => φ y) x) =
      c * (∫ x in B.carrier, u x * coordinateDerivative α (fun y => φ y) x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with x hx
    simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hright : (∫ x in B.carrier, (c • d) x * φ x) =
      c * (∫ x in B.carrier, d x * φ x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c d] with x hx
    simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  change _ = (-1 : ℂ) ^ α.degree * _
  rw [hleft, hright, h φ]
  ring

 theorem weakDerivative_zero {n k : ℕ} (B : LocalBall n) (α : MultiIndex n k) :
    IsWeakDerivative B α (0 : BallL2 B) (0 : BallL2 B) := by
  intro φ
  have hL : (fun x => (0 : BallL2 B) x * coordinateDerivative α (fun y => φ y) x)
      =ᵐ[volume.restrict B.carrier] (fun _ => (0 : ℂ)) := by
    filter_upwards [Lp.coeFn_zero (μ := volume.restrict B.carrier) (p := 2) (E := ℂ)]
      with x hx
    rw [hx]; simp
  have hR : (fun x => (0 : BallL2 B) x * φ x)
      =ᵐ[volume.restrict B.carrier] (fun _ => (0 : ℂ)) := by
    filter_upwards [Lp.coeFn_zero (μ := volume.restrict B.carrier) (p := 2) (E := ℂ)]
      with x hx
    rw [hx]; simp
  rw [integral_congr_ae hL, integral_congr_ae hR]
  simp

def coordinateH1Submodule {n : ℕ} (B : LocalBall n) :
    Submodule ℂ (PiLp 2 (fun _ : MultiIndex n 1 => BallL2 B)) where
  carrier := {h | ∀ α, IsWeakDerivative B α (h (zeroIndex n)) (h α)}
  zero_mem' := by
    intro α
    rw [PiLp.zero_apply, PiLp.zero_apply]
    exact weakDerivative_zero B α
  add_mem' := by
    intro h g hh hg α
    rw [PiLp.add_apply, PiLp.add_apply]
    have hsm := weak_derivative_smul
      B α (-1) (g (zeroIndex n)) (g α) (hg α)
    have hsub := weak_derivative_sub
      B α (h (zeroIndex n)) ((-1 : ℂ) • g (zeroIndex n)) (h α) ((-1 : ℂ) • g α)
      (hh α) hsm
    rwa [neg_one_smul, neg_one_smul, sub_neg_eq_add, sub_neg_eq_add] at hsub
  smul_mem' := by
    intro c h hh α
    rw [PiLp.smul_apply, PiLp.smul_apply]
    exact weak_derivative_smul
      B α c (h (zeroIndex n)) (h α) (hh α)

 def mulBall {n : ℕ} (B : LocalBall n) (b : Space n → ℂ)
    (hb : MemLp b ⊤ (volume.restrict B.carrier)) : BallL2 B →L[ℂ] BallL2 B :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (volume.restrict B.carrier) ⊤ 2 2 (hb.toLp b)
private theorem mulBall_ae {n : ℕ} (B : LocalBall n) (b : Space n → ℂ)
    (hb : MemLp b ⊤ (volume.restrict B.carrier)) (u : BallL2 B) :
    (fun x => mulBall B b hb u x) =ᵐ[volume.restrict B.carrier] (fun x => b x * u x) := by
  have he := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hb.toLp b) u
  filter_upwards [he, hb.coeFn_toLp] with x hx hxb
  simpa only [mulBall, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.mul_apply', hxb] using hx
private theorem memLp_top_on_ball {n : ℕ} (B : LocalBall n) (Ω : Set (Space n))
    (hΩ : IsOpen Ω) (hB : IsCompact (closure B.carrier) ∧ closure B.carrier ⊆ Ω)
    (b : Space n → ℂ) (hb : ContinuousOn b Ω) :
    MemLp b ⊤ (volume.restrict B.carrier) := by
  obtain ⟨C,hC⟩ := hB.1.exists_bound_of_continuousOn (hb.mono hB.2)
  apply memLp_top_of_bound (hb.mono (subset_closure.trans hB.2) |>.aestronglyMeasurable B.toOpens.isOpen.measurableSet) C
  exact ae_restrict_of_forall_mem B.toOpens.isOpen.measurableSet (fun x hx => hC x (subset_closure hx))

abbrev CoordinateH1 {n : ℕ} (B : LocalBall n) := ↥(coordinateH1Submodule B)

abbrev CompactMultiplier :=
  {η : RealSmoothCutoff F ζ hζ U R P H // HasCompactSupport η.val}

def multiplierCoordinate (η : CompactMultiplier (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (x : Space (3 * d F)) : ℂ :=
  liftExtension a (cutoffLift η.val a) ((baseReindex (F := F)).symm x)

def MultipliedData (η : CompactMultiplier (U := U) (H := H))
    (s t : BorelL2Sections F ζ hζ U R P H)
    (r z : SquareFiniteFamily (U := U) (H := H)) : Prop :=
  ∀ a : ActualChart (U := U) (H := H),
    (fun y : a.domain => sectionFields t.val a (KPContActualCotangentPieceHilbertSum.coordinates a y)) =ᵐ[a.liftedMeasure]
      (fun y => cutoffLift η.val a (KPContActualCotangentPieceHilbertSum.coordinates a y) *
        sectionFields s.val a (KPContActualCotangentPieceHilbertSum.coordinates a y)) ∧
    localCoefficient a z.val =ᵐ[a.liftedMeasure]
      (fun y => let x := KPContActualCotangentPieceHilbertSum.coordinates a y
        cutoffLift η.val a x • localCoefficient a r.val y +
          sectionFields s.val a x • cutoffDifferential η.val a x)

variable (F ζ hζ)
variable (U R P H)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

local notation "A" => KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization
local notation "Q" => KPContActualSectorFriedrichsSynthesis.formDomain F ζ hζ U R P H μG hμG hR realization

private theorem closedGradient_weak_chart (u : Q)
    (s : BorelL2Sections F ζ hζ U R P H) (r : SquareFiniteFamily (U := U) (H := H))
    (hs : sectorLineIsometry F ζ hζ U R P H (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) =
      mk F ζ hζ U R P H s)
    (hr : KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r = (A).closure u) :
    WeakChartData s r.val := by
  obtain ⟨fs, hfs, hgrad, -⟩ :=
    (kp_cont_actual_sector_friedrichs_synthesis F ζ hζ μG hμG U R hR P H realization).form_core u
  have hp := hfs.prodMk_nhds hgrad
  intro a B hB ε
  let c : ℂ := KPCuspGenuineMonodromy.chi F ζ hζ ε
  let v := (A).closure u
  have hweak : ∀ α, IsWeakDerivative B α
      (ballDerivative a B hB (zeroIndex (3 * d F)) (u.val,v))
      (ballDerivative a B hB α (u.val,v)) := by
    intro α
    apply weakDerivative_of_tendsto B α
      (fun m => ballDerivative a B hB (zeroIndex (3 * d F))
        (KPContActualSectorTestEmbeddings.iota (fs m), KPContActualSectorTestEmbeddings.j (D_U (fs m))))
      (fun m => ballDerivative a B hB α
        (KPContActualSectorTestEmbeddings.iota (fs m), KPContActualSectorTestEmbeddings.j (D_U (fs m))))
    · exact ((ballDerivative a B hB _).continuous.tendsto _).comp hp
    · exact ((ballDerivative a B hB α).continuous.tendsto _).comp hp
    · exact fun m => ballDerivative_test_weak a B hB (fs m) α
  let h : IntegerSobolev B 1 := ⟨fun α => c • ballDerivative a B hB α (u.val,v), by
    intro α
    exact weak_derivative_smul B α c _ _ (hweak α)⟩
  refine ⟨h, ?_, ?_⟩
  · have hz := ballDerivative_zero a B hB u.val v
    have heq := KPContActualSectorBallRestriction.scalarBall_ae a B hB u.val s hs
    filter_upwards [Lp.coeFn_smul c (ballDerivative a B hB (zeroIndex (3 * d F)) (u.val,v)), heq]
      with x hx he
    change (c • ballDerivative a B hB (zeroIndex (3 * d F)) (u.val,v)) x = _
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul, hz, he]
    rfl
  · intro α j hj
    have hα := index_one_eq_first α j hj
    have hf := ballDerivative_first a B hB u.val v j
    have heq := KPContActualSectorBallRestriction.coordinateBall_ae a B hB j v r hr
    filter_upwards [Lp.coeFn_smul c (ballDerivative a B hB α (u.val,v)), heq] with x hx he
    change (c • ballDerivative a B hB α (u.val,v)) x = _
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul, hα, hf, he]
    rfl

 def graphDomain (w : ClosedGradientSpace A) : Q :=
  ⟨closedGradientEmbedding A w, (A).closure.mem_domain_of_mem_graph w.property⟩

 theorem graphDomain_gradient (w : ClosedGradientSpace A) :
    (A).closure (graphDomain F ζ hζ U R P H μG hμG hR realization w) =
      closedGradientCoordinate A w := by
  obtain ⟨u, hu, hv⟩ := (A).closure.mem_graph_iff.mp w.property
  have he : u = graphDomain F ζ hζ U R P H μG hμG hR realization w := Subtype.ext hu
  rw [← he]
  exact hv

private theorem closedGradient_isActualWeak (u : Q) :
    IsActualWeakGradient (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) ((A).closure u) := by
  obtain ⟨s, hs⟩ := Quotient.exists_rep
    (sectorLineIsometry F ζ hζ U R P H (u : KPContSectorClosedLpSubspace.H F ζ hζ R U))
  change mk F ζ hζ U R P H s = _ at hs
  obtain ⟨r,hr⟩ := KPContActualSectorCotangentL2.ofFamily_surjective F ζ hζ U R P H ((A).closure u)
  exact ⟨s,r,hs.symm,hr,closedGradient_weak_chart F ζ hζ U R P H μG hμG hR realization u s r hs.symm hr⟩

 def coordinateGraphMap (a : ActualChart (U := U) (H := H))
    (B : LocalBall (3 * d F)) (hB : InteriorBall a B) :
    ClosedGradientSpace A →L[ℂ] CoordinateH1 B := by
  let L : ClosedGradientSpace A →L[ℂ] PiLp 2 (fun _ : MultiIndex (3 * d F) 1 => BallL2 B) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : MultiIndex (3 * d F) 1 => BallL2 B)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun α => (ballDerivative a B hB α).comp
        ((closedGradientEmbedding A).prod (closedGradientCoordinate A))))
  apply L.codRestrict (coordinateH1Submodule B)
  intro w
  obtain ⟨fs,hfs,hgrad,-⟩ :=
    (kp_cont_actual_sector_friedrichs_synthesis F ζ hζ μG hμG U R hR P H realization).form_core
      (graphDomain F ζ hζ U R P H μG hμG hR realization w)
  rw [graphDomain_gradient] at hgrad
  intro α
  change IsWeakDerivative B α
    (ballDerivative a B hB (zeroIndex (3 * d F))
      (closedGradientEmbedding A w, closedGradientCoordinate A w))
    (ballDerivative a B hB α (closedGradientEmbedding A w, closedGradientCoordinate A w))
  apply weakDerivative_of_tendsto B α
    (fun m => ballDerivative a B hB (zeroIndex (3 * d F))
      (KPContActualSectorTestEmbeddings.iota (fs m), KPContActualSectorTestEmbeddings.j (D_U (fs m))))
    (fun m => ballDerivative a B hB α
      (KPContActualSectorTestEmbeddings.iota (fs m), KPContActualSectorTestEmbeddings.j (D_U (fs m))))
  · exact ((ballDerivative a B hB _).continuous.tendsto _).comp (hfs.prodMk_nhds hgrad)
  · exact ((ballDerivative a B hB α).continuous.tendsto _).comp (hfs.prodMk_nhds hgrad)
  · exact fun m => ballDerivative_test_weak a B hB (fs m) α

private theorem graph_tests_tendsto (w : ClosedGradientSpace A) :
    ∃ fs : ℕ → S_U F ζ hζ U R P H,
      Filter.Tendsto (fun n => KPContActualFormCutoffClosedProduct.graphTestLift
        F ζ hζ U R P H μG hμG hR realization (fs n)) Filter.atTop (𝓝 w) := by
  obtain ⟨fs,hfs,hgrad,-⟩ :=
    (kp_cont_actual_sector_friedrichs_synthesis F ζ hζ μG hμG U R hR P H realization).form_core
      (graphDomain F ζ hζ U R P H μG hμG hR realization w)
  rw [graphDomain_gradient] at hgrad
  refine ⟨fs, ?_⟩
  rw [tendsto_subtype_rng]
  have hw : (w : WithLp 2 (_ × _)) = WithLp.toLp 2
      (closedGradientEmbedding A w, closedGradientCoordinate A w) := by
    apply WithLp.ofLp_injective
    rfl
  rw [hw]
  exact ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (hfs.prodMk_nhds hgrad)

private theorem smooth_cutoff_flat (η : CompactMultiplier (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (multiplierCoordinate η a) (coordinateDomain a) := by
  apply smooth_flattened
  obtain ⟨g,hg,he⟩ := η.val.smooth a
  exact ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn hg,
    fun x => congrArg Complex.ofReal (he x)⟩

private theorem scalarBall_product_test (η : CompactMultiplier (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F)) (hB : InteriorBall a B)
    (f : S_U F ζ hζ U R P H) :
    KPContActualSectorBallRestriction.scalarBall a B hB
        (KPContActualSectorTestEmbeddings.iota (scalarMultiply η.val f)) =
      mulBall B (multiplierCoordinate η a)
        (memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _
          (smooth_cutoff_flat F ζ hζ U R P H η a).continuousOn)
        (KPContActualSectorBallRestriction.scalarBall a B hB
          (KPContActualSectorTestEmbeddings.iota f)) := by
  apply Lp.ext
  filter_upwards [scalarBall_test a B hB (scalarMultiply η.val f),
    scalarBall_test a B hB f,
    mulBall_ae B (multiplierCoordinate η a) _
      (KPContActualSectorBallRestriction.scalarBall a B hB
        (KPContActualSectorTestEmbeddings.iota f))] with x h1 h2 h3
  rw [h1,h3,h2]
  simp only [multiplierCoordinate, scalarMultiply, liftExtension]
  split_ifs <;> simp

private theorem scalarBall_graph_product
    (η : CompactMultiplier (U := U) (H := H))
    (M : ClosedGradientSpace A →L[ℂ] ClosedGradientSpace A)
    (hM : ∀ f : S_U F ζ hζ U R P H,
      M (KPContActualFormCutoffClosedProduct.graphTestLift F ζ hζ U R P H μG hμG hR realization f) =
        KPContActualFormCutoffClosedProduct.graphTestLift F ζ hζ U R P H μG hμG hR realization
          (scalarMultiply η.val f))
    (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F)) (hB : InteriorBall a B)
    (w : ClosedGradientSpace A) :
    KPContActualSectorBallRestriction.scalarBall a B hB (closedGradientEmbedding A (M w)) =
      mulBall B (multiplierCoordinate η a)
        (memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _
          (smooth_cutoff_flat F ζ hζ U R P H η a).continuousOn)
        (KPContActualSectorBallRestriction.scalarBall a B hB (closedGradientEmbedding A w)) := by
  obtain ⟨fs,hfs⟩ := graph_tests_tendsto F ζ hζ U R P H μG hμG hR realization w
  let L := (KPContActualSectorBallRestriction.scalarBall a B hB).comp ((closedGradientEmbedding A).comp M)
  let N := (mulBall B (multiplierCoordinate η a)
    (memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _ (smooth_cutoff_flat F ζ hζ U R P H η a).continuousOn)).comp
      ((KPContActualSectorBallRestriction.scalarBall a B hB).comp (closedGradientEmbedding A))
  apply tendsto_nhds_unique ((L.continuous.tendsto w).comp hfs)
    (((N.continuous.tendsto w).comp hfs).congr' ?_)
  filter_upwards with n
  dsimp [L,N]
  rw [hM]
  exact (scalarBall_product_test F ζ hζ U R P H η a B hB (fs n)).symm

 def decode (x : Space (3*d F)) (j : Fin (3*d F)) (v : KPContCotangentActualGenuineTwistIsotropy.E F) : ℂ :=
  let p := (baseReindex (F := F)).symm x
  let ik := (coefficientIndex (F := F)).symm j
  ![(Real.exp (-p (ik.1,2)) : ℂ) * v (ik.1,1),
    (Real.exp (-p (ik.1,2)) : ℂ) * v (ik.1,2), v (ik.1,0)] ik.2

private theorem decode_add_smul (x : Space (3*d F)) (j : Fin (3*d F))
    (b c : ℂ) (v w : KPContCotangentActualGenuineTwistIsotropy.E F) :
    decode F x j (b • v + c • w) = b * decode F x j v + c * decode F x j w := by
  generalize hi : (coefficientIndex (F := F)).symm j = ik
  rcases ik with ⟨i,k⟩
  fin_cases k <;> simp [decode, hi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

 def cutoffPartial (η : CompactMultiplier (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (j : Fin (3*d F)) (x : Space (3*d F)) : ℂ :=
  fderiv ℝ (multiplierCoordinate η a) x (EuclideanSpace.single j 1)

private theorem cutoffPartial_cont (η : CompactMultiplier (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (j : Fin (3*d F)) :
    ContinuousOn (cutoffPartial F ζ hζ U R P H η a j) (coordinateDomain a) := by
  exact (((smooth_cutoff_flat F ζ hζ U R P H η a).fderiv_of_isOpen
    (coordinateDomain_isOpen a) (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const).continuousOn

private theorem cutoffPartial_decode (η : CompactMultiplier (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (j : Fin (3*d F))
    (x : Space (3*d F)) (hx : x ∈ coordinateDomain a) :
    cutoffPartial F ζ hζ U R P H η a j x = decode F x j
      (cutoffDifferential η.val a ⟨(baseReindex (F := F)).symm x, hx⟩) := by
  have hp := (smooth_liftExtension a (cutoffLift η.val a) (by
    obtain ⟨g,hg,he⟩ := η.val.smooth a
    exact ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn hg,
      fun x => congrArg Complex.ofReal (he x)⟩)).differentiableOn (by simp) _ hx
  have hpd := hp.differentiableAt ((show IsOpen (omega a) from a.domain_open.preimage (by
    unfold labeledA; fun_prop)).mem_nhds hx)
  exact (flattened_differential a _ x hx hpd j).trans (decoder_differential a _ x hx j).symm

include μG hμG hR realization in
private theorem coordinateBall_product_test
    (η : CompactMultiplier (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (B : LocalBall (3*d F)) (hB : InteriorBall a B)
    (j : Fin (3*d F)) (f : S_U F ζ hζ U R P H) :
    KPContActualSectorBallRestriction.coordinateBall a B hB j
      (KPContActualSectorTestEmbeddings.j (D_U (scalarMultiply η.val f))) =
      mulBall B (multiplierCoordinate η a)
        (memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _
          (smooth_cutoff_flat F ζ hζ U R P H η a).continuousOn)
        (KPContActualSectorBallRestriction.coordinateBall a B hB j (KPContActualSectorTestEmbeddings.j (D_U f))) +
      mulBall B (cutoffPartial F ζ hζ U R P H η a j)
        (memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _
          (cutoffPartial_cont F ζ hζ U R P H η a j))
        (KPContActualSectorBallRestriction.scalarBall a B hB (KPContActualSectorTestEmbeddings.iota f)) := by
  have hb := memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _
    (smooth_cutoff_flat F ζ hζ U R P H η a).continuousOn
  have hd := memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _
    (cutoffPartial_cont F ζ hζ U R P H η a j)
  apply Lp.ext
  filter_upwards [KPContActualSectorBallRestriction.coordinateBall_ae a B hB j _
      (KPContActualSectorTestEmbeddings.cotangentSquareFamily (D_U (scalarMultiply η.val f))) rfl,
    KPContActualSectorBallRestriction.coordinateBall_ae a B hB j _
      (KPContActualSectorTestEmbeddings.cotangentSquareFamily (D_U f)) rfl,
    scalarBall_test a B hB f, mulBall_ae B (multiplierCoordinate η a) hb
      (KPContActualSectorBallRestriction.coordinateBall a B hB j (KPContActualSectorTestEmbeddings.j (D_U f))),
    mulBall_ae B (cutoffPartial F ζ hζ U R P H η a j) hd
      (KPContActualSectorBallRestriction.scalarBall a B hB (KPContActualSectorTestEmbeddings.iota f)),
    Lp.coeFn_add (mulBall B (multiplierCoordinate η a) hb
      (KPContActualSectorBallRestriction.coordinateBall a B hB j (KPContActualSectorTestEmbeddings.j (D_U f))))
      (mulBall B (cutoffPartial F ζ hζ U R P H η a j) hd
        (KPContActualSectorBallRestriction.scalarBall a B hB (KPContActualSectorTestEmbeddings.iota f))),
    ae_restrict_mem B.toOpens.isOpen.measurableSet] with x h1 h2 h3 h4 h5 h6 hx
  change KPContActualSectorBallRestriction.coordinateBall a B hB j
    (KPContActualSectorTestEmbeddings.j (D_U (scalarMultiply η.val f))) x = _ at h1
  change KPContActualSectorBallRestriction.coordinateBall a B hB j
    (KPContActualSectorTestEmbeddings.j (D_U f)) x = _ at h2
  rw [h1,h6]
  simp only [Pi.add_apply]
  simp only [h4,h5,h2,h3]
  have hx' := hB.2 (subset_closure hx)
  have hp := congrArg (fun W : T_U F ζ hζ U R P H => coefficient W.val a
    ⟨(baseReindex (F := F)).symm x,hx'⟩)
    ((kp_cont_actual_sector_test_differential_descent F ζ hζ μG hμG U R hR P H realization).differential_product η.val f)
  change decode F x j (liftExtension a (coefficient (D_U (scalarMultiply η.val f)).val a)
    ((baseReindex (F := F)).symm x)) = _
  have hxomega : (baseReindex (F := F)).symm x ∈ omega a := hx'
  simp only [liftExtension, dif_pos hxomega]
  rw [hp]
  change decode F x j (_ • _ + _ • _) = _
  rw [decode_add_smul F, cutoffPartial_decode F ζ hζ U R P H η a j x hx']
  simp only [multiplierCoordinate, KPContActualSectorCoordinateNullEquivalence.coordinateW,
    KPContActualSectorTestEmbeddings.cotangentSquareFamily, liftExtension, dif_pos hxomega, decode]
  change _ * decode F x j (coefficient (D_U f).val a ⟨_,hxomega⟩) +
    _ * decode F x j (cutoffDifferential η.val a ⟨_,hxomega⟩) =
    _ * decode F x j (coefficient (D_U f).val a ⟨_,hxomega⟩) +
    decode F x j (cutoffDifferential η.val a ⟨_,hxomega⟩) * _
  ring

private theorem coordinateBall_graph_product
    (η : CompactMultiplier (U := U) (H := H))
    (M : ClosedGradientSpace A →L[ℂ] ClosedGradientSpace A)
    (hM : ∀ f : S_U F ζ hζ U R P H,
      M (KPContActualFormCutoffClosedProduct.graphTestLift F ζ hζ U R P H μG hμG hR realization f) =
        KPContActualFormCutoffClosedProduct.graphTestLift F ζ hζ U R P H μG hμG hR realization
          (scalarMultiply η.val f))
    (a : ActualChart (U := U) (H := H)) (B : LocalBall (3*d F)) (hB : InteriorBall a B)
    (j : Fin (3*d F)) (w : ClosedGradientSpace A) :
    KPContActualSectorBallRestriction.coordinateBall a B hB j (closedGradientCoordinate A (M w)) =
      mulBall B (multiplierCoordinate η a)
        (memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _
          (smooth_cutoff_flat F ζ hζ U R P H η a).continuousOn)
        (KPContActualSectorBallRestriction.coordinateBall a B hB j (closedGradientCoordinate A w)) +
      mulBall B (cutoffPartial F ζ hζ U R P H η a j)
        (memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _
          (cutoffPartial_cont F ζ hζ U R P H η a j))
        (KPContActualSectorBallRestriction.scalarBall a B hB (closedGradientEmbedding A w)) := by
  obtain ⟨fs,hfs⟩ := graph_tests_tendsto F ζ hζ U R P H μG hμG hR realization w
  let L := (KPContActualSectorBallRestriction.coordinateBall a B hB j).comp ((closedGradientCoordinate A).comp M)
  let N := (mulBall B (multiplierCoordinate η a)
    (memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _ (smooth_cutoff_flat F ζ hζ U R P H η a).continuousOn)).comp
      ((KPContActualSectorBallRestriction.coordinateBall a B hB j).comp (closedGradientCoordinate A)) +
    (mulBall B (cutoffPartial F ζ hζ U R P H η a j)
      (memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _
        (cutoffPartial_cont F ζ hζ U R P H η a j))).comp
        ((KPContActualSectorBallRestriction.scalarBall a B hB).comp (closedGradientEmbedding A))
  apply tendsto_nhds_unique ((L.continuous.tendsto w).comp hfs)
    (((N.continuous.tendsto w).comp hfs).congr' ?_)
  filter_upwards with n
  dsimp [L,N]
  rw [hM]
  exact (coordinateBall_product_test F ζ hζ U R P H μG hμG hR realization η a B hB j (fs n)).symm

private theorem ball_product_ae
    (η : CompactMultiplier (U := U) (H := H))
    (M : ClosedGradientSpace A →L[ℂ] ClosedGradientSpace A)
    (hM : ∀ f : S_U F ζ hζ U R P H,
      M (KPContActualFormCutoffClosedProduct.graphTestLift F ζ hζ U R P H μG hμG hR realization f) =
        KPContActualFormCutoffClosedProduct.graphTestLift F ζ hζ U R P H μG hμG hR realization
          (scalarMultiply η.val f))
    (w : ClosedGradientSpace A)
    (s t : BorelL2Sections F ζ hζ U R P H) (r z : SquareFiniteFamily (U := U) (H := H))
    (hs : sectorLineIsometry F ζ hζ U R P H (closedGradientEmbedding A w) = mk F ζ hζ U R P H s)
    (ht : sectorLineIsometry F ζ hζ U R P H (closedGradientEmbedding A (M w)) = mk F ζ hζ U R P H t)
    (hr : KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r = closedGradientCoordinate A w)
    (hz : KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H z = closedGradientCoordinate A (M w))
    (a : ActualChart (U := U) (H := H)) (B : LocalBall (3*d F)) (hB : InteriorBall a B) :
    ∀ᵐ x ∂volume.restrict B.carrier,
      scalarCoordinate t a x = multiplierCoordinate η a x * scalarCoordinate s a x ∧
      ∀ j, covariantCoordinate z.val a x j =
        multiplierCoordinate η a x * covariantCoordinate r.val a x j +
        scalarCoordinate s a x * cutoffPartial F ζ hζ U R P H η a j x := by
  have hb := memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _
    (smooth_cutoff_flat F ζ hζ U R P H η a).continuousOn
  have hd := fun j => memLp_top_on_ball B _ (coordinateDomain_isOpen a) hB _
    (cutoffPartial_cont F ζ hζ U R P H η a j)
  have hscalar := mulBall_ae B (multiplierCoordinate η a) hb
    (KPContActualSectorBallRestriction.scalarBall a B hB (closedGradientEmbedding A w))
  rw [← scalarBall_graph_product F ζ hζ U R P H μG hμG hR realization η M hM] at hscalar
  have hcoord : ∀ j, ∀ᵐ x ∂volume.restrict B.carrier,
      covariantCoordinate z.val a x j = multiplierCoordinate η a x * covariantCoordinate r.val a x j +
        scalarCoordinate s a x * cutoffPartial F ζ hζ U R P H η a j x := by
    intro j
    have heq := coordinateBall_graph_product F ζ hζ U R P H μG hμG hR realization η M hM a B hB j w
    have hae := Lp.coeFn_add (mulBall B (multiplierCoordinate η a) hb
      (KPContActualSectorBallRestriction.coordinateBall a B hB j (closedGradientCoordinate A w)))
      (mulBall B (cutoffPartial F ζ hζ U R P H η a j) (hd j)
        (KPContActualSectorBallRestriction.scalarBall a B hB (closedGradientEmbedding A w)))
    rw [← heq] at hae
    filter_upwards [hae,
      mulBall_ae B (multiplierCoordinate η a) hb
        (KPContActualSectorBallRestriction.coordinateBall a B hB j (closedGradientCoordinate A w)),
      mulBall_ae B (cutoffPartial F ζ hζ U R P H η a j) (hd j)
        (KPContActualSectorBallRestriction.scalarBall a B hB (closedGradientEmbedding A w)),
      KPContActualSectorBallRestriction.coordinateBall_ae a B hB j _ z hz,
      KPContActualSectorBallRestriction.coordinateBall_ae a B hB j _ r hr,
      KPContActualSectorBallRestriction.scalarBall_ae a B hB _ s hs] with x h1 h2 h3 h4 h5 h6
    change _ = covariantCoordinate z.val a x j at h4
    change _ = covariantCoordinate r.val a x j at h5
    rw [← h4, h1]
    simp only [Pi.add_apply, h2,h3,h5,h6]
    change _ * _ + _ * scalarCoordinate s a x = _
    ring
  filter_upwards [hscalar, KPContActualSectorBallRestriction.scalarBall_ae a B hB _ s hs,
    KPContActualSectorBallRestriction.scalarBall_ae a B hB _ t ht, ae_all_iff.mpr hcoord] with x h1 h2 h3 h4
  refine ⟨?_,h4⟩
  change _ = scalarCoordinate s a x at h2
  change _ = scalarCoordinate t a x at h3
  simpa only [h2,h3] using h1

private theorem ae_of_interior_balls
    (a : ActualChart (U := U) (H := H)) (p : Space (3*d F) → Prop)
    (hp : ∀ B : LocalBall (3*d F), InteriorBall a B → ∀ᵐ x ∂volume.restrict B.carrier, p x) :
    ∀ᵐ x ∂volume.restrict (coordinateDomain a), p x := by
  let I := {B : LocalBall (3*d F) // InteriorBall a B}
  have hcover : (⋃ i : I, i.val.carrier) = coordinateDomain a := by
    ext x
    constructor
    · intro hx
      obtain ⟨B,hx⟩ := Set.mem_iUnion.mp hx
      exact B.property.2 (subset_closure hx)
    · intro hx
      obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp ((coordinateDomain_isOpen a).mem_nhds hx)
      have hn : 0 < 3*d F := by
        have hh := KPArch.complex_places_of_primitive_twelfth_root F ζ hζ
        have hd : 0 < d F := by simpa only [d, ← hh.2.1] using hh.2.2
        omega
      let B : LocalBall (3*d F) := ⟨hn, x, ε / 2, by positivity⟩
      have hB : InteriorBall a B := by
        refine ⟨isCompact_closedBall x (ε/2) |>.of_isClosed_subset isClosed_closure
          Metric.closure_ball_subset_closedBall, ?_⟩
        intro y hy
        apply hsub
        have hh : dist y x ≤ ε/2 := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy)
        exact Metric.mem_ball.mpr (by linarith)
      exact Set.mem_iUnion.mpr ⟨⟨B,hB⟩, Metric.mem_ball_self B.radius_pos⟩
  obtain ⟨T,hTc,hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i : I => i.val.carrier)
    (fun i => i.val.toOpens.isOpen)
  rw [← hcover, ← hT]
  exact (ae_restrict_biUnion_iff _ hTc _).mpr (fun i _ => hp i.val i.property)

private theorem decode_injective (x : Space (3*d F)) :
    Function.Injective (fun v : KPContCotangentActualGenuineTwistIsotropy.E F => fun j => decode F x j v) := by
  intro v w h
  apply PiLp.ext
  intro ik
  rcases ik with ⟨i,k⟩
  have hh := fun l : Fin 3 => congrFun h ((coefficientIndex (F := F)) (i,l))
  have h1 := hh 0
  have h2 := hh 1
  have h0 := hh 2
  simp only [decode, Equiv.symm_apply_apply] at h1 h2 h0
  have he : (Real.exp (-(baseReindex (F := F)).symm x (i,2)) : ℂ) ≠ 0 := by
    exact_mod_cast Real.exp_ne_zero _
  fin_cases k
  · exact h0
  · exact mul_left_cancel₀ he h1
  · exact mul_left_cancel₀ he h2

set_option maxHeartbeats 1000000 in
private theorem MultipliedData_of_lift
    (η : CompactMultiplier (U := U) (H := H))
    (M : ClosedGradientSpace A →L[ℂ] ClosedGradientSpace A)
    (hM : ∀ f : S_U F ζ hζ U R P H,
      M (KPContActualFormCutoffClosedProduct.graphTestLift F ζ hζ U R P H μG hμG hR realization f) =
        KPContActualFormCutoffClosedProduct.graphTestLift F ζ hζ U R P H μG hμG hR realization
          (scalarMultiply η.val f))
    (w : ClosedGradientSpace A)
    (s t : BorelL2Sections F ζ hζ U R P H) (r z : SquareFiniteFamily (U := U) (H := H))
    (hs : sectorLineIsometry F ζ hζ U R P H (closedGradientEmbedding A w) = mk F ζ hζ U R P H s)
    (ht : sectorLineIsometry F ζ hζ U R P H (closedGradientEmbedding A (M w)) = mk F ζ hζ U R P H t)
    (hr : KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r = closedGradientCoordinate A w)
    (hz : KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H z = closedGradientCoordinate A (M w)) :
    MultipliedData η s t r z := by
  intro a
  have hball := ae_of_interior_balls F ζ hζ U R P H a _
    (fun B hB => ball_product_ae F ζ hζ U R P H μG hμG hR realization η M hM w s t r z hs ht hr hz a B hB)
  have ha : ∀ᵐ x ∂measure a,
      scalarCoordinate t a x = multiplierCoordinate η a x * scalarCoordinate s a x ∧
      ∀ j, covariantCoordinate z.val a x j =
        multiplierCoordinate η a x * covariantCoordinate r.val a x j +
        scalarCoordinate s a x * cutoffPartial F ζ hζ U R P H η a j x := by
    change ∀ᵐ x ∂(volume.restrict (coordinateDomain a)).withDensity
      (fun x => ENNReal.ofReal (weight a x)), _
    exact (show (volume.restrict (coordinateDomain a)).withDensity
      (fun x => ENNReal.ofReal (weight a x)) ≪ volume.restrict (coordinateDomain a)
      from withDensity_absolutelyContinuous _ _).ae_le hball
  change ∀ᵐ x ∂KPChartL2.weightedMeasure (3*d F) (chart a) (weight a), _ at ha
  rw [← lifted_measure_transport (a := a)] at ha
  have hm : Measurable (fun y : a.domain => fromActual (ζ := ζ) (hζ := hζ) y.val) := by
    apply Continuous.measurable
    unfold fromActual labeledAInv
    exact (baseReindex (F := F)).continuous.comp
      ((CotangentLogCoframe.A (d F)).symm.continuous.comp
        (continuous_pi (fun k => (continuous_apply ((placeEquiv F ζ hζ) k)).comp continuous_subtype_val)))
  have hp := ae_of_ae_map hm.aemeasurable ha
  have hpoint : ∀ (y : a.domain),
      (scalarCoordinate t a (fromActual (ζ := ζ) (hζ := hζ) y.val) =
        multiplierCoordinate η a (fromActual (ζ := ζ) (hζ := hζ) y.val) *
          scalarCoordinate s a (fromActual (ζ := ζ) (hζ := hζ) y.val) ∧
      ∀ j, covariantCoordinate z.val a (fromActual (ζ := ζ) (hζ := hζ) y.val) j =
        multiplierCoordinate η a (fromActual (ζ := ζ) (hζ := hζ) y.val) *
          covariantCoordinate r.val a (fromActual (ζ := ζ) (hζ := hζ) y.val) j +
        scalarCoordinate s a (fromActual (ζ := ζ) (hζ := hζ) y.val) *
          cutoffPartial F ζ hζ U R P H η a j (fromActual (ζ := ζ) (hζ := hζ) y.val)) →
      sectionFields t.val a (coordinates a y) = cutoffLift η.val a (coordinates a y) * sectionFields s.val a (coordinates a y) ∧
      localCoefficient a z.val y = cutoffLift η.val a (coordinates a y) • localCoefficient a r.val y +
        sectionFields s.val a (coordinates a y) • cutoffDifferential η.val a (coordinates a y) := by
    intro y h
    have hcoord : (coordinates a y).val = (baseReindex (F := F)).symm
      (fromActual (ζ := ζ) (hζ := hζ) y.val) := by simp [coordinates, fromActual]
    have hxomega : (baseReindex (F := F)).symm (fromActual (ζ := ζ) (hζ := hζ) y.val) ∈ omega a :=
      hcoord ▸ (coordinates a y).property
    have hx : fromActual (ζ := ζ) (hζ := hζ) y.val ∈ coordinateDomain a := hxomega
    have hc : (coordinates a y).val ∈ omega a := (coordinates a y).property
    constructor
    · simpa only [scalarCoordinate, multiplierCoordinate, liftExtension, ← hcoord, dif_pos hc] using h.1
    · apply decode_injective F (fromActual (ζ := ζ) (hζ := hζ) y.val)
      funext j
      dsimp only
      rw [decode_add_smul F]
      have hj := h.2 j
      rw [cutoffPartial_decode F ζ hζ U R P H η a j _ hx] at hj
      simpa only [covariantCoordinate, scalarCoordinate, multiplierCoordinate, liftExtension,
        ← hcoord, dif_pos hc, localCoefficient, decode] using hj
  have hh : ∀ᵐ y ∂a.liftedMeasure,
      sectionFields t.val a (coordinates a y) = cutoffLift η.val a (coordinates a y) * sectionFields s.val a (coordinates a y) ∧
      localCoefficient a z.val y = cutoffLift η.val a (coordinates a y) • localCoefficient a r.val y +
        sectionFields s.val a (coordinates a y) • cutoffDifferential η.val a (coordinates a y) := by
    filter_upwards [hp] with y hy
    exact hpoint y hy
  exact ⟨hh.mono (fun _ h => h.1), hh.mono (fun _ h => h.2)⟩

private theorem localized_coordinate_map_of_lift
    (η : CompactMultiplier (U := U) (H := H))
    (M : ClosedGradientSpace A →L[ℂ] ClosedGradientSpace A)
    (hM : ∀ f : S_U F ζ hζ U R P H,
      M (KPContActualFormCutoffClosedProduct.graphTestLift F ζ hζ U R P H μG hμG hR realization f) =
        KPContActualFormCutoffClosedProduct.graphTestLift F ζ hζ U R P H μG hμG hR realization
          (scalarMultiply η.val f))
    (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F)) (hB : InteriorBall a B) :
    ∃ (Lη : ClosedGradientSpace A →L[ℂ] CoordinateH1 B) (C : ℝ),
      0 < C ∧ (∀ w, ‖Lη w‖ ≤ C * ‖w‖) ∧ ∀ (w : ClosedGradientSpace A)
      (s : BorelL2Sections F ζ hζ U R P H),
      sectorLineIsometry F ζ hζ U R P H (closedGradientEmbedding A w) = mk F ζ hζ U R P H s →
      (fun x => (Lη w).val (zeroIndex (3 * d F)) x) =ᵐ[volume.restrict B.carrier]
        (fun x => multiplierCoordinate η a x * scalarCoordinate s a x) := by
  letI : NormedAddCommGroup (CoordinateH1 B) := Submodule.normedAddCommGroup (coordinateH1Submodule B)
  letI : NormedAddCommGroup (ClosedGradientSpace A) := Submodule.normedAddCommGroup (closedGradientGraph A)
  letI : NormedSpace ℂ (CoordinateH1 B) := Submodule.normedSpace (coordinateH1Submodule B)
  letI : NormedSpace ℂ (ClosedGradientSpace A) := Submodule.normedSpace (closedGradientGraph A)
  letI : IsBoundedSMul ℂ (CoordinateH1 B) := IsBoundedSMul.of_norm_smul_le
    (fun c x => norm_smul_le c (x : PiLp 2 (fun _ : MultiIndex (3*d F) 1 => BallL2 B)))
  letI : IsBoundedSMul ℂ (ClosedGradientSpace A) := IsBoundedSMul.of_norm_smul_le
    (fun c x => norm_smul_le c (x : WithLp 2
      (KPContSectorClosedLpSubspace.H F ζ hζ R U × KPContActualSectorCotangentL2.V F ζ hζ U R P H)))
  let L := (coordinateGraphMap F ζ hζ U R P H μG hμG hR realization a B hB).comp M
  refine ⟨L, ‖L‖ + 1, by positivity, fun w => ?_, ?_⟩
  · exact (L.le_opNorm w).trans (by nlinarith [norm_nonneg w])
  · intro w s hs
    change (fun x => ballDerivative a B hB (zeroIndex (3*d F))
      (closedGradientEmbedding A (M w), closedGradientCoordinate A (M w)) x) =ᵐ[_] _
    rw [ballDerivative_zero]
    rw [scalarBall_graph_product F ζ hζ U R P H μG hμG hR realization η M hM]
    filter_upwards [mulBall_ae B (multiplierCoordinate η a) _
      (KPContActualSectorBallRestriction.scalarBall a B hB (closedGradientEmbedding A w)),
      KPContActualSectorBallRestriction.scalarBall_ae a B hB _ s hs] with x h1 h2
    rw [h1,h2]
    rfl

structure Properties : Prop where
  weak_local : ∀ u : Q, ActualWeakH1Loc (H := H) (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
  closed_gradient : ∀ u : Q,
    IsActualWeakGradient (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) ((A).closure u)
  form_integral : ∀ (u v : Q) (r s : SquareFiniteFamily (U := U) (H := H)),
    KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r = (A).closure u →
    KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H s = (A).closure v →
    Integrable (pair r.val s.val) (KPContActualSectorCotangentL2.muU F ζ hζ U R P) ∧
    closedGradientForm A u v = ∫ x, pair r.val s.val x
      ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P
  energy_integral : ∀ (u : Q) (r : SquareFiniteFamily (U := U) (H := H)),
    KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r = (A).closure u →
    (∀ i, Integrable (placeSquare r.val i) (KPContActualSectorCotangentL2.muU F ζ hζ U R P)) ∧
    closedGradientEnergy A u = ∑ i : Fin (d F), ∫ x, placeSquare r.val i x
      ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P

  multiplier : ∀ η : CompactMultiplier (U := U) (H := H),
    ∃ (Mη : ClosedGradientSpace A →L[ℂ] ClosedGradientSpace A) (C : ℝ),
      0 < C ∧ (∀ w, ‖Mη w‖ ≤ C * ‖w‖) ∧ ∀ w : ClosedGradientSpace A,
      ∃ (s t : BorelL2Sections F ζ hζ U R P H)
        (r z : SquareFiniteFamily (U := U) (H := H)),
        sectorLineIsometry F ζ hζ U R P H (closedGradientEmbedding A w) = mk F ζ hζ U R P H s ∧
        sectorLineIsometry F ζ hζ U R P H (closedGradientEmbedding A (Mη w)) = mk F ζ hζ U R P H t ∧
        KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r = closedGradientCoordinate A w ∧
        KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H z = closedGradientCoordinate A (Mη w) ∧
        MultipliedData η s t r z

  localized_coordinate_map : ∀ (η : CompactMultiplier (U := U) (H := H))
      (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F)), InteriorBall a B →
    ∃ (Lη : ClosedGradientSpace A →L[ℂ] CoordinateH1 B) (C : ℝ),
      0 < C ∧ (∀ w, ‖Lη w‖ ≤ C * ‖w‖) ∧ ∀ (w : ClosedGradientSpace A)
      (s : BorelL2Sections F ζ hζ U R P H),
      sectorLineIsometry F ζ hζ U R P H (closedGradientEmbedding A w) = mk F ζ hζ U R P H s →
      (fun x => (Lη w).val (zeroIndex (3 * d F)) x) =ᵐ[volume.restrict B.carrier]
        (fun x => multiplierCoordinate η a x * scalarCoordinate s a x)

end DedekindZetaZeroFree.KPContActualSectorFormWeakLocalization

namespace DedekindZetaZeroFree

open KPContActualSectorFormWeakLocalization

set_option maxHeartbeats 1000000 in

theorem kp_cont_actual_sector_form_weak_localization
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualSectorFormWeakLocalization.Properties F ζ hζ U R P H μG hμG hR realization := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨s,r,hs,hr,hw⟩ := closedGradient_isActualWeak F ζ hζ U R P H μG hμG hR realization u
    exact ⟨s,r.val,hs,hw⟩
  · exact closedGradient_isActualWeak F ζ hζ U R P H μG hμG hR realization
  · intro u v r s hr hs
    refine ⟨KPContActualCotangentIntrinsicHilbertIntegral.integrable_pair r s, ?_⟩
    exact (kp_cont_actual_sector_cotangent_l2 F ζ hζ μG hμG U R hR P H realization).inner_integral
      _ _ r s hr hs
  · intro u r hr
    refine ⟨place_square_integrable r, ?_⟩
    change ‖(KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H
      μG hμG hR realization).closure u‖ ^ 2 = _
    rw [(kp_cont_actual_sector_cotangent_l2 F ζ hζ μG hμG U R hR P H realization).norm_integral _ r hr]
    rw [← integral_finsetSum _ (fun i _ => place_square_integrable r i)]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => (place_square_sum r.val x).symm))
  · intro η
    obtain ⟨B,D,hB,hD,hη,hdη⟩ := KPContActualSectorMultiplier.compactCutoff_bounds
      F ζ hζ U R P H η.val η.property
    obtain ⟨M⟩ := KPContActualSectorMultiplier.boundedSectorMultiplier F ζ hζ U R P H η.val B hB hη
    obtain ⟨L,hL,hLt⟩ := KPContActualFormCutoffClosedProduct.exists_lift
      F ζ hζ U R P H μG hμG hR realization η.val M B D hB hD hη hdη
    let A := KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization
    letI : NormedAddCommGroup (ClosedGradientSpace A) := Submodule.normedAddCommGroup (closedGradientGraph A)
    letI : NormedSpace ℂ (ClosedGradientSpace A) := Submodule.normedSpace (closedGradientGraph A)
    letI : IsBoundedSMul ℂ (ClosedGradientSpace A) := IsBoundedSMul.of_norm_smul_le
      (fun c x => norm_smul_le c (x : WithLp 2
        (KPContSectorClosedLpSubspace.H F ζ hζ R U × KPContActualSectorCotangentL2.V F ζ hζ U R P H)))
    refine ⟨L, ‖L‖ + 1, by positivity, fun w => (L.le_opNorm w).trans (by nlinarith [norm_nonneg w]), ?_⟩
    intro w
    obtain ⟨s,hs⟩ := Quotient.exists_rep (KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ U R P H
      (closedGradientEmbedding A w))
    obtain ⟨t,ht⟩ := Quotient.exists_rep (KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ U R P H
      (closedGradientEmbedding A (L w)))
    obtain ⟨r,hr⟩ := KPContActualSectorCotangentL2.ofFamily_surjective F ζ hζ U R P H (closedGradientCoordinate A w)
    obtain ⟨z,hz⟩ := KPContActualSectorCotangentL2.ofFamily_surjective F ζ hζ U R P H (closedGradientCoordinate A (L w))
    refine ⟨s,t,r,z,hs.symm,ht.symm,hr,hz,?_⟩
    exact MultipliedData_of_lift F ζ hζ U R P H μG hμG hR realization η L hLt w s t r z hs.symm ht.symm hr hz
  · intro η a B hB
    obtain ⟨C,D,hC,hD,hη,hdη⟩ := KPContActualSectorMultiplier.compactCutoff_bounds
      F ζ hζ U R P H η.val η.property
    obtain ⟨M⟩ := KPContActualSectorMultiplier.boundedSectorMultiplier F ζ hζ U R P H η.val C hC hη
    obtain ⟨L,hL,hLt⟩ := KPContActualFormCutoffClosedProduct.exists_lift
      F ζ hζ U R P H μG hμG hR realization η.val M C D hC hD hη hdη
    exact localized_coordinate_map_of_lift F ζ hζ U R P H μG hμG hR realization η L hLt a B hB

end DedekindZetaZeroFree

end

end
