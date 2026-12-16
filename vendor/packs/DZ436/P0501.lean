-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0454
public import DZ436.P0416
public import DZ436.P0442
public import DZ436.P0422
public import DZ436.P0472
public import DZ436.P0430
public import DZ436.P0367
public import DZ436.P0244
public import DZ436.P0394
public import DZ436.P0366
public import DZ436.P0434
public import DZ436.P0228
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.LocalQuadraticCharacterLaws
section






namespace DedekindZetaZeroFree.RMKummerLocalSquareLaws

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

theorem lambda_mul (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x y : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    RMKummerLocalNormCharacter.lambda F h12 (x * y) v t =
      RMKummerLocalNormCharacter.lambda F h12 x v t *
        RMKummerLocalNormCharacter.lambda F h12 y v t := by
  letI : ValuativeRel (v.adicCompletion F) :=
    ClassFieldTheory.finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v
  rw [RMKummerLocalHilbertComparison.lambda_eq_inverse_localHilbertSymbol,
    RMKummerLocalHilbertComparison.lambda_eq_inverse_localHilbertSymbol,
    RMKummerLocalHilbertComparison.lambda_eq_inverse_localHilbertSymbol, map_mul]
  erw [ClassFieldTheory.localHilbertSymbol_mul_right, map_mul, mul_inv_rev]
  exact mul_comm _ _

private theorem lambda_at_one (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty)
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    RMKummerLocalNormCharacter.lambda F h12 1 v t = 1 := by
  have h := lambda_mul F h12 1 1 v t
  simp only [one_mul] at h
  exact mul_eq_left.mp h.symm

private theorem lambda_square (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    RMKummerLocalNormCharacter.lambda F h12 x v t ^ 2 = 1 := by
  letI : ValuativeRel (v.adicCompletion F) :=
    ClassFieldTheory.finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v
  rw [RMKummerLocalHilbertComparison.lambda_eq_inverse_localHilbertSymbol, inv_pow]
  erw [rmKummerQuadraticRootsComplexMap_pow_two, inv_one]

theorem lambda_div (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x y : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    RMKummerLocalNormCharacter.lambda F h12 (x / y) v t =
      RMKummerLocalNormCharacter.lambda F h12 x v t *
        (RMKummerLocalNormCharacter.lambda F h12 y v t)⁻¹ := by
  have h := lambda_mul F h12 (x / y) y v t
  have h' := congrArg (fun z : Fˣ => RMKummerLocalNormCharacter.lambda F h12 z v t)
    (div_mul_cancel x y)
  with_reducible exact eq_mul_inv_of_mul_eq (h.symm.trans h')

theorem lambda_mul_sq (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x y : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    RMKummerLocalNormCharacter.lambda F h12 (x * y ^ 2) v t =
      RMKummerLocalNormCharacter.lambda F h12 x v t := by
  rw [lambda_mul, pow_two, lambda_mul, ← pow_two, lambda_square, mul_one]

theorem lambda_one (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty)
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    RMKummerLocalNormCharacter.lambda F h12 1 v t = 1 := by
  exact lambda_at_one F h12 v t

theorem lambda_eq_one_or_neg_one (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    RMKummerLocalNormCharacter.lambda F h12 x v t = 1 ∨
      RMKummerLocalNormCharacter.lambda F h12 x v t = -1 := by
  have h : (RMKummerLocalNormCharacter.lambda F h12 x v t : ℂ) ^ 2 = 1 := by
    exact congrArg (fun z : ℂˣ => (z : ℂ)) (lambda_square F h12 x v t)
  rcases sq_eq_one_iff.mp h with h | h
  · left; exact Units.ext h
  · right; exact Units.ext h

theorem lambda_inv_eq_conj (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    (((RMKummerLocalNormCharacter.lambda F h12 x v t)⁻¹ : ℂˣ) : ℂ) =
      star (RMKummerLocalNormCharacter.lambda F h12 x v t : ℂ) := by
  rcases lambda_eq_one_or_neg_one F h12 x v t with h | h <;>
    simp [h]

end
end DedekindZetaZeroFree.RMKummerLocalSquareLaws

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.SquareConductorInvariance
section







namespace DedekindZetaZeroFree.RMKummerSquareConductor

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

private theorem ideal_eq_of_exponents (F : Type) [Field F] [NumberField F]
    (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ v : HeightOneSpectrum (𝓞 F),
      idealPrimeExponent v.asIdeal I = idealPrimeExponent v.asIdeal J) : I = J := by
  rw [← Ideal.iInf_maxPowDividing_eq hI, ← Ideal.iInf_maxPowDividing_eq hJ]
  apply iInf_congr
  intro v
  rw [HeightOneSpectrum.maxPowDividing_eq_pow_multiset_count v hI,
    HeightOneSpectrum.maxPowDividing_eq_pow_multiset_count v hJ]
  exact congrArg (fun n => v.asIdeal ^ n) (h v)

theorem isLeast_mul_sq_iff (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x y : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    IsLeast {k : ℕ |
      ClassFieldTheory.rayLocalHigherUnitGroup v k ≤
        (RMKummerLocalNormCharacter.lambda F h12 (x * y ^ 2) v).ker} n ↔
    IsLeast {k : ℕ |
      ClassFieldTheory.rayLocalHigherUnitGroup v k ≤
        (RMKummerLocalNormCharacter.lambda F h12 x v).ker} n := by
  have hchar : RMKummerLocalNormCharacter.lambda F h12 (x * y ^ 2) v =
      RMKummerLocalNormCharacter.lambda F h12 x v := by
    apply MonoidHom.ext
    intro t
    exact RMKummerLocalSquareLaws.lambda_mul_sq F h12 x y v t
  rw [hchar]

theorem finiteExponent_mul_sq (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x y : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    (M F (RMKummerConductor.m F h12 (x * y ^ 2))
      (RMKummerConductor.m_ne_bot F h12 (x * y ^ 2))).finitePart v =
    (M F (RMKummerConductor.m F h12 x)
      (RMKummerConductor.m_ne_bot F h12 x)).finitePart v := by
  exact ((isLeast_mul_sq_iff F h12 x y v _).mp
    (RMKummerLeastLocalExponent.finiteExponent_isLeast F h12 (x * y ^ 2) v)).unique
      (RMKummerLeastLocalExponent.finiteExponent_isLeast F h12 x v)

theorem m_mul_sq (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x y : Fˣ) :
    RMKummerConductor.m F h12 (x * y ^ 2) = RMKummerConductor.m F h12 x := by
  apply ideal_eq_of_exponents F _ _
    (RMKummerConductor.m_ne_bot F h12 (x * y ^ 2))
    (RMKummerConductor.m_ne_bot F h12 x)
  intro v
  simpa only [RMKummerLeastLocalExponent.finiteExponent_eq_ord] using
    finiteExponent_mul_sq F h12 x y v

theorem m_one (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) :
    RMKummerConductor.m F h12 (1 : Fˣ) = ⊤ := by
  apply ideal_eq_of_exponents F _ _ (RMKummerConductor.m_ne_bot F h12 1) top_ne_bot
  intro v
  have hzero : ClassFieldTheory.rayLocalHigherUnitGroup v 0 ≤
      (RMKummerLocalNormCharacter.lambda F h12 1 v).ker := by
    intro t _
    exact MonoidHom.mem_ker.mpr (RMKummerLocalSquareLaws.lambda_one F h12 v t)
  have hle := (RMKummerLeastLocalExponent.finiteExponent_isLeast F h12 1 v).2 hzero
  rw [RMKummerLeastLocalExponent.finiteExponent_eq_ord] at hle
  have heq := Nat.eq_zero_of_le_zero hle
  rw [heq]
  unfold idealPrimeExponent
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one,
    Multiset.count_zero]

end
end DedekindZetaZeroFree.RMKummerSquareConductor

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.PrincipalProductAndPrimeFrobenius
section







namespace DedekindZetaZeroFree.RMKummerPrincipalPrime

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

theorem principal_product (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (α : 𝓞 F) (hα : α ≠ 0)
    (hcop : Ideal.span ({α} : Set (𝓞 F)) ⊔ RMKummerConductor.m F h12 x = ⊤) :
    RMKummerConductor.Xi F h12 x (Ideal.span {α}) =
      ∏ v ∈ (M F (RMKummerConductor.m F h12 x)
        (RMKummerConductor.m_ne_bot F h12 x)).finitePart.support,
        (RMKummerLocalNormCharacter.lambda F h12 x v
          (frozenPrincipalLocalUnit F α hα v) : ℂ)⁻¹ := by
  change frozenRayValue F _ _ _ _ = _
  rw [frozenRayValue_of_primeTo F _ _ _ _
    (by simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hα) hcop]
  change (RMKummerConductor.rho F h12 x
    (frozenPrincipalRayClass F _ _ α hα hcop) : ℂ) = _
  rw [rm_kummer_ray_principal_relation F (RMKummerConductor.totallyComplex F h12)]
  rw [map_prod, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro v hv
  have heq := RMKummerLocalNormCharacter.rho_localToRay F h12 x v
    (frozenPrincipalLocalUnit F α hα v)
  change RMKummerConductor.rho F h12 x
      (frozenFinitePlaceRayClass F _ _ v (frozenPrincipalLocalUnit F α hα v)) =
    RMKummerLocalNormCharacter.lambda F h12 x v
      (frozenPrincipalLocalUnit F α hα v) at heq
  simpa only [map_inv, Units.val_inv_eq_inv_val] using congrArg Units.val (congrArg Inv.inv heq)

theorem prime_arithmeticFrobenius (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ (M F (RMKummerConductor.m F h12 x)
      (RMKummerConductor.m_ne_bot F h12 x)).finitePart.support)
    (w : HeightOneSpectrum (𝓞 (RMKummerConductor.E F h12 x)))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    RMKummerConductor.Xi F h12 x v.asIdeal =
      (RMKummerConductor.kappa F h12 x
        (ClassFieldTheory.arithmeticFrobeniusAt (K := F) w) : ℂ) := by
  have hcop : v.asIdeal ⊔ RMKummerConductor.m F h12 x = ⊤ := by
    apply (RayClassBridge.integralUnit_mem_primeTo_iff F _
      (RMKummerConductor.m_ne_bot F h12 x) _ v.ne_bot).mp
    intro q hq
    exact FractionalIdeal.count_maximal_coprime F q
      (fun h => hv (h ▸ hq))
  change frozenRayValue F _ _ _ _ = _
  rw [frozenRayValue_of_primeTo F _ _ _ _ v.ne_bot hcop]
  exact congrArg Units.val (RMKummerConductor.rho_prime F h12 x v hv w hw)

private theorem lambda_eq_of_order_one
    (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ (M F (RMKummerConductor.m F h12 x)
      (RMKummerConductor.m_ne_bot F h12 x)).finitePart.support)
    (π π' : (v.adicCompletion F)ˣ)
    (hπ : (FiniteIdeleGroup.localOrder v π).toAdd = 1)
    (hπ' : (FiniteIdeleGroup.localOrder v π').toAdd = 1) :
    RMKummerLocalNormCharacter.lambda F h12 x v π =
      RMKummerLocalNormCharacter.lambda F h12 x v π' := by
  have he : idealPrimeExponent v.asIdeal (RMKummerConductor.m F h12 x) = 0 := by
    simpa only [M_finitePart] using Finsupp.notMem_support_iff.mp hv
  have hu : π / π' ∈ (v.adicCompletionIntegers F).units := by
    apply (FiniteIdeleGroup.localOrder_eq_zero_iff v _).mp
    rw [map_div]
    change (FiniteIdeleGroup.localOrder v π).toAdd -
      (FiniteIdeleGroup.localOrder v π').toAdd = 0
    rw [hπ, hπ', sub_self]
  have hl := RMKummerLeastLocalExponent.lambda_trivial_on_conductor_units
    F h12 x v (π / π') (by
      rw [he, RMKummerLeastLocalExponent.higherUnitGroup_zero F v]
      exact hu)
  rw [map_div] at hl
  exact eq_of_div_eq_one hl

private theorem localOrder_of_uniformizer
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (π : (v.adicCompletion F)ˣ)
    (hπ : HeightOneSpectrum.adicCompletion.valuation F v (π : v.adicCompletion F) =
      WithZero.exp (-1 : ℤ)) :
    (FiniteIdeleGroup.localOrder v π).toAdd = 1 := by
  rw [FiniteIdeleGroup.localOrder_apply]
  change -WithZero.log (HeightOneSpectrum.adicCompletion.valuation F v
    (π : v.adicCompletion F)) = 1
  rw [hπ, WithZero.log_exp]
  rfl

theorem arithmeticFrobenius_eq_lambda_uniformizer
    (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ (M F (RMKummerConductor.m F h12 x)
      (RMKummerConductor.m_ne_bot F h12 x)).finitePart.support)
    (w : HeightOneSpectrum (𝓞 (RMKummerConductor.E F h12 x)))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (π : (v.adicCompletion F)ˣ)
    (hπ : HeightOneSpectrum.adicCompletion.valuation F v (π : v.adicCompletion F) =
      WithZero.exp (-1 : ℤ)) :
    RMKummerConductor.kappa F h12 x
        (ClassFieldTheory.arithmeticFrobeniusAt (K := F) w) =
      RMKummerLocalNormCharacter.lambda F h12 x v π := by
  let m := M F (RMKummerConductor.m F h12 x)
    (RMKummerConductor.m_ne_bot F h12 x)
  let e := ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele F m
  have hr : RMKummerLocalNormCharacter.localToRay F h12 x v
      (FiniteIdeleGroup.chosenLocalOrderSection v 1) =
      ClassFieldTheory.rayClassOfFinitePrime m v hv := by
    apply e.injective
    change e (e.symm _) = _
    rw [e.apply_symm_apply]
    exact (ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele_prime
      F m v hv).symm
  rw [← RMKummerConductor.rho_prime F h12 x v hv w hw, ← hr,
    RMKummerLocalNormCharacter.rho_localToRay]
  exact lambda_eq_of_order_one F h12 x v hv _ π
    (FiniteIdeleGroup.localOrder_chosenLocalOrderSection v 1)
    (localOrder_of_uniformizer F v π hπ)

end
end DedekindZetaZeroFree.RMKummerPrincipalPrime

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.QuotientRadicalPrimeValues
section







namespace DedekindZetaZeroFree.RMKummerQuotientPrime

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

private theorem prime_eq_lambda (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ RMKummerConductor.m F h12 x)
    (π : (v.adicCompletion F)ˣ)
    (hπ : HeightOneSpectrum.adicCompletion.valuation F v (π : v.adicCompletion F) =
      WithZero.exp (-1 : ℤ)) :
    RMKummerConductor.Xi F h12 x v.asIdeal =
      (RMKummerLocalNormCharacter.lambda F h12 x v π : ℂ) := by
  have hs : v ∉ (M F (RMKummerConductor.m F h12 x)
      (RMKummerConductor.m_ne_bot F h12 x)).finitePart.support := by
    rw [Finsupp.notMem_support_iff, M_finitePart, idealPrimeExponent,
      Multiset.count_eq_zero, UniqueFactorizationMonoid.mem_normalizedFactors_iff
        (RMKummerConductor.m_ne_bot F h12 x)]
    exact fun h => hv h.2
  obtain ⟨Q, hQmax, hQover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := 𝓞 (RMKummerConductor.E F h12 x)) v.asIdeal
  letI : Q.LiesOver v.asIdeal := hQover
  let w : HeightOneSpectrum (𝓞 (RMKummerConductor.E F h12 x)) :=
    ⟨Q, hQmax.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  rw [RMKummerPrincipalPrime.prime_arithmeticFrobenius F h12 x v hs w hQover,
    RMKummerPrincipalPrime.arithmeticFrobenius_eq_lambda_uniformizer
      F h12 x v hs w hQover π hπ]

theorem quotient_prime (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x y : Fˣ)
    (v : HeightOneSpectrum (𝓞 F))
    (hv : ¬ v.asIdeal ∣ RMKummerConductor.m F h12 x *
      RMKummerConductor.m F h12 y * RMKummerConductor.m F h12 (x / y)) :
    RMKummerConductor.Xi F h12 (x / y) v.asIdeal =
      RMKummerConductor.Xi F h12 x v.asIdeal *
        star (RMKummerConductor.Xi F h12 y v.asIdeal) := by
  have hx : ¬ v.asIdeal ∣ RMKummerConductor.m F h12 x := by
    intro h
    exact hv (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h (RMKummerConductor.m F h12 y))
      (RMKummerConductor.m F h12 (x / y)))
  have hy : ¬ v.asIdeal ∣ RMKummerConductor.m F h12 y := by
    intro h
    exact hv (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h (RMKummerConductor.m F h12 x))
      (RMKummerConductor.m F h12 (x / y)))
  have hxy : ¬ v.asIdeal ∣ RMKummerConductor.m F h12 (x / y) := by
    intro h
    exact hv (dvd_mul_of_dvd_right h
      (RMKummerConductor.m F h12 x * RMKummerConductor.m F h12 y))
  obtain ⟨a, ha⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v
    (WithZero.exp (-1 : ℤ))
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  let π : (v.adicCompletion F)ˣ := Units.mk0 a ha0
  have hπ : HeightOneSpectrum.adicCompletion.valuation F v (π : v.adicCompletion F) =
      WithZero.exp (-1 : ℤ) := ha
  rw [prime_eq_lambda F h12 (x / y) v hxy π hπ,
    prime_eq_lambda F h12 x v hx π hπ, prime_eq_lambda F h12 y v hy π hπ]
  have h := congrArg Units.val (RMKummerLocalSquareLaws.lambda_div F h12 x y v π)
  simpa only [Units.val_mul, RMKummerLocalSquareLaws.lambda_inv_eq_conj] using h

end
end DedekindZetaZeroFree.RMKummerQuotientPrime

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.SquarefreeRadicalRepresentatives
section







namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical nonZeroDivisors
open IsDedekindDomain

namespace KummerSquarefreeMembers

variable {F : Type} [Field F] [NumberField F]

theorem exterior_iff (A : SArithmeticData F) (c : Ideal (𝓞 F)) :
    c ⊔ uniformSquareUnitModulus A.Sf = ⊤ ↔ c ⊔ A.cS = ⊤ := by
  simp only [← Ideal.isCoprime_iff_sup_eq, uniformSquareUnitModulus,
    squareUnitModulus, SArithmeticData.cS, IsCoprime.prod_right_iff]
  constructor
  · intro h v hv
    exact (IsCoprime.pow_right_iff (squareUnitDepth_bounds v).1).mp (h v hv)
  · intro h v hv
    exact (h v hv).pow_right

def exteriorIndex (A : SArithmeticData F) (c : Ideal (𝓞 F))
    (hc : Squarefree c) (hcop : c ⊔ uniformSquareUnitModulus A.Sf = ⊤) :
    A.Exterior :=
  ⟨c, hc.ne_zero, (exterior_iff A c).mp hcop⟩

@[simp] theorem exteriorIndex_val (A : SArithmeticData F) (c : Ideal (𝓞 F))
    (hc : Squarefree c) (hcop : c ⊔ uniformSquareUnitModulus A.Sf = ⊤) :
    (exteriorIndex A c hc hcop).val = c := rfl

structure AllowedRepresentative (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) (I : A.Exterior) where
  integral : A.R
  radical : Fˣ
  generates : A.Generates I integral
  radical_eq : (radical : F) = (integral : F)
  allowed : A.IsAllowed C.correction.B radical

def chooseRepresentative (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) (I : A.Exterior) :
    AllowedRepresentative A σ η hS C I :=
  let r := (C.allowed_integral I).choose
  let a := (C.allowed_integral I).choose_spec.choose
  let h := (C.allowed_integral I).choose_spec.choose_spec
  ⟨r, a, h.1, h.2.1, h.2.2⟩

def generator (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) (c : Ideal (𝓞 F))
    (hc : Squarefree c) (hcop : c ⊔ uniformSquareUnitModulus A.Sf = ⊤) : Fˣ :=
  (chooseRepresentative A σ η hS C (exteriorIndex A c hc hcop)).radical

theorem AllowedRepresentative.isAllowedGenerator
    {A : SArithmeticData F} {σ : F →+* ℂ}
    {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
    {C : A.GeneralArithmeticContext σ η hS} {I : A.Exterior}
    (a : AllowedRepresentative A σ η hS C I) :
    A.IsAllowedGenerator C.correction.B
      (A.extendIdeal I : FractionalIdeal A.R⁰ F) a.radical := by
  refine ⟨?_, a.allowed⟩
  rw [← a.generates.2, FractionalIdeal.coeIdeal_span_singleton]
  change FractionalIdeal.spanSingleton A.R⁰ (a.integral : F) = _
  rw [← a.radical_eq]

theorem representative_top_square
    {A : SArithmeticData F} {σ : F →+* ℂ}
    {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
    {C : A.GeneralArithmeticContext σ η hS} {I : A.Exterior}
    (a : AllowedRepresentative A σ η hS C I) (hI : I.val = ⊤) :
    ∃ y : Fˣ, a.radical = y ^ 2 := by
  have hone : A.IsAllowedGenerator C.correction.B
      (A.extendIdeal I : FractionalIdeal A.R⁰ F) 1 := by
    constructor
    · simp [SArithmeticData.extendIdeal, hI, FractionalIdeal.spanSingleton_one,
        Ideal.map_top]
    · change A.sClass 1 ∈ C.correction.B
      simp
  have h := C.allowed_unique _ _ _ a.isAllowedGenerator hone
  obtain ⟨u, hu, heq⟩ := h
  change u ^ 6 = a.radical / 1 at heq
  refine ⟨u ^ 3, ?_⟩
  simpa [← pow_mul] using heq.symm

end KummerSquarefreeMembers
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.CubicSexticExteriorValues
section






namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical

namespace KummerExteriorValues

variable {F : Type} [Field F] [NumberField F]

def exteriorIndex (A : SArithmeticData F) (d : Ideal (𝓞 F))
    (hd : d ≠ ⊥) (hcop : d ⊔ uniformSquareUnitModulus A.Sf = ⊤) : A.Exterior :=
  ⟨d, hd, (KummerSquarefreeMembers.exterior_iff A d).mp hcop⟩

@[simp] theorem exteriorIndex_val (A : SArithmeticData F) (d : Ideal (𝓞 F))
    (hd : d ≠ ⊥) (hcop : d ⊔ uniformSquareUnitModulus A.Sf = ⊤) :
    (exteriorIndex A d hd hcop).val = d := rfl

def sexticValue (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) (c d : A.Exterior) : ℂ :=
  σ (A.sexticResidue d
    (KummerSquarefreeMembers.chooseRepresentative A σ η hS C c).integral)

def cubicSexticValue (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) (c d : A.Exterior) : ℂ :=
  sexticValue A σ η hS C c d ^ 3

theorem cubicSexticValue_symmetry (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) (c d : A.Exterior)
    (hcop : c.val ⊔ d.val = ⊤) :
    cubicSexticValue A σ η hS C c d = cubicSexticValue A σ η hS C d c := by
  let a := KummerSquarefreeMembers.chooseRepresentative A σ η hS C c
  let b := KummerSquarefreeMembers.chooseRepresentative A σ η hS C d
  have h := C.reciprocity.1 c d a.integral b.integral a.radical b.radical
    a.generates b.generates a.radical_eq b.radical_eq a.allowed b.allowed hcop
  exact congrArg (fun z : F => σ z ^ 3) h.symm

theorem cubicSexticValue_shared_zero (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) (c d : A.Exterior)
    (hshared : c.val ⊔ d.val ≠ ⊤) :
    cubicSexticValue A σ η hS C c d = 0 ∧
      cubicSexticValue A σ η hS C d c = 0 := by
  let a := KummerSquarefreeMembers.chooseRepresentative A σ η hS C c
  let b := KummerSquarefreeMembers.chooseRepresentative A σ η hS C d
  have h := C.reciprocity.2.2.2 c d a.integral b.integral
    a.generates b.generates hshared
  constructor
  · change σ (A.sexticResidue d a.integral) ^ 3 = 0
    rw [h.2, map_zero, zero_pow (by decide)]
  · change σ (A.sexticResidue c b.integral) ^ 3 = 0
    rw [h.1, map_zero, zero_pow (by decide)]

def ExteriorValuesSpec (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (Xi : Fˣ → Ideal (𝓞 F) → ℂ) : Prop :=
  (∀ (c : Ideal (𝓞 F)) (hc : Squarefree c)
      (hcopc : c ⊔ uniformSquareUnitModulus A.Sf = ⊤)
      (d : Ideal (𝓞 F)) (hd : d ≠ ⊥)
      (hcopd : d ⊔ uniformSquareUnitModulus A.Sf = ⊤),
    Xi (KummerSquarefreeMembers.generator A σ η hS C c hc hcopc) d =
      cubicSexticValue A σ η hS C
        (KummerSquarefreeMembers.exteriorIndex A c hc hcopc)
        (exteriorIndex A d hd hcopd)) ∧
  (∀ (c : Ideal (𝓞 F)) (hc : Squarefree c)
      (hcopc : c ⊔ uniformSquareUnitModulus A.Sf = ⊤)
      (d : Ideal (𝓞 F)) (hd : d ≠ ⊥)
      (hcopd : d ⊔ uniformSquareUnitModulus A.Sf = ⊤), c ⊔ d ≠ ⊤ →
    Xi (KummerSquarefreeMembers.generator A σ η hS C c hc hcopc) d = 0 ∧
      cubicSexticValue A σ η hS C
        (KummerSquarefreeMembers.exteriorIndex A c hc hcopc)
        (exteriorIndex A d hd hcopd) = 0) ∧
  (∀ (c d : Ideal (𝓞 F)) (hc : Squarefree c) (hd : Squarefree d)
      (hcopc : c ⊔ uniformSquareUnitModulus A.Sf = ⊤)
      (hcopd : d ⊔ uniformSquareUnitModulus A.Sf = ⊤), c ⊔ d = ⊤ →
    Xi (KummerSquarefreeMembers.generator A σ η hS C c hc hcopc) d =
      Xi (KummerSquarefreeMembers.generator A σ η hS C d hd hcopd) c)

end KummerExteriorValues
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.SquareClassImages
section







open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree
noncomputable section
set_option autoImplicit false
namespace SArithmeticData
variable {F : Type} [Field F] [NumberField F]

abbrev FiniteSquareClasses (A : SArithmeticData F) :=
  (v : {v // v ∈ A.Sf}) → ClassFieldTheory.PowerClassGroup (v.val.adicCompletion F) 2

def finiteSquareClass (A : SArithmeticData F) : A.G →* A.FiniteSquareClasses where
  toFun x v := ClassFieldTheory.powerClass (v.val.adicCompletion F) 2 (x.2 v)
  map_one' := by ext v; exact map_one _
  map_mul' := by intros; ext v; exact map_mul _ _ _

def pi₂ (A : SArithmeticData F) : A.V →* A.FiniteSquareClasses :=
  QuotientGroup.lift A.sixthPowers A.finiteSquareClass (by
    rintro x ⟨y, rfl⟩
    ext v
    apply (ClassFieldTheory.powerClass_eq_one_iff _ 2 _).mpr
    refine ⟨(y.2 v) ^ 3, ?_⟩
    change ((y.2 v) ^ 3) ^ 2 = (y ^ 6).2 v
    simp [← pow_mul])

def B₂ (A : SArithmeticData F) (B : Subgroup A.V) : Subgroup A.FiniteSquareClasses :=
  Subgroup.map A.pi₂ B

theorem finiteSquareClasses_finite (A : SArithmeticData F) : Finite A.FiniteSquareClasses := by
  letI (v : {v // v ∈ A.Sf}) : Finite
      (ClassFieldTheory.PowerClassGroup (v.val.adicCompletion F) 2) := by
    letI := ClassFieldTheory.finitePlaceCompletionValuativeRel F v.val
    letI := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v.val
    letI : CharZero (v.val.adicCompletion F) :=
      charZero_of_injective_algebraMap (algebraMap F _).injective
    exact ClassFieldTheory.powerClassGroup_finite _ 2 (by norm_num)
  infer_instance

theorem B₂_finite (A : SArithmeticData F) (B : Subgroup A.V) : Finite (A.B₂ B) := by
  letI := A.finiteSquareClasses_finite
  infer_instance

theorem finiteSquareClass_gamma_independent (A : SArithmeticData F)
    (x y : A.G) (hxy : x / y ∈ A.Gamma) :
    A.finiteSquareClass x = A.finiteSquareClass y := by
  have hker : A.finiteSquareClass (x / y) = 1 := by
    obtain ⟨z, ⟨u, hu, rfl⟩, hz⟩ := hxy
    rw [← hz]
    ext v
    apply (ClassFieldTheory.powerClass_eq_one_iff _ 2 _).mpr
    refine ⟨(A.diagonal u).2 v ^ 3, ?_⟩
    change ((A.diagonal u).2 v ^ 3) ^ 2 = (A.diagonal (u ^ 6)).2 v
    simp [map_pow, ← pow_mul]
  rw [map_div] at hker
  exact div_eq_one.mp hker

abbrev ExteriorFractional (A : SArithmeticData F) := (FractionalIdeal A.R⁰ F)ˣ

def exteriorFractional (A : SArithmeticData F) (I : A.Exterior) : A.ExteriorFractional :=
  (show IsUnit (A.extendIdeal I : FractionalIdeal A.R⁰ F) from by
    have hO : IsUnit (I.val : FractionalIdeal (𝓞 F)⁰ F) :=
      isUnit_iff_ne_zero.mpr (FractionalIdeal.coeIdeal_ne_zero.mpr I.property.1)
    change IsUnit ((Ideal.map (algebraMap (𝓞 F) A.R) I.val : Ideal A.R) :
      FractionalIdeal A.R⁰ F)
    rw [← FractionalIdeal.extendedHom_coeIdeal_eq_map (K := F) F A.R I.val]
    exact hO.map (FractionalIdeal.extendedHom F A.R)).unit

theorem exteriorFractional_val (A : SArithmeticData F) (I : A.Exterior) :
    (A.exteriorFractional I : FractionalIdeal A.R⁰ F) = A.extendIdeal I := by
  exact IsUnit.unit_spec _

namespace GeneralArithmeticContext
variable {A : SArithmeticData F} {σ : F →+* ℂ}
  {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

def squareClsGenerator (C : A.GeneralArithmeticContext σ η hS)
    (I : A.ExteriorFractional) : Fˣ :=
  Classical.choose (A.exists_allowed_generator_of_isUnit C.classGroup_trivial
    C.correction.H C.correction.B C.correction.B_complement I.val I.isUnit)

theorem squareClsGenerator_spec (C : A.GeneralArithmeticContext σ η hS)
    (I : A.ExteriorFractional) :
    A.IsAllowedGenerator C.correction.B I.val (C.squareClsGenerator I) :=
  Classical.choose_spec (A.exists_allowed_generator_of_isUnit C.classGroup_trivial
    C.correction.H C.correction.B C.correction.B_complement I.val I.isUnit)

def cls (C : A.GeneralArithmeticContext σ η hS)
    (I : A.ExteriorFractional) : A.B₂ C.correction.B :=
  ⟨A.pi₂ (A.sClass (C.squareClsGenerator I)),
    ⟨A.sClass (C.squareClsGenerator I), (C.squareClsGenerator_spec I).2, rfl⟩⟩

private theorem generator_class_independent (C : A.GeneralArithmeticContext σ η hS)
    (I : A.ExteriorFractional) (x : Fˣ)
    (hx : A.IsAllowedGenerator C.correction.B I.val x) :
    A.finiteSquareClass (A.diagonal (C.squareClsGenerator I)) =
      A.finiteSquareClass (A.diagonal x) := by
  apply A.finiteSquareClass_gamma_independent
  rw [← map_div]
  exact ⟨_, C.allowed_unique I.val _ _ (C.squareClsGenerator_spec I) hx, rfl⟩

theorem cls_top (C : A.GeneralArithmeticContext σ η hS) : C.cls 1 = 1 := by
  apply Subtype.ext
  change A.finiteSquareClass (A.diagonal (C.squareClsGenerator 1)) = 1
  have hx : A.IsAllowedGenerator C.correction.B (1 : A.ExteriorFractional).val 1 := by
    constructor
    · simp [FractionalIdeal.spanSingleton_one]
    · exact C.correction.B.one_mem
  simpa using generator_class_independent C 1 1 hx

theorem cls_mul (C : A.GeneralArithmeticContext σ η hS)
    (I J : A.ExteriorFractional) : C.cls (I * J) = C.cls I * C.cls J := by
  apply Subtype.ext
  change A.finiteSquareClass (A.diagonal (C.squareClsGenerator (I * J))) =
    A.finiteSquareClass (A.diagonal (C.squareClsGenerator I)) *
      A.finiteSquareClass (A.diagonal (C.squareClsGenerator J))
  rw [← map_mul, ← map_mul]
  apply generator_class_independent
  exact A.allowed_generator_mul C.correction.B I.val J.val _ _
    (C.squareClsGenerator_spec I) (C.squareClsGenerator_spec J)

theorem cls_allowed_generator (C : A.GeneralArithmeticContext σ η hS)
    (I : A.ExteriorFractional) (x : Fˣ)
    (hx : A.IsAllowedGenerator C.correction.B I.val x) :
    (C.cls I).val = A.finiteSquareClass (A.diagonal x) := by
  exact generator_class_independent C I x hx

def integralCls (C : A.GeneralArithmeticContext σ η hS)
    (a : Ideal (𝓞 F)) : A.B₂ C.correction.B :=
  if ha : a ≠ ⊥ ∧ a ⊔ A.cS = ⊤ then
    C.cls (A.exteriorFractional ⟨a, ha.1, ha.2⟩)
  else 1

theorem integralCls_exterior (C : A.GeneralArithmeticContext σ η hS)
    (I : A.Exterior) : C.integralCls I.val = C.cls (A.exteriorFractional I) := by
  simp only [integralCls, dif_pos I.property]
  rfl

theorem integralCls_top (C : A.GeneralArithmeticContext σ η hS) :
    C.integralCls ⊤ = 1 := by
  let T : A.Exterior := ⟨⊤, top_ne_bot, by simp⟩
  have hT : A.exteriorFractional T = 1 := by
    apply Units.ext
    rw [A.exteriorFractional_val]
    change ((Ideal.map (algebraMap (𝓞 F) A.R) ⊤ : Ideal A.R) : FractionalIdeal A.R⁰ F) = 1
    rw [Ideal.map_top, FractionalIdeal.coeIdeal_top]
  rw [show (⊤ : Ideal (𝓞 F)) = T.val from rfl, C.integralCls_exterior, hT, C.cls_top]

private theorem supported_coprime_exterior (A : SArithmeticData F)
    (qS : Ideal (𝓞 F)) (hqS : qS ≠ ⊥)
    (hsupport : ∀ v : HeightOneSpectrum (𝓞 F), qS ≤ v.asIdeal ↔ v ∈ A.Sf)
    (a : Ideal (𝓞 F)) (ha : a ⊔ qS = ⊤) : a ≠ ⊥ ∧ a ⊔ A.cS = ⊤ := by
  have hsix : Ideal.span {(6 : 𝓞 F)} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    letI := Algebra.IsIntegral.isLocalHom ℤ (𝓞 F)
    have hn : ¬ IsUnit (6 : ℤ) := by norm_num [Int.isUnit_iff]
    simpa only [map_ofNat] using
      ((isUnit_map_iff (algebraMap ℤ (𝓞 F)) (6 : ℤ)).not.mpr hn)
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hsix
  have hp0 : p ≠ ⊥ := by
    intro hz
    have h6 : (6 : 𝓞 F) ∈ p := hle (Ideal.mem_span_singleton_self _)
    rw [hz, Ideal.mem_bot] at h6
    norm_num at h6
  let v : HeightOneSpectrum (𝓞 F) := ⟨p, hp.isPrime, hp0⟩
  have hv : v ∈ A.Sf := A.above_six v (hle (Ideal.mem_span_singleton_self _))
  have hqnot : qS ≠ ⊤ := by
    intro he
    have hqv := (hsupport v).mpr hv
    rw [he] at hqv
    exact hp.ne_top (top_unique hqv)
  have ha0 : a ≠ ⊥ := by
    intro he
    rw [he, bot_sup_eq] at ha
    exact hqnot ha
  refine ⟨ha0, (A.exterior_iff ⟨a, ha0⟩).mpr ?_⟩
  intro w hw
  apply top_unique
  rw [← ha]
  exact sup_le_sup_left ((hsupport w).mpr hw) a

theorem integralCls_mul (C : A.GeneralArithmeticContext σ η hS)
    (qS : Ideal (𝓞 F)) (hqS : qS ≠ ⊥)
    (hsupport : ∀ v : HeightOneSpectrum (𝓞 F), qS ≤ v.asIdeal ↔ v ∈ A.Sf)
    (a b : Ideal (𝓞 F)) (ha : a ⊔ qS = ⊤) (hb : b ⊔ qS = ⊤) :
    C.integralCls (a * b) = C.integralCls a * C.integralCls b := by
  obtain ⟨ha0, hac⟩ := supported_coprime_exterior A qS hqS hsupport a ha
  obtain ⟨hb0, hbc⟩ := supported_coprime_exterior A qS hqS hsupport b hb
  have hab0 : a * b ≠ ⊥ := mul_ne_zero ha0 hb0
  have habc : a * b ⊔ A.cS = ⊤ := by
    rw [Ideal.mul_sup_eq_of_coprime_left hac, hbc]
  let I : A.Exterior := ⟨a, ha0, hac⟩
  let J : A.Exterior := ⟨b, hb0, hbc⟩
  let K : A.Exterior := ⟨a * b, hab0, habc⟩
  have hmul : A.exteriorFractional K = A.exteriorFractional I * A.exteriorFractional J := by
    apply Units.ext
    change (A.exteriorFractional K).val =
      (A.exteriorFractional I).val * (A.exteriorFractional J).val
    rw [A.exteriorFractional_val, A.exteriorFractional_val, A.exteriorFractional_val]
    change ((Ideal.map (algebraMap (𝓞 F) A.R) (a * b) : Ideal A.R) :
      FractionalIdeal A.R⁰ F) = _
    rw [Ideal.map_mul, FractionalIdeal.coeIdeal_mul]
    rfl
  rw [show a * b = K.val from rfl, C.integralCls_exterior,
    show a = I.val from rfl, C.integralCls_exterior,
    show b = J.val from rfl, C.integralCls_exterior, hmul, C.cls_mul]

theorem integralCls_mul_uniform (C : A.GeneralArithmeticContext σ η hS)
    (a b : Ideal (𝓞 F))
    (ha : a ⊔ uniformSquareUnitModulus A.Sf = ⊤)
    (hb : b ⊔ uniformSquareUnitModulus A.Sf = ⊤) :
    C.integralCls (a * b) = C.integralCls a * C.integralCls b := by
  exact C.integralCls_mul _ (uniformSquareUnitModulus_spec A.Sf).1
    (uniformSquareUnitModulus_spec A.Sf).2.1 a b ha hb

end GeneralArithmeticContext
end SArithmeticData
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.PrimitiveProductCharacterCompatibility
section







namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical

namespace KummerProductPrimitive
variable {F : Type} [Field F] [NumberField F]

def transport {m n : Ideal (𝓞 F)} (h : m = n)
    (χ : RayClassCharacter F m) : RayClassCharacter F n :=
  h ▸ χ

@[simp] theorem transport_apply {m n : Ideal (𝓞 F)} (h : m = n)
    (χ : RayClassCharacter F m) (I : Ideal (𝓞 F)) :
    transport h χ I = χ I := by
  subst n
  rfl

theorem transport_primitive {m n : Ideal (𝓞 F)} (h : m = n)
    (χ : RayClassCharacter F m) (hχ : χ.IsPrimitive) :
    (transport h χ).IsPrimitive := by
  subst n
  exact hχ

@[simp] theorem character_bottom {m : Ideal (𝓞 F)} (χ : RayClassCharacter F m) :
    χ ⊥ = 0 :=
  (χ.eq_zero_iff' ⊥).2 (Or.inl rfl)

def quotientRadical (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (a b : Ideal (𝓞 F)) (ha : Squarefree a) (hb : Squarefree b)
    (hqa : a ⊔ uniformSquareUnitModulus A.Sf = ⊤)
    (hqb : b ⊔ uniformSquareUnitModulus A.Sf = ⊤) : Fˣ :=
  KummerSquarefreeMembers.generator A σ η hS C a ha hqa /
    KummerSquarefreeMembers.generator A σ η hS C b hb hqb

def ExactProductOutput (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (m : Fˣ → Ideal (𝓞 F)) (Xi : (x : Fˣ) → RayClassCharacter F (m x)) : Prop :=
  ∀ (a b : Ideal (𝓞 F)) (ha : Squarefree a)
    (hqa : a ⊔ uniformSquareUnitModulus A.Sf = ⊤)
    (hb : Squarefree b) (hqb : b ⊔ uniformSquareUnitModulus A.Sf = ⊤),
    a ⊔ b = ⊤ → C.integralCls a = C.integralCls b →
    ∃ hcond : m (quotientRadical A σ η hS C a b ha hb hqa hqb) = a * b,
      (transport hcond (Xi (quotientRadical A σ η hS C a b ha hb hqa hqb))).IsPrimitive ∧
      ∀ n : Ideal (𝓞 F),
        n ⊔ (m (KummerSquarefreeMembers.generator A σ η hS C a ha hqa) *
          m (KummerSquarefreeMembers.generator A σ η hS C b hb hqb)) = ⊤ →
        transport hcond (Xi (quotientRadical A σ η hS C a b ha hb hqa hqb)) n =
          Xi (KummerSquarefreeMembers.generator A σ η hS C a ha hqa) n *
            (starRingEnd ℂ) (Xi (KummerSquarefreeMembers.generator A σ η hS C b hb hqb) n)

end KummerProductPrimitive
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.TotalQuadraticCharacterFamily
section






namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical

namespace KummerFamilyAssembly
variable {F : Type} [Field F] [NumberField F]

def trivialTop : RayClassCharacter F ⊤ where
  toFun I := if I = ⊥ then 0 else 1
  map_mul' I J := by
    simp only [Ideal.mul_eq_bot]
    by_cases hI : I = ⊥ <;> by_cases hJ : J = ⊥ <;> simp [hI, hJ]
  map_top' := by simp
  eq_zero_iff' I := by simp
  map_span' α hα _ _ := by
    simp [Ideal.span_singleton_eq_bot, hα]

@[simp] theorem trivialTop_apply (I : Ideal (𝓞 F)) :
    (trivialTop (F := F)) I = if I = ⊥ then 0 else 1 := rfl

@[simp] theorem trivialTop_bottom : (trivialTop (F := F)) ⊥ = 0 := by simp

@[simp] theorem trivialTop_nonzero (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    (trivialTop (F := F)) I = 1 := by simp [hI]

def Constrained (A : SArithmeticData F) (c : Ideal (𝓞 F)) : Prop :=
  Squarefree c ∧ c ⊔ uniformSquareUnitModulus A.Sf = ⊤

def totalConductor (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (m : Fˣ → Ideal (𝓞 F)) (c : Ideal (𝓞 F)) : Ideal (𝓞 F) :=
  if h : Constrained A c then
    m (KummerSquarefreeMembers.generator A σ η hS C c h.1 h.2)
  else ⊤

def totalCharacter (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (m : Fˣ → Ideal (𝓞 F)) (Xi : (x : Fˣ) → RayClassCharacter F (m x))
    (c : Ideal (𝓞 F)) : RayClassCharacter F (totalConductor A σ η hS C m c) :=
  if h : Constrained A c then
    KummerProductPrimitive.transport (by simp [totalConductor, h])
      (Xi (KummerSquarefreeMembers.generator A σ η hS C c h.1 h.2))
  else
    KummerProductPrimitive.transport (by simp [totalConductor, h]) (trivialTop (F := F))

@[simp] theorem totalConductor_constrained (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (m : Fˣ → Ideal (𝓞 F)) (c : Ideal (𝓞 F)) (h : Constrained A c) :
    totalConductor A σ η hS C m c =
      m (KummerSquarefreeMembers.generator A σ η hS C c h.1 h.2) := by
  simp [totalConductor, h]

@[simp] theorem totalConductor_unconstrained (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (m : Fˣ → Ideal (𝓞 F)) (c : Ideal (𝓞 F)) (h : ¬ Constrained A c) :
    totalConductor A σ η hS C m c = ⊤ := by
  simp [totalConductor, h]

@[simp] theorem totalCharacter_constrained_apply
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (m : Fˣ → Ideal (𝓞 F)) (Xi : (x : Fˣ) → RayClassCharacter F (m x))
    (c : Ideal (𝓞 F)) (h : Constrained A c) (I : Ideal (𝓞 F)) :
    totalCharacter A σ η hS C m Xi c I =
      Xi (KummerSquarefreeMembers.generator A σ η hS C c h.1 h.2) I := by
  simp [totalCharacter, h]

@[simp] theorem totalCharacter_unconstrained_apply
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (m : Fˣ → Ideal (𝓞 F)) (Xi : (x : Fˣ) → RayClassCharacter F (m x))
    (c : Ideal (𝓞 F)) (h : ¬ Constrained A c) (I : Ideal (𝓞 F)) :
    totalCharacter A σ η hS C m Xi c I = if I = ⊥ then 0 else 1 := by
  simp [totalCharacter, h]

end KummerFamilyAssembly
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.PrimeFreeFactorization
section






noncomputable section
open scoped NumberField Classical
open UniqueFactorizationMonoid
namespace DedekindZetaZeroFree.CorrectionFactors.Exponent
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F] {A : SArithmeticData F}

theorem exists_primeFree (I : A.Exterior) (p : ExteriorPrime A) :
    ∃ J : A.Exterior,
      I.val = p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val * J.val ∧
      ¬p.val.asIdeal ∣ J.val := by
  obtain ⟨n, J, hnot, heq⟩ := WfDvdMonoid.max_power_factor'
    I.property.1 p.val.prime.not_isUnit
  have hJ : J ≠ 0 := by
    intro h
    simp [h] at heq
    exact I.property.1 heq
  have hnf : (normalizedFactors J).count p.val.asIdeal = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro hmem
    exact hnot (dvd_of_mem_normalizedFactors hmem)
  have hn : idealPrimeExponent p.val.asIdeal I.val = n := by
    rw [idealPrimeExponent, heq, normalizedFactors_mul
      (pow_ne_zero n p.val.prime.ne_zero) hJ,
      p.val.irreducible.normalizedFactors_pow, Multiset.count_add]
    simp [hnf]
  have hcop : J ⊔ A.cS = ⊤ := by
    apply top_unique
    rw [← I.property.2]
    apply sup_le_sup_right
    rw [heq]
    exact Ideal.mul_le_right
  exact ⟨⟨J, hJ, hcop⟩, hn ▸ heq, hnot⟩

end DedekindZetaZeroFree.CorrectionFactors.Exponent

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.ValuationUnitParts
section







noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.CorrectionFactors.ValuationGenerator
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem exists_unitPart (C : A.GeneralArithmeticContext σ η hS)
    (I : A.Exterior) (u : A.R) (hu : A.Generates I u) (p : ExteriorPrime A) :
    ∃ v : A.R, u = generator C p ^ idealPrimeExponent p.val.asIdeal I.val * v ∧
      IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) v) := by
  obtain ⟨J, hJ, hnot⟩ := Exponent.exists_primeFree I p
  obtain ⟨r, a, hr, har, ha⟩ := C.allowed_integral J
  have hspan : Ideal.span {generator C p ^ idealPrimeExponent p.val.asIdeal I.val * r} =
      Ideal.span {u} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
      (generator_generates C p).2, hr.2, hu.2]
    change Ideal.map (algebraMap (𝓞 F) A.R) p.val.asIdeal ^ _ *
      Ideal.map (algebraMap (𝓞 F) A.R) J.val =
      Ideal.map (algebraMap (𝓞 F) A.R) I.val
    conv_rhs => rw [hJ, Ideal.map_mul, Ideal.map_pow]
  obtain ⟨eps, heps⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  refine ⟨(eps : A.R) * r, ?_, ?_⟩
  · rw [← heps]
    ring
  · rw [map_mul]
    exact (eps.isUnit.map _).mul (LocalAlgebra.generator_residue_unit J r hr p hnot)

theorem chi_eq_zero_of_decomposition (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (u v : A.R) (n : ℕ) (hn : n ≠ 0)
    (hu : u = generator C p ^ n * v) :
    chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) u) = 0 := by
  have hgen : Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (generator C p) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← (generator_generates C p).2]
    exact Ideal.mem_span_singleton_self _
  rw [hu, map_mul, map_pow, hgen, zero_pow hn, zero_mul, MulChar.map_zero]

end DedekindZetaZeroFree.CorrectionFactors.ValuationGenerator

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.ExteriorPrimeRadicalNormBound
section







open scoped NumberField
open IsDedekindDomain

namespace DedekindZetaZeroFree.Detector.Conductor.RadicalQuotient

 noncomputable def valuationIdeal (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) : Ideal (S.integer F) where
  carrier := {a | v.valuation F (a : F) < 1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change v.valuation F ((x : F) + (y : F)) < 1
    exact lt_of_le_of_lt (ValuationClass.map_add_le_max _ _ _) (max_lt hx hy)
  smul_mem' := by
    intro x y hy
    change v.valuation F ((x : F) * (y : F)) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (x.property v hv) zero_le)
      (by simpa using hy)

private lemma valuationIdeal_prime (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
    (valuationIdeal F S v hv).IsPrime := by
  constructor
  · intro h
    have hh : (1 : S.integer F) ∈ valuationIdeal F S v hv := by rw [h]; trivial
    change v.valuation F (1 : F) < 1 at hh
    simpa using hh
  · intro x y hxy
    change v.valuation F ((x : F) * (y : F)) < 1 at hxy
    change v.valuation F (x : F) < 1 ∨ v.valuation F (y : F) < 1
    by_contra h
    have h' := not_or.mp h
    have hx : v.valuation F (x : F) = 1 := le_antisymm (x.property v hv) (le_of_not_gt h'.1)
    have hy : v.valuation F (y : F) = 1 := le_antisymm (y.property v hv) (le_of_not_gt h'.2)
    simpa [map_mul, hx, hy] using hxy

private lemma valuationIdeal_comap (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
    Ideal.comap (algebraMap (𝓞 F) (S.integer F)) (valuationIdeal F S v hv) = v.asIdeal := by
  ext r
  change v.valuation F (algebraMap (𝓞 F) (S.integer F) r : F) < 1 ↔ r ∈ v.asIdeal
  change v.valuation F (r : F) < 1 ↔ r ∈ v.asIdeal
  exact v.valuation_lt_one_iff_mem r

theorem exterior_prime_product_le_radical_index
    (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    [IsPrincipalIdealRing (S.integer F)]
    (a : S.integer F) (ha : a ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, v ∉ S ∧ v.valuation F (a : F) < 1) :
    (∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ)) ≤
      (Nat.card ((S.integer F) ⧸ (Ideal.span {a}).radical) : ℝ) := by
  classical
  let R := S.integer F
  let J : Ideal R := (Ideal.span {a}).radical
  let I : Ideal (𝓞 F) := Ideal.comap (algebraMap (𝓞 F) R) J
  have hfinite : Finite (R ⧸ Ideal.span {a}) := by
    obtain ⟨Sf, hSf⟩ := hS.exists_finset_coe
    subst S
    exact (sProductModulus_eq_principalIdeal_index F Sf a ha).1
  have hfiniteJ : Finite (R ⧸ J) :=
    Finite.of_surjective _ (Ideal.Quotient.factor_surjective
      (Ideal.le_radical (I := Ideal.span {a})))
  letI := hfiniteJ
  have hIJ : Nat.card ((𝓞 F) ⧸ I) ≤ Nat.card (R ⧸ J) :=
    Nat.card_le_card_of_injective _ (Ideal.quotientMap_injective (f := algebraMap (𝓞 F) R) (I := J))
  have hIp : ∀ v ∈ T, I ≤ v.asIdeal := by
    intro v hv
    have hvS := (hT v hv).1
    have hle : Ideal.span {a} ≤ valuationIdeal F S v hvS := by
      rw [Ideal.span_le]
      intro x hx
      have heq : x = a := Set.mem_singleton_iff.mp hx
      subst x
      exact (hT v hv).2
    have hr : J ≤ valuationIdeal F S v hvS :=
      (valuationIdeal_prime F S v hvS).radical_le_iff.mpr hle
    exact (Ideal.comap_mono hr).trans_eq (valuationIdeal_comap F S v hvS)
  let P : T → Ideal (𝓞 F) := fun v => v.val.asIdeal
  have hpair : Pairwise (fun v w => IsCoprime (P v) (P w)) := by
    intro v w hn
    rw [Ideal.isCoprime_iff_sup_eq]
    exact v.val.isMaximal.coprime_of_ne w.val.isMaximal
      (fun h => hn (Subtype.ext (HeightOneSpectrum.ext h)))
  have hprod : (∏ v : T, P v) = ⨅ v : T, P v := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := P) (fun v _ w _ hn => hpair hn)
  have hPI : (∏ v : T, P v) ≥ I := by
    rw [hprod]
    exact le_iInf fun v => hIp v.val v.property
  have hdiv : Ideal.absNorm (∏ v : T, P v) ∣ Ideal.absNorm I :=
    Ideal.absNorm_dvd_absNorm_of_le hPI
  have hnorm : Ideal.absNorm (∏ v : T, P v) ≤ Nat.card (R ⧸ J) := by
    calc
      _ ≤ Ideal.absNorm I := Nat.le_of_dvd (by
        letI : Finite ((𝓞 F) ⧸ I) := Finite.of_injective _
          (Ideal.quotientMap_injective (f := algebraMap (𝓞 F) R) (I := J))
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
        exact Nat.card_pos) hdiv
      _ = Nat.card ((𝓞 F) ⧸ I) := by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      _ ≤ _ := hIJ
  simpa only [map_prod, Finset.prod_coe_sort, Nat.cast_prod, P, R, J] using
    (show (Ideal.absNorm (∏ v : T, P v) : ℝ) ≤ (Nat.card (R ⧸ J) : ℝ) from
      Nat.cast_le.mpr hnorm)

end DedekindZetaZeroFree.Detector.Conductor.RadicalQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.StandardResidueTraceCharacter
section









noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.PrincipalMellinSource.ProfileCore.FixedSupport

variable {F : Type} [Field F] [NumberField F]

abbrev StandardResidue (p : KPFinitePlace F) :=
  IsLocalRing.ResidueField (p.adicCompletionIntegers F)

def standardReduction (p : KPFinitePlace F) :
    p.adicCompletionIntegers F →+* StandardResidue p := IsLocalRing.residue _

def standardResidueFieldEquiv (p : KPFinitePlace F) :
    StandardResidue p ≃+* (𝓞 F ⧸ p.asIdeal) :=
  (GlobalClassFieldTheory.ClassFieldAxiom.ringOfIntegersQuotientEquivAdicResidueField p).symm

instance standardResidueFinite (p : KPFinitePlace F) : Finite (StandardResidue p) := by
  letI := Ideal.finiteQuotientOfFreeOfNeBot p.asIdeal p.ne_bot
  exact Finite.of_equiv (𝓞 F ⧸ p.asIdeal) (standardResidueFieldEquiv p).symm.toEquiv

end DedekindZetaZeroFree.PrincipalMellinSource.ProfileCore.FixedSupport

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.DivisorBoundsAndDampedTails
section






open scoped NumberField Topology
open Filter
open scoped Topology

namespace DedekindZetaZeroFree.Detector

open UniqueFactorizationMonoid

noncomputable def idealDivisorCount (F : Type) [Field F] [NumberField F]
    (n : Ideal (𝓞 F)) : ℕ :=
  Set.ncard {d : Ideal (𝓞 F) | d ≠ ⊥ ∧ d ∣ n}

noncomputable def idealNormCount (F : Type) [Field F] [NumberField F] (X : ℝ) : ℕ :=
  Set.ncard {n : Ideal (𝓞 F) | n ≠ ⊥ ∧ (Ideal.absNorm n : ℝ) ≤ X}

theorem ideal_divisors_finite (F : Type) [Field F] [NumberField F]
    (n : Ideal (𝓞 F)) (hn : n ≠ ⊥) :
    {d : Ideal (𝓞 F) | d ≠ ⊥ ∧ d ∣ n}.Finite := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine (Ring.HasFiniteQuotients.finite_setOfPred_mem x hx0).subset ?_
  intro d hd
  exact Ideal.le_of_dvd hd.2 hx

theorem ideals_bounded_norm_finite (F : Type) [Field F] [NumberField F] (X : ℝ) :
    {n : Ideal (𝓞 F) | n ≠ ⊥ ∧ (Ideal.absNorm n : ℝ) ≤ X}.Finite := by
  refine (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊X⌋₊).subset ?_
  intro n hn
  exact Nat.le_floor hn.2

private theorem divisor_card (F : Type) [Field F] [NumberField F] (n : Ideal (𝓞 F)) (hn : n ≠ ⊥) :
    idealDivisorCount F n ≤ ∏ p ∈ (normalizedFactors n).toFinset, ((normalizedFactors n).count p + 1) := by
  classical
  let s := (normalizedFactors n).toFinset
  let D := {d : Ideal (𝓞 F) | d ≠ ⊥ ∧ d ∣ n}
  haveI := (ideal_divisors_finite F n hn).fintype
  let f : D → ((p : s) → Fin ((normalizedFactors n).count p.val + 1)) := fun d p =>
    ⟨(normalizedFactors d.val).count p.val, Nat.lt_succ_of_le
      (Multiset.count_le_of_le p.val ((dvd_iff_normalizedFactors_le_normalizedFactors d.property.1 hn).mp d.property.2))⟩
  have hf : Function.Injective f := by
    intro a b hab
    have he : normalizedFactors a.val = normalizedFactors b.val := by
      apply Multiset.ext.mpr
      intro p
      by_cases hp : p ∈ s
      · exact congrArg Fin.val (congrFun hab ⟨p, hp⟩)
      · have hpa : p ∉ normalizedFactors a.val := by
          intro H
          exact hp (Multiset.mem_toFinset.mpr (Multiset.mem_of_le
            ((dvd_iff_normalizedFactors_le_normalizedFactors a.property.1 hn).mp a.property.2) H))
        have hpb : p ∉ normalizedFactors b.val := by
          intro H
          exact hp (Multiset.mem_toFinset.mpr (Multiset.mem_of_le
            ((dvd_iff_normalizedFactors_le_normalizedFactors b.property.1 hn).mp b.property.2) H))
        rw [Multiset.count_eq_zero.mpr hpa, Multiset.count_eq_zero.mpr hpb]
    apply Subtype.ext
    rw [← Ideal.prod_normalizedFactors_eq_self a.property.1,
      ← Ideal.prod_normalizedFactors_eq_self b.property.1, he]
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_pi] at hc
  simp only [Fintype.card_fin, Finset.prod_coe_sort] at hc
  change Fintype.card D ≤ ∏ p : s, ((normalizedFactors n).count p.val + 1) at hc
  rw [Finset.prod_coe_sort s (fun p => (normalizedFactors n).count p + 1)] at hc
  simpa only [idealDivisorCount, D, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, s] using hc
private theorem local_bound (a : ℝ) (ha : 1 < a) (k : ℕ) :
    (k + 1 : ℝ) ≤ (1 + (a-1)⁻¹) * a^k := by
  have h := k.cast_le_pow_div_sub ha
  have hp : 1 ≤ a^k := one_le_pow₀ ha.le
  rw [div_eq_mul_inv] at h
  nlinarith
private theorem local_large (a : ℝ) (ha : 2 ≤ a) (k : ℕ) :
    (k+1:ℝ) ≤ a^k := by
  have h : (k+1:ℝ) ≤ (2:ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hp : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      norm_num only [Nat.cast_add, Nat.cast_one]
      nlinarith
  exact h.trans (pow_le_pow_left₀ (by norm_num) ha k)

theorem ideal_divisor_bound (F : Type) [Field F] [NumberField F]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : Ideal (𝓞 F), n ≠ ⊥ →
      (idealDivisorCount F n : ℝ) ≤ C * (Ideal.absNorm n : ℝ) ^ ε := by
  classical
  let a : ℝ := (2:ℝ)^ε
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) hε
  let B : ℝ := 1 + (a-1)⁻¹
  have hB : 1 ≤ B := by dsimp [B]; have := inv_nonneg.mpr (sub_nonneg.mpr ha.le); linarith
  let T : ℝ := (2:ℝ)^ε⁻¹
  let e : Finset (Ideal (𝓞 F)) := (ideals_bounded_norm_finite F T).toFinset
  refine ⟨B^e.card, pow_pos (lt_of_lt_of_le zero_lt_one hB) _, ?_⟩
  intro n hn
  let s := (normalizedFactors n).toFinset
  have hp (p : Ideal (𝓞 F)) (hps : p ∈ s) : Prime p :=
    prime_of_normalized_factor p (Multiset.mem_toFinset.mp hps)
  have hlocal (p : Ideal (𝓞 F)) (hps : p ∈ s) :
      (((normalizedFactors n).count p + 1 : ℕ) : ℝ) ≤
      (if p ∈ e then B else 1) * ((Ideal.absNorm p : ℝ)^ε)^((normalizedFactors n).count p) := by
    have hNp : 2 ≤ (Ideal.absNorm p : ℝ) := idealNorm_prime_ge_two p (hp p hps)
    have hap : a ≤ (Ideal.absNorm p : ℝ)^ε := Real.rpow_le_rpow (by norm_num) hNp hε.le
    by_cases hpe : p ∈ e
    · rw [if_pos hpe]
      have hb := local_bound a ha ((normalizedFactors n).count p)
      norm_num only [Nat.cast_add, Nat.cast_one]
      exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hap _) (by linarith : 0 ≤ B))
    · rw [if_neg hpe, one_mul]
      have hT : T ≤ (Ideal.absNorm p : ℝ) := by
        by_contra H
        apply hpe
        apply (ideals_bounded_norm_finite F T).mem_toFinset.mpr
        exact ⟨(hp p hps).ne_zero, le_of_lt (lt_of_not_ge H)⟩
      have htwo : (2:ℝ) ≤ (Ideal.absNorm p : ℝ)^ε := by
        have H := Real.rpow_le_rpow (show 0 ≤ T by positivity) hT hε.le
        have he : T^ε = (2:ℝ) := Real.rpow_inv_rpow (by norm_num) hε.ne'
        rwa [he] at H
      norm_num only [Nat.cast_add, Nat.cast_one]
      exact local_large _ htwo _
  have hconst : (∏ p ∈ s, if p ∈ e then B else 1) ≤ B^e.card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hB
    apply Finset.card_le_card
    intro p hps
    exact (Finset.mem_filter.mp hps).2
  have hnorm : (∏ p ∈ s, (Ideal.absNorm p : ℝ)^((normalizedFactors n).count p)) = (Ideal.absNorm n : ℝ) := by
    have hid := Ideal.prod_normalizedFactors_eq_self hn
    rw [Finset.prod_multiset_count] at hid
    have H := congrArg (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ)) hid
    simpa only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow, s] using H
  have heq : (∏ p ∈ s, ((Ideal.absNorm p : ℝ)^ε)^((normalizedFactors n).count p)) =
      (Ideal.absNorm n : ℝ)^ε := by
    calc
      _ = ∏ p ∈ s, ((Ideal.absNorm p : ℝ)^((normalizedFactors n).count p))^ε := by
        apply Finset.prod_congr rfl
        intro p hps
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
      _ = (∏ p ∈ s, (Ideal.absNorm p : ℝ)^((normalizedFactors n).count p))^ε :=
        Real.finsetProd_rpow s _ (fun p _ => by positivity) ε
      _ = _ := by rw [hnorm]
  calc
    _ ≤ ∏ p ∈ s, (((normalizedFactors n).count p + 1 : ℕ) : ℝ) := by
      exact_mod_cast divisor_card F n hn
    _ ≤ ∏ p ∈ s, (if p ∈ e then B else 1) * ((Ideal.absNorm p : ℝ)^ε)^((normalizedFactors n).count p) :=
      Finset.prod_le_prod₀ (fun p _ => by positivity) hlocal
    _ = (∏ p ∈ s, if p ∈ e then B else 1) * (Ideal.absNorm n : ℝ)^ε := by
      rw [Finset.prod_mul_distrib, heq]
    _ ≤ _ := mul_le_mul_of_nonneg_right hconst (by positivity)

private theorem sqrt_sum (N : ℕ) : (∑ i ∈ Finset.range N, ((i+1:ℕ):ℝ)^(-(1/2:ℝ))) ≤ 2 * Real.sqrt N := by
  have step (i : ℕ) : ((i+1:ℕ):ℝ)^(-(1/2:ℝ)) ≤ 2 * (Real.sqrt (i+1) - Real.sqrt i) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    norm_num only [Nat.cast_add, Nat.cast_one]
    have hp : 0 < Real.sqrt (i+1) := Real.sqrt_pos.2 (by positivity)
    rw [inv_eq_one_div, div_le_iff₀ hp]
    have h1 := Real.sq_sqrt (show 0 ≤ (i:ℝ)+1 by positivity)
    have h0 := Real.sq_sqrt (show 0 ≤ (i:ℝ) by positivity)
    have hd := sq_nonneg (Real.sqrt (i+1) - Real.sqrt i)
    norm_num only [Nat.cast_add, Nat.cast_one]
    nlinarith
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h := step N
    norm_num only [Nat.cast_add, Nat.cast_one] at *
    linarith

private theorem weighted {F : Type} [Field F] [NumberField F] (K : ℝ)
    (hK : ∀ X : ℝ, 1 ≤ X → ((normBoundedIdeals F X).ncard : ℝ) ≤ K * X)
    (u : Finset (NonzeroIdeal F)) (N : ℕ)
    (hN : ∀ I ∈ u, Ideal.absNorm I.val ≤ N)
    (g : ℕ → ℝ) (hg0 : 0 ≤ g) (hg : Antitone g) :
    ∑ I ∈ u, g (Ideal.absNorm I.val - 1) ≤ K * ∑ i ∈ Finset.range N, g i := by
  let f : ℕ → ℝ := fun i => ((u.filter (fun I => Ideal.absNorm I.val - 1 = i)).card : ℝ)
  have hsum (k : ℕ) : ∑ i ∈ Finset.range k, f i =
      ((u.filter (fun I => Ideal.absNorm I.val - 1 < k)).card : ℝ) := by
    simp only [f, ← Finset.sum_boole]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I hI
    simp
  have hfc (k : ℕ) (hk : k ≤ N) : ∑ i ∈ Finset.range k, f i ≤
      ∑ i ∈ Finset.range k, K := by
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    by_cases hk0 : k = 0
    · simp [hk0]
    have hsub : (↑(u.filter (fun I => Ideal.absNorm I.val - 1 < k)) : Set (NonzeroIdeal F)) ⊆
        normBoundedIdeals F k := by
      intro I hI
      have hi := (Finset.mem_filter.mp hI).2
      have hp := (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr I.property))
      change (Ideal.absNorm I.val : ℝ) ≤ (k : ℝ)
      exact_mod_cast (show Ideal.absNorm I.val ≤ k by omega)
    have hc := Set.ncard_le_ncard hsub (normBoundedIdeals_finite F k)
    have hb := hK k (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk0))
    exact (by exact_mod_cast hc : ((u.filter (fun I => Ideal.absNorm I.val - 1 < k)).card : ℝ) ≤
      ((normBoundedIdeals F k).ncard : ℝ)).trans hb
  have he : ∑ I ∈ u, g (Ideal.absNorm I.val - 1) = ∑ i ∈ Finset.range N, f i * g i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun I : NonzeroIdeal F => Ideal.absNorm I.val - 1)
      (t := Finset.range N) (fun I hI => Finset.mem_range.mpr (by have := hN I hI; have := (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr I.property)); omega))]
    apply Finset.sum_congr rfl
    intro i hi
    calc ∑ I ∈ u with Ideal.absNorm I.val - 1 = i, g (Ideal.absNorm I.val - 1)
        = ∑ I ∈ u with Ideal.absNorm I.val - 1 = i, g i := by
            apply Finset.sum_congr rfl
            intro I hI
            rw [(Finset.mem_filter.mp hI).2]
         _ = f i * g i := by simp [f, nsmul_eq_mul]
  rw [he, Finset.mul_sum]
  exact Finset.sum_mul_le_sum_mul_of_sum_range_le hfc hg0 (hg.antitoneOn _)

theorem ideal_norm_summation_bounds (F : Type) [Field F] [NumberField F] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (idealNormCount F X : ℝ) ≤ C * X ∧
      (∑ᶠ d : Ideal (𝓞 F),
        if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X then
          (Ideal.absNorm d : ℝ) ^ (-(1 / 2 : ℝ)) else 0) ≤ C * X ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨K, K', hK0, hK'0, hKall⟩ := ideal_counting_harmonic_bounds F
  have hK : ∀ X : ℝ, 1 ≤ X → ((normBoundedIdeals F X).ncard : ℝ) ≤ K * X := by
    simpa using (hKall Set.univ).1
  have himage (X : ℝ) : (fun I : NonzeroIdeal F => I.val) '' normBoundedIdeals F X =
      {n : Ideal (𝓞 F) | n ≠ ⊥ ∧ (Ideal.absNorm n : ℝ) ≤ X} := by
    ext n
    constructor
    · rintro ⟨I, hI, rfl⟩
      exact ⟨I.property, hI⟩
    · intro hn
      exact ⟨⟨n, hn.1⟩, hn.2, rfl⟩
  refine ⟨2*K, by positivity, ?_⟩
  intro X hX
  constructor
  · have he : idealNormCount F X = (normBoundedIdeals F X).ncard := by
      rw [idealNormCount, ← himage]
      exact Set.InjOn.ncard_image (fun a _ b _ h => Subtype.ext h)
    rw [he]
    have := hK X hX
    nlinarith
  · let u := (normBoundedIdeals_finite F X).toFinset
    let v := (ideals_bounded_norm_finite F X).toFinset
    have he : (∑ᶠ d : Ideal (𝓞 F), if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X then
        (Ideal.absNorm d : ℝ)^(-(1/2:ℝ)) else 0) =
        ∑ I ∈ u, (Ideal.absNorm I.val : ℝ)^(-(1/2:ℝ)) := by
      rw [finsum_eq_sum_of_support_subset (s := v)]
      · have hv : v = u.image (fun I : NonzeroIdeal F => I.val) := by
          apply Finset.coe_injective
          simpa only [v, u, Finset.coe_image, Set.Finite.coe_toFinset] using (himage X).symm
        rw [hv]
        rw [Finset.sum_image (g := fun I : NonzeroIdeal F => I.val) (fun a _ b _ h => Subtype.ext h)]
        apply Finset.sum_congr rfl
        intro I hI
        have hmem : I ∈ normBoundedIdeals F X := (normBoundedIdeals_finite F X).mem_toFinset.mp hI
        rw [if_pos ⟨I.property, hmem⟩]
      · intro n hn
        apply (Set.Finite.mem_toFinset _).mpr
        by_contra H
        simp only [Function.mem_support] at hn
        exact hn (if_neg H)
    rw [he]
    let g : ℕ → ℝ := fun i => ((i+1:ℕ):ℝ)^(-(1/2:ℝ))
    have hg : Antitone g := by
      intro i j hij
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.succ_le_succ hij) (by norm_num)
    have hw := weighted K hK u ⌊X⌋₊ (fun I hI => by
      have hmem : I ∈ normBoundedIdeals F X := (normBoundedIdeals_finite F X).mem_toFinset.mp hI
      exact Nat.le_floor (show (Ideal.absNorm I.val : ℝ) ≤ X from hmem))
      g (fun i => by dsimp [g]; positivity) hg
    have he2 : (fun I : NonzeroIdeal F => g (Ideal.absNorm I.val - 1)) =
        (fun I => (Ideal.absNorm I.val : ℝ)^(-(1/2:ℝ))) := by
      funext I
      simp only [g, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr I.property))]
    rw [he2] at hw
    calc
      _ ≤ K * ∑ i ∈ Finset.range ⌊X⌋₊, g i := hw
      _ ≤ K * (2 * Real.sqrt ⌊X⌋₊) := mul_le_mul_of_nonneg_left (sqrt_sum _) hK0.le
      _ ≤ K * (2 * Real.sqrt X) := by gcongr; exact Nat.floor_le (by linarith)
      _ = _ := by rw [← Real.sqrt_eq_rpow]; ring

noncomputable def idealDampedTail (F : Type) [Field F] [NumberField F]
    (α : ℝ → Ideal (𝓞 F) → ℝ) (X β : ℝ) : ℝ :=
  ∑' n : Ideal (𝓞 F),
    if n ≠ ⊥ ∧ X ^ (11 : ℕ) < (Ideal.absNorm n : ℝ) then
      |α X n| * (Ideal.absNorm n : ℝ) ^ (-β) *
        Real.exp (-(Ideal.absNorm n : ℝ) / X ^ (10 : ℕ)) else 0

private theorem exp_poly_bound (t : ℝ) (ht : 0 < t) :
    Real.exp (-t) ≤ 6 / t ^ 3 := by
  have h := Real.pow_div_factorial_le_exp t ht.le 3
  norm_num at h
  rw [Real.exp_neg]
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos ht _)).mpr
  nlinarith
private theorem term_bound (C X β N A : ℝ) (hC : 0 < C) (hX : 2 ≤ X)
    (hβ : (0.996 : ℝ) ≤ β) (hN : 1 ≤ N) (hA : 0 ≤ A) (hAC : A ≤ C * N) :
    A * N ^ (-β) * Real.exp (-N / X ^ (10 : ℕ)) ≤
      C * 6 * X ^ (30 : ℕ) * N ^ (-(2 : ℝ)) := by
  have hXp : 0 < X := by linarith
  have hNp : 0 < N := by linarith
  have hr : N ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  have he : Real.exp (-N / X ^ (10 : ℕ)) ≤ 6 / (N / X ^ (10 : ℕ)) ^ 3 := by
    simpa only [neg_div] using exp_poly_bound (N / X ^ (10 : ℕ)) (by positivity)
  have hm : A * N ^ (-β) ≤ C * N :=
    le_trans (mul_le_of_le_one_right hA hr) hAC
  calc
    _ ≤ (C * N) * (6 / (N / X ^ (10 : ℕ)) ^ 3) :=
      mul_le_mul hm he (Real.exp_nonneg _) (by positivity)
    _ = C * 6 * X ^ (30 : ℕ) * N ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hNp.le, Real.rpow_two]
      field_simp

theorem ideal_damped_tail_summable (F : Type) [Field F] [NumberField F]
    (α : ℝ → Ideal (𝓞 F) → ℝ)
    (hα : ∀ X : ℝ, 2 ≤ X → ∀ n : Ideal (𝓞 F), n ≠ ⊥ →
      |α X n| ≤ (idealDivisorCount F n : ℝ))
    (X β : ℝ) (hX : 2 ≤ X) (hβ : (0.996 : ℝ) ≤ β) :
    Summable (fun n : Ideal (𝓞 F) =>
      if n ≠ ⊥ ∧ X ^ (11 : ℕ) < (Ideal.absNorm n : ℝ) then
        |α X n| * (Ideal.absNorm n : ℝ) ^ (-β) *
          Real.exp (-(Ideal.absNorm n : ℝ) / X ^ (10 : ℕ)) else 0) := by
  classical
  obtain ⟨C, hC, hCn⟩ := ideal_divisor_bound F 1 (by norm_num)
  have hs := (ideal_norm_rpow_summable F 2 (by norm_num)).mul_left (C * 6 * X ^ (30 : ℕ))
  have hsub : Summable (fun n : NonzeroIdeal F =>
      if X ^ (11 : ℕ) < (Ideal.absNorm n.1 : ℝ) then
        |α X n.1| * (Ideal.absNorm n.1 : ℝ) ^ (-β) *
          Real.exp (-(Ideal.absNorm n.1 : ℝ) / X ^ (10 : ℕ)) else 0) := by
    apply hs.of_nonneg_of_le
    · intro n
      split_ifs <;> positivity
    · intro n
      change _ ≤ C * 6 * X ^ (30 : ℕ) * (Ideal.absNorm n.1 : ℝ) ^ (-(2 : ℝ))
      split_ifs
      · apply term_bound C X β _ _ hC hX hβ
        · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr n.2)
        · exact abs_nonneg _
        · simpa only [Real.rpow_one] using (hα X hX n.1 n.2).trans (hCn n.1 n.2)
      · positivity
  have hh := (summable_subtype_iff_indicator (s := {n : Ideal (𝓞 F) | n ≠ ⊥})
    (f := fun n => if X ^ (11 : ℕ) < (Ideal.absNorm n : ℝ) then
      |α X n| * (Ideal.absNorm n : ℝ) ^ (-β) * Real.exp (-(Ideal.absNorm n : ℝ) / X ^ (10 : ℕ)) else 0)).mp hsub
  apply hh.congr
  intro n
  simp only [Set.indicator_apply, Set.mem_setOf_eq, ← ite_and]

private theorem split_term_bound (C X β N A : ℝ) (hC : 0 < C) (hX : 2 ≤ X)
    (hβ : (0.996 : ℝ) ≤ β) (hN : 1 ≤ N) (hNX : X ^ (11 : ℕ) < N)
    (hA : 0 ≤ A) (hAC : A ≤ C * N) :
    A * N ^ (-β) * Real.exp (-N / X ^ (10 : ℕ)) ≤
      C * 48 * X ^ (30 : ℕ) * Real.exp (-X / 2) * N ^ (-(2 : ℝ)) := by
  have hXp : 0 < X := by linarith
  have hNp : 0 < N := by linarith
  have hr : N ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  have he : Real.exp (-N / (2 * X ^ (10 : ℕ))) ≤ 6 / (N / (2 * X ^ (10 : ℕ))) ^ 3 := by
    simpa only [neg_div] using exp_poly_bound (N / (2 * X ^ (10 : ℕ))) (by positivity)
  have hf : Real.exp (-N / (2 * X ^ (10 : ℕ))) ≤ Real.exp (-X / 2) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * X ^ (10 : ℕ)) (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith [show X ^ (11 : ℕ) = X * X ^ (10 : ℕ) by ring]
  have hm : A * N ^ (-β) ≤ C * N :=
    le_trans (mul_le_of_le_one_right hA hr) hAC
  have heq : -N / X ^ (10 : ℕ) = -N / (2 * X ^ (10 : ℕ)) + -N / (2 * X ^ (10 : ℕ)) := by ring
  rw [heq, Real.exp_add, ← mul_assoc]
  calc
    _ ≤ ((C * N) * Real.exp (-X / 2)) * (6 / (N / (2 * X ^ (10 : ℕ))) ^ 3) :=
      mul_le_mul (mul_le_mul hm hf (Real.exp_nonneg _) (by positivity)) he
        (Real.exp_nonneg _) (by positivity)
    _ = C * 48 * X ^ (30 : ℕ) * Real.exp (-X / 2) * N ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hNp.le, Real.rpow_two]
      field_simp
      norm_num
private theorem base_summable (F : Type) [Field F] [NumberField F] :
    Summable (fun n : Ideal (𝓞 F) => if n ≠ ⊥ then
      (Ideal.absNorm n : ℝ) ^ (-(2 : ℝ)) else 0) := by
  have hs := ideal_norm_rpow_summable F 2 (by norm_num)
  have hh := (summable_subtype_iff_indicator (s := {n : Ideal (𝓞 F) | n ≠ ⊥})
    (f := fun n : Ideal (𝓞 F) => (Ideal.absNorm n : ℝ) ^ (-(2 : ℝ)))).mp
    (show Summable (fun n : NonzeroIdeal F =>
        (Ideal.absNorm n.1 : ℝ) ^ (-(2 : ℝ))) by exact hs)
  apply hh.congr
  intro n
  simp [Set.indicator_apply]

theorem ideal_damped_tail_uniform (F : Type) [Field F] [NumberField F]
    (α : ℝ → Ideal (𝓞 F) → ℝ)
    (hα : ∀ X : ℝ, 2 ≤ X → ∀ n : Ideal (𝓞 F), n ≠ ⊥ →
      |α X n| ≤ (idealDivisorCount F n : ℝ)) :
    ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ β : ℝ, (0.996 : ℝ) ≤ β →
        |idealDampedTail F α X β| < δ := by
  classical
  obtain ⟨C, hC, hCn⟩ := ideal_divisor_bound F 1 (by norm_num)
  let T := ∑' n : Ideal (𝓞 F), if n ≠ ⊥ then
    (Ideal.absNorm n : ℝ) ^ (-(2 : ℝ)) else 0
  have hT : 0 ≤ T := tsum_nonneg (by intro n; split_ifs <;> positivity)
  have tend : Tendsto (fun X : ℝ => (C * 48 * T) *
      (X ^ (30 : ℕ) * Real.exp (-X / 2))) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (30 : ℝ) (1 / 2 : ℝ)
      (by norm_num)
    convert (tendsto_const_nhds (x := C * 48 * T)).mul h using 1
    · ext x; rw [show (30 : ℝ) = (30 : ℕ) by norm_num, Real.rpow_natCast]; congr 2; ring
    · simp
  intro δ hδ
  have ev : ∀ᶠ X : ℝ in atTop,
      (C * 48 * T) * (X ^ (30 : ℕ) * Real.exp (-X / 2)) < δ :=
    tend.eventually (gt_mem_nhds hδ)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp ev
  refine ⟨max 2 X₁, le_max_left _ _, ?_⟩
  intro X hX β hβ
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hhX : X₁ ≤ X := (le_max_right _ _).trans hX
  have hs := ideal_damped_tail_summable F α hα X β hX2 hβ
  let b : Ideal (𝓞 F) → ℝ := fun n => if n ≠ ⊥ then
    (Ideal.absNorm n : ℝ) ^ (-(2 : ℝ)) else 0
  let D : ℝ := C * 48 * X ^ (30 : ℕ) * Real.exp (-X / 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb := (base_summable F).mul_left D
  have hle : idealDampedTail F α X β ≤ D * T := by
    change _ ≤ D * ∑' n, b n
    rw [idealDampedTail, ← (base_summable F).tsum_mul_left]
    apply hs.tsum_le_tsum _ hb
    intro n
    by_cases hn : n ≠ ⊥ ∧ X ^ (11 : ℕ) < (Ideal.absNorm n : ℝ)
    · simp only [if_pos hn, b, if_pos hn.1]
      apply split_term_bound C X β _ _ hC hX2 hβ _ hn.2 (abs_nonneg _)
      · simpa only [Real.rpow_one] using (hα X hX2 n hn.1).trans (hCn n hn.1)
      · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hn.1)
    · simp only [if_neg hn, b]
      split_ifs <;> positivity
  have hn : 0 ≤ idealDampedTail F α X β := by
    apply tsum_nonneg
    intro n
    split_ifs <;> positivity
  rw [abs_of_nonneg hn]
  apply lt_of_le_of_lt hle
  convert hX₁ X hhX using 1
  dsimp [D]
  ring

end DedekindZetaZeroFree.Detector

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.AdditiveCoefficientEnergy
section






section

namespace DedekindZetaZeroFree.ProbeCoefficientEnergy
noncomputable section
open scoped Classical

theorem finite_row_minkowski {ι κ : Type*} (M : Finset ι)
    (f : κ → ι → ℂ) (u : κ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ j, 0 ≤ u j) (hsum : Summable u)
    (hmode : ∀ j, (∑ m ∈ M, ‖f j m‖ ^ 2) ≤ B * (u j) ^ 2) :
    (∀ m ∈ M, Summable (fun j => f j m)) ∧
      (∑ m ∈ M, ‖∑' j, f j m‖ ^ 2) ≤ B * (∑' j, u j) ^ 2 := by
  classical
  let g : κ → EuclideanSpace ℂ ↥M := fun j => WithLp.toLp 2 (fun m : ↥M => f j m.1)

  have hgnorm_sq : ∀ j, ‖g j‖ ^ 2 = ∑ m ∈ M, ‖f j m‖ ^ 2 := by
    intro j
    rw [EuclideanSpace.norm_sq_eq]
    simp only [g, PiLp.toLp_apply]
    rw [← Finset.sum_subtype M (fun x => Iff.rfl) (fun a => ‖f j a‖ ^ 2)]

  have hgnorm : ∀ j, ‖g j‖ ≤ Real.sqrt B * u j := by
    intro j
    have h1 : ‖g j‖ ^ 2 ≤ B * (u j) ^ 2 := by rw [hgnorm_sq j]; exact hmode j
    have h2 : ‖g j‖ ≤ Real.sqrt (B * (u j) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (g j))]
      exact Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul hB, Real.sqrt_sq (hu j)] at h2
  have hsumg : Summable g :=
    Summable.of_norm_bounded (hsum.mul_left (Real.sqrt B)) hgnorm
  have hsum_norm : Summable (fun j => ‖g j‖) :=
    Summable.of_norm_bounded (hsum.mul_left (Real.sqrt B))
      (fun j => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hgnorm j)

  have hnorm_tsum : ‖∑' j, g j‖ ≤ Real.sqrt B * (∑' j, u j) := by
    calc ‖∑' j, g j‖ ≤ ∑' j, ‖g j‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' j, Real.sqrt B * u j :=
          Summable.tsum_le_tsum hgnorm hsum_norm (hsum.mul_left _)
      _ = Real.sqrt B * ∑' j, u j := tsum_mul_left

  have hkey : (∑' j, g j).ofLp = fun m : ↥M => ∑' j, f j m.1 := by
    funext m
    have hsum_e : Summable (fun j => (EuclideanSpace.equiv ↥M ℂ) (g j)) :=
      hsumg.mapL (EuclideanSpace.equiv ↥M ℂ : EuclideanSpace ℂ ↥M →L[ℂ] (↥M → ℂ))
    calc (∑' j, g j).ofLp m
        = ((EuclideanSpace.equiv ↥M ℂ) (∑' j, g j)) m := rfl
      _ = ((∑' j, (EuclideanSpace.equiv ↥M ℂ) (g j))) m := by
            rw [ContinuousLinearEquiv.map_tsum]
      _ = ∑' j, (EuclideanSpace.equiv ↥M ℂ) (g j) m := Pi.tsum_apply hsum_e
      _ = ∑' j, f j m.1 := by
            apply tsum_congr
            intro j
            simp only [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv, g, PiLp.toLp_apply]

  have hsq : ‖∑' j, g j‖ ^ 2 = ∑ m ∈ M, ‖∑' j, f j m‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hkey]
    simp only
    rw [← Finset.sum_subtype M (fun x => Iff.rfl) (fun a => ‖∑' j, f j a‖ ^ 2)]
  refine ⟨?_, ?_⟩
  · intro m hm
    simpa only [EuclideanSpace.coe_proj, g, PiLp.toLp_apply] using
      hsumg.mapL (EuclideanSpace.proj (𝕜 := ℂ) ⟨m, hm⟩)
  · rw [← hsq]
    calc ‖∑' j, g j‖ ^ 2 ≤ (Real.sqrt B * (∑' j, u j)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_tsum 2
      _ = B * (∑' j, u j) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB]

end
end DedekindZetaZeroFree.ProbeCoefficientEnergy

end

section

namespace DedekindZetaZeroFree.ProbeCoefficientEnergy
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]

private theorem sum_units {R : Type*} [CommMonoid R] [Fintype R]
    {M : Type*} [AddCommMonoid M] (f : R → M)
    (hf : ∀ x, ¬IsUnit x → f x = 0) :
    (∑ x : Rˣ, f x) = ∑ x : R, f x := by
  apply Fintype.sum_of_injective (fun x : Rˣ => (x : R)) Units.val_injective
  · intro x hx
    apply hf
    simpa only [Set.mem_range, IsUnit] using hx
  · intro x; rfl
 def presentation (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A) :
    ProbeSeparation.Presentation F A.Sf where
  generator I hI := D.generator (A.exteriorIdealEquiv.symm ⟨I,hI⟩)
  generator_nonzero I hI := (D.generates _).1
  generator_span I hI := by
    have h := (D.generates (A.exteriorIdealEquiv.symm ⟨I,hI⟩)).2
    exact h.trans (congrArg Subtype.val (A.exteriorIdealEquiv.apply_symm_apply ⟨I,hI⟩))
  lift I d := Quotient.out (d : A.R ⧸ I)
  lift_spec I d := Quotient.out_eq _
private theorem generator_eq (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (s : A.Exterior) (h : Ideal.span {D.generator s} ≠ ⊥) :
    (presentation A D).generator (Ideal.span {D.generator s}) h = D.generator s := by
  change D.generator (A.exteriorIdealEquiv.symm _) = _
  congr 1
  apply A.exteriorIdealEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact (D.generates s).2
 theorem span_ne (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (s : A.Exterior) : Ideal.span {D.generator s} ≠ ⊥ := by
  rw [(D.generates s).2]
  exact A.extendIdeal_ne_zero s
 def rho (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (T : Finset A.Exterior) (i : Σ s : ↥T, (FiniteTransform.Residue A.R.toSubring (D.generator s))ˣ) :
    ProbeSeparation.ReducedPair F A.Sf := ⟨⟨Ideal.span {D.generator i.1}, span_ne A D i.1⟩, i.2⟩
private theorem rho_injective (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (T : Finset A.Exterior) : Function.Injective (rho A D T) := by
  apply Function.Injective.sigma_map
    (β₂ := fun I : {I : Ideal A.R // I ≠ ⊥} => (A.R ⧸ I.val)ˣ)
    (f₁ := fun s : ↥T => (⟨Ideal.span {D.generator s}, span_ne A D s⟩ : {I : Ideal A.R // I ≠ ⊥}))
    (f₂ := fun _ d => d)
  · intro s t h
    apply Subtype.ext
    apply A.exteriorIdealEquiv.injective
    apply Subtype.ext
    simpa only [A.exteriorIdealEquiv_apply, ← (D.generates s).2, ← (D.generates t).2] using congrArg Subtype.val h
  · intro s x y h; exact h
private theorem rho_norm (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (T : Finset A.Exterior) (i : Σ s : ↥T, (FiniteTransform.Residue A.R.toSubring (D.generator s))ˣ) :
    ProbeSeparation.denominatorNorm F (rho A D T i) = A.exteriorNorm i.1 := by
  change (Nat.card (A.R ⧸ Ideal.span {D.generator i.1}) : ℝ) = _
  rw [(D.generates i.1).2, A.exteriorResidue_card]
  rfl
private theorem row_mem (A : SArithmeticData F) (N : ℝ) (hN : 1 ≤ N)
    (K : Set A.G) {m : A.R} (hm : m ∈ NormalizedProbe.scaledIntegralRows A N K) :
    m ∈ ProbeAdditive.boxRows F A.Sf N (NormalizedProbe.asLocalPoint A '' K) := by
  obtain ⟨k, hk, he⟩ := hm
  refine ⟨NormalizedProbe.asLocalPoint A k, ⟨k,hk,rfl⟩, ?_⟩
  rw [he]
  have hmul : ∀ x y : A.G, NormalizedProbe.asLocalPoint A (x*y) =
      NormalizedProbe.asLocalPoint A x * NormalizedProbe.asLocalPoint A y := by
    intro x y; ext <;> rfl
  rw [hmul]
  simp only [NormalizedProbe.radialSection, dif_pos (by linarith : 0 < N),
    NormalizedProbe.asLocalPoint, SArithmeticData.localToAdditive_radialSection]
private theorem point_continuous (A : SArithmeticData F) : Continuous (NormalizedProbe.asLocalPoint A) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro w
    exact Units.continuous_val.comp ((continuous_apply w).comp continuous_fst)
  · apply continuous_pi
    intro v
    exact Units.continuous_val.comp ((continuous_apply v).comp continuous_snd)
private theorem indexed_sieve (A : SArithmeticData F)
    (e : (v : A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (htrace : ProbeAdditive.TraceCompatible F A.Sf e)
    (K : Set A.G) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N V : ℝ, 1 ≤ N → 1 ≤ V →
    ∀ (M : Finset A.R), (↑M : Set A.R) ⊆ NormalizedProbe.scaledIntegralRows A N K →
    ∀ (I : Type) [Fintype I] (p : ProbeSeparation.Presentation F A.Sf)
      (r : I → ProbeSeparation.ReducedPair F A.Sf), Function.Injective r →
      (∀ i, ProbeSeparation.denominatorNorm F (r i) ≤ V) → ∀ b : I → ℂ,
    (∑ m ∈ M, ‖∑ i, b i * ProbeAdditive.phase F A.Sf e
      (sLocalDiagonal F A.Sf (-((m : F) * ProbeSeparation.value F p (r i))))‖ ^ 2) ≤
    C * (N + V^2) * ∑ i, ‖b i‖^2 := by
  let K' := NormalizedProbe.asLocalPoint A '' K
  have hK' : IsCompact K' := hK.image (point_continuous A)
  obtain ⟨C, hC, hb⟩ := probe_additive_row_box_sieve F A.zeta12 A.primitive_zeta12
    A.Sf e he htrace K' hK'
  refine ⟨C, hC, ?_⟩
  intro N V hN hV M hM I inst p r hr hnorm b
  let P := Finset.univ.image r
  let E : I ≃ ↥P := Equiv.ofBijective
    (fun i => ⟨r i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩) (by
      constructor
      · intro i j h; exact hr (congrArg Subtype.val h)
      · intro x; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
        exact ⟨i, Subtype.ext hi⟩)
  have hP : ∀ x ∈ P, ProbeSeparation.denominatorNorm F x ≤ V := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hnorm i
  let bP : ↥P → ℂ := fun x => b (E.symm x)
  have hinner (m : A.R) :
      (∑ i, b i * ProbeAdditive.phase F A.Sf e
        (sLocalDiagonal F A.Sf (-((m : F) * ProbeSeparation.value F p (r i))))) =
      ∑ x : ↥P, bP x * ProbeAdditive.phase F A.Sf e
        (sLocalDiagonal F A.Sf (-((m : F) * ProbeSeparation.value F p x.val))) := by
    apply Fintype.sum_equiv E
    intro i
    change b i * _ = b (E.symm (E i)) * _
    rw [E.symm_apply_apply]
    rfl
  have henergy : (∑ x : ↥P, ‖bP x‖^2) = ∑ i, ‖b i‖^2 := by
    symm; apply Fintype.sum_equiv E
    intro i; simp [bP]
  let rows := (probe_additive_box_rows_finite F A.Sf N K' hK').toFinset
  have hsub : M ⊆ rows := by
    intro m hm
    simpa only [rows, Set.Finite.mem_toFinset] using (row_mem A N hN K (hM hm))
  have hh := (hb N V hN hV p P hP).1 (fun x => starRingEnd ℂ (bP x))
  have hphase (m : A.R) (x : ↥P) :
      ProbeAdditive.phase F A.Sf e
        (sLocalDiagonal F A.Sf (-((m : F) * ProbeSeparation.value F p x.val))) =
      starRingEnd ℂ (ProbeAdditive.phase F A.Sf e
        (sLocalDiagonal F A.Sf ((m : F) * ProbeSeparation.value F p x.val))) := by
    rw [map_neg, ProbeAdditive.phase_neg]
  have hneg (m : A.R) :
      ‖∑ x : ↥P, bP x * ProbeAdditive.phase F A.Sf e
        (sLocalDiagonal F A.Sf (-((m : F) * ProbeSeparation.value F p x.val)))‖ =
      ‖∑ x : ↥P, starRingEnd ℂ (bP x) * ProbeAdditive.phase F A.Sf e
        (sLocalDiagonal F A.Sf ((m : F) * ProbeSeparation.value F p x.val))‖ := by
    rw [← Complex.norm_conj]
    simp only [map_sum, map_mul, hphase, RingHomCompTriple.comp_apply,
      starRingEnd_self_apply, RingHom.id_apply]
  simp only [Complex.norm_conj] at hh
  rw [henergy] at hh
  have hrowsum : (∑ m : ↥rows, ‖∑ x : ↥P, starRingEnd ℂ (bP x) * ProbeAdditive.phase F A.Sf e
      (sLocalDiagonal F A.Sf ((m.val : F) * ProbeSeparation.value F p x.val))‖^2) =
      ∑ m ∈ rows, ‖∑ x : ↥P, starRingEnd ℂ (bP x) * ProbeAdditive.phase F A.Sf e
      (sLocalDiagonal F A.Sf ((m : F) * ProbeSeparation.value F p x.val))‖^2 := Finset.sum_coe_sort rows (fun m : A.R => ‖∑ x : ↥P, starRingEnd ℂ (bP x) * ProbeAdditive.phase F A.Sf e
      (sLocalDiagonal F A.Sf ((m : F) * ProbeSeparation.value F p x.val))‖^2)
  rw [hrowsum] at hh
  calc
    _ = ∑ m ∈ M, ‖∑ x : ↥P, starRingEnd ℂ (bP x) * ProbeAdditive.phase F A.Sf e
        (sLocalDiagonal F A.Sf ((m : F) * ProbeSeparation.value F p x.val))‖^2 := by
      apply Finset.sum_congr rfl; intro m hm; rw [hinner, hneg]
    _ ≤ ∑ m ∈ rows, ‖∑ x : ↥P, starRingEnd ℂ (bP x) * ProbeAdditive.phase F A.Sf e
        (sLocalDiagonal F A.Sf ((m : F) * ProbeSeparation.value F p x.val))‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ _ := hh
private theorem phase_eq (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (e : (v : A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (hsame : ∀ x : F, D.additiveCharacter x = ProbeAdditive.phase F A.Sf e (sLocalDiagonal F A.Sf x))
    (T : Finset A.Exterior) (i : Σ s : ↥T, (FiniteTransform.Residue A.R.toSubring (D.generator s))ˣ)
    (m : A.R) :
    ProbeAdditive.phase F A.Sf e (sLocalDiagonal F A.Sf (-((m : F) *
      ProbeSeparation.value F (presentation A D) (rho A D T i)))) =
    D.additiveCharacter ((-m : A.R) * (FiniteTransform.canonicalLifts A.R.toSubring (D.generator i.1)).val i.2 / (D.generator i.1 : F)) := by
  rw [hsame]
  congr 1
  change sLocalDiagonal F A.Sf (-( (m : F) * (((Quotient.out (i.2 : FiniteTransform.Residue A.R.toSubring (D.generator i.1)) : A.R) : F) /
    ((presentation A D).generator (Ideal.span {D.generator i.1}) (span_ne A D i.1) : F)))) = _
  rw [generator_eq A D i.1 (span_ne A D i.1)]
  congr 1
  change -( (m : F) * (((Quotient.out (i.2 : FiniteTransform.Residue A.R.toSubring (D.generator i.1)) : A.R) : F) / (D.generator i.1 : F))) = _
  simp only [FiniteTransform.canonicalLifts, Subalgebra.coe_neg]
  ring
 def coeff (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (Y L : ℝ) (j : ℤ) (s : A.Exterior)
    (d : FiniteTransform.Residue A.R.toSubring (D.generator s)) : ℂ :=
  (Y⁻¹ : ℂ) * (Real.sqrt (A.exteriorNorm s) : ℂ)⁻¹ * D.character (D.generator s) d *
    ProbeLogWeight.mode L j (A.exteriorNorm s / Y)
private theorem expansion (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (e : (v : A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (hsame : ∀ x : F, D.additiveCharacter x = ProbeAdditive.phase F A.Sf e (sLocalDiagonal F A.Sf x))
    (T : Finset A.Exterior) (Y L : ℝ) (j : ℤ) (m : A.R) :
    (Y⁻¹ : ℂ) * ∑ s ∈ T, NormalizedProbe.gaussRow A D s m *
      ProbeLogWeight.mode L j (A.exteriorNorm s / Y) =
    (letI := fun s : ↥T => D.finiteResidue (D.generator s) (D.generates s).1
    ∑ i : (Σ s : ↥T, (FiniteTransform.Residue A.R.toSubring (D.generator s))ˣ),
      coeff A D Y L j i.1 i.2 * ProbeAdditive.phase F A.Sf e
      (sLocalDiagonal F A.Sf (-((m : F) * ProbeSeparation.value F (presentation A D) (rho A D T i))))) := by
  letI := fun s : ↥T => D.finiteResidue (D.generator s) (D.generates s).1
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort T]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [NormalizedProbe.gaussRow, FiniteTransform.gaussSum, FiniteTransform.gaussSumWithLifts]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  have hu := sum_units (fun d : FiniteTransform.Residue A.R.toSubring (D.generator s) =>
      (Y⁻¹ : ℂ) * ((Real.sqrt (A.exteriorNorm s) : ℂ)⁻¹ * (D.character (D.generator s) d *
        D.additiveCharacter ((-m : A.R) * (FiniteTransform.canonicalLifts A.R.toSubring (D.generator s)).val d / (D.generator s : F))) *
        ProbeLogWeight.mode L j (A.exteriorNorm s / Y)))
    (by intro d hd; simp [MulChar.map_nonunit _ hd])
  rw [← hu]
  apply Finset.sum_congr rfl
  intro d hd
  rw [phase_eq A D e hsame T ⟨s,d⟩ m]
  dsimp [coeff]
  ring

theorem gauss_mode_row_sieve (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (e : (v : A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (htrace : ProbeAdditive.TraceCompatible F A.Sf e)
    (hsame : ∀ x : F, D.additiveCharacter x =
      ProbeAdditive.phase F A.Sf e (sLocalDiagonal F A.Sf x))
    (K : Set A.G) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N V : ℝ), 1 ≤ N → 1 ≤ V →
      ∀ (M : Finset A.R), (↑M : Set A.R) ⊆ NormalizedProbe.scaledIntegralRows A N K →
      ∀ (T : Finset A.Exterior), (∀ s ∈ T, A.exteriorNorm s ≤ V) →
      ∀ (Y L : ℝ) (j : ℤ),
        (∑ m ∈ M, ‖(Y⁻¹ : ℂ) * ∑ s ∈ T,
          NormalizedProbe.gaussRow A D s m *
            ProbeLogWeight.mode L j (A.exteriorNorm s / Y)‖ ^ 2) ≤
        C * (N + V ^ 2) * ∑ s ∈ T,
          (letI := D.finiteResidue (D.generator s) (D.generates s).1
           ∑ d : FiniteTransform.Residue A.R.toSubring (D.generator s),
             ‖(Y⁻¹ : ℂ) * (Real.sqrt (A.exteriorNorm s) : ℂ)⁻¹ *
               D.character (D.generator s) d *
                 ProbeLogWeight.mode L j (A.exteriorNorm s / Y)‖ ^ 2) := by
  obtain ⟨C, hC, hb⟩ := indexed_sieve A e he htrace K hK
  refine ⟨C, hC, ?_⟩
  intro N V hN hV M hM T hT Y L j
  letI := fun s : ↥T => D.finiteResidue (D.generator s) (D.generates s).1
  let I := Σ s : ↥T, (FiniteTransform.Residue A.R.toSubring (D.generator s))ˣ
  have hnorm : ∀ i : I, ProbeSeparation.denominatorNorm F (rho A D T i) ≤ V := by
    intro i
    rw [rho_norm]
    exact hT i.1 i.1.property
  have hh := hb N V hN hV M hM I (presentation A D) (rho A D T)
    (rho_injective A D T) hnorm (fun i => coeff A D Y L j i.1 i.2)
  have heng : (∑ i : I, ‖coeff A D Y L j i.1 i.2‖^2) =
      ∑ s ∈ T, (letI := D.finiteResidue (D.generator s) (D.generates s).1
      ∑ d : FiniteTransform.Residue A.R.toSubring (D.generator s),
        ‖coeff A D Y L j s d‖^2) := by
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort T]
    apply Finset.sum_congr rfl
    intro s hs
    exact sum_units (fun d : FiniteTransform.Residue A.R.toSubring (D.generator s) => ‖coeff A D Y L j s d‖^2)
      (by intro d hd; simp [coeff, MulChar.map_nonunit _ hd])
  rw [heng] at hh
  have hleft : (∑ m ∈ M, ‖(Y⁻¹ : ℂ) * ∑ s ∈ T,
      NormalizedProbe.gaussRow A D s m * ProbeLogWeight.mode L j (A.exteriorNorm s / Y)‖^2) =
      ∑ m ∈ M, ‖∑ i : I, coeff A D Y L j i.1 i.2 * ProbeAdditive.phase F A.Sf e
        (sLocalDiagonal F A.Sf (-((m : F) * ProbeSeparation.value F (presentation A D) (rho A D T i))))‖^2 := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [expansion A D e hsame T Y L j m]
  rw [hleft]
  exact hh

end
end DedekindZetaZeroFree.ProbeCoefficientEnergy

end

section

namespace DedekindZetaZeroFree.ProbeCoefficientEnergy
noncomputable section
open scoped Classical NumberField BoundedContinuousFunction
variable {F : Type} [Field F] [NumberField F]

theorem separated_finite_row_energy (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (e : (v : A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (htrace : ProbeAdditive.TraceCompatible F A.Sf e)
    (hsame : ∀ x : F, D.additiveCharacter x =
      ProbeAdditive.phase F A.Sf e (sLocalDiagonal F A.Sf x))
    (K : Set A.G) (hK : IsCompact K)
    (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ) (hc : Summable (fun j => ‖c j‖))
    (v0 v1 E : ℝ) (hE : 0 ≤ E)
    (henergy : ∀ Y : ℝ, 1 ≤ Y → ∀ (L : ℝ) (j : ℤ) (T : Finset A.Exterior),
      (∀ s ∈ T, v0 * Y ≤ A.exteriorNorm s ∧ A.exteriorNorm s ≤ v1 * Y) →
      (∑ s ∈ T,
        (letI := D.finiteResidue (D.generator s) (D.generates s).1
         ∑ d : FiniteTransform.Residue A.R.toSubring (D.generator s),
           ‖(Y⁻¹ : ℂ) * (Real.sqrt (A.exteriorNorm s) : ℂ)⁻¹ *
             D.character (D.generator s) d *
               ProbeLogWeight.mode L j (A.exteriorNorm s / Y)‖ ^ 2)) ≤ E / Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
      ∀ (M : Finset A.R),
        (↑M : Set A.R) ⊆ NormalizedProbe.scaledIntegralRows A (X * Y) K →
      ∀ (T : Finset A.Exterior),
        (∀ s ∈ T, v0 * Y ≤ A.exteriorNorm s ∧ A.exteriorNorm s ≤ v1 * Y) →
      ∀ (L : ℝ) (y : A.R → SLocalProduct F A.Sf),
        (∑ m ∈ M, ‖(Real.sqrt (X * Y) : ℂ)⁻¹ *
          ((Y⁻¹ : ℂ) * ∑' j : ℤ, c j (y m) * ∑ s ∈ T,
            NormalizedProbe.gaussRow A D s m *
              ProbeLogWeight.mode L j (A.exteriorNorm s / Y))‖ ^ 2) ≤
        C * (X * Y)⁻¹ * (X * Y + Y ^ 2) / Y := by
  obtain ⟨C₀, hC₀, hsieve⟩ := gauss_mode_row_sieve A D e he htrace hsame K hK
  let a : ℝ := max 1 v1
  have ha : 1 ≤ a := le_max_left _ _
  have ha0 : 0 ≤ a := le_trans zero_le_one ha
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  let S : ℝ := ∑' j : ℤ, ‖c j‖
  refine ⟨C₀ * a ^ 2 * E * S ^ 2, by positivity, ?_⟩
  intro X Y hX hY M hM T hT L y
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hXY0 : 0 < X * Y := mul_pos hX0 hY0
  have hXY : 1 ≤ X * Y := by nlinarith
  have haY : 1 ≤ a * Y := by nlinarith
  have hT' : ∀ s ∈ T, A.exteriorNorm s ≤ a * Y := by
    intro s hs
    exact (hT s hs).2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 v1) hY0.le)
  let r : ℤ → A.R → ℂ := fun j m => (Y⁻¹ : ℂ) * ∑ s ∈ T,
    NormalizedProbe.gaussRow A D s m *
      ProbeLogWeight.mode L j (A.exteriorNorm s / Y)
  let B : ℝ := C₀ * (X * Y + (a * Y) ^ 2) * (E / Y)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hr : ∀ j, (∑ m ∈ M, ‖r j m‖ ^ 2) ≤ B := by
    intro j
    exact (hsieve (X * Y) (a * Y) hXY haY M hM T hT' Y L j).trans
      (mul_le_mul_of_nonneg_left (henergy Y hY L j T hT) (by positivity))
  have hmode : ∀ j, (∑ m ∈ M, ‖c j (y m) * r j m‖ ^ 2) ≤ B * ‖c j‖ ^ 2 := by
    intro j
    calc
      (∑ m ∈ M, ‖c j (y m) * r j m‖ ^ 2) ≤
          ∑ m ∈ M, ‖c j‖ ^ 2 * ‖r j m‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro m hm
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
            (BoundedContinuousFunction.norm_coe_le_norm (c j) (y m))) (sq_nonneg _)
      _ = ‖c j‖ ^ 2 * (∑ m ∈ M, ‖r j m‖ ^ 2) := by rw [Finset.mul_sum]
      _ ≤ ‖c j‖ ^ 2 * B := mul_le_mul_of_nonneg_left (hr j) (sq_nonneg _)
      _ = B * ‖c j‖ ^ 2 := mul_comm _ _
  obtain ⟨hsummable, hbound⟩ := finite_row_minkowski M
    (fun j m => c j (y m) * r j m) (fun j => ‖c j‖) B hB
    (fun j => norm_nonneg _) hc hmode
  have hnorm : ‖(Real.sqrt (X * Y) : ℂ)⁻¹‖ ^ 2 = (X * Y)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hXY0.le]
  have heq (m : A.R) :
      (Y⁻¹ : ℂ) * ∑' j : ℤ, c j (y m) * ∑ s ∈ T,
        NormalizedProbe.gaussRow A D s m *
          ProbeLogWeight.mode L j (A.exteriorNorm s / Y) =
      ∑' j : ℤ, c j (y m) * r j m := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    dsimp [r]
    ring
  simp_rw [heq, norm_mul, mul_pow, hnorm]
  rw [← Finset.mul_sum]
  calc
    (X * Y)⁻¹ * (∑ m ∈ M, ‖∑' j : ℤ, c j (y m) * r j m‖ ^ 2) ≤
        (X * Y)⁻¹ * (B * S ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hXY0.le)
    _ ≤ C₀ * a ^ 2 * E * S ^ 2 * (X * Y)⁻¹ * (X * Y + Y ^ 2) / Y := by
      have hcut : X * Y + (a * Y) ^ 2 ≤ a ^ 2 * (X * Y + Y ^ 2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ha2) hXY0.le]
      have hh := mul_le_mul_of_nonneg_left hcut
        (show 0 ≤ (X * Y)⁻¹ * C₀ * (E / Y) * S ^ 2 by positivity)
      dsimp [B]
      convert hh using 1 <;> ring

end
end DedekindZetaZeroFree.ProbeCoefficientEnergy

end

section

namespace DedekindZetaZeroFree
namespace NormalizedProbe
noncomputable section
open scoped NumberField Classical BoundedContinuousFunction

variable {F : Type} [Field F] [NumberField F]

def additiveCoefficient (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (X Y : ℝ) (t : A.G1) (m : A.R) : ℂ :=
  (Y⁻¹ : ℂ) * ∑' s : A.Exterior,
    (W1 (A.exteriorNorm s / Y) : ℂ) *
      (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹ * gaussRow A D s m *
      W0 (sLocalDiagonal F A.Sf (m : F) *
        asLocalPoint A (((t : A.G) * radialSection A (A.exteriorNorm s * X))⁻¹))

theorem additiveCoefficient_uniform_support (A : SArithmeticData F)
    (Ω : Set A.G1) (hΩ : IsCompact (closure Ω))
    (W0 : SLocalProduct F A.Sf → ℂ) (hW0 : HasCompactSupport W0)
    (hUnits : tsupport W0 ⊆ {x | IsUnit x}) (W1 : ProbeRealAnnularWeight) :
    ∃ K : Set A.G, IsCompact K ∧
      ∀ (X Y : ℝ), 0 < X → 0 < Y →
        Set.Finite (scaledIntegralRows A (X * Y) K) ∧
        ∀ (t : A.G1), t ∈ Ω →
          (∀ (s : A.Exterior) (m : A.R),
            W1 (A.exteriorNorm s / Y) ≠ 0 →
            W0 (sLocalDiagonal F A.Sf (m : F) *
              asLocalPoint A (((t : A.G) *
                radialSection A (A.exteriorNorm s * X))⁻¹)) ≠ 0 →
            m ∈ scaledIntegralRows A (X * Y) K) ∧
          ∀ (D : ComparisonPoissonCoefficientData F A),
            Function.support (additiveCoefficient A D W0 W1 X Y t) ⊆
              scaledIntegralRows A (X * Y) K := by
  obtain ⟨K, hK, hrows⟩ := common_finite_row_support A Ω hΩ W0 hW0 hUnits
    (tsupport (W1 : ℝ → ℝ)) W1.compactSupport W1.support_positive
  refine ⟨K, hK, ?_⟩
  intro X Y hX hY
  obtain ⟨hfinite, hterm⟩ := hrows W1 Set.Subset.rfl X Y hX hY
  refine ⟨hfinite, ?_⟩
  intro t ht
  refine ⟨hterm t ht, ?_⟩
  intro D m hm
  by_contra hout
  apply hm
  unfold additiveCoefficient
  have hz : ∀ s : A.Exterior,
      (W1 (A.exteriorNorm s / Y) : ℂ) *
        (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹ * gaussRow A D s m *
        W0 (sLocalDiagonal F A.Sf (m : F) *
          asLocalPoint A (((t : A.G) *
            radialSection A (A.exteriorNorm s * X))⁻¹)) = 0 := by
    intro s
    by_cases hw1 : W1 (A.exteriorNorm s / Y) = 0
    · simp [hw1]
    · have hw0 : W0 (sLocalDiagonal F A.Sf (m : F) *
          asLocalPoint A (((t : A.G) *
            radialSection A (A.exteriorNorm s * X))⁻¹)) = 0 := by
        by_contra hw0
        exact hout (hterm t ht s m hw1 hw0)
      exact mul_eq_zero_of_right _ hw0
  simp only [hz, tsum_zero, mul_zero]

theorem additiveCoefficient_square_summable (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (Ω : Set A.G1) (hΩ : IsCompact (closure Ω))
    (W0 : SLocalProduct F A.Sf → ℂ) (hW0 : HasCompactSupport W0)
    (hUnits : tsupport W0 ⊆ {x | IsUnit x}) (W1 : ProbeRealAnnularWeight)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (t : A.G1) (ht : t ∈ Ω) :
    Summable (fun m : A.R => ‖additiveCoefficient A D W0 W1 X Y t m‖ ^ 2) := by
  obtain ⟨K, _, hrows⟩ := additiveCoefficient_uniform_support A Ω hΩ W0 hW0 hUnits W1
  obtain ⟨hfinite, hsupport⟩ := hrows X Y hX hY
  apply summable_of_hasFiniteSupport
  apply hfinite.subset
  intro m hm
  apply (hsupport t ht).2 D
  intro hz
  exact hm (by simp [hz])

theorem additiveCoefficient_energy_normalization_le {C X Y : ℝ}
    (hC : 0 ≤ C) (hX : 0 < X) (hY : 0 < Y) (hYX : Y ≤ X) :
    C * (X * Y)⁻¹ * (X * Y + Y ^ 2) / Y ≤ 2 * C / Y := by
  apply (div_le_div_iff_of_pos_right hY).2
  have hxy : 0 < X * Y := mul_pos hX hY
  calc
    C * (X * Y)⁻¹ * (X * Y + Y ^ 2) ≤ C * (X * Y)⁻¹ * (2 * (X * Y)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (inv_nonneg.mpr hxy.le))
      nlinarith [mul_nonneg (sub_nonneg.mpr hYX) hY.le]
    _ = 2 * C := by field_simp; <;> ring

private lemma finiteCharacter_norm_le_one {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (d : R) : ‖χ d‖ ≤ 1 := by
  by_cases hd : IsUnit d
  · obtain ⟨u, rfl⟩ := hd
    have h := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)
    simpa using h.le
  · simp [χ.map_nonunit hd]
private lemma normalizedResidueCoefficient_energy {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (Y q : ℝ) (hq : 0 < q)
    (hcard : (Fintype.card R : ℝ) ≤ q) (z : R → ℂ) (hz : ∀ d, ‖z d‖ ≤ 1) :
    (∑ d : R, ‖(Y⁻¹ : ℂ) * (Real.sqrt q : ℂ)⁻¹ * χ d * z d‖ ^ 2) ≤ Y⁻¹ ^ 2 := by
  have hterm (d : R) :
      ‖(Y⁻¹ : ℂ) * (Real.sqrt q : ℂ)⁻¹ * χ d * z d‖ ^ 2 ≤ Y⁻¹ ^ 2 * q⁻¹ := by
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg q)]
    rw [← abs_inv]
    have hn := finiteCharacter_norm_le_one χ d
    have hz0 := norm_nonneg (z d)
    have hn0 := norm_nonneg (χ d)
    have ha : 0 ≤ |Y⁻¹| * (Real.sqrt q)⁻¹ := by positivity
    have hp : ‖χ d‖ * ‖z d‖ ≤ 1 := mul_le_one₀ hn hz0 (hz d)
    have hb : |Y⁻¹| * (Real.sqrt q)⁻¹ * ‖χ d‖ * ‖z d‖ ≤
        |Y⁻¹| * (Real.sqrt q)⁻¹ := by nlinarith
    have he : (|Y⁻¹| * (Real.sqrt q)⁻¹) ^ 2 = Y⁻¹ ^ 2 * q⁻¹ := by
      simp only [mul_pow, sq_abs, inv_pow, Real.sq_sqrt hq.le]
    rw [← he]
    exact pow_le_pow_left₀ (by positivity) hb 2
  calc
    _ ≤ ∑ d : R, Y⁻¹ ^ 2 * q⁻¹ := Finset.sum_le_sum (fun d _ => hterm d)
    _ = (Fintype.card R : ℝ) * (Y⁻¹ ^ 2 * q⁻¹) := by simp
    _ ≤ q * (Y⁻¹ ^ 2 * q⁻¹) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = Y⁻¹ ^ 2 := by field_simp

private lemma gaussResidue_card (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (s : A.Exterior) : Nat.card (FiniteTransform.Residue A.R.toSubring (D.generator s)) =
      Ideal.absNorm s.val := by
  change Nat.card (A.R ⧸ Ideal.span {D.generator s}) = _
  rw [(D.generates s).2, A.exteriorResidue_card]

def gaussFrequencyCoefficient (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (Y L : ℝ) (j : ℤ)
    (s : A.Exterior) (d : FiniteTransform.Residue A.R.toSubring (D.generator s)) : ℂ :=
  (Y⁻¹ : ℂ) * (Real.sqrt (A.exteriorNorm s) : ℂ)⁻¹ *
    D.character (D.generator s) d * ProbeLogWeight.mode L j (A.exteriorNorm s / Y)

theorem gaussFrequencyCoefficient_square_energy (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (Y L : ℝ) (j : ℤ) (s : A.Exterior) :
    letI := D.finiteResidue (D.generator s) (D.generates s).1
    (∑ d : FiniteTransform.Residue A.R.toSubring (D.generator s),
      ‖gaussFrequencyCoefficient A D Y L j s d‖ ^ 2) ≤ Y⁻¹ ^ 2 := by
  letI := D.finiteResidue (D.generator s) (D.generates s).1
  have hcard : (Fintype.card (FiniteTransform.Residue A.R.toSubring
      (D.generator s)) : ℝ) ≤ A.exteriorNorm s := by
    rw [← Nat.card_eq_fintype_card, gaussResidue_card]
    exact le_rfl
  exact normalizedResidueCoefficient_energy (D.character (D.generator s)) Y
    (A.exteriorNorm s) (A.exteriorNorm_pos s) hcard
    (fun _ => ProbeLogWeight.mode L j (A.exteriorNorm s / Y))
    (fun _ => (ProbeLogWeight.norm_mode _ _ _).le)

def gaussFrequencyEnergy (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (Y L : ℝ) (j : ℤ) (s : A.Exterior) : ℝ :=
  letI := D.finiteResidue (D.generator s) (D.generates s).1
  ∑ d : FiniteTransform.Residue A.R.toSubring (D.generator s),
    ‖gaussFrequencyCoefficient A D Y L j s d‖ ^ 2

theorem gaussFrequencyEnergy_annular_bound (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (v0 v1 : ℝ) (hv0 : 0 < v0) (hv1 : v0 ≤ v1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y →
      {s : A.Exterior | v0 * Y ≤ A.exteriorNorm s ∧ A.exteriorNorm s ≤ v1 * Y}.Finite ∧
      ∀ (L : ℝ) (j : ℤ) (T : Finset A.Exterior),
        (∀ s ∈ T, v0 * Y ≤ A.exteriorNorm s ∧ A.exteriorNorm s ≤ v1 * Y) →
        (∑ s ∈ T, gaussFrequencyEnergy A D Y L j s) ≤ C / Y := by
  obtain ⟨C, hC, hcount⟩ := ProbeExteriorIdealCount.ideal_count_annulus F A.cS v0 v1 hv0 hv1
  refine ⟨C, hC, ?_⟩
  intro Y hY
  obtain ⟨hfinite, hcard⟩ := hcount Y hY
  refine ⟨hfinite, ?_⟩
  intro L j T hT
  have hsub : (↑T : Set A.Exterior) ⊆
      {s : A.Exterior | v0 * Y ≤ A.exteriorNorm s ∧ A.exteriorNorm s ≤ v1 * Y} := by
    intro s hs
    exact hT s hs
  have hc : (T.card : ℝ) ≤ C * Y := by
    have hn := Set.ncard_le_ncard hsub hfinite
    rw [Set.ncard_coe_finset] at hn
    change (Nat.card ↥{s : A.Exterior | v0 * Y ≤ A.exteriorNorm s ∧
      A.exteriorNorm s ≤ v1 * Y} : ℝ) ≤ C * Y at hcard
    rw [Nat.card_coe_set_eq] at hcard
    exact (Nat.cast_le.mpr hn).trans hcard
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  calc
    (∑ s ∈ T, gaussFrequencyEnergy A D Y L j s) ≤ ∑ s ∈ T, Y⁻¹ ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      exact gaussFrequencyCoefficient_square_energy A D Y L j s
    _ = (T.card : ℝ) * Y⁻¹ ^ 2 := by simp
    _ ≤ (C * Y) * Y⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = C / Y := by field_simp; <;> ring

theorem additiveCoefficient_scaled_normalization (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (t : A.G1) (m : A.R) :
    additiveCoefficient A D W0 W1 X Y t m =
      ((Real.sqrt (X * Y) : ℂ)⁻¹) *
        ((Y⁻¹ : ℂ) * ∑' s : A.Exterior,
          (W1 (A.exteriorNorm s / Y) : ℂ) *
            ((Real.sqrt (A.exteriorNorm s / Y) : ℂ)⁻¹) * gaussRow A D s m *
            W0 (sLocalDiagonal F A.Sf (m : F) *
              asLocalPoint A (((t : A.G) *
                radialSection A (A.exteriorNorm s * X))⁻¹))) := by
  have hsqrt : ∀ s : A.Exterior,
      (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹ =
        (Real.sqrt (X * Y) : ℂ)⁻¹ *
          (Real.sqrt (A.exteriorNorm s / Y) : ℂ)⁻¹ := by
    intro s
    have hq : 0 < A.exteriorNorm s := A.exteriorNorm_pos s
    have h1 : Real.sqrt (A.exteriorNorm s * X) =
        Real.sqrt (X * Y) * Real.sqrt (A.exteriorNorm s / Y) := by
      rw [← Real.sqrt_mul (mul_nonneg hX.le hY.le) (A.exteriorNorm s / Y)]
      congr 1
      field_simp
    rw [h1]
    push_cast
    rw [mul_inv]
  have hterm : ∀ s : A.Exterior,
      (W1 (A.exteriorNorm s / Y) : ℂ) *
        (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹ * gaussRow A D s m *
        W0 (sLocalDiagonal F A.Sf (m : F) *
          asLocalPoint A (((t : A.G) *
            radialSection A (A.exteriorNorm s * X))⁻¹)) =
      ((Real.sqrt (X * Y) : ℂ)⁻¹) *
        ((W1 (A.exteriorNorm s / Y) : ℂ) *
          ((Real.sqrt (A.exteriorNorm s / Y) : ℂ)⁻¹) * gaussRow A D s m *
          W0 (sLocalDiagonal F A.Sf (m : F) *
            asLocalPoint A (((t : A.G) *
              radialSection A (A.exteriorNorm s * X))⁻¹))) := by
    intro s
    rw [hsqrt s]
    ring
  unfold additiveCoefficient
  rw [tsum_congr hterm, tsum_mul_left]
  ring

private lemma asLocalPoint_mul (A : SArithmeticData F) (g h : A.G) :
    asLocalPoint A (g * h) = asLocalPoint A g * asLocalPoint A h := by rfl
private lemma localUnits_point (A : SArithmeticData F) (g : A.G) :
    (ProbeSheet.localUnits A g).val = asLocalPoint A g := by rfl
private lemma radialSection_mul' (A : SArithmeticData F) (T U : ℝ) (hT : 0 < T) (hU : 0 < U) :
    radialSection A (T * U) = radialSection A T * radialSection A U := by
  simp only [radialSection, dif_pos hT, dif_pos hU, dif_pos (mul_pos hT hU)]
  exact A.radialSection_mul T U hT hU
private lemma logweight_argument (A : SArithmeticData F) (q X Y : ℝ)
    (hq : 0 < q) (hX : 0 < X) (hY : 0 < Y) (t : A.G1) (m : A.R) :
    sLocalDiagonal F A.Sf (m : F) *
      asLocalPoint A (((t : A.G) * radialSection A (q * X))⁻¹) =
    (sLocalDiagonal F A.Sf (m : F) *
      asLocalPoint A (((t : A.G) * radialSection A (X * Y))⁻¹)) *
      (ProbeSheet.ell A (q / Y))⁻¹.val := by
  have hqxy : q * X = X * Y * (q / Y) := by field_simp
  rw [hqxy, radialSection_mul' A _ _ (mul_pos hX hY) (div_pos hq hY)]
  simp only [ProbeSheet.ell, dif_pos (div_pos hq hY)]
  rw [← map_inv, localUnits_point]
  rw [← mul_assoc, mul_inv, asLocalPoint_mul]
  simp only [radialSection, dif_pos (div_pos hq hY)]
  ring
private lemma sqrt_neg_half (v : ℝ) (hv : 0 < v) :
    (Real.sqrt v : ℂ)⁻¹ = (v ^ (-(1 / 2 : ℝ)) : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Complex.ofReal_inv, ← Real.rpow_neg hv.le]

theorem additiveCoefficient_logweight (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (t : A.G1) (m : A.R) :
    additiveCoefficient A D W0 W1 X Y t m =
      (Real.sqrt (X * Y) : ℂ)⁻¹ * ((Y⁻¹ : ℂ) * ∑' s : A.Exterior,
        gaussRow A D s m * ProbeLogWeight.row A W0 W1 (A.exteriorNorm s / Y)
          (sLocalDiagonal F A.Sf (m : F) *
            asLocalPoint A (((t : A.G) * radialSection A (X * Y))⁻¹))) := by
  rw [additiveCoefficient_scaled_normalization A D W0 W1 X Y hX hY]
  congr 2
  apply tsum_congr
  intro s
  rw [logweight_argument A _ X Y (A.exteriorNorm_pos s) hX hY t m,
    sqrt_neg_half _ (div_pos (A.exteriorNorm_pos s) hY)]
  unfold ProbeLogWeight.row
  ring

theorem additiveCoefficient_logweight_expansion (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (v0 v1 a L : ℝ) (K : Set (SLocalProduct F A.Sf))
    (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ)
    (hc : ProbeLogWeight.Separation A W0 W1 v0 v1 a L K c)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (t : A.G1) (m : A.R) :
    additiveCoefficient A D W0 W1 X Y t m =
      (Real.sqrt (X * Y) : ℂ)⁻¹ * ((Y⁻¹ : ℂ) * ∑' s : A.Exterior,
        gaussRow A D s m * ProbeLogWeight.truncatedSeries A v0 v1 L c
          (A.exteriorNorm s / Y) (sLocalDiagonal F A.Sf (m : F) *
            asLocalPoint A (((t : A.G) * radialSection A (X * Y))⁻¹))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcut, _⟩ := hc
  rw [additiveCoefficient_logweight A D W0 W1 X Y hX hY]
  congr 2
  apply tsum_congr
  intro s
  rw [hcut _ (div_pos (A.exteriorNorm_pos s) hY)]

private lemma finite_mode_exchange (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ) (hc : Summable (fun j => ‖c j‖))
    (L Y : ℝ) (T : Finset A.Exterior) (y : SLocalProduct F A.Sf) (m : A.R) :
    (∑ s ∈ T, gaussRow A D s m *
      ∑' j : ℤ, c j y * ProbeLogWeight.mode L j (A.exteriorNorm s / Y)) =
    ∑' j : ℤ, c j y * ∑ s ∈ T,
      gaussRow A D s m * ProbeLogWeight.mode L j (A.exteriorNorm s / Y) := by
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum]
  · apply tsum_congr
    intro j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    ring
  · intro s hs
    exact (ProbeLogWeight.summable_norm_modes A c hc L (A.exteriorNorm s / Y) y).of_norm.mul_left _

theorem additiveCoefficient_finite_fourier_exchange (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (v0 v1 a L : ℝ) (K : Set (SLocalProduct F A.Sf))
    (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ)
    (hc : ProbeLogWeight.Separation A W0 W1 v0 v1 a L K c)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (T : Finset A.Exterior)
    (hT : ∀ s, s ∈ T ↔ A.exteriorNorm s / Y ∈ Set.Icc v0 v1)
    (t : A.G1) (m : A.R) :
    additiveCoefficient A D W0 W1 X Y t m =
      (Real.sqrt (X * Y) : ℂ)⁻¹ * ((Y⁻¹ : ℂ) * ∑' j : ℤ,
        c j (sLocalDiagonal F A.Sf (m : F) *
          asLocalPoint A (((t : A.G) * radialSection A (X * Y))⁻¹)) *
        ∑ s ∈ T, gaussRow A D s m * ProbeLogWeight.mode L j (A.exteriorNorm s / Y)) := by
  have hcnorm := hc.2.2.2.2.2.2.2.2.2.2.2.1
  rw [additiveCoefficient_logweight_expansion A D W0 W1 v0 v1 a L K c hc X Y hX hY]
  congr 2
  rw [tsum_eq_sum (s := T) (fun s hs => ?_)]
  · simp only [ProbeLogWeight.truncatedSeries]
    have hf : ∀ s ∈ T, A.exteriorNorm s / Y ∈ Set.Icc v0 v1 :=
      fun s hs => (hT s).mp hs
    calc
      _ = ∑ s ∈ T, gaussRow A D s m * ∑' j : ℤ,
          c j (sLocalDiagonal F A.Sf (m : F) *
            asLocalPoint A (((t : A.G) * radialSection A (X * Y))⁻¹)) *
          ProbeLogWeight.mode L j (A.exteriorNorm s / Y) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [if_pos (hf s hs)]
      _ = _ := finite_mode_exchange A D c hcnorm L Y T _ m
  · simp [ProbeLogWeight.truncatedSeries, (hT s).not.mp hs]

theorem principal_additiveCoefficient_square_energy (A : SArithmeticData F)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) (P : PrincipalData A σ η hS)
    (Ω : Set A.G1) (hΩ : IsCompact (closure Ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
      ∀ (t : A.G1), t ∈ Ω →
        Summable (fun m : A.R =>
          ‖additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m‖ ^ 2) ∧
        (∑' m : A.R,
          ‖additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m‖ ^ 2) ≤
          C * (X * Y)⁻¹ * (X * Y + Y ^ 2) / Y ∧
        (Y ≤ X → (∑' m : A.R,
          ‖additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m‖ ^ 2) ≤
          2 * C / Y) := by
  obtain ⟨Kbox, hKbox, hsupport⟩ := additiveCoefficient_uniform_support A Ω hΩ
    P.W0 P.compactSupport P.supportUnits P.W1
  obtain ⟨v0, v1, a, L, K, c, hc⟩ := probe_logweight_separation F A P.W0 P.W1
    P.annular P.compactSupport P.supportUnits
  have hv0 : 0 < v0 := hc.1
  have hv1 : v0 ≤ v1 := hc.2.1.le
  have hcnorm : Summable (fun j : ℤ => ‖c j‖) := hc.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨E, hE, hcount⟩ := gaussFrequencyEnergy_annular_bound A P.coefficients
    v0 v1 hv0 hv1
  have hrawenergy : ∀ Y : ℝ, 1 ≤ Y → ∀ (L : ℝ) (j : ℤ) (T : Finset A.Exterior),
      (∀ s ∈ T, v0 * Y ≤ A.exteriorNorm s ∧ A.exteriorNorm s ≤ v1 * Y) →
      (∑ s ∈ T,
        (letI := P.coefficients.finiteResidue (P.coefficients.generator s)
          (P.coefficients.generates s).1
         ∑ d : FiniteTransform.Residue A.R.toSubring (P.coefficients.generator s),
           ‖(Y⁻¹ : ℂ) * (Real.sqrt (A.exteriorNorm s) : ℂ)⁻¹ *
             P.coefficients.character (P.coefficients.generator s) d *
               ProbeLogWeight.mode L j (A.exteriorNorm s / Y)‖ ^ 2)) ≤ E / Y := by
    intro Y hY L j T hT
    exact (hcount Y hY).2 L j T hT
  obtain ⟨C, hC, hbound⟩ := ProbeCoefficientEnergy.separated_finite_row_energy A
    P.coefficients P.finiteTrace P.continuousTrace P.traceCompatible P.sameTrace
    Kbox hKbox c hcnorm v0 v1 E hE hrawenergy
  refine ⟨C, hC, ?_⟩
  intro X Y hX hY t ht
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  obtain ⟨hMfinite, hsupp⟩ := hsupport X Y hXpos hYpos
  let M : Finset A.R := hMfinite.toFinset
  have hM : (↑M : Set A.R) ⊆ scaledIntegralRows A (X * Y) Kbox := by
    intro m hm
    exact hMfinite.mem_toFinset.mp hm
  let T : Finset A.Exterior := (hcount Y hY).1.toFinset
  have hTann : ∀ s ∈ T, v0 * Y ≤ A.exteriorNorm s ∧ A.exteriorNorm s ≤ v1 * Y := by
    intro s hs
    exact (hcount Y hY).1.mem_toFinset.mp hs
  have hT : ∀ s, s ∈ T ↔ A.exteriorNorm s / Y ∈ Set.Icc v0 v1 := by
    intro s
    rw [(hcount Y hY).1.mem_toFinset]
    change (v0 * Y ≤ A.exteriorNorm s ∧ A.exteriorNorm s ≤ v1 * Y) ↔
      (v0 ≤ A.exteriorNorm s / Y ∧ A.exteriorNorm s / Y ≤ v1)
    rw [le_div_iff₀ hYpos, div_le_iff₀ hYpos]
  have henergy : (∑' m : A.R,
      ‖additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m‖ ^ 2) ≤
      C * (X * Y)⁻¹ * (X * Y + Y ^ 2) / Y := by
    rw [tsum_eq_sum (s := M) (fun m hm => ?_)]
    · convert hbound X Y hX hY M hM T hTann L
        (fun m => sLocalDiagonal F A.Sf (m : F) *
          asLocalPoint A (((t : A.G) * radialSection A (X * Y))⁻¹)) using 1
      apply Finset.sum_congr rfl
      intro m hm
      rw [additiveCoefficient_finite_fourier_exchange A P.coefficients P.W0 P.W1
        v0 v1 a L K c hc X Y hXpos hYpos T hT t m]
    · have hz : additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m = 0 := by
        apply Function.notMem_support.mp
        intro hnonzero
        exact hm (hMfinite.mem_toFinset.mpr ((hsupp t ht).2 P.coefficients hnonzero))
      simp [hz]
  refine ⟨additiveCoefficient_square_summable A P.coefficients Ω hΩ P.W0
    P.compactSupport P.supportUnits P.W1 X Y hXpos hYpos t ht, henergy, ?_⟩
  intro hYX
  exact henergy.trans (additiveCoefficient_energy_normalization_le hC hXpos hYpos hYX)

end
end NormalizedProbe
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.ProbeExponentBound
section






set_option synthInstance.maxHeartbeats 160000

namespace DedekindZetaZeroFree
namespace PoissonProbe
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000
open scoped NumberField Classical
open MeasureTheory

variable {F : Type} [Field F] [NumberField F]

def BalancedReflectedMomentConclusion (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) : Prop :=
  ∀ Kshape : Set A.G, IsCompact Kshape →
    ∀ Cstar : ℝ, 0 < Cstar → ∀ δ : ℝ, 0 < δ →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ Z : ℝ, 2 ≤ Z →
        ∀ rows : Finset (ThetaReflectionData.Row A),
          (∀ m ∈ rows, ActualRowTransfer.rowShape A m ∈ Kshape ∧
            A.exteriorNorm (ActualRowTransfer.rowIdeal A m) ≤
              Cstar * Z ^ (1033 / 1000 : ℝ)) →
          (∑ m ∈ rows, ‖ThetaReflectionData.forwardB A D m Z‖ ^ 2) ≤
            K * Z ^ (2 * (1033 / 1000 : ℝ) - 1 + δ)

theorem reflected_probe_exponent_identity (ε : ℝ) :
    (2 * (1033 / 1000 : ℝ) - 1 + 2 * ε - 133 / 1000) / 2 =
      933 / 2000 + ε := by
  ring

private theorem norm_continuous (A : SArithmeticData F) : Continuous A.norm := by
  unfold SArithmeticData.norm
  fun_prop

 theorem norm_pos (A : SArithmeticData F) (k : A.G) : 0 < A.norm k := by
  unfold SArithmeticData.norm
  apply mul_pos
  · exact Finset.prod_pos (fun w _ => pow_pos (norm_pos_iff.mpr (k.1 w).ne_zero) _)
  · exact Finset.prod_pos (fun v _ => norm_pos_iff.mpr (k.2 v).ne_zero)

 def normalizeShape (A : SArithmeticData F) (k : A.G) : A.G :=
  k / A.radialSection (A.norm k) (norm_pos A k)

private theorem normalizeShape_continuous (A : SArithmeticData F) :
    Continuous (normalizeShape A) := by
  exact continuous_id.div' (A.continuous_radialSection.comp
    ((norm_continuous A).subtype_mk (norm_pos A)))

private theorem localPoint_injective (A : SArithmeticData F) :
    Function.Injective (NormalizedProbe.asLocalPoint A) := by
  intro x y h
  apply Prod.ext
  · funext w
    apply Units.ext
    exact congrFun (congrArg Prod.fst h) w
  · funext v
    apply Units.ext
    exact congrFun (congrArg Prod.snd h) v

private theorem scaled_row_shape (A : SArithmeticData F) (T : ℝ) (hT : 0 < T)
    (K : Set A.G) (m : ThetaReflectionData.Row A)
    (hm : m.val ∈ NormalizedProbe.scaledIntegralRows A T K) :
    ∃ k ∈ K, ActualRowTransfer.rowShape A m = normalizeShape A k ∧
      A.exteriorNorm (ActualRowTransfer.rowIdeal A m) = T * A.norm k := by
  obtain ⟨k, hk, he⟩ := hm
  have hd : NormalizedProbe.asLocalPoint A (A.diagonal (ThetaReflectionData.rowUnit A m)) =
      sLocalDiagonal F A.Sf (m.val : F) := by
    ext w <;> rfl
  have hg : A.diagonal (ThetaReflectionData.rowUnit A m) =
      A.radialSection T hT * k := by
    apply localPoint_injective A
    rw [hd, he]
    simp only [NormalizedProbe.radialSection, dif_pos hT]
  have hn : A.exteriorNorm (ActualRowTransfer.rowIdeal A m) = T * A.norm k := by
    rw [← A.generator_norm (ActualRowTransfer.rowIdeal A m) m.val
      ⟨m.property, ActualRowTransfer.span_rowIdeal A m⟩
      (ThetaReflectionData.rowUnit A m) (by rfl), hg]
    have hmul (x y : A.G) : A.norm (x * y) = A.norm x * A.norm y := by
      simp only [SArithmeticData.norm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
        Units.val_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
      ring
    rw [hmul, A.norm_radialSection]
  refine ⟨k, hk, ?_, hn⟩
  unfold ActualRowTransfer.rowShape normalizeShape
  rw [hg]
  simp only [hn, A.radialSection_mul T (A.norm k) hT (norm_pos A k)]
  simp only [mul_div_mul_left_eq_div]

private theorem integrand_eq_rows (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (P : NormalizedProbe.DomainData A)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (X Y Z : ℝ) (hY : 0 < Y) (t : A.G1) (rs : Finset A.R)
    (hterm : ∀ (s : A.Exterior) (m : A.R), W1 (A.exteriorNorm s / Y) ≠ 0 →
      W0 (sLocalDiagonal F A.Sf (m : F) *
        NormalizedProbe.asLocalPoint A (((t : A.G) *
          NormalizedProbe.radialSection A (A.exteriorNorm s * X))⁻¹)) ≠ 0 → m ∈ rs) :
    NormalizedProbe.integrand A D P W0 W1 X Y Z t =
      ∑ m ∈ rs, NormalizedProbe.additiveCoefficient A D W0 W1 X Y t m *
        NormalizedProbe.rowB A D m Z := by
  classical
  let ss := (NormalizedProbe.exterior_weight_finite A W1 Y hY).toFinset
  let c : A.Exterior → A.R → ℂ := fun s m =>
    (W1 (A.exteriorNorm s / Y) : ℂ) *
      (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹ * NormalizedProbe.gaussRow A D s m *
      W0 (sLocalDiagonal F A.Sf (m : F) *
        NormalizedProbe.asLocalPoint A (((t : A.G) *
          NormalizedProbe.radialSection A (A.exteriorNorm s * X))⁻¹))
  have hcs (s : A.Exterior) (hs : s ∉ ss) (m : A.R) : c s m = 0 := by
    have hw : W1 (A.exteriorNorm s / Y) = 0 := by
      simpa only [ss, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] using hs
    simp [c, hw]
  have hcm (s : A.Exterior) (m : A.R) (hm : m ∉ rs) : c s m = 0 := by
    by_cases hw : W1 (A.exteriorNorm s / Y) = 0
    · simp [c, hw]
    · have hw0 : W0 (sLocalDiagonal F A.Sf (m : F) *
        NormalizedProbe.asLocalPoint A (((t : A.G) *
          NormalizedProbe.radialSection A (A.exteriorNorm s * X))⁻¹)) = 0 := by
        by_contra hh
        exact hm (hterm s m hw hh)
      simp only [c, hw0, mul_zero]
  have hinner (s : A.Exterior) :
      ((W1 (A.exteriorNorm s / Y) : ℂ) *
        (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹) *
      (∑' m : A.R, NormalizedProbe.gaussRow A D s m *
        W0 (sLocalDiagonal F A.Sf (m : F) *
          NormalizedProbe.asLocalPoint A (((t : A.G) *
            NormalizedProbe.radialSection A (A.exteriorNorm s * X))⁻¹)) *
        NormalizedProbe.rowB A D m Z) =
      ∑ m ∈ rs, c s m * NormalizedProbe.rowB A D m Z := by
    rw [← tsum_mul_left]
    simp only [← mul_assoc]
    change (∑' m, c s m * NormalizedProbe.rowB A D m Z) = _
    exact tsum_eq_sum (fun m hm => by rw [hcm s m hm, zero_mul])
  unfold NormalizedProbe.integrand
  simp_rw [hinner]
  rw [tsum_eq_sum (s := ss) (fun s hs => by simp [hcs s hs])]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  unfold NormalizedProbe.additiveCoefficient
  change _ = (Y⁻¹ : ℂ) * (∑' s, c s m) * NormalizedProbe.rowB A D m Z
  rw [tsum_eq_sum (s := ss) (fun s hs => hcs s hs m), mul_assoc, Finset.sum_mul]

theorem principal_reflected_exponent_bound_of_moment (A : SArithmeticData F)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (hmoment : BalancedReflectedMomentConclusion A P.coefficients)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 ≤ Cε ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖NormalizedProbe.probe A P.coefficients P.domain P.W0 P.W1
        (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z‖ ≤
        Cε * Z ^ (933 / 2000 + ε) := by
  classical
  letI : MeasurableSpace A.G1 := borel _
  letI : BorelSpace A.G1 := ⟨rfl⟩
  letI : MeasureTheory.Measure.IsHaarMeasure P.domain.measure := P.domain.haar
  obtain ⟨Kbox, hKbox, hsupport⟩ := NormalizedProbe.additiveCoefficient_uniform_support A
    P.domain.domain P.domain.relativelyCompact P.W0 P.compactSupport P.supportUnits P.W1
  let Kshape := normalizeShape A '' Kbox
  have hKshape : IsCompact Kshape := hKbox.image (normalizeShape_continuous A)
  obtain ⟨Cstar, hCstar⟩ := hKbox.exists_bound_of_continuousOn (norm_continuous A).continuousOn
  let Cnorm := max Cstar 1
  have hCnorm : 0 < Cnorm := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨KB, hKB, hmomentB⟩ := hmoment Kshape hKshape Cnorm hCnorm (2 * ε) (by positivity)
  obtain ⟨CA, hCA, henergy⟩ := NormalizedProbe.principal_additiveCoefficient_square_energy
    A σ η hS P P.domain.domain P.domain.relativelyCompact
  let Cpoint := Real.sqrt (2 * CA * KB)
  have hCpoint : 0 ≤ Cpoint := Real.sqrt_nonneg _
  have hmass : P.domain.measure P.domain.domain < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono subset_closure)
      P.domain.relativelyCompact.measure_lt_top
  refine ⟨Cpoint * P.domain.measure.real P.domain.domain, by positivity, ?_⟩
  intro Z hZ
  have hZpos : 0 < Z := by linarith
  have hZone : 1 ≤ Z := by linarith
  let X := Z ^ (9 / 10 : ℝ)
  let Y := Z ^ (133 / 1000 : ℝ)
  have hX : 1 ≤ X := Real.one_le_rpow hZone (by norm_num)
  have hY : 1 ≤ Y := Real.one_le_rpow hZone (by norm_num)
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hYX : Y ≤ X := Real.rpow_le_rpow_of_exponent_le hZone (by norm_num)
  have hXY : X * Y = Z ^ (1033 / 1000 : ℝ) := by
    dsimp [X, Y]
    rw [← Real.rpow_add hZpos]
    norm_num
  obtain ⟨hf, hs⟩ := hsupport X Y hXpos hYpos
  let rs := hf.toFinset
  let rows : Finset (ThetaReflectionData.Row A) := rs.subtype (fun m => m ≠ 0)
  have hB : (∑ m ∈ rows, ‖ThetaReflectionData.forwardB A P.coefficients m Z‖ ^ 2) ≤
      KB * Z ^ (2 * (1033 / 1000 : ℝ) - 1 + 2 * ε) := by
    apply hmomentB Z hZ rows
    intro m hm
    have hmem : m.val ∈ NormalizedProbe.scaledIntegralRows A (X * Y) Kbox := by
      exact hf.mem_toFinset.mp (Finset.mem_subtype.mp hm)
    obtain ⟨k, hk, hshape, hn⟩ := scaled_row_shape A (X * Y) (mul_pos hXpos hYpos)
      Kbox m hmem
    constructor
    · exact ⟨k, hk, hshape.symm⟩
    · rw [hn, hXY, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hZpos.le _)
      exact (le_abs_self (A.norm k)).trans ((hCstar k hk).trans (le_max_left _ _))
  have hBrs : (∑ m ∈ rs, ‖NormalizedProbe.rowB A P.coefficients m Z‖ ^ 2) ≤
      KB * Z ^ (2 * (1033 / 1000 : ℝ) - 1 + 2 * ε) := by
    have heq : (∑ m ∈ rows, ‖ThetaReflectionData.forwardB A P.coefficients m Z‖ ^ 2) =
        ∑ m ∈ rs, ‖NormalizedProbe.rowB A P.coefficients m Z‖ ^ 2 := by
      simp_rw [← NormalizedProbe.rowB_nonzero]
      dsimp only [rows]
      rw [Finset.sum_subtype_eq_sum_filter
        (fun m : A.R => ‖NormalizedProbe.rowB A P.coefficients m Z‖ ^ 2)]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro m hm hn
      have hz : m = 0 := by simpa only [Finset.mem_filter, hm, true_and, not_not] using hn
      simp [hz, NormalizedProbe.rowB]
    rwa [heq] at hB
  have hpoint : ∀ t ∈ P.domain.domain,
      ‖NormalizedProbe.integrand A P.coefficients P.domain P.W0 P.W1 X Y Z t‖ ≤
        Cpoint * Z ^ (933 / 2000 + ε) := by
    intro t ht
    have hterm := (hs t ht).1
    rw [integrand_eq_rows A P.coefficients P.domain P.W0 P.W1 X Y Z hYpos t rs
      (fun s m hw1 hw0 => hf.mem_toFinset.mpr (hterm s m hw1 hw0))]
    obtain ⟨hsummable, _, hsmall⟩ := henergy X Y hX hY t ht
    have hArs : (∑ m ∈ rs,
        ‖NormalizedProbe.additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m‖ ^ 2) ≤
        2 * CA / Y :=
      (Summable.sum_le_tsum rs (fun m _ => sq_nonneg _) hsummable).trans (hsmall hYX)
    calc
      _ ≤ ∑ m ∈ rs,
          ‖NormalizedProbe.additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m‖ *
          ‖NormalizedProbe.rowB A P.coefficients m Z‖ := by
        simpa only [norm_mul] using norm_sum_le rs (fun m =>
          NormalizedProbe.additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m *
            NormalizedProbe.rowB A P.coefficients m Z)
      _ ≤ Real.sqrt (∑ m ∈ rs,
          ‖NormalizedProbe.additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m‖ ^ 2) *
          Real.sqrt (∑ m ∈ rs, ‖NormalizedProbe.rowB A P.coefficients m Z‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt (2 * CA / Y) *
          Real.sqrt (KB * Z ^ (2 * (1033 / 1000 : ℝ) - 1 + 2 * ε)) :=
        mul_le_mul (Real.sqrt_le_sqrt hArs) (Real.sqrt_le_sqrt hBrs)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Cpoint * Z ^ (933 / 2000 + ε) := by
        rw [← Real.sqrt_mul (by positivity)]
        have halg : 2 * CA / Y * (KB * Z ^ (2 * (1033 / 1000 : ℝ) - 1 + 2 * ε)) =
            (2 * CA * KB) * Z ^ (2 * (1033 / 1000 : ℝ) - 1 + 2 * ε - 133 / 1000) := by
          dsimp [Y]
          rw [Real.rpow_sub hZpos]
          ring
        rw [halg, Real.sqrt_mul (by positivity)]
        change Cpoint * Real.sqrt (Z ^ (2 * (1033 / 1000 : ℝ) - 1 + 2 * ε - 133 / 1000)) = _
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hZpos.le]
        congr 1
        congr 1
        rw [← reflected_probe_exponent_identity ε]
        ring
  have hint := MeasureTheory.norm_setIntegral_le_of_norm_le_const hmass hpoint
  change ‖∫ t in P.domain.domain,
    NormalizedProbe.integrand A P.coefficients P.domain P.W0 P.W1 X Y Z t
      ∂P.domain.measure‖ ≤ _
  exact hint.trans_eq (by ring)

end
end PoissonProbe
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.PrefixMaximalInequality
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped BigOperators

def detector_prefixSum {m : ℕ} (a b : Fin m → ℂ) (l : Fin (m + 1)) : ℂ :=
  ∑ k : Fin m, if k.val < l.val then a k * b k else 0

def detector_prefixMaxSq {m : ℕ} (a b : Fin m → ℂ) : ℝ :=
  (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
    (fun l => ‖detector_prefixSum a b l‖ ^ 2)

private lemma weighted_norm (t : ℝ) (ht : 0 < t) (u v : ℂ) :
    t * ‖u + v‖ ^ 2 ≤ t * (t + 1) * ‖u‖ ^ 2 + (t + 1) * ‖v‖ ^ 2 := by
  have hn := norm_add_le u v
  have hu := norm_nonneg u
  have hv := norm_nonneg v
  have huv := norm_nonneg (u + v)
  have hs := sq_nonneg (t * ‖u‖ - ‖v‖)
  nlinarith [sq_le_sq₀ huv (add_nonneg hu hv) |>.mpr hn]

private lemma max_nonneg {m : ℕ} (a b : Fin m → ℂ) : 0 ≤ detector_prefixMaxSq a b := by
  classical
  exact (sq_nonneg _).trans (Finset.le_sup' (s := Finset.univ) (f := fun l => ‖detector_prefixSum a b l‖ ^ 2) (Finset.mem_univ (0 : Fin (m + 1))))

private lemma prefix_le_max {m : ℕ} (a b : Fin m → ℂ) (l : Fin (m+1)) :
    ‖detector_prefixSum a b l‖ ^ 2 ≤ detector_prefixMaxSq a b := by
  classical
  exact Finset.le_sup' (f := fun l => ‖detector_prefixSum a b l‖ ^ 2) (Finset.mem_univ l)

private lemma split_max {m : ℕ} (a b : Fin m → ℂ) (p : ℕ) (t : ℝ) (ht : 0 < t) :
    let b₁ := fun k : Fin m => if k.val < p then b k else 0
    let b₂ := fun k : Fin m => if k.val < p then 0 else b k
    t * detector_prefixMaxSq a b ≤
      t * detector_prefixMaxSq a b₁ + (t + 1) * detector_prefixMaxSq a b₂ +
        t * (t+1) * ‖∑ k, a k * b₁ k‖ ^ 2 := by
  classical
  dsimp only
  rw [detector_prefixMaxSq]
  rw [Finset.mul₀_sup' (le_of_lt ht)]
  apply Finset.sup'_le
  intro l hl
  by_cases hp : l.val ≤ p
  · have he : detector_prefixSum a b l = detector_prefixSum a (fun k => if k.val < p then b k else 0) l := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hk' : k.val < l.val
      · have hkp : k.val < p := lt_of_lt_of_le hk' hp
        simp [hk', hkp]
      · simp [hk']
    rw [he]
    have h1 := prefix_le_max a (fun k => if k.val < p then b k else 0) l
    have h2 := max_nonneg a (fun k => if k.val < p then 0 else b k)
    have h3 : 0 ≤ ‖∑ k, a k * (if k.val < p then b k else 0)‖ ^ 2 := sq_nonneg _
    have h12 := mul_le_mul_of_nonneg_left h1 ht.le
    have h22 := mul_nonneg (by linarith : 0 ≤ t+1) h2
    have h32 := mul_nonneg (mul_nonneg ht.le (by linarith : 0 ≤ t+1)) h3
    linarith
  · have he : detector_prefixSum a b l =
        (∑ k, a k * (if k.val < p then b k else 0)) +
          detector_prefixSum a (fun k => if k.val < p then 0 else b k) l := by
      rw [detector_prefixSum, detector_prefixSum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hkp : k.val < p
      · have hkl : k.val < l.val := by omega
        simp [hkp, hkl]
      · by_cases hkl : k.val < l.val <;> simp [hkp, hkl]
    rw [he]
    have hw := weighted_norm t ht (∑ k, a k * (if k.val < p then b k else 0))
      (detector_prefixSum a (fun k => if k.val < p then 0 else b k) l)
    have h1 := max_nonneg a (fun k => if k.val < p then b k else 0)
    have h2 := prefix_le_max a (fun k => if k.val < p then 0 else b k) l
    nlinarith

private lemma base_max {m : ℕ} (a b : Fin m → ℂ) (r : ℕ)
    (hb : ∀ k : Fin m, b k ≠ 0 → r ≤ k.val ∧ k.val < r+1) :
    detector_prefixMaxSq a b ≤ ‖∑ k, a k * b k‖ ^ 2 := by
  classical
  apply Finset.sup'_le
  intro l hl
  by_cases hr : r < l.val
  · have he : detector_prefixSum a b l = ∑ k, a k * b k := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hbk : b k = 0
      · simp [hbk]
      · have := hb k hbk
        have hkl : k.val < l.val := by omega
        simp [hkl]
    rw [he]
  · have he : detector_prefixSum a b l = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hbk : b k = 0
      · simp [hbk]
      · have := hb k hbk
        have hkl : ¬k.val < l.val := by omega
        simp [hkl]
    rw [he]
    simp

private lemma recursive_max (m : ℕ) (J : Type) [Fintype J] (A : J → Fin m → ℂ)
    (K : ℝ) (hK : 0 ≤ K)
    (hop : ∀ b : Fin m → ℂ, (∑ j, ‖∑ k, A j k * b k‖ ^ 2) ≤ K * ∑ k, ‖b k‖ ^ 2)
    (n : ℕ) : ∀ (r : ℕ) (b : Fin m → ℂ),
    (∀ k : Fin m, b k ≠ 0 → r ≤ k.val ∧ k.val < r + 2^n) →
    (∑ j, detector_prefixMaxSq (A j) b) ≤ (n+1 : ℝ)^2 * K * ∑ k, ‖b k‖ ^ 2 := by
  classical
  induction n with
  | zero =>
    intro r b hb
    simpa using (Finset.sum_le_sum (fun j _ => base_max (A j) b r (by simpa using hb))).trans (hop b)
  | succ n ih =>
    intro r b hb
    let p := r + 2^n
    let b₁ := fun k : Fin m => if k.val < p then b k else 0
    let b₂ := fun k : Fin m => if k.val < p then 0 else b k
    have hb₁ : ∀ k : Fin m, b₁ k ≠ 0 → r ≤ k.val ∧ k.val < r + 2^n := by
      intro k hk
      dsimp [b₁] at hk
      split_ifs at hk with hkp
      · exact ⟨(hb k hk).1, hkp⟩
      · contradiction
    have hb₂ : ∀ k : Fin m, b₂ k ≠ 0 → p ≤ k.val ∧ k.val < p + 2^n := by
      intro k hk
      dsimp [b₂] at hk
      split_ifs at hk with hkp
      · contradiction
      · have := hb k hk
        rw [pow_succ] at this
        dsimp [p]
        omega
    have h1 := ih r b₁ hb₁
    have h2 := ih p b₂ hb₂
    have h3 := hop b₁
    have ht : 0 < (n+1 : ℝ) := by positivity
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => split_max (A j) b p (n+1) ht)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    change (n+1 : ℝ) * (∑ j, detector_prefixMaxSq (A j) b) ≤
      (n+1 : ℝ) * (∑ j, detector_prefixMaxSq (A j) b₁) +
      ((n+1 : ℝ)+1) * (∑ j, detector_prefixMaxSq (A j) b₂) +
      (n+1 : ℝ) * ((n+1 : ℝ)+1) * (∑ j, ‖∑ k, A j k * b₁ k‖^2) at hs
    have he : (∑ k, ‖b k‖^2) = (∑ k, ‖b₁ k‖^2) + (∑ k, ‖b₂ k‖^2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [b₁, b₂]
      split_ifs <;> simp
    have he1 : 0 ≤ K * ∑ k, ‖b₁ k‖^2 := mul_nonneg hK (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have he2 : 0 ≤ K * ∑ k, ‖b₂ k‖^2 := mul_nonneg hK (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have h1' := mul_le_mul_of_nonneg_left h1 ht.le
    have h2' := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ (n+1 : ℝ)+1)
    have h3' := mul_le_mul_of_nonneg_left h3 (mul_nonneg ht.le (by linarith : 0 ≤ (n+1 : ℝ)+1))
    rw [he]
    push_cast
    nlinarith [mul_nonneg (by positivity : 0 ≤ (n : ℝ)) he1,
      mul_nonneg (by positivity : 0 ≤ (n+1 : ℝ)) he2]

theorem detector_prefix_maximal :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (J : Type) [Fintype J] (A : J → Fin m → ℂ) (K : ℝ),
        0 ≤ K →
        (∀ b : Fin m → ℂ,
          (∑ j : J, ‖∑ k : Fin m, A j k * b k‖ ^ 2) ≤
            K * ∑ k : Fin m, ‖b k‖ ^ 2) →
        ∀ b : Fin m → ℂ,
          (∑ j : J, detector_prefixMaxSq (A j) b) ≤
            C * K * (1 + Real.log (m + 1)) ^ 2 * ∑ k : Fin m, ‖b k‖ ^ 2 := by
  refine ⟨16, by norm_num, ?_⟩
  intro m J inst A K hK hop b
  let n := Nat.log2 (m+1) + 1
  have hb : ∀ k : Fin m, b k ≠ 0 → 0 ≤ k.val ∧ k.val < 0 + 2^n := by
    intro k hk
    have := Nat.lt_log2_self (n := m+1)
    exact ⟨Nat.zero_le _, by dsimp [n]; omega⟩
  have hbound := recursive_max m J A K hK hop n 0 b hb
  have hlog : 0 ≤ Real.log (m+1) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 m)
  have hl2 : (1/2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl := Real.log2_le_logb (m+1)
  rw [Real.logb] at hl
  have hm : ((m+1 : ℕ) : ℝ) = (m : ℝ)+1 := by norm_cast
  rw [hm] at hl
  have hl' : (Nat.log2 (m+1) : ℝ) * Real.log 2 ≤ Real.log (m+1) :=
    (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp hl
  have hn : (n+1 : ℝ) ≤ 4 * (1 + Real.log (m+1)) := by
    dsimp [n]
    push_cast
    have hnl : 0 ≤ (Nat.log2 (m+1) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hn0 : 0 ≤ (n+1 : ℝ) := by positivity
  have hs : (n+1 : ℝ)^2 ≤ 16 * (1+Real.log (m+1))^2 := by nlinarith
  have he : 0 ≤ K * ∑ k, ‖b k‖^2 := mul_nonneg hK (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  calc
    _ ≤ (n+1 : ℝ)^2 * K * ∑ k, ‖b k‖^2 := hbound
    _ ≤ 16 * K * (1+Real.log (m+1))^2 * ∑ k, ‖b k‖^2 := by
      convert mul_le_mul_of_nonneg_right hs he using 1 <;> ring

theorem detector_normCutoff_eq_prefix (m : ℕ) (q : Fin m → ℝ)
    (hq : Monotone q) (x : ℝ) :
    ∃ l : Fin (m + 1),
      (Finset.univ.filter fun k : Fin m => q k ≤ x) =
        (Finset.univ.filter fun k : Fin m => k.val < l.val) := by
  classical
  let s := Finset.univ.filter fun k : Fin m => q k ≤ x
  refine ⟨⟨s.card, Nat.lt_succ_of_le (by simpa [s] using Finset.card_le_card (Finset.filter_subset (fun k : Fin m => q k ≤ x) Finset.univ))⟩, ?_⟩
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change q k ≤ x ↔ k.val < s.card
  constructor
  · intro hk
    have hsub : (Finset.univ.filter fun i : Fin m => i.val ≤ k.val) ⊆ s := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hq (by simpa using (Finset.mem_filter.mp hi).2)).trans hk⟩
    have hc := Finset.card_le_card hsub
    have he : (Finset.univ.filter fun i : Fin m => i.val ≤ k.val).card = k.val + 1 := by
      rw [show (Finset.univ.filter fun i : Fin m => i.val ≤ k.val) = Finset.Iic k by ext i; simp]
      exact Fin.card_Iic k
    omega
  · intro hk
    by_contra h
    have hsub : s ⊆ (Finset.univ.filter fun i : Fin m => i.val < k.val) := by
      intro i hi
      change i ∈ Finset.univ.filter (fun k : Fin m => q k ≤ x) at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hlt
      exact h ((hq (by simpa using Nat.le_of_not_gt hlt)).trans hi)
    have hc := Finset.card_le_card hsub
    have he : (Finset.univ.filter fun i : Fin m => i.val < k.val).card = k.val := by
      rw [show (Finset.univ.filter fun i : Fin m => i.val < k.val) = Finset.Iio k by ext i; simp]
      exact Fin.card_Iio k
    omega

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.FinitePolynomialMaximalEstimate
section






namespace DedekindZetaZeroFree.DetectorMaximalFiniteHeight
noncomputable section
open scoped BigOperators
open MeasureTheory

def maxSq {κ : Type*} [Fintype κ] [Nonempty κ] (P : κ → ℝ → ℂ) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => ‖P k t‖ ^ 2)

lemma maxSq_continuous {κ : Type*} [Fintype κ] [Nonempty κ]
    (P : κ → ℝ → ℂ) (hP : ∀ k, Continuous (P k)) : Continuous (maxSq P) := by
  apply Continuous.finset_sup'_apply
  intro k _
  exact (hP k).norm.pow 2

lemma le_maxSq {κ : Type*} [Fintype κ] [Nonempty κ]
    (P : κ → ℝ → ℂ) (t : ℝ) (k : κ) : ‖P k t‖ ^ 2 ≤ maxSq P t := by
  exact Finset.le_sup' (f := fun k => ‖P k t‖ ^ 2) (Finset.mem_univ k)

lemma maxSq_nonneg {κ : Type*} [Fintype κ] [Nonempty κ]
    (P : κ → ℝ → ℂ) (t : ℝ) : 0 ≤ maxSq P t :=
  (sq_nonneg _).trans (le_maxSq P t (Classical.arbitrary κ))

theorem maxSq_sobolev {κ : Type*} [Fintype κ] [Nonempty κ]
    (P : κ → ℝ → ℂ) (hP : ∀ k, ContDiff ℝ 1 (P k))
    (T : ℝ) (hT : 0 ≤ T) :
    sSup (maxSq P '' Set.Icc (-T) T) ≤
      2 * ∫ t in (-T - 1)..(T + 1),
        (maxSq P t + maxSq (fun k => deriv (P k)) t) := by
  let M := maxSq P
  let D := maxSq (fun k => deriv (P k))
  let H := fun t => M t + D t
  have hMc : Continuous M := maxSq_continuous P (fun k => (hP k).continuous)
  have hDc : Continuous D := maxSq_continuous _
    (fun k => (hP k).continuous_deriv (by norm_num))
  have hHc : Continuous H := hMc.add hDc
  have hHnonneg : ∀ x, 0 ≤ H x := fun x =>
    add_nonneg (maxSq_nonneg P x) (maxSq_nonneg _ x)
  have hbound : ∀ k x, ‖deriv (fun t => ‖P k t‖ ^ 2) x‖ ≤ H x := by
    intro k x
    have hd : Differentiable ℝ (P k) := (hP k).differentiable (by norm_num)
    rw [(hd x).hasDerivAt.norm_sq.deriv]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hi := abs_real_inner_le_norm (P k x) (deriv (P k) x)
    change |(deriv (P k) x * (starRingEnd ℂ) (P k x)).re| ≤
      ‖P k x‖ * ‖deriv (P k) x‖ at hi
    have hp := le_maxSq P x k
    have hd' := le_maxSq (fun k => deriv (P k)) x k
    dsimp [H, M, D]
    nlinarith [sq_nonneg (‖P k x‖ - ‖deriv (P k) x‖)]
  have hI : IntervalIntegrable H volume (-T - 1) (T + 1) :=
    hHc.intervalIntegrable _ _
  have hpoint : ∀ t ∈ Set.Icc (-T) T, M t ≤
      2 * ∫ x in (-T - 1)..(T + 1), H x := by
    intro t ht
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k => ‖P k t‖ ^ 2)
    have hkt : M t = ‖P k t‖ ^ 2 := hk
    let I : ℝ := ∫ x in (-T - 1)..(T + 1), H x
    have hx : ∀ x ∈ Set.Icc t (t + 1), M t ≤ M x + I := by
      intro x hx
      have hd : Differentiable ℝ (P k) := (hP k).differentiable (by norm_num)
      have he := norm_sub_le_integral_of_norm_deriv_le_of_le hx.1
        ((hP k).continuous.norm.pow 2).continuousOn
        (hd.norm_sq ℂ).differentiableOn
        (Filter.Eventually.of_forall (fun u _ => hbound k u))
        (hHc.intervalIntegrable t x)
      have hm : (∫ u in t..x, H u) ≤ I :=
        intervalIntegral.integral_mono_interval (by linarith [ht.1]) hx.1
          (by linarith [hx.2, ht.2])
          (Filter.Eventually.of_forall hHnonneg) hI
      have ha : ‖P k t‖ ^ 2 - ‖P k x‖ ^ 2 ≤
          ‖‖P k x‖ ^ 2 - ‖P k t‖ ^ 2‖ := by
        rw [Real.norm_eq_abs]
        linarith [neg_le_abs (‖P k x‖ ^ 2 - ‖P k t‖ ^ 2)]
      change ‖‖P k x‖ ^ 2 - ‖P k t‖ ^ 2‖ ≤ ∫ u in t..x, H u at he
      have hl := le_maxSq P x k
      rw [hkt]
      dsimp [M] at hl ⊢
      linarith
    have havg := intervalIntegral.integral_mono_on (by linarith : t ≤ t + 1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => M t)
        volume t (t + 1))
      ((hMc.add continuous_const).intervalIntegrable t (t + 1)) hx
    have hm : (∫ x in t..(t + 1), M x) ≤ I := by
      calc
        _ ≤ ∫ x in t..(t + 1), H x :=
          intervalIntegral.integral_mono_on (by linarith)
            (hMc.intervalIntegrable _ _) (hHc.intervalIntegrable _ _)
            (fun x _ => by dsimp [H]; exact le_add_of_nonneg_right (maxSq_nonneg _ x))
        _ ≤ I := intervalIntegral.integral_mono_interval (by linarith [ht.1])
          (by linarith) (by linarith [ht.2])
          (Filter.Eventually.of_forall hHnonneg) hI
    change (∫ u in t..(t + 1), M t) ≤ (∫ u in t..(t + 1), M u + I) at havg
    rw [intervalIntegral.integral_add (hMc.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const] at havg
    simp only [add_sub_cancel_left, one_smul] at havg
    dsimp [I] at hm havg
    linarith
  apply csSup_le
  · exact ⟨M 0, 0, ⟨by linarith, hT⟩, rfl⟩
  · rintro y ⟨t, ht, rfl⟩
    exact hpoint t ht

def phase (q t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ) * (Real.log q : ℂ))

lemma phase_norm (q t : ℝ) : ‖phase q t‖ = 1 := by
  simp [phase, Complex.norm_exp]

lemma phase_contDiff (q : ℝ) : ContDiff ℝ 1 (phase q) := by
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)

lemma phase_hasDerivAt (q t : ℝ) :
    HasDerivAt (phase q) (phase q t * (-Complex.I * (Real.log q : ℂ))) t := by
  have hlin : HasDerivAt (fun x : ℝ =>
      -Complex.I * (x : ℂ) * (Real.log q : ℂ))
      (-Complex.I * (Real.log q : ℂ)) t := by
    convert (((hasDerivAt_id (t : ℂ)).const_mul (-Complex.I)).comp_ofReal).mul_const
      (Real.log q : ℂ) using 1 <;> simp only [id_eq, mul_one]
  exact hlin.cexp

lemma prefix_contDiff {m : ℕ} (a b : Fin m → ℂ) (q : Fin m → ℝ)
    (l : Fin (m+1)) :
    ContDiff ℝ 1 (fun t => detector_prefixSum a (fun k => b k * phase (q k) t) l) := by
  apply ContDiff.sum
  intro k _
  by_cases h : k.val < l.val
  · simp only [if_pos h]
    exact contDiff_const.mul (contDiff_const.mul (phase_contDiff (q k)))
  · simp only [if_neg h]
    exact contDiff_const

lemma prefix_deriv {m : ℕ} (a b : Fin m → ℂ) (q : Fin m → ℝ)
    (l : Fin (m+1)) (t : ℝ) :
    deriv (fun t => detector_prefixSum a (fun k => b k * phase (q k) t) l) t =
      detector_prefixSum a
        (fun k => ((-Complex.I * (Real.log (q k) : ℂ)) * b k) * phase (q k) t) l := by
  apply HasDerivAt.deriv
  unfold detector_prefixSum
  apply HasDerivAt.fun_sum
  intro k _
  by_cases h : k.val < l.val
  · simp only [if_pos h]
    convert (phase_hasDerivAt (q k) t).const_mul (a k * b k) using 1
    · funext x; ring
    · ring
  · simp only [if_neg h]
    exact hasDerivAt_const t 0

theorem finite_polynomial_maximal :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (ι : Type) [Fintype ι]
      (A : ι → Fin m → ℂ) (q : Fin m → ℝ) (K L T : ℝ),
      0 ≤ K → 0 ≤ L → 0 ≤ T →
      (∀ k, |Real.log (q k)| ≤ L) →
      (∀ c : Fin m → ℂ, (∑ i, ‖∑ k, A i k * c k‖ ^ 2) ≤ K * ∑ k, ‖c k‖ ^ 2) →
      ∀ b : Fin m → ℂ,
      (∑ i, sSup ((fun t => detector_prefixMaxSq (A i)
        (fun k => b k * phase (q k) t)) '' Set.Icc (-T) T)) ≤
      C * (T + 1) * K * (1 + Real.log (m + 1)) ^ 2 * (1 + L ^ 2) *
        ∑ k, ‖b k‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hprefix⟩ := detector_prefix_maximal
  refine ⟨4 * C₁, by positivity, ?_⟩
  intro m ι _ A q K L T hK hL hT hq hop b
  let P := fun i (l : Fin (m+1)) t =>
    detector_prefixSum (A i) (fun k => b k * phase (q k) t) l
  let H := fun i t => maxSq (P i) t + maxSq (fun l => deriv (P i l)) t
  have hc : ∀ i, Continuous (H i) := by
    intro i
    exact (maxSq_continuous (P i) (fun l => (prefix_contDiff _ _ _ l).continuous)).add
      (maxSq_continuous _ (fun l => (prefix_contDiff _ _ _ l).continuous_deriv (by norm_num)))
  have hheight := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    maxSq_sobolev (P i) (fun l => prefix_contDiff _ _ _ l) T hT)
  change (∑ i, sSup ((fun t => detector_prefixMaxSq (A i)
      (fun k => b k * phase (q k) t)) '' Set.Icc (-T) T)) ≤
    ∑ i, 2 * ∫ t in (-T-1)..(T+1), H i t at hheight
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum
    (fun i _ => (hc i).intervalIntegrable _ _)] at hheight
  let E := ∑ k, ‖b k‖ ^ 2
  let R := C₁ * K * (1 + Real.log (m+1)) ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpoint : ∀ t, (∑ i, H i t) ≤ R * (1 + L ^ 2) * E := by
    intro t
    have he : (∑ k, ‖b k * phase (q k) t‖ ^ 2) = E := by
      simp [phase_norm, norm_mul, E]
    have hb := hprefix m ι A K hK hop (fun k => b k * phase (q k) t)
    rw [he] at hb
    let d := fun k => (-Complex.I * (Real.log (q k) : ℂ)) * b k
    have hd := hprefix m ι A K hK hop (fun k => d k * phase (q k) t)
    have hde : (∑ k, ‖d k * phase (q k) t‖ ^ 2) ≤ L ^ 2 * E := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      dsimp [d]
      simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, one_mul, phase_norm, mul_one, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq₀ (abs_nonneg _) hL |>.mpr (hq k)) (sq_nonneg _)
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hde hR)
    have hm : (∑ i, H i t) =
        (∑ i, detector_prefixMaxSq (A i) (fun k => b k * phase (q k) t)) +
        (∑ i, detector_prefixMaxSq (A i) (fun k => d k * phase (q k) t)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [H, P, maxSq, detector_prefixMaxSq]
      congr 2
      funext l
      rw [prefix_deriv]
    rw [hm]
    change _ ≤ R * E at hb
    change _ ≤ R * (L ^ 2 * E) at hd'
    nlinarith
  have hi := intervalIntegral.integral_mono_on (by linarith : -T-1 ≤ T+1)
    ((continuous_finsetSum _ (fun i _ => hc i)).intervalIntegrable _ _)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => R * (1+L^2) * E)
      volume (-T-1) (T+1)) (fun t _ => hpoint t)
  rw [intervalIntegral.integral_const] at hi
  have hfinal := hheight.trans (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
  dsimp [R, E] at hfinal
  convert hfinal using 1 <;> ring

theorem finite_polynomial_maximal_universe :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (ι : Type*) [Fintype ι]
      (A : ι → Fin m → ℂ) (q : Fin m → ℝ) (K L T : ℝ),
      0 ≤ K → 0 ≤ L → 0 ≤ T →
      (∀ k, |Real.log (q k)| ≤ L) →
      (∀ c : Fin m → ℂ, (∑ i, ‖∑ k, A i k * c k‖ ^ 2) ≤ K * ∑ k, ‖c k‖ ^ 2) →
      ∀ b : Fin m → ℂ,
      (∑ i, sSup ((fun t => detector_prefixMaxSq (A i)
        (fun k => b k * phase (q k) t)) '' Set.Icc (-T) T)) ≤
      C * (T + 1) * K * (1 + Real.log (m + 1)) ^ 2 * (1 + L ^ 2) *
        ∑ k, ‖b k‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := finite_polynomial_maximal
  refine ⟨C, hC, ?_⟩
  intro m ι _ A q K L T hK hL hT hq hop b
  let e := (Fintype.equivFin ι).symm
  have hop' : ∀ c : Fin m → ℂ,
      (∑ j : Fin (Fintype.card ι), ‖∑ k, A (e j) k * c k‖ ^ 2) ≤
        K * ∑ k, ‖c k‖ ^ 2 := by
    intro c
    rw [e.sum_comp (fun i => ‖∑ k, A i k * c k‖ ^ 2)]
    exact hop c
  have hh := h m (Fin (Fintype.card ι)) (fun j => A (e j)) q K L T hK hL hT hq hop' b
  rw [e.sum_comp (fun i => sSup ((fun t => detector_prefixMaxSq (A i)
    (fun k => b k * phase (q k) t)) '' Set.Icc (-T) T))] at hh
  exact hh

end
end DedekindZetaZeroFree.DetectorMaximalFiniteHeight

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.Codifferent.ReducedPairs
section







namespace DedekindZetaZeroFree.CodifferentResidueSieve
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]
private theorem reduction (A : SArithmeticData F) [IsPrincipalIdealRing A.R]
    (p : ProbeSeparation.Presentation F A.Sf) (x : F) :
    ∃ α : ProbeSeparation.ReducedPair F A.Sf,
      (∃ r : A.R, x = ProbeSeparation.value F p α + (r : F)) ∧
      α.1.val = Ideal.span {(IsFractionRing.den A.R x : A.R)} := by
  let b : A.R := IsFractionRing.den A.R x
  let n : A.R := IsFractionRing.num A.R x
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den A.R x).property
  have hI : Ideal.span {b} ≠ ⊥ := by simpa using hb
  let t : A.R := p.generator (Ideal.span {b}) hI
  have hass : Associated t b := Ideal.span_singleton_eq_span_singleton.mp (p.generator_span _ _)
  obtain ⟨u, hu⟩ := hass
  let e : A.R := n * (u⁻¹ : A.Rˣ)
  have ht : t = b * (u⁻¹ : A.Rˣ) := by
    rw [← hu]
    simp
  have hcop : IsCoprime e t := by
    have hc := (IsFractionRing.num_den_reduced A.R x).isCoprime
    change IsCoprime n b at hc
    rw [ht]
    simpa only [e, isCoprime_mul_unit_right (Units.isUnit (u⁻¹))] using hc
  have htq : Ideal.Quotient.mk (Ideal.span {b}) t = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← p.generator_span _ hI]
    exact Ideal.subset_span (Set.mem_singleton _)
  have heq : IsUnit (Ideal.Quotient.mk (Ideal.span {b}) e) := by
    have hc := hcop.map (Ideal.Quotient.mk (Ideal.span {b}))
    rw [htq, isCoprime_zero_right] at hc
    exact hc
  let d := heq.unit
  let α : ProbeSeparation.ReducedPair F A.Sf := ⟨⟨Ideal.span {b}, hI⟩, d⟩
  have hmem : e - p.lift (Ideal.span {b}) d ∈ Ideal.span {t} := by
    rw [p.generator_span]
    apply Ideal.Quotient.eq.mp
    rw [p.lift_spec]
    exact heq.unit_spec.symm
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  have hx : x = (e : F) / (t : F) := by
    have hn := IsFractionRing.mk'_num_den' A.R x
    change (n : F) / (b : F) = x at hn
    rw [← hn, ht]
    simp only [e, Subalgebra.coe_mul]
    have huF : ((u⁻¹ : A.Rˣ) : F) ≠ 0 := by exact_mod_cast Units.ne_zero (u⁻¹)
    field_simp
  refine ⟨α, ⟨r, ?_⟩, rfl⟩
  change x = (p.lift (Ideal.span {b}) d : F) / (t : F) + (r : F)
  rw [hx]
  have htF : (t : F) ≠ 0 := by exact_mod_cast p.generator_nonzero _ hI
  have hrF := congrArg (fun z : A.R => (z : F)) hr
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub] at hrF
  field_simp
  linear_combination hrF

private theorem den_dvd (A : SArithmeticData F) [IsPrincipalIdealRing A.R]
    (n b : A.R) (hb : b ≠ 0) :
    (IsFractionRing.den A.R ((n : F) / (b : F)) : A.R) ∣ b := by
  let x := (n : F) / (b : F)
  have h := IsFractionRing.mk'_num_den' A.R x
  change (IsFractionRing.num A.R x : F) / (IsFractionRing.den A.R x : F) =
    (n : F) / (b : F) at h
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hdF : (IsFractionRing.den A.R x : F) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den A.R x).property
  have he : IsFractionRing.num A.R x * b = n * (IsFractionRing.den A.R x : A.R) := by
    apply Subtype.val_injective
    change (IsFractionRing.num A.R x : F) * (b : F) =
      (n : F) * (IsFractionRing.den A.R x : F)
    field_simp at h
    linear_combination h
  apply (IsFractionRing.num_den_reduced A.R x).symm.dvd_of_dvd_mul_left
  rw [he]
  exact dvd_mul_left _ _

private theorem phase_shift (A : SArithmeticData F) (htrace : TraceDualData A)
    (x : F) (r : A.R) : phase A (x + (r : F)) = phase A x := by
  unfold phase
  rw [map_add, ProbeAdditive.phase_add]
  have hr := htrace.compatible r
  change ProbeAdditive.phase F A.Sf (finiteTrace A)
    (sLocalDiagonal F A.Sf (r : F)) = 1 at hr
  rw [hr, mul_one]

theorem scaled_reduced_pair_adapter
    {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (htrace : TraceDualData A)
    (K_bal : Set A.G) (B : Subgroup A.V)
    (s : A.BalancedIdealSection B K_bal)
    (V : ℝ) (hV : 1 ≤ V)
    (Q : Type) [Fintype Q] (q : Q → Ideal A.R)
    [∀ j, Fintype (A.R ⧸ q j)]
    (hinj : Function.Injective q) (hq : ∀ j, q j ≠ ⊥)
    (hnorm : ∀ j, (Nat.card (A.R ⧸ q j) : ℝ) ≤ V) :
    ∃ (p : ProbeSeparation.Presentation F A.Sf)
      (rho : (Σ j, (A.R ⧸ q j)ˣ) → ProbeSeparation.ReducedPair F A.Sf),
      Function.Injective rho ∧
      (∀ jd, ProbeSeparation.denominatorNorm F (rho jd) ≤ denominatorScale A * V) ∧
      ∃ psi : ∀ j, AddChar (A.R ⧸ q j) ℂ,
        (∀ j, (psi j).IsPrimitive) ∧
        ∀ j (d : (A.R ⧸ q j)ˣ) (m : A.R),
          psi j (Ideal.Quotient.mk (q j) m * (d : A.R ⧸ q j)) =
            ProbeAdditive.phase F A.Sf (finiteTrace A) (sLocalDiagonal F A.Sf
              (-((m : F) * ProbeSeparation.value F p (rho ⟨j, d⟩)))) := by
  let p : ProbeSeparation.Presentation F A.Sf := {
    generator I hI := s.generator (A.exteriorIdealEquiv.symm ⟨I, hI⟩)
    generator_nonzero I hI := (s.generates _).1
    generator_span I hI := by
      have h := (s.generates (A.exteriorIdealEquiv.symm ⟨I, hI⟩)).2
      have he := congrArg Subtype.val (A.exteriorIdealEquiv.apply_symm_apply ⟨I, hI⟩)
      rw [A.exteriorIdealEquiv_apply] at he
      exact h.trans he
    lift I d := Classical.choose (Ideal.Quotient.mk_surjective (I := I) (d : A.R ⧸ I))
    lift_spec I d := Classical.choose_spec (Ideal.Quotient.mk_surjective (I := I) (d : A.R ⧸ I)) }
  letI : IsPrincipalIdealRing A.R := ⟨fun I => by
    by_cases hI : I = ⊥
    · subst I; infer_instance
    · exact ⟨⟨p.generator I hI, (p.generator_span I hI).symm⟩⟩⟩
  let δ : A.R := p.generator (different A) htrace.different_nonzero
  have hδ : δ ≠ 0 := p.generator_nonzero _ _
  have hδspan : Ideal.span {δ} = different A := p.generator_span _ _
  let a : Q → A.R := fun j => p.generator (q j) (hq j)
  have ha : ∀ j, a j ≠ 0 := fun j => p.generator_nonzero _ _
  have haspan : ∀ j, Ideal.span {a j} = q j := fun j => p.generator_span _ _
  let x : (Σ j, (A.R ⧸ q j)ˣ) → F :=
    fun jd => (p.lift (q jd.1) jd.2 : F) / ((δ : F) * (a jd.1 : F))
  choose rho hrepr hden using fun jd => reduction A p (x jd)
  choose r hr using hrepr
  have hpairinj : Function.Injective
      (fun jd : (Σ j, (A.R ⧸ q j)ˣ) =>
        (⟨⟨q jd.1, hq jd.1⟩, jd.2⟩ : ProbeSeparation.ReducedPair F A.Sf)) := by
    apply Function.Injective.sigma_map
      (β₂ := fun I : {I : Ideal A.R // I ≠ ⊥} => (A.R ⧸ I.val)ˣ)
      (f₁ := fun j => (⟨q j, hq j⟩ : {I : Ideal A.R // I ≠ ⊥}))
      (f₂ := fun _ d => d)
    · intro j k hjk; exact hinj (congrArg Subtype.val hjk)
    · intro j d e h; exact h
  have hx : ∀ jd, (δ : F) * x jd =
      ProbeSeparation.value F p ⟨⟨q jd.1, hq jd.1⟩, jd.2⟩ := by
    intro jd
    dsimp [x, ProbeSeparation.value, a]
    have hdF : (δ : F) ≠ 0 := by exact_mod_cast hδ
    field_simp
  refine ⟨p, rho, ?_, ?_, ?_⟩
  · intro jd kd heq
    apply hpairinj
    apply probe_reduced_fraction_injective F A.Sf p
    apply (QuotientAddGroup.mk'_eq_mk' _).mpr
    refine ⟨(δ * (r kd - r jd) : A.R), (δ * (r kd - r jd)).property, ?_⟩
    have hj := hr jd
    have hk := hr kd
    rw [heq] at hj
    have hj' := congrArg (fun z : F => (δ : F) * z) hj
    have hk' := congrArg (fun z : F => (δ : F) * z) hk
    rw [hx jd] at hj'
    rw [hx kd] at hk'
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub]
    linear_combination hj' - hk'
  · intro jd
    have hdvd := den_dvd A (p.lift (q jd.1) jd.2) (δ * a jd.1) (mul_ne_zero hδ (ha _))
    change (IsFractionRing.den A.R (x jd) : A.R) ∣ δ * a jd.1 at hdvd
    have hle : Ideal.span {δ * a jd.1} ≤ (rho jd).1.val := by
      rw [hden jd]
      exact Ideal.span_singleton_le_span_singleton.mpr hdvd
    have hfin := (sProductModulus_eq_principalIdeal_index F A.Sf
      (δ * a jd.1) (mul_ne_zero hδ (ha _))).1
    letI := hfin
    have hcard := Nat.card_le_card_of_surjective (Ideal.Quotient.factor hle)
      (Ideal.Quotient.factor_surjective hle)
    have hmul : Nat.card (A.R ⧸ Ideal.span {δ * a jd.1}) =
        Nat.card (A.R ⧸ different A) * Nat.card (A.R ⧸ q jd.1) := by
      rw [← Submodule.cardQuot_apply, ← Ideal.span_singleton_mul_span_singleton,
        hδspan, haspan, cardQuot_mul]
      rfl
    have hc : ProbeSeparation.denominatorNorm F (rho jd) ≤
        (Nat.card (A.R ⧸ different A) : ℝ) * (Nat.card (A.R ⧸ q jd.1) : ℝ) := by
      unfold ProbeSeparation.denominatorNorm
      exact_mod_cast hcard.trans_eq hmul
    exact hc.trans (mul_le_mul (le_max_right _ _) (hnorm jd.1)
      (Nat.cast_nonneg _) (le_trans (by norm_num) (le_max_left _ _)))
  · have hres := fun j => htrace.residue δ hδ hδspan (q j) (a j) (ha j) (haspan j)
    choose psi hprim hpsi using hres
    refine ⟨psi, hprim, ?_⟩
    intro j d m
    rw [← p.lift_spec (q j) d, ← map_mul, hpsi]
    change phase A (-((m : F) * (p.lift (q j) d : F) /
      ((δ : F) * (a j : F)))) = phase A _
    have hj := hr ⟨j, d⟩
    have harg : -((m : F) * (p.lift (q j) d : F) /
        ((δ : F) * (a j : F))) =
        -((m : F) * ProbeSeparation.value F p (rho ⟨j, d⟩)) +
          ((-(m * r ⟨j, d⟩) : A.R) : F) := by
      change (p.lift (q j) d : F) / ((δ : F) * (a j : F)) = _ at hj
      simp only [Subalgebra.coe_neg, Subalgebra.coe_mul]
      rw [mul_div_assoc, hj]
      ring
    rw [harg, phase_shift A htrace]

end
end DedekindZetaZeroFree.CodifferentResidueSieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.DyadicPrefixMaxima
section






namespace DedekindZetaZeroFree.DetectorMaximalExpressions
noncomputable section
open scoped NumberField Classical

def dyadicPrefix (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N y t : ℝ) : ℂ :=
  ∑ᶠ J : Ideal (𝓞 F),
    if J ≠ ⊥ ∧ N < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ y then
      b J * ω J * (Ideal.absNorm J : ℂ) ^ (-Complex.I * (t : ℂ)) else 0

def support (F : Type) [Field F] [NumberField F]
    (b : Ideal (𝓞 F) → ℂ) (N : ℝ) : Prop :=
  ∀ J, ¬ (J ≠ ⊥ ∧ N < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N) → b J = 0

def mass (F : Type) [Field F] [NumberField F]
    (b : Ideal (𝓞 F) → ℂ) (N : ℝ) : ℝ :=
  ∑ᶠ J : Ideal (𝓞 F),
    if J ≠ ⊥ ∧ N < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N then
      ‖b J‖ ^ 2 else 0

def prefixMaximum (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N t : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ y ∈ Set.Icc N (2 * N), v = ‖dyadicPrefix F b ω N y t‖ ^ 2}

def heightMaximum (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N T : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ t ∈ Set.Icc (-T) T, v = prefixMaximum F b ω N t}

end
end DedekindZetaZeroFree.DetectorMaximalExpressions

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.IdealOperatorMaximalEstimate
section








namespace DedekindZetaZeroFree.DetectorMaximalIdealAdapter
noncomputable section
open scoped BigOperators NumberField Classical

def dyad (F : Type) [Field F] [NumberField F] (N : ℝ) : Finset (Ideal (𝓞 F)) :=
  ((Detector.ideals_bounded_norm_finite F (2 * N)).toFinset).filter
    (fun J => N < (Ideal.absNorm J : ℝ))

@[simp] lemma mem_dyad (F : Type) [Field F] [NumberField F] (N : ℝ)
    (J : Ideal (𝓞 F)) : J ∈ dyad F N ↔
    J ≠ ⊥ ∧ N < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N := by
  simp only [dyad, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  tauto

private lemma sorted_equiv {α : Type*} [Fintype α] (f : α → ℝ) :
    ∃ e : Fin (Fintype.card α) ≃ α, Monotone (fun k => f (e k)) := by
  obtain ⟨ord, hf, _⟩ := (monovary_self f).exists_monotone
  letI := ord
  let e := Fintype.orderIsoFinOfCardEq α rfl
  exact ⟨e.toEquiv, hf.comp e.monotone⟩

lemma exists_sortedEnumeration (F : Type) [Field F] [NumberField F] (N : ℝ) :
    ∃ e : Fin (dyad F N).card ≃ dyad F N,
      Monotone (fun k => (Ideal.absNorm (e k).val : ℝ)) := by
  have h := sorted_equiv (fun J : dyad F N => (Ideal.absNorm J.val : ℝ))
  rw [Fintype.card_coe] at h
  exact h

def enumeration (F : Type) [Field F] [NumberField F] (N : ℝ) :
    Fin (dyad F N).card ≃ dyad F N :=
  (exists_sortedEnumeration F N).choose

lemma enumeration_monotone (F : Type) [Field F] [NumberField F] (N : ℝ) :
    Monotone (fun k => (Ideal.absNorm (enumeration F N k).val : ℝ)) :=
  (exists_sortedEnumeration F N).choose_spec

lemma sum_enumeration (F : Type) [Field F] [NumberField F] (N : ℝ)
    {M : Type*} [AddCommMonoid M] (f : Ideal (𝓞 F) → M) :
    (∑ k : Fin (dyad F N).card, f (enumeration F N k).val) =
      ∑ J ∈ dyad F N, f J := by
  exact ((enumeration F N).sum_comp (fun J : dyad F N => f J.val)).trans
    (Finset.sum_coe_sort _ _)

lemma coefficientMass_eq (F : Type) [Field F] [NumberField F]
    (b : Ideal (𝓞 F) → ℂ) (N : ℝ) :
    (∑ᶠ J : Ideal (𝓞 F),
      if J ≠ ⊥ ∧ N < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N
        then ‖b J‖ ^ 2 else 0) =
      ∑ k : Fin (dyad F N).card, ‖b (enumeration F N k).val‖ ^ 2 := by
  rw [sum_enumeration F N (fun J => ‖b J‖ ^ 2)]
  rw [finsum_eq_sum_of_support_subset _ (s := dyad F N)]
  · apply Finset.sum_congr rfl
    intro J hJ
    simp [(mem_dyad F N J).mp hJ]
  · intro J hJ
    by_contra h
    simp only [Function.mem_support] at hJ
    simp [(mem_dyad F N J).not.mp h] at hJ

lemma norm_pos (F : Type) [Field F] [NumberField F] (N : ℝ)
    (k : Fin (dyad F N).card) :
    0 < (Ideal.absNorm (enumeration F N k).val : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero
    (Ideal.absNorm_eq_zero_iff.not.mpr ((mem_dyad F N _).mp (enumeration F N k).property).1)

lemma cpow_eq_phase (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-Complex.I * (t : ℂ)) =
      DetectorMaximalFiniteHeight.phase (n : ℝ) t := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Nat.ne_of_gt hn)]
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using
      (Complex.ofReal_log (Nat.cast_nonneg n : (0 : ℝ) ≤ n)).symm
  rw [hlog]
  unfold DetectorMaximalFiniteHeight.phase
  congr 1
  ring

lemma cutoff_eq_prefix (F : Type) [Field F] [NumberField F] (N : ℝ)
    (b ω : Ideal (𝓞 F) → ℂ) (y t : ℝ) (hy : y ≤ 2 * N) :
    ∃ l : Fin ((dyad F N).card + 1),
      (∑ᶠ J : Ideal (𝓞 F),
        if J ≠ ⊥ ∧ N < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ y
          then b J * ω J * (Ideal.absNorm J : ℂ) ^ (-Complex.I * (t : ℂ)) else 0) =
      detector_prefixSum (fun k => ω (enumeration F N k).val)
        (fun k => b (enumeration F N k).val *
          DetectorMaximalFiniteHeight.phase (Ideal.absNorm (enumeration F N k).val : ℝ) t) l := by
  let q := fun k => (Ideal.absNorm (enumeration F N k).val : ℝ)
  obtain ⟨l, hl⟩ := detector_normCutoff_eq_prefix (dyad F N).card q
    (enumeration_monotone F N) y
  refine ⟨l, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := dyad F N)]
  · rw [← sum_enumeration F N]
    unfold detector_prefixSum
    apply Finset.sum_congr rfl
    intro k _
    have hk := (mem_dyad F N _).mp (enumeration F N k).property
    have hkl : q k ≤ y ↔ k.val < l.val := by
      have := congr_arg (fun s => k ∈ s) hl
      exact Iff.of_eq (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this)
    have hc : ((enumeration F N k).val ≠ ⊥ ∧
        N < (Ideal.absNorm (enumeration F N k).val : ℝ) ∧
        (Ideal.absNorm (enumeration F N k).val : ℝ) ≤ y) ↔ q k ≤ y :=
      ⟨fun h => h.2.2, fun h => ⟨hk.1, hk.2.1, h⟩⟩
    simp only [hc, hkl]
    by_cases h : k.val < l.val
    · simp only [if_pos h]
      rw [cpow_eq_phase _ (by exact_mod_cast norm_pos F N k)]
      ring
    · simp [h]
  · intro J hJ
    by_contra h
    have hbad : ¬ (J ≠ ⊥ ∧ N < (Ideal.absNorm J : ℝ) ∧ (Ideal.absNorm J : ℝ) ≤ y) := by
      intro hgood
      exact h ((mem_dyad F N J).mpr ⟨hgood.1, hgood.2.1, hgood.2.2.trans hy⟩)
    simp [Function.mem_support, hbad] at hJ

def extend (F : Type) [Field F] [NumberField F] (N : ℝ)
    (c : Fin (dyad F N).card → ℂ) (J : Ideal (𝓞 F)) : ℂ :=
  if h : J ∈ dyad F N then c ((enumeration F N).symm ⟨J, h⟩) else 0

lemma extend_zero (F : Type) [Field F] [NumberField F] (N : ℝ)
    (c : Fin (dyad F N).card → ℂ) (J : Ideal (𝓞 F)) (hJ : J ∉ dyad F N) :
    extend F N c J = 0 := by simp [extend, hJ]

@[simp] lemma extend_enumeration (F : Type) [Field F] [NumberField F] (N : ℝ)
    (c : Fin (dyad F N).card → ℂ) (k : Fin (dyad F N).card) :
    extend F N c (enumeration F N k).val = c k := by
  simp [extend, (enumeration F N k).property]

lemma ball_sum_eq (F : Type) [Field F] [NumberField F] (N : ℝ)
    {M : Type*} [AddCommMonoid M] (f : Ideal (𝓞 F) → M)
    (hf : ∀ J, J ∉ dyad F N → f J = 0) :
    (∑ᶠ J : Ideal (𝓞 F), if J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N then f J else 0) =
      ∑ k : Fin (dyad F N).card, f (enumeration F N k).val := by
  rw [sum_enumeration F N f]
  rw [finsum_eq_sum_of_support_subset _ (s := dyad F N)]
  · apply Finset.sum_congr rfl
    intro J hJ
    have h := (mem_dyad F N J).mp hJ
    simp [h.1, h.2.2]
  · intro J hJ
    by_contra h
    simp [Function.mem_support, hf J h] at hJ

lemma operator_transfer (F : Type) [Field F] [NumberField F]
    (ι : Type*) [Fintype ι] (ω : ι → Ideal (𝓞 F) → ℂ) (N K : ℝ)
    (hop : ∀ c : Ideal (𝓞 F) → ℂ, (∀ J, J ∉ dyad F N → c J = 0) →
      (∑ i, ‖∑ᶠ J : Ideal (𝓞 F),
        if J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N then c J * ω i J else 0‖ ^ 2) ≤
      K * (∑ᶠ J : Ideal (𝓞 F),
        if J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N then ‖c J‖ ^ 2 else 0)) :
    ∀ c : Fin (dyad F N).card → ℂ,
      (∑ i, ‖∑ k, ω i (enumeration F N k).val * c k‖ ^ 2) ≤ K * ∑ k, ‖c k‖ ^ 2 := by
  intro c
  have h := hop (extend F N c) (extend_zero F N c)
  have he : ∀ i, (∑ᶠ J : Ideal (𝓞 F),
      if J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N then extend F N c J * ω i J else 0) =
      ∑ k, ω i (enumeration F N k).val * c k := by
    intro i
    rw [ball_sum_eq F N _ (fun J hJ => by rw [extend_zero F N c J hJ, zero_mul])]
    simp [mul_comm]
  have hm : (∑ᶠ J : Ideal (𝓞 F),
      if J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N then ‖extend F N c J‖ ^ 2 else 0) =
      ∑ k, ‖c k‖ ^ 2 := by
    rw [ball_sum_eq F N _ (fun J hJ => by rw [extend_zero F N c J hJ]; simp)]
    simp
  simpa only [he, hm] using h

lemma prefixMaximum_le (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N t : ℝ) (hN : 2 ≤ N) :
    DetectorMaximalExpressions.prefixMaximum F b ω N t ≤
      detector_prefixMaxSq (fun k => ω (enumeration F N k).val)
        (fun k => b (enumeration F N k).val *
          DetectorMaximalFiniteHeight.phase (Ideal.absNorm (enumeration F N k).val : ℝ) t) := by
  apply csSup_le
  · exact ⟨‖DetectorMaximalExpressions.dyadicPrefix F b ω N N t‖ ^ 2,
      N, ⟨le_rfl, by linarith⟩, rfl⟩
  · rintro v ⟨y, hy, rfl⟩
    obtain ⟨l, hl⟩ := cutoff_eq_prefix F N b ω y t hy.2
    change ‖_‖ ^ 2 ≤ _
    unfold DetectorMaximalExpressions.dyadicPrefix
    rw [hl]
    exact Finset.le_sup' (f := fun l => ‖detector_prefixSum _ _ l‖ ^ 2)
      (Finset.mem_univ l)

lemma heightMaximum_le (F : Type) [Field F] [NumberField F]
    (b ω : Ideal (𝓞 F) → ℂ) (N T : ℝ) (hN : 2 ≤ N) (hT : 0 ≤ T) :
    DetectorMaximalExpressions.heightMaximum F b ω N T ≤
      sSup ((fun t => detector_prefixMaxSq (fun k => ω (enumeration F N k).val)
        (fun k => b (enumeration F N k).val *
          DetectorMaximalFiniteHeight.phase (Ideal.absNorm (enumeration F N k).val : ℝ) t)) ''
        Set.Icc (-T) T) := by
  let P := fun (l : Fin ((dyad F N).card + 1)) t =>
    detector_prefixSum (fun k => ω (enumeration F N k).val)
      (fun k => b (enumeration F N k).val *
        DetectorMaximalFiniteHeight.phase (Ideal.absNorm (enumeration F N k).val : ℝ) t) l
  have hc : Continuous (DetectorMaximalFiniteHeight.maxSq P) :=
    DetectorMaximalFiniteHeight.maxSq_continuous P (fun l =>
      (DetectorMaximalFiniteHeight.prefix_contDiff _ _ _ l).continuous)
  have hb : BddAbove ((DetectorMaximalFiniteHeight.maxSq P) '' Set.Icc (-T) T) :=
    (isCompact_Icc.image hc).bddAbove
  apply csSup_le
  · exact ⟨DetectorMaximalExpressions.prefixMaximum F b ω N 0,
      0, ⟨by linarith, hT⟩, rfl⟩
  · rintro v ⟨t, ht, rfl⟩
    exact (prefixMaximum_le F b ω N t hN).trans (le_csSup hb ⟨t, ht, rfl⟩)

theorem ideal_operator_maximal :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [NumberField F]
      (ι : Type*) [Fintype ι] (ω : ι → Ideal (𝓞 F) → ℂ) (N T K L : ℝ),
      2 ≤ N → 0 ≤ T → 0 ≤ K → 0 ≤ L →
      (∀ J ∈ dyad F N, |Real.log (Ideal.absNorm J : ℝ)| ≤ L) →
      (∀ c : Ideal (𝓞 F) → ℂ, (∀ J, J ∉ dyad F N → c J = 0) →
        (∑ i, ‖∑ᶠ J : Ideal (𝓞 F),
          if J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N then c J * ω i J else 0‖ ^ 2) ≤
        K * (∑ᶠ J : Ideal (𝓞 F),
          if J ≠ ⊥ ∧ (Ideal.absNorm J : ℝ) ≤ 2 * N then ‖c J‖ ^ 2 else 0)) →
      ∀ b : Ideal (𝓞 F) → ℂ,
        (∑ i, DetectorMaximalExpressions.heightMaximum F b (ω i) N T) ≤
          C * (T + 1) * K * (1 + Real.log ((dyad F N).card + 1)) ^ 2 *
            (1 + L ^ 2) * DetectorMaximalExpressions.mass F b N := by
  obtain ⟨C, hC, h⟩ := DetectorMaximalFiniteHeight.finite_polynomial_maximal_universe
  refine ⟨C, hC, ?_⟩
  intro F _ _ ι _ ω N T K L hN hT hK hL hq hop b
  have hh := h (dyad F N).card ι (fun i k => ω i (enumeration F N k).val)
    (fun k => (Ideal.absNorm (enumeration F N k).val : ℝ)) K L T hK hL hT
    (fun k => hq _ (enumeration F N k).property) (operator_transfer F ι ω N K hop)
    (fun k => b (enumeration F N k).val)
  rw [← coefficientMass_eq F b N] at hh
  exact (Finset.sum_le_sum (fun i _ => heightMaximum_le F b (ω i) N T hN hT)).trans hh

lemma log_bound (F : Type) [Field F] [NumberField F] (N : ℝ) (hN : 2 ≤ N) :
    ∀ J ∈ dyad F N, |Real.log (Ideal.absNorm J : ℝ)| ≤ Real.log (2 * N) := by
  intro J hJ
  have hj := (mem_dyad F N J).mp hJ
  have hn : (1 : ℝ) ≤ Ideal.absNorm J := by linarith [hj.2.1]
  rw [abs_of_nonneg (Real.log_nonneg hn)]
  exact Real.log_le_log (by linarith) hj.2.2

lemma card_bound (F : Type) [Field F] [NumberField F] :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℝ, 2 ≤ N → (dyad F N).card ≤ D * N := by
  obtain ⟨D, hD, h⟩ := Detector.ideal_norm_summation_bounds F
  refine ⟨2 * D, by positivity, ?_⟩
  intro N hN
  have hc := (h (2 * N) (by linarith)).1
  have hcard : (dyad F N).card ≤ Detector.idealNormCount F (2 * N) := by
    unfold dyad Detector.idealNormCount
    rw [Set.ncard_eq_toFinset_card _ (Detector.ideals_bounded_norm_finite F (2 * N))]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hcast : ((dyad F N).card : ℝ) ≤ Detector.idealNormCount F (2 * N) :=
    Nat.cast_le.mpr hcard
  nlinarith

end
end DedekindZetaZeroFree.DetectorMaximalIdealAdapter

end
