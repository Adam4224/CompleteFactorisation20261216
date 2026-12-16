-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0460
public import DZ436.P0454
public import DZ436.P0442
public import DZ436.P0323
public import DZ436.P0257
public import DZ436.P0455
public import DZ436.P0461
public import DZ436.P0264

@[expose] public section

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.PrimePowerChineseRemainders
section








section

open scoped NumberField Classical
open NumberField IsDedekindDomain
open UniqueFactorizationMonoid
noncomputable section
namespace DedekindZetaZeroFree.MaskedPrimePowerCRTFactorization
open LocalFiniteSums LocalFiniteSumCompatibility
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem transport_apply_mk (J K : Ideal A.R) (h : J = K)
    (χ : MulChar (A.R ⧸ J) ℂ) (x : A.R) :
    GeneratorInvariance.transportCharacter J K h χ (Ideal.Quotient.mk K x) =
      χ (Ideal.Quotient.mk J x) := by
  subst h; rfl

private theorem sexticExponent_intNat (n : ℕ) :
    SArithmeticData.sexticExponent (n : ℤ) = n % 6 := by
  simp only [SArithmeticData.sexticExponent]
  have h : ((n : ℤ) % 6) = ((n % 6 : ℕ) : ℤ) := by norm_num
  rw [h, Int.toNat_natCast]

private theorem gaussCRT_char_base (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (x : A.R) :
    MulChar.ofUnitHom ((Units.map σ.toMonoidHom).comp (A.sexticResidueFamily I))
      (Ideal.Quotient.mk (A.extendIdeal I) x) = σ (A.sexticResidue I x) := by
  by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) x)
  · change _ = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [← hx.unit_spec, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    rfl
  · rw [MulChar.map_nonunit _ hx]
    change 0 = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [MulChar.map_nonunit _ hx, map_zero]

private theorem sexticPowerChar_one_apply (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (x : A.R) :
    (A.sexticResiduePowerChar σ I 1) (Ideal.Quotient.mk (A.extendIdeal I) x) =
      (σ (A.sexticResidue I x) : ℂ) := by
  unfold SArithmeticData.sexticResiduePowerChar
  rw [show SArithmeticData.sexticExponent 1 = 1 by decide, pow_one]
  exact gaussCRT_char_base A σ I x

private theorem gaussCRT_char_unit (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (x : A.R) (hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) x))
    (j : ℤ) : A.sexticResiduePowerChar σ I j (Ideal.Quotient.mk (A.extendIdeal I) x) =
    σ (A.sexticResidue I x) ^ SArithmeticData.sexticExponent j := by
  unfold SArithmeticData.sexticResiduePowerChar
  rw [← hx.unit_spec, MulChar.pow_apply_coe]
  rw [hx.unit_spec, gaussCRT_char_base]

private theorem sexticResidue_unit_six (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (x : A.R) (hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) x)) :
    (σ (A.sexticResidue I x)) ^ 6 = 1 := by
  have hv : A.sexticResidue I x = (A.sexticResidueFamily I hx.unit : F) :=
    (congrArg (MulChar.ofUnitHom (A.sexticResidueFamily I)) hx.unit_spec.symm).trans
      (MulChar.ofUnitHom_coe _ _)
  rw [hv, ← map_pow, ← Units.val_pow_eq_pow_val,
    A.sexticResidueFamily_normalized.1 I hx.unit, Units.val_one, map_one]

private theorem maskedPower_apply (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (r : A.R) :
    maskedPower C p n (n : ℤ) (residueMap C p n r)
      = (σ (A.sexticResidue (primeIdeal p) r)) ^ n := by
  by_cases hn : n = 0
  · subst hn
    rw [maskedPower_zero_depth]
    simp
  · rw [maskedPower_eq_reduction C p n hn (n : ℤ) (residueMap C p n r),
      ← sexticPower_eq_chi_pow]
    rw [show reduction C p n hn (residueMap C p n r) =
        Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) r from by
      rw [residueMap, reduction]; exact Ideal.Quotient.factor_mk _ _]
    by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) r)
    · rw [gaussCRT_char_unit A σ (primeIdeal p) r hx (n : ℤ), sexticExponent_intNat]
      exact (pow_eq_pow_mod n (sexticResidue_unit_six A σ (primeIdeal p) r hx)).symm
    · rw [A.sexticResiduePowerChar_nonunit σ (primeIdeal p) (n : ℤ) _ hx,
        ArithmeticContext.actual_sextic_nonunit A (primeIdeal p) r hx]
      simp [hn]

private theorem sexticResidue_finset_prod (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (P : Finset (ExteriorPrime A))
    (hSupport : ∀ p : ExteriorPrime A, exponent p I ≠ 0 → p ∈ P) (r : A.R) :
    A.sexticResidue I r =
      ∏ p : P, (A.sexticResidue (primeIdeal p.val) r) ^ (exponent p.val I) := by
  classical
  let g : HeightOneSpectrum (𝓞 F) → F := fun v =>
    if h : v.asIdeal ⊔ A.cS = ⊤ then A.sexticResidue ⟨v.asIdeal, v.ne_bot, h⟩ r else 1
  have hg : ∀ (Q : A.Exterior) (v : HeightOneSpectrum (𝓞 F)), Q.val = v.asIdeal →
      g v = A.sexticResidue Q r := by
    intro Q v hQ
    have h : v.asIdeal ⊔ A.cS = ⊤ := by rw [← hQ]; exact Q.property.2
    simp only [g, dif_pos h]
    congr 1
    exact Subtype.ext hQ.symm
  have hfac := ArithmeticContext.actual_sextic_factorization_finprod A r g hg I
  let f : HeightOneSpectrum (𝓞 F) → F := fun v => g v ^ idealPrimeExponent v.asIdeal I.val
  have hsub : Function.mulSupport f ⊆ (P.image (fun p : ExteriorPrime A => p.val)) := by
    intro v hv
    have he : idealPrimeExponent v.asIdeal I.val ≠ 0 := by
      intro h0
      exact hv (by simp [f, h0])
    have hmem : v.asIdeal ∈ normalizedFactors I.val :=
      Multiset.count_pos.mp (Nat.pos_of_ne_zero he)
    have hdvd : v.asIdeal ∣ I.val := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
    have htop : v.asIdeal ⊔ A.cS = ⊤ := by
      rw [eq_top_iff, ← I.property.2]
      exact sup_le_sup_right (Ideal.dvd_iff_le.mp hdvd) A.cS
    let q : ExteriorPrime A := ⟨v, htop⟩
    have hqP : q ∈ P := by
      apply hSupport q
      change idealPrimeExponent q.val.asIdeal I.val ≠ 0
      exact he
    exact Finset.mem_image.mpr ⟨q, hqP, rfl⟩
  have h1 : A.sexticResidue I r = ∏ v ∈ (P.image (fun p : ExteriorPrime A => p.val)), f v :=
    hfac.trans (finprod_eq_prod_of_mulSupport_subset f hsub)
  rw [h1, Finset.prod_image (s := P) (g := fun p : ExteriorPrime A => p.val)
      (fun p _ q _ h => Subtype.ext h)]
  rw [Finset.univ_eq_attach]
  rw [Finset.prod_attach P (fun p : ExteriorPrime A =>
    (A.sexticResidue (primeIdeal p) r) ^ (exponent p I))]
  apply Finset.prod_congr rfl
  intro p _
  simp only [f, hg (primeIdeal p) p rfl, exponent, primeIdeal]

theorem character_crt (C : A.GeneralArithmeticContext σ η hS)
    (I : A.Exterior) (s : A.R) (hs : A.Generates I s)
    (P : Finset (ExteriorPrime A))
    (hSupport : ∀ p : ExteriorPrime A, exponent p I ≠ 0 → p ∈ P)
    (E : FiniteTransform.Residue A.R.toSubring s ≃+* PrimePowerProduct C I P)
    (hE : ∀ (r : A.R) (p : P),
      E (FiniteTransform.residueMap A.R.toSubring s r) p =
        LocalFiniteSums.residueMap C p.val (exponent p.val I) r)
    (d : FiniteTransform.Residue A.R.toSubring s) :
    GeneratorInvariance.transportCharacter _ _ hs.2.symm
        (A.sexticResiduePowerChar σ I 1) d =
      ∏ p : P, maskedPower C p.val (exponent p.val I) (exponent p.val I) (E d p) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
  have htr : GeneratorInvariance.transportCharacter (A.extendIdeal I) (Ideal.span {s}) hs.2.symm
      (A.sexticResiduePowerChar σ I 1) (Ideal.Quotient.mk (Ideal.span {s}) r)
      = (A.sexticResiduePowerChar σ I 1) (Ideal.Quotient.mk (A.extendIdeal I) r) :=
    transport_apply_mk _ _ _ _ _
  refine htr.trans ?_
  rw [sexticPowerChar_one_apply]
  symm
  trans ∏ p : P, (σ (A.sexticResidue (primeIdeal p.val) r)) ^ (exponent p.val I)
  · exact Finset.prod_congr rfl (fun p _ => by
      change maskedPower C (↑p) (exponent (↑p) I) (↑(exponent (↑p) I))
        (E (FiniteTransform.residueMap A.R.toSubring s r) p) =
        σ (A.sexticResidue (primeIdeal ↑p) r) ^ exponent (↑p) I
      rw [hE r p, maskedPower_apply])
  · rw [show (∏ p : P, (σ (A.sexticResidue (primeIdeal p.val) r)) ^ (exponent p.val I))
        = ∏ p : P, σ ((A.sexticResidue (primeIdeal p.val) r) ^ (exponent p.val I)) from
      Finset.prod_congr rfl (fun p _ => (map_pow σ _ _).symm)]
    rw [← map_prod, sexticResidue_finset_prod A σ I P hSupport r]

end DedekindZetaZeroFree.MaskedPrimePowerCRTFactorization

end

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.MaskedPrimePowerCRTFactorization
open LocalFiniteSums
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

 def quo (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ) :
    LocalIntegers p →+* Residue C p n :=
  (LocalFiniteSumCompatibility.residueEquiv C p n).symm.toRingHom.comp (Ideal.Quotient.mk _)

private lemma quo_integer (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (n : ℕ) (x : A.R) :
    quo C p n (LocalFiniteSumCompatibility.integerMap p x) = residueMap C p n x := by
  apply (LocalFiniteSumCompatibility.residueEquiv C p n).injective
  change (LocalFiniteSumCompatibility.residueEquiv C p n)
    ((LocalFiniteSumCompatibility.residueEquiv C p n).symm
      (Ideal.Quotient.mk _ (LocalFiniteSumCompatibility.integerMap p x))) = _
  rw [RingEquiv.apply_symm_apply]
  exact (LocalFiniteSumCompatibility.residueEquiv_mk C p n x).symm

private lemma quo_eq_iff (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (n : ℕ) (x y : LocalIntegers p) :
    quo C p n x = quo C p n y ↔
      CompatiblePrimeRawLocal.Congruent C p n (x : LocalField p) (y : LocalField p) := by
  change (LocalFiniteSumCompatibility.residueEquiv C p n).symm (Ideal.Quotient.mk _ x) =
    (LocalFiniteSumCompatibility.residueEquiv C p n).symm (Ideal.Quotient.mk _ y) ↔ _
  rw [(LocalFiniteSumCompatibility.residueEquiv C p n).symm.injective.eq_iff,
    Ideal.Quotient.eq]
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hh := congrArg (fun z : LocalIntegers p => (z : LocalField p)) hr
    simpa [LocalFiniteSumCompatibility.localUniformizer, LocalFiniteSumCompatibility.integerMap,
      uniformizer, mul_comm] using hh.symm
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    apply Subtype.ext
    simpa [LocalFiniteSumCompatibility.localUniformizer, LocalFiniteSumCompatibility.integerMap,
      uniformizer, mul_comm] using hr.symm

private lemma uniformizer_ne_zero (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : uniformizer C p ≠ 0 := by
  rw [uniformizer]
  intro h0
  have h0' : (generator C p : F) = 0 :=
    (algebraMap F (LocalField p)).injective (by rw [h0, map_zero])
  exact (generator_generates C p).1 (Subtype.ext h0')

private lemma numerator_crt_point
    (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (t k J : ℕ) (a h : A.R) (aU hU : (LocalIntegers p)ˣ)
    (haU : ((aU : LocalIntegers p) : LocalField p) =
      algebraMap F (LocalField p) (a : F) / uniformizer C p ^ t)
    (hhU : ((hU : LocalIntegers p) : LocalField p) =
      algebraMap F (LocalField p) (h : F) / uniformizer C p ^ J)
    (d : Residue C p k) :
    CompatiblePrimeRawLocal.numeratorCongruence C p t k J aU hU
        (CompatiblePrimeRawLocal.canonicalLocalRepresentative C p k d) ↔
      residueMap C p k h = residueMap C p k a * d := by
  have hπ : uniformizer C p ≠ 0 := uniformizer_ne_zero C p
  have hXi : (hU : LocalIntegers p) *
      (LocalFiniteSumCompatibility.localUniformizer C p) ^ J =
      LocalFiniteSumCompatibility.integerMap p h := by
    apply Subtype.ext
    change (hU : LocalField p) *
      (LocalFiniteSumCompatibility.localUniformizer C p : LocalField p) ^ J =
      algebraMap F (LocalField p) (h : F)
    rw [show ((hU : LocalIntegers p) : LocalField p) =
        algebraMap F (LocalField p) (h : F) / uniformizer C p ^ J from hhU]
    rw [show ((LocalFiniteSumCompatibility.localUniformizer C p : LocalIntegers p) : LocalField p)
        = uniformizer C p from rfl]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hπ)
  have hYi : (aU : LocalIntegers p) *
      (LocalFiniteSumCompatibility.localUniformizer C p) ^ t *
      LocalFiniteSumCompatibility.integerMap p ((lifts C p k).val d) =
      LocalFiniteSumCompatibility.integerMap p (a * (lifts C p k).val d) := by
    apply Subtype.ext
    change (aU : LocalField p) *
      (LocalFiniteSumCompatibility.localUniformizer C p : LocalField p) ^ t *
      algebraMap F (LocalField p) (((lifts C p k).val d : A.R) : F) =
      algebraMap F (LocalField p) ((a : F) * (((lifts C p k).val d : A.R) : F))
    rw [show ((aU : LocalIntegers p) : LocalField p) =
        algebraMap F (LocalField p) (a : F) / uniformizer C p ^ t from haU]
    rw [show ((LocalFiniteSumCompatibility.localUniformizer C p : LocalIntegers p) : LocalField p)
        = uniformizer C p from rfl]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hπ), map_mul]
  have hdrep : CompatiblePrimeRawLocal.canonicalLocalRepresentative C p k d =
      ((LocalFiniteSumCompatibility.integerMap p ((lifts C p k).val d) : LocalIntegers p)
        : LocalField p) := rfl
  have hkey : CompatiblePrimeRawLocal.numeratorCongruence C p t k J aU hU
        (CompatiblePrimeRawLocal.canonicalLocalRepresentative C p k d) ↔
      quo C p k ((hU : LocalIntegers p) *
        (LocalFiniteSumCompatibility.localUniformizer C p) ^ J) =
      quo C p k ((aU : LocalIntegers p) *
        (LocalFiniteSumCompatibility.localUniformizer C p) ^ t *
        LocalFiniteSumCompatibility.integerMap p ((lifts C p k).val d)) := by
    rw [CompatiblePrimeRawLocal.numeratorCongruence, quo_eq_iff, hdrep]
    rfl
  rw [hkey, hXi, hYi, quo_integer, quo_integer]
  rw [map_mul]
  rw [show residueMap C p k ((lifts C p k).val d) = d from (lifts C p k).property d]

theorem numerator_crt (C : A.GeneralArithmeticContext σ η hS)
    (Is Ia Ih : A.Exterior) (s a h : A.R) (hs : A.Generates Is s)
    (P : Finset (ExteriorPrime A))
    (hSupportS : ∀ p : ExteriorPrime A, exponent p Is ≠ 0 → p ∈ P)
    (E : FiniteTransform.Residue A.R.toSubring s ≃+* PrimePowerProduct C Is P)
    (hE : ∀ (r : A.R) (p : P),
      E (FiniteTransform.residueMap A.R.toSubring s r) p =
        LocalFiniteSums.residueMap C p.val (exponent p.val Is) r)
    (aU hU : (p : P) → (LocalIntegers p.val)ˣ)
    (haU : ∀ p : P, ((aU p).val : LocalField p.val) =
      algebraMap F (LocalField p.val) (a : F) / uniformizer C p.val ^ exponent p.val Ia)
    (hhU : ∀ p : P, ((hU p).val : LocalField p.val) =
      algebraMap F (LocalField p.val) (h : F) / uniformizer C p.val ^ exponent p.val Ih)
    (d : FiniteTransform.Residue A.R.toSubring s) :
    (FiniteTransform.residueMap A.R.toSubring s h =
      FiniteTransform.residueMap A.R.toSubring s a * d) ↔
    ∀ p : P, CompatiblePrimeRawLocal.numeratorCongruence C p.val
      (exponent p.val Ia) (exponent p.val Is) (exponent p.val Ih) (aU p) (hU p)
      (CompatiblePrimeRawLocal.canonicalLocalRepresentative C p.val
        (exponent p.val Is) (E d p)) := by
  constructor
  · intro hg p
    have h1 : E (FiniteTransform.residueMap A.R.toSubring s h) =
        E (FiniteTransform.residueMap A.R.toSubring s a) * E d := by
      rw [hg, map_mul]
    have hp : E (FiniteTransform.residueMap A.R.toSubring s h) p =
        E (FiniteTransform.residueMap A.R.toSubring s a) p * E d p := by
      rw [h1, Pi.mul_apply]
    rw [hE h p, hE a p] at hp
    exact (numerator_crt_point C p.val (exponent p.val Ia) (exponent p.val Is)
      (exponent p.val Ih) a h (aU p) (hU p) (haU p) (hhU p) (E d p)).mpr hp
  · intro hl
    have h1 : E (FiniteTransform.residueMap A.R.toSubring s h) =
        E (FiniteTransform.residueMap A.R.toSubring s a) * E d := by
      funext p
      rw [Pi.mul_apply, hE h p, hE a p]
      exact (numerator_crt_point C p.val (exponent p.val Ia) (exponent p.val Is)
        (exponent p.val Ih) a h (aU p) (hU p) (haU p) (hhU p) (E d p)).mp (hl p)
    have h2 := congrArg (fun z => E.symm z) h1
    simpa only [RingEquiv.symm_apply_apply, map_mul] using h2

end DedekindZetaZeroFree.MaskedPrimePowerCRTFactorization

end

end

section

open scoped BigOperators Classical
noncomputable section
namespace DedekindZetaZeroFree.MaskedPrimePowerCRTFactorization

theorem constrained_sum_crt
    {W ι D V : Type*} [CommSemiring W] [Fintype ι] [Fintype D] [Fintype V]
    {Dp Vp : ι → Type*} [∀ i, Fintype (Dp i)] [∀ i, Fintype (Vp i)]
    (Ed : D ≃ ((i : ι) → Dp i)) (Ev : V ≃ ((i : ι) → Vp i))
    (c : D → Prop) [DecidablePred c]
    (cs : ∀ i, Dp i → Prop) [∀ i, DecidablePred (cs i)]
    (χd : D → W) (χv : V → W) (φ : D → V → W)
    (χdp : ∀ i, Dp i → W) (χvp : ∀ i, Vp i → W)
    (φp : ∀ i, Dp i → Vp i → W)
    (hc : ∀ d, c d ↔ ∀ i, cs i (Ed d i))
    (hχd : ∀ d, χd d = ∏ i, χdp i (Ed d i))
    (hχv : ∀ v, χv v = ∏ i, χvp i (Ev v i))
    (hφ : ∀ d v, c d → φ d v = ∏ i, φp i (Ed d i) (Ev v i)) :
    (∑ d, if c d then χd d * ∑ v, χv v * φ d v else 0) =
      ∏ i, ∑ d : Dp i, if cs i d then
        χdp i d * ∑ v : Vp i, χvp i v * φp i d v else 0 := by
  classical
  have hprod (d : (i : ι) → Dp i) :
      (if ∀ i, cs i (d i) then
        (∏ i, χdp i (d i)) * ∑ v : (i : ι) → Vp i,
          (∏ i, χvp i (v i)) * ∏ i, φp i (d i) (v i) else 0) =
        ∏ i, if cs i (d i) then
          χdp i (d i) * ∑ v : Vp i, χvp i v * φp i (d i) v else 0 := by
    split_ifs with hd
    · simp only [hd, ↓reduceIte]
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun i v => χvp i v * φp i (d i) v),
        ← Finset.prod_mul_distrib]
    · obtain ⟨i, hi⟩ := not_forall.mp hd
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  calc
    _ = ∑ d : (i : ι) → Dp i,
        if ∀ i, cs i (d i) then
          (∏ i, χdp i (d i)) * ∑ v : (i : ι) → Vp i,
            (∏ i, χvp i (v i)) * ∏ i, φp i (d i) (v i) else 0 := by
      apply Fintype.sum_equiv Ed
      intro d
      by_cases hd : c d
      · rw [if_pos hd, if_pos ((hc d).mp hd)]
        rw [hχd]
        congr 1
        apply Fintype.sum_equiv Ev
        intro v
        rw [hχv, hφ d v hd]
      · rw [if_neg hd, if_neg (fun h => hd ((hc d).mpr h))]
    _ = ∑ d : (i : ι) → Dp i, ∏ i, if cs i (d i) then
          χdp i (d i) * ∑ v : Vp i, χvp i v * φp i (d i) v else 0 := by
      exact Finset.sum_congr rfl (fun d _ => hprod d)
    _ = _ := (Fintype.prod_sum (fun i (d : Dp i) => if cs i d then
      χdp i d * ∑ v : Vp i, χvp i v * φp i d v else 0)).symm

end DedekindZetaZeroFree.MaskedPrimePowerCRTFactorization

end

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.MaskedQuotientCRT
open LocalFiniteSums
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

def primeExponent (p : ExteriorPrime A) (I : A.Exterior) : ℕ :=
  idealPrimeExponent p.val.asIdeal I.val

 theorem prime_outside (p : ExteriorPrime A) : p.val ∉ A.Sf := by
  intro hp
  have hc : A.cS ≤ p.val.asIdeal := Ideal.IsPrime.prod_le p.val.isPrime |>.mpr ⟨p.val, hp, le_rfl⟩
  apply p.val.isPrime.ne_top
  apply top_le_iff.mp
  calc
    ⊤ = p.val.asIdeal ⊔ A.cS := p.property.symm
    _ ≤ p.val.asIdeal := sup_le le_rfl hc

 def boundIdeal (p : ExteriorPrime A) (n : ℕ) : Ideal A.R where
  carrier := {a | p.val.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change p.val.valuation F ((a : F) + (b : F)) ≤ _
    exact (ValuationClass.map_add_le_max _ _ _).trans (max_le ha hb)
  smul_mem' := by
    intro a b hb
    change p.val.valuation F ((a : F) * (b : F)) ≤ _
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (a.property p.val (prime_outside p)) zero_le).trans (by simpa using hb)

private theorem generates_valuation (p : ExteriorPrime A)
    (I : A.Exterior) (r : A.R) (hr : A.Generates I r) :
    p.val.valuation F (r : F) = WithZero.exp (-(primeExponent p I : ℤ)) := by
  let n := primeExponent p I
  have hdvd (k : ℕ) : p.val.asIdeal ^ k ∣ I.val ↔ k ≤ n := by
    rw [pow_dvd_iff_le_emultiplicity,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors p.val.irreducible I.property.1]
    simp [n, primeExponent, idealPrimeExponent]
  have hIn : I.val ≤ p.val.asIdeal ^ n := Ideal.dvd_iff_le.mp ((hdvd n).mpr le_rfl)
  have hnot : ¬ I.val ≤ p.val.asIdeal ^ (n + 1) := by
    rw [← Ideal.dvd_iff_le, hdvd]; omega
  have hmap : A.extendIdeal I ≤ boundIdeal p n := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change p.val.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))
    rw [p.val.valuation_of_algebraMap]
    exact (p.val.intValuation_le_pow_iff_mem a n).mpr (hIn ha)
  have hrv : p.val.valuation F (r : F) ≤ WithZero.exp (-(n : ℤ)) := by
    apply hmap
    rw [← hr.2]
    exact Ideal.subset_span (Set.mem_singleton r)
  obtain ⟨a, ha, han⟩ : ∃ a : 𝓞 F, a ∈ I.val ∧ a ∉ p.val.asIdeal ^ (n + 1) := by
    contrapose! hnot
    exact hnot
  have ham : algebraMap (𝓞 F) A.R a ∈ Ideal.span ({r} : Set A.R) := by
    rw [hr.2]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ham
  have hav : p.val.valuation F (a : F) ≤ p.val.valuation F (r : F) := by
    have hh := congrArg (fun t : A.R => (t : F)) hy
    change (a : F) = (r : F) * (y : F) at hh
    rw [hh, map_mul]
    exact (mul_le_mul_of_nonneg_left (y.property p.val (prime_outside p)) zero_le).trans (by simp)
  have hrv' : ¬ p.val.valuation F (r : F) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
    intro h
    apply han
    apply (p.val.intValuation_le_pow_iff_mem a (n + 1)).mp
    rw [← p.val.valuation_of_algebraMap (K := F)]
    exact hav.trans h
  have hnz : p.val.valuation F (r : F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hr.1)
  rw [← WithZero.exp_log hnz, WithZero.exp_le_exp] at hrv hrv'
  have hv : WithZero.log (p.val.valuation F (r : F)) = -(n : ℤ) := by
    push_cast at hrv'
    omega
  rw [← WithZero.exp_log hnz, hv]

theorem localUnitPart_exists (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (I : A.Exterior) (x : A.R) (hx : A.Generates I x) :
    ∃ u : (LocalIntegers p)ˣ,
      (u.val : LocalField p) = algebraMap F (LocalField p) (x : F) /
        uniformizer C p ^ primeExponent p I := by
  have hvx := generates_valuation p I x hx
  have hvπ := generates_valuation p (primeIdeal p) (generator C p) (generator_generates C p)
  have hp : primeExponent p (primeIdeal p) = 1 := by
    simp [primeExponent, primeIdeal, idealPrimeExponent,
      UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible]
  rw [hp] at hvπ
  let z : LocalField p := algebraMap F (LocalField p) (x : F) /
    uniformizer C p ^ primeExponent p I
  have hz : Valued.v z = 1 := by
    dsimp [z, uniformizer]
    rw [map_div₀, map_pow]
    change Valued.v ((x : F) : LocalField p) /
        Valued.v (((generator C p : A.R) : F) : LocalField p) ^ primeExponent p I = 1
    rw [p.val.valuedAdicCompletion_eq_valuation',
      p.val.valuedAdicCompletion_eq_valuation', hvx, hvπ]
    rw [← WithZero.exp_nsmul]
    simp
  let r : LocalIntegers p := ⟨z, by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hz]⟩
  have hu : IsUnit r := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hz
  refine ⟨hu.unit, ?_⟩
  rw [hu.unit_spec]

def localUnitPart (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (I : A.Exterior) (x : A.R) (hx : A.Generates I x) :
    (LocalIntegers p)ˣ :=
  Classical.choose (localUnitPart_exists C p I x hx)

theorem localUnitPart_spec (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (I : A.Exterior) (x : A.R) (hx : A.Generates I x) :
    ((localUnitPart C p I x hx).val : LocalField p) =
      algebraMap F (LocalField p) (x : F) / uniformizer C p ^ primeExponent p I :=
  Classical.choose_spec (localUnitPart_exists C p I x hx)

def coefficient (C : A.GeneralArithmeticContext σ η hS)
    (Is Ia : A.Exterior) (s a h : A.R)
    (hs : A.Generates Is s) (ha : A.Generates Ia a) : ℂ := by
  letI : Finite (FiniteTransform.Residue A.R.toSubring s) := by
    change Finite (A.R ⧸ Ideal.span {s})
    rw [hs.2]
    exact A.exteriorResidue_finite Is
  letI : Finite (FiniteTransform.Residue A.R.toSubring a) := by
    change Finite (A.R ⧸ Ideal.span {a})
    rw [ha.2]
    exact A.exteriorResidue_finite Ia
  letI : Fintype (FiniteTransform.Residue A.R.toSubring s) := Fintype.ofFinite _
  letI : Fintype (FiniteTransform.Residue A.R.toSubring a) := Fintype.ofFinite _
  exact FiniteTransform.finiteCoefficient A.R.toSubring s a h
    (GeneratorInvariance.transportCharacter _ _ hs.2.symm
      (A.sexticResiduePowerChar σ Is 1))
    (GeneratorInvariance.transportCharacter _ _ ha.2.symm
      (A.sexticResiduePowerChar σ Ia 1))
    (Circle.coeHom.compAddChar A.fieldTraceCharacter)

open UniqueFactorizationMonoid

theorem full_prime_power_crt (C : A.GeneralArithmeticContext σ η hS)
    (Is Ia Ih : A.Exterior) (s a h : A.R)
    (hs : A.Generates Is s) (ha : A.Generates Ia a) (hh : A.Generates Ih h)
    (hsAllowed : A.IsAllowed C.correction.B
      (Units.mk0 (s : F) (by exact_mod_cast hs.1)))
    (haAllowed : A.IsAllowed C.correction.B
      (Units.mk0 (a : F) (by exact_mod_cast ha.1)))
    (P : Finset (ExteriorPrime A))
    (hSupportS : ∀ p : ExteriorPrime A, primeExponent p Is ≠ 0 → p ∈ P)
    (hSupportA : ∀ p : ExteriorPrime A, primeExponent p Ia ≠ 0 → p ∈ P)
    (hSupportH : ∀ p : ExteriorPrime A, primeExponent p Ih ≠ 0 → p ∈ P) :
    coefficient C Is Ia s a h hs ha =
      ∏ p ∈ P, CompatiblePrimeRawLocal.R C p
        (primeExponent p Ia) (primeExponent p Is) (primeExponent p Ih)
        (localUnitPart C p Is s hs) (localUnitPart C p Ia a ha)
        (localUnitPart C p Ih h hh) := by
  letI : Finite (FiniteTransform.Residue A.R.toSubring s) := by
    change Finite (A.R ⧸ Ideal.span {s})
    rw [hs.2]
    exact A.exteriorResidue_finite Is
  letI : Finite (FiniteTransform.Residue A.R.toSubring a) := by
    change Finite (A.R ⧸ Ideal.span {a})
    rw [ha.2]
    exact A.exteriorResidue_finite Ia
  letI : Fintype (FiniteTransform.Residue A.R.toSubring s) := Fintype.ofFinite _
  letI : Fintype (FiniteTransform.Residue A.R.toSubring a) := Fintype.ofFinite _
  obtain ⟨Es, hEs⟩ := MaskedPrimePowerCRTFactorization.quotient_crt C Is s hs P hSupportS
  obtain ⟨Ea, hEa⟩ := MaskedPrimePowerCRTFactorization.quotient_crt C Ia a ha P hSupportA
  let sU := fun p : P => localUnitPart C p.val Is s hs
  let aU := fun p : P => localUnitPart C p.val Ia a ha
  let hU := fun p : P => localUnitPart C p.val Ih h hh
  have hsU : ∀ p : P, ((sU p).val : LocalField p.val) =
      algebraMap F (LocalField p.val) (s : F) /
        uniformizer C p.val ^ MaskedPrimePowerCRTFactorization.exponent p.val Is :=
    fun p => localUnitPart_spec C p.val Is s hs
  have haU : ∀ p : P, ((aU p).val : LocalField p.val) =
      algebraMap F (LocalField p.val) (a : F) /
        uniformizer C p.val ^ MaskedPrimePowerCRTFactorization.exponent p.val Ia :=
    fun p => localUnitPart_spec C p.val Ia a ha
  have hhU : ∀ p : P, ((hU p).val : LocalField p.val) =
      algebraMap F (LocalField p.val) (h : F) /
        uniformizer C p.val ^ MaskedPrimePowerCRTFactorization.exponent p.val Ih :=
    fun p => localUnitPart_spec C p.val Ih h hh
  have H := MaskedPrimePowerCRTFactorization.constrained_sum_crt Es.toEquiv Ea.toEquiv
    (fun d => FiniteTransform.residueMap A.R.toSubring s h =
      FiniteTransform.residueMap A.R.toSubring s a * d)
    (fun p d => CompatiblePrimeRawLocal.numeratorCongruence C p.val
      (primeExponent p.val Ia) (primeExponent p.val Is) (primeExponent p.val Ih)
      (aU p) (hU p) (CompatiblePrimeRawLocal.canonicalLocalRepresentative C p.val
        (primeExponent p.val Is) d))
    (GeneratorInvariance.transportCharacter _ _ hs.2.symm
      (A.sexticResiduePowerChar σ Is 1))
    (GeneratorInvariance.transportCharacter _ _ ha.2.symm
      (A.sexticResiduePowerChar σ Ia 1))
    (fun d v => (Circle.coeHom.compAddChar A.fieldTraceCharacter)
      (((h : F) - (a : F) * ((FiniteTransform.canonicalLifts A.R.toSubring s).val d : F)) *
        ((FiniteTransform.canonicalLifts A.R.toSubring a).val v : F) / ((s : F) * (a : F))))
    (fun p d => maskedPower C p.val (primeExponent p.val Is) (primeExponent p.val Is) d)
    (fun p v => maskedPower C p.val (primeExponent p.val Ia) (primeExponent p.val Ia) v)
    (fun p d v => CompatiblePrimeRawLocal.rawPhase C p.val
      (primeExponent p.val Ia) (primeExponent p.val Is) (primeExponent p.val Ih)
      (sU p) (aU p) (hU p)
      (CompatiblePrimeRawLocal.canonicalLocalRepresentative C p.val (primeExponent p.val Is) d)
      (CompatiblePrimeRawLocal.canonicalLocalRepresentative C p.val (primeExponent p.val Ia) v))
    (fun d => MaskedPrimePowerCRTFactorization.numerator_crt C Is Ia Ih s a h hs P hSupportS
      Es hEs aU hU haU hhU d)
    (fun d => MaskedPrimePowerCRTFactorization.character_crt C Is s hs P hSupportS Es hEs d)
    (fun v => MaskedPrimePowerCRTFactorization.character_crt C Ia a ha P hSupportA Ea hEa v)
    (fun d v hc => MaskedPrimePowerCRTFactorization.phase_crt C Is Ia Ih s a h hs ha P
      hSupportS hSupportA Es Ea hEs hEa sU aU hU hsU haU hhU d v hc)
  rw [← Finset.prod_coe_sort P (fun p => CompatiblePrimeRawLocal.R C p
    (primeExponent p Ia) (primeExponent p Is) (primeExponent p Ih)
    (localUnitPart C p Is s hs) (localUnitPart C p Ia a ha)
    (localUnitPart C p Ih h hh))]
  convert H using 1 <;>
    simp only [coefficient, FiniteTransform.finiteCoefficient,
      FiniteTransform.finiteCoefficientWithLifts, CompatiblePrimeRawLocal.R,
      CompatiblePrimeRawLocal.RWithLifts, CompatiblePrimeRawLocal.canonicalLocalLifts,
      sU, aU, hU]
  all_goals
    congr 1

end DedekindZetaZeroFree.MaskedQuotientCRT

end

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.MaskedProductChineseRemainder
section







section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.MaskedProductAssembly
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

def indexedPrime (A : SArithmeticData F)
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal)
    (v : P) : LocalFiniteSums.ExteriorPrime A :=
  ⟨v.val, by rw [← hp v]; exact (p v).property.2⟩

@[simp] theorem indexedPrime_ideal (A : SArithmeticData F)
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal) (v : P) :
    LocalFiniteSums.primeIdeal (indexedPrime A P p hp v) = p v := by
  exact Subtype.ext (hp v).symm

private theorem span_prod (A : SArithmeticData F) {ι : Type*}
    (T : Finset ι) (f : ι → A.R) :
    Ideal.span {∏ i ∈ T, f i} = ∏ i ∈ T, Ideal.span {f i} := by
  induction T using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_one, Ideal.one_eq_top]
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      ← Ideal.span_singleton_mul_span_singleton, ih]

private theorem product_generates (A : SArithmeticData F)
    (I : A.Exterior) (P : Finset (HeightOneSpectrum (𝓞 F)))
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal)
    (π : P → A.R) (hπ : ∀ v : P, A.Generates (p v) (π v))
    (e : P → ℕ) (hI : I.val = ∏ v : P, v.val.asIdeal ^ e v) :
    A.Generates I (∏ v : P, π v ^ e v) := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (hπ v).1), ?_⟩
  rw [span_prod]
  change _ = Ideal.map (algebraMap (𝓞 F) A.R) I.val
  conv_rhs => rw [hI]
  rw [show Ideal.map (algebraMap (𝓞 F) A.R) =
    Ideal.mapHom (algebraMap (𝓞 F) A.R) from rfl, map_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [← Ideal.span_singleton_pow, (hπ v).2]
  change Ideal.map (algebraMap (𝓞 F) A.R) (p v).val ^ _ = _
  rw [hp v]
  exact (Ideal.map_pow (algebraMap (𝓞 F) A.R) v.val.asIdeal _).symm

private theorem exponent_mul (q I K : Ideal (𝓞 F)) (hI : I ≠ 0) (hK : K ≠ 0) :
    idealPrimeExponent q (I * K) = idealPrimeExponent q I + idealPrimeExponent q K := by
  simp [idealPrimeExponent, UniqueFactorizationMonoid.normalizedFactors_mul hI hK]

private theorem exponent_pow (q I : Ideal (𝓞 F)) (n : ℕ) :
    idealPrimeExponent q (I ^ n) = n * idealPrimeExponent q I := by
  simp [idealPrimeExponent, UniqueFactorizationMonoid.normalizedFactors_pow]

private theorem exponent_prod {ι : Type*} (T : Finset ι)
    (f : ι → Ideal (𝓞 F)) (hf : ∀ i ∈ T, f i ≠ 0) (q : Ideal (𝓞 F)) :
    idealPrimeExponent q (∏ i ∈ T, f i) = ∑ i ∈ T, idealPrimeExponent q (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [idealPrimeExponent, ← Ideal.one_eq_top]
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      exponent_mul q _ _ (hf i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private theorem exponent_prime (q v : HeightOneSpectrum (𝓞 F)) :
    idealPrimeExponent q.asIdeal v.asIdeal = if q = v then 1 else 0 := by
  simp only [idealPrimeExponent,
    UniqueFactorizationMonoid.normalizedFactors_irreducible v.irreducible,
    normalize_eq, Multiset.count_singleton]
  congr 1
  exact propext HeightOneSpectrum.ext_iff.symm

private theorem exponent_prime_product (P : Finset (HeightOneSpectrum (𝓞 F)))
    (e : P → ℕ) (q : HeightOneSpectrum (𝓞 F)) :
    idealPrimeExponent q.asIdeal (∏ v : P, v.val.asIdeal ^ e v) =
      ∑ v : P, if q = v.val then e v else 0 := by
  rw [exponent_prod _ _ (fun v _ => pow_ne_zero _ v.val.ne_bot)]
  apply Finset.sum_congr rfl
  intro v _
  rw [exponent_pow, exponent_prime]
  split <;> simp_all

private theorem exponent_off_support (P : Finset (HeightOneSpectrum (𝓞 F)))
    (e : P → ℕ) (q : HeightOneSpectrum (𝓞 F))
    (hq : ¬ ∃ v : P, q = v.val) :
    idealPrimeExponent q.asIdeal (∏ v : P, v.val.asIdeal ^ e v) = 0 := by
  rw [exponent_prime_product]
  apply Finset.sum_eq_zero
  intro v _
  exact if_neg (fun h => hq ⟨v, h⟩)

theorem prime_product_assembly_data
    (A : SArithmeticData F)
    (Ic In Is Ir Iu : A.Exterior) (u : A.R) (hu : A.Generates Iu u)
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal)
    (π : P → A.R) (hπ : ∀ v : P, A.Generates (p v) (π v))
    (hSupport : ∀ I ∈ ({Ic, In, Is, Ir, Iu} : Finset A.Exterior),
      I.val = ∏ v : P, v.val.asIdeal ^ idealPrimeExponent v.val.asIdeal I.val)
    (n m : ℕ) :
    let k := fun v : P => idealPrimeExponent v.val.asIdeal Is.val
    let t := fun v : P => idealPrimeExponent v.val.asIdeal Ic.val +
      n * idealPrimeExponent v.val.asIdeal In.val
    let J := fun v : P => idealPrimeExponent v.val.asIdeal Iu.val +
      m * idealPrimeExponent v.val.asIdeal Ir.val
    ∃ Ia Ih : A.Exterior,
      ∃ hs : A.Generates Is (∏ v : P, π v ^ k v),
      ∃ ha : A.Generates Ia (∏ v : P, π v ^ t v),
      ∃ hh : A.Generates Ih
        (u * (∏ v : P, π v ^ idealPrimeExponent v.val.asIdeal Ir.val) ^ m),
      (∀ v : P,
        MaskedQuotientCRT.primeExponent (indexedPrime A P p hp v) Is = k v ∧
        MaskedQuotientCRT.primeExponent (indexedPrime A P p hp v) Ia = t v ∧
        MaskedQuotientCRT.primeExponent (indexedPrime A P p hp v) Ih = J v) ∧
      (∀ q : LocalFiniteSums.ExteriorPrime A,
        (MaskedQuotientCRT.primeExponent q Is ≠ 0 ∨
         MaskedQuotientCRT.primeExponent q Ia ≠ 0 ∨
         MaskedQuotientCRT.primeExponent q Ih ≠ 0) →
        ∃ v : P, q.val = v.val) := by
  classical
  dsimp only
  let Ia : A.Exterior := ⟨Ic.val * In.val ^ n,
    mul_ne_zero Ic.property.1 (pow_ne_zero _ In.property.1),
    by rw [Ideal.mul_sup_eq_of_coprime_left Ic.property.2];
       exact Ideal.pow_sup_eq_top In.property.2⟩
  let Ih : A.Exterior := ⟨Iu.val * Ir.val ^ m,
    mul_ne_zero Iu.property.1 (pow_ne_zero _ Ir.property.1),
    by rw [Ideal.mul_sup_eq_of_coprime_left Iu.property.2];
       exact Ideal.pow_sup_eq_top Ir.property.2⟩
  have hsupp (I : A.Exterior) (hI : I ∈ ({Ic, In, Is, Ir, Iu} : Finset A.Exterior)) :=
    hSupport I hI
  have hIs := hsupp Is (by simp)
  have hIc := hsupp Ic (by simp)
  have hIn := hsupp In (by simp)
  have hIr := hsupp Ir (by simp)
  have hIu := hsupp Iu (by simp)
  have hIa : Ia.val = ∏ v : P, v.val.asIdeal ^
      (idealPrimeExponent v.val.asIdeal Ic.val + n * idealPrimeExponent v.val.asIdeal In.val) := by
    change Ic.val * In.val ^ n = _
    conv_lhs => rw [hIc, hIn]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    rw [pow_add, Nat.mul_comm n, pow_mul]
  have hs := product_generates A Is P p hp π hπ _ hIs
  have ha := product_generates A Ia P p hp π hπ _ hIa
  have hr := product_generates A Ir P p hp π hπ _ hIr
  have hh : A.Generates Ih
      (u * (∏ v : P, π v ^ idealPrimeExponent v.val.asIdeal Ir.val) ^ m) := by
    refine ⟨mul_ne_zero hu.1 (pow_ne_zero _ hr.1), ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, hu.2, hr.2]
    change Ideal.map (algebraMap (𝓞 F) A.R) Iu.val *
      Ideal.map (algebraMap (𝓞 F) A.R) Ir.val ^ m =
      Ideal.map (algebraMap (𝓞 F) A.R) (Iu.val * Ir.val ^ m)
    rw [Ideal.map_mul, Ideal.map_pow]
  refine ⟨Ia, Ih, hs, ha, hh, ?_, ?_⟩
  · intro v
    change idealPrimeExponent v.val.asIdeal Is.val = _ ∧
      idealPrimeExponent v.val.asIdeal (Ic.val * In.val ^ n) = _ ∧
      idealPrimeExponent v.val.asIdeal (Iu.val * Ir.val ^ m) = _
    rw [exponent_mul _ _ _ Ic.property.1 (pow_ne_zero _ In.property.1),
      exponent_mul _ _ _ Iu.property.1 (pow_ne_zero _ Ir.property.1),
      exponent_pow, exponent_pow]
    exact ⟨rfl, rfl, rfl⟩
  · intro q hq
    by_contra hnot
    have hz (I : A.Exterior) (hI : I ∈ ({Ic, In, Is, Ir, Iu} : Finset A.Exterior)) :
        idealPrimeExponent q.val.asIdeal I.val = 0 := by
      rw [hsupp I hI]
      exact exponent_off_support P _ q.val hnot
    have hzIs := hz Is (by simp)
    have hzIc := hz Ic (by simp)
    have hzIn := hz In (by simp)
    have hzIr := hz Ir (by simp)
    have hzIu := hz Iu (by simp)
    change (idealPrimeExponent q.val.asIdeal Is.val ≠ 0 ∨
      idealPrimeExponent q.val.asIdeal (Ic.val * In.val ^ n) ≠ 0 ∨
      idealPrimeExponent q.val.asIdeal (Iu.val * Ir.val ^ m) ≠ 0) at hq
    rw [exponent_mul _ _ _ Ic.property.1 (pow_ne_zero _ In.property.1),
      exponent_mul _ _ _ Iu.property.1 (pow_ne_zero _ Ir.property.1),
      exponent_pow, exponent_pow, hzIs, hzIc, hzIn, hzIr, hzIu] at hq
    simpa using hq

end
end DedekindZetaZeroFree.MaskedProductAssembly

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.MaskedProductAssembly
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem indexed_coefficient_crt
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (D : ComparisonPoissonCoefficientData F A)
    (hCharacter : ∀ (I : A.Exterior) (a : A.R) (ha : A.Generates I a),
      D.character a = GeneratorInvariance.transportCharacter _ _ ha.2.symm
        (A.sexticResiduePowerChar σ I 1))
    (hTrace : ∀ x : F, D.additiveCharacter x = (A.fieldTraceCharacter x : ℂ))
    (Is Ia Ih : A.Exterior) (s a h : A.R)
    (hs : A.Generates Is s) (ha : A.Generates Ia a) (hh : A.Generates Ih h)
    (hsAllowed : A.IsAllowed C.correction.B
      (Units.mk0 (s : F) (by exact_mod_cast hs.1)))
    (haAllowed : A.IsAllowed C.correction.B
      (Units.mk0 (a : F) (by exact_mod_cast ha.1)))
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal)
    (hSupport : ∀ q : LocalFiniteSums.ExteriorPrime A,
      (MaskedQuotientCRT.primeExponent q Is ≠ 0 ∨
       MaskedQuotientCRT.primeExponent q Ia ≠ 0 ∨
       MaskedQuotientCRT.primeExponent q Ih ≠ 0) →
      ∃ v : P, q.val = v.val) :
    GeneratorInvariance.coefficient A D s a h hs.1 ha.1 =
      ∏ v : P, CompatiblePrimeRawLocal.R C (indexedPrime A P p hp v)
        (MaskedQuotientCRT.primeExponent (indexedPrime A P p hp v) Ia)
        (MaskedQuotientCRT.primeExponent (indexedPrime A P p hp v) Is)
        (MaskedQuotientCRT.primeExponent (indexedPrime A P p hp v) Ih)
        (MaskedQuotientCRT.localUnitPart C (indexedPrime A P p hp v) Is s hs)
        (MaskedQuotientCRT.localUnitPart C (indexedPrime A P p hp v) Ia a ha)
        (MaskedQuotientCRT.localUnitPart C (indexedPrime A P p hp v) Ih h hh) := by
  let Q : Finset (LocalFiniteSums.ExteriorPrime A) :=
    (Finset.univ : Finset P).image (indexedPrime A P p hp)
  have hinj : Set.InjOn (indexedPrime A P p hp) ↑(Finset.univ : Finset P) := by
    intro x _ y _ hxy
    exact Subtype.ext (by
      simpa only [indexedPrime] using
        congrArg (fun z : LocalFiniteSums.ExteriorPrime A => z.val) hxy)
  have hmemS : ∀ q : LocalFiniteSums.ExteriorPrime A,
      MaskedQuotientCRT.primeExponent q Is ≠ 0 → q ∈ Q := by
    intro q hq
    obtain ⟨v, hv⟩ := hSupport q (Or.inl hq)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, Subtype.ext hv.symm⟩
  have hmemA : ∀ q : LocalFiniteSums.ExteriorPrime A,
      MaskedQuotientCRT.primeExponent q Ia ≠ 0 → q ∈ Q := by
    intro q hq
    obtain ⟨v, hv⟩ := hSupport q (Or.inr (Or.inl hq))
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, Subtype.ext hv.symm⟩
  have hmemH : ∀ q : LocalFiniteSums.ExteriorPrime A,
      MaskedQuotientCRT.primeExponent q Ih ≠ 0 → q ∈ Q := by
    intro q hq
    obtain ⟨v, hv⟩ := hSupport q (Or.inr (Or.inr hq))
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, Subtype.ext hv.symm⟩
  have hcoeff : GeneratorInvariance.coefficient A D s a h hs.1 ha.1 =
      MaskedQuotientCRT.coefficient C Is Ia s a h hs ha := by
    unfold GeneratorInvariance.coefficient MaskedQuotientCRT.coefficient
    rw [hCharacter Is s hs, hCharacter Ia a ha]
    have he : D.additiveCharacter =
        Circle.coeHom.compAddChar A.fieldTraceCharacter := by
      ext x
      exact hTrace x
    rw [he]
    congr 1 <;> exact Subsingleton.elim _ _
  rw [hcoeff]
  rw [MaskedQuotientCRT.full_prime_power_crt C Is Ia Ih s a h hs ha hh
    hsAllowed haAllowed Q hmemS hmemA hmemH]
  rw [Finset.prod_image hinj]

end
end DedekindZetaZeroFree.MaskedProductAssembly

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.MaskedProductAssembly
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

private theorem transport
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (p : LocalFiniteSums.ExteriorPrime A)
    (π : A.R) (hπ : A.Generates (LocalFiniteSums.primeIdeal p) π)
    (I : A.Exterior) (x x₀ : A.R) (hx : A.Generates I x)
    (hfree : x = π ^ MaskedQuotientCRT.primeExponent p I * x₀)
    (u₀ : (LocalFiniteSums.LocalIntegers p)ˣ)
    (hu₀ : (u₀.val : LocalFiniteSums.LocalField p) =
      algebraMap F (LocalFiniteSums.LocalField p) (x₀ : F)) :
    MaskedQuotientCRT.localUnitPart C p I x hx =
      MaskedQuotientCRT.localUnitPart C p (LocalFiniteSums.primeIdeal p) π hπ ^
        MaskedQuotientCRT.primeExponent p I * u₀ := by
  have hp : MaskedQuotientCRT.primeExponent p (LocalFiniteSums.primeIdeal p) = 1 := by
    simp [MaskedQuotientCRT.primeExponent, LocalFiniteSums.primeIdeal,
      idealPrimeExponent,
      UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible]
  apply Units.ext
  apply Subtype.ext
  change ((MaskedQuotientCRT.localUnitPart C p I x hx).val :
      LocalFiniteSums.LocalField p) = _
  rw [MaskedQuotientCRT.localUnitPart_spec]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  change _ = (((MaskedQuotientCRT.localUnitPart C p
    (LocalFiniteSums.primeIdeal p) π hπ).val : LocalFiniteSums.LocalField p) ^
      MaskedQuotientCRT.primeExponent p I) * (u₀.val : LocalFiniteSums.LocalField p)
  rw [MaskedQuotientCRT.localUnitPart_spec, hp, pow_one, hu₀, hfree]
  change algebraMap F (LocalFiniteSums.LocalField p)
      ((π : F) ^ MaskedQuotientCRT.primeExponent p I * (x₀ : F)) / _ = _
  simp only [map_mul, map_pow, div_pow]
  ring

variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem unit_exists
    (p : LocalFiniteSums.ExteriorPrime A) (x : A.R)
    (hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal (LocalFiniteSums.primeIdeal p)) x)) :
    ∃ u : (LocalFiniteSums.LocalIntegers p)ˣ,
      (u.val : LocalFiniteSums.LocalField p) =
        algebraMap F (LocalFiniteSums.LocalField p) (x : F) := by
  let i : LocalFiniteSums.LocalIntegers p :=
    ⟨algebraMap F (LocalFiniteSums.LocalField p) (x : F),
      CompatiblePrimeRawLocal.sInteger_local_integral p x⟩
  let e := A.exteriorLocalResidueEquiv (LocalFiniteSums.primeIdeal p) p.val rfl
  have he := A.exteriorLocalResidueEquiv_apply (LocalFiniteSums.primeIdeal p) p.val rfl x
  have hi_eq : i = A.exteriorIntegerMap (LocalFiniteSums.primeIdeal p) p.val rfl x := rfl
  have hr : IsUnit (IsLocalRing.residue (LocalFiniteSums.LocalIntegers p) i) := by
    rw [hi_eq, ← he]
    exact hx.map e.toRingHom
  have hi : IsUnit i := (IsLocalRing.residue_ne_zero_iff_isUnit i).mp hr.ne_zero
  refine ⟨hi.unit, ?_⟩
  rw [hi.unit_spec]

private theorem chi_embedded
    (p : LocalFiniteSums.ExteriorPrime A) (x : A.R)
    (u : (LocalFiniteSums.LocalIntegers p)ˣ)
    (hu : (u.val : LocalFiniteSums.LocalField p) =
      algebraMap F (LocalFiniteSums.LocalField p) (x : F)) :
    CompatiblePrimeRawLocal.chiOnUnits (σ := σ) p u =
      σ (A.sexticResidue (LocalFiniteSums.primeIdeal p) x) := by
  have he : u.val = ⟨algebraMap F (LocalFiniteSums.LocalField p) (x : F),
      CompatiblePrimeRawLocal.sInteger_local_integral p x⟩ := Subtype.ext hu
  unfold CompatiblePrimeRawLocal.chiOnUnits
  rw [he, CompatiblePrimeRawLocal.localReduction_sInteger]
  change A.sexticResiduePowerChar σ (LocalFiniteSums.primeIdeal p) 1
    (Ideal.Quotient.mk (A.extendIdeal (LocalFiniteSums.primeIdeal p)) x) = _
  unfold SArithmeticData.sexticResiduePowerChar
  rw [show SArithmeticData.sexticExponent 1 = 1 by decide, pow_one]
  unfold SArithmeticData.sexticResidue SArithmeticData.residueValue
  have hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal (LocalFiniteSums.primeIdeal p)) x) := by
    rw [← CompatiblePrimeRawLocal.localReduction_sInteger p x, ← he]
    exact u.isUnit.map (CompatiblePrimeRawLocal.localReduction p)
  rw [← hx.unit_spec, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
  rfl

private theorem cross_unit
    (A : SArithmeticData F)
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal)
    (π : P → A.R) (hπ : ∀ v : P, A.Generates (p v) (π v))
    (v w : P) (hwv : w ≠ v) :
    IsUnit (Ideal.Quotient.mk (A.extendIdeal (p v)) (π w)) := by

  have hne : v.val ≠ w.val := fun h => hwv (Subtype.ext h).symm
  have hcop : IsCoprime (v.val.asIdeal) (w.val.asIdeal) :=
    HeightOneSpectrum.isCoprime_of_ne v.val w.val hne
  have hsup : (p v).val ⊔ (p w).val = ⊤ := by
    rw [hp v, hp w]
    exact hcop.sup_eq

  have hcopR : A.extendIdeal (p v) ⊔ A.extendIdeal (p w) = ⊤ := by
    rw [SArithmeticData.extendIdeal, SArithmeticData.extendIdeal, ← Ideal.map_sup, hsup,
      Ideal.map_top]
  obtain ⟨i, hi, j, hj, hij⟩ := (Ideal.isCoprime_iff_sup_eq.mpr hcopR).exists

  rw [← (hπ w).2] at hj
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hj

  have hunit : IsUnit (Ideal.Quotient.mk (A.extendIdeal (p v)) (π w)) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (A.extendIdeal (p v)) y) ?_
    rw [← map_mul, ← hy]
    have hj_eq : j = 1 - i := by rw [eq_sub_iff_add_eq, add_comm]; exact hij
    rw [hj_eq, RingHom.map_sub, RingHom.map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hi, sub_zero]
  exact hunit

private theorem chi_mul (p : LocalFiniteSums.ExteriorPrime A)
    (u v : (LocalFiniteSums.LocalIntegers p)ˣ) :
    CompatiblePrimeRawLocal.chiOnUnits (σ := σ) p (u * v) =
      CompatiblePrimeRawLocal.chiOnUnits (σ := σ) p u *
        CompatiblePrimeRawLocal.chiOnUnits (σ := σ) p v := by
  simp only [CompatiblePrimeRawLocal.chiOnUnits, Units.val_mul, map_mul]

private theorem chi_pow (p : LocalFiniteSums.ExteriorPrime A)
    (u : (LocalFiniteSums.LocalIntegers p)ˣ) (n : ℕ) :
    CompatiblePrimeRawLocal.chiOnUnits (σ := σ) p (u ^ n) =
      CompatiblePrimeRawLocal.chiOnUnits (σ := σ) p u ^ n := by
  simp only [CompatiblePrimeRawLocal.chiOnUnits, Units.val_pow_eq_pow_val, map_pow]

private theorem chi_prod {ι : Type*} (p : LocalFiniteSums.ExteriorPrime A)
    (T : Finset ι) (f : ι → (LocalFiniteSums.LocalIntegers p)ˣ) :
    CompatiblePrimeRawLocal.chiOnUnits (σ := σ) p (∏ w ∈ T, f w) =
      ∏ w ∈ T, CompatiblePrimeRawLocal.chiOnUnits (σ := σ) p (f w) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [CompatiblePrimeRawLocal.chiOnUnits]
  | @insert i T hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, chi_mul, ih]

theorem prime_product_local_rescale
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal)
    (π : P → A.R) (hπ : ∀ v : P, A.Generates (p v) (π v))
    (t k j l : P → ℕ) (u : A.R)
    (Is Ia Ih : A.Exterior)
    (hs : A.Generates Is (∏ v : P, π v ^ k v))
    (ha : A.Generates Ia (∏ v : P, π v ^ t v))
    (hh : A.Generates Ih (u * (∏ v : P, π v ^ l v) ^ 6))
    (hdepth : ∀ v : P,
      MaskedQuotientCRT.primeExponent (indexedPrime A P p hp v) Is = k v ∧
      MaskedQuotientCRT.primeExponent (indexedPrime A P p hp v) Ia = t v ∧
      MaskedQuotientCRT.primeExponent (indexedPrime A P p hp v) Ih = j v + 6 * l v)
    (uPrimeFree : P → A.R)
    (hPrimeFree : ∀ v : P, u = π v ^ j v * uPrimeFree v)
    (hPrimeUnit : ∀ v : P,
      IsUnit (Ideal.Quotient.mk (A.extendIdeal (p v)) (uPrimeFree v)))
    (v : P) :
    CompatiblePrimeRawLocal.R C (indexedPrime A P p hp v)
        (t v) (k v) (j v + 6 * l v)
        (MaskedQuotientCRT.localUnitPart C (indexedPrime A P p hp v) Is
          (∏ w : P, π w ^ k w) hs)
        (MaskedQuotientCRT.localUnitPart C (indexedPrime A P p hp v) Ia
          (∏ w : P, π w ^ t w) ha)
        (MaskedQuotientCRT.localUnitPart C (indexedPrime A P p hp v) Ih
          (u * (∏ w : P, π w ^ l w) ^ 6) hh) =
      σ (A.sexticResidue (p v) (uPrimeFree v)) ^ ((k v : ℤ) - (t v : ℤ)) *
        (∏ w ∈ ({v}ᶜ : Finset P), σ (A.sexticResidue (p v) (π w)) ^ k w) ^ (t v : ℤ) *
        (∏ w ∈ ({v}ᶜ : Finset P), σ (A.sexticResidue (p v) (π w)) ^ t w) ^
          ((t v : ℤ) - k v) *
        (let b := MaskedQuotientCRT.localUnitPart C (indexedPrime A P p hp v)
          (LocalFiniteSums.primeIdeal (indexedPrime A P p hp v)) (π v)
          (by simpa using hπ v)
        CompatiblePrimeRawLocal.R C (indexedPrime A P p hp v)
          (t v) (k v) (j v + 6 * l v) (b ^ k v) (b ^ t v) (b ^ (j v + 6 * l v))) := by
  classical
  let q := indexedPrime A P p hp v
  have hq : LocalFiniteSums.primeIdeal q = p v := indexedPrime_ideal A P p hp v
  have hπq : A.Generates (LocalFiniteSums.primeIdeal q) (π v) := by simpa [hq] using hπ v
  let b := MaskedQuotientCRT.localUnitPart C q (LocalFiniteSums.primeIdeal q) (π v) hπq
  have hcross (w : P) (hw : w ≠ v) :
      ∃ z : (LocalFiniteSums.LocalIntegers q)ˣ,
        (z.val : LocalFiniteSums.LocalField q) =
          algebraMap F (LocalFiniteSums.LocalField q) (π w : F) :=
    unit_exists q (π w) (by rw [hq]; exact cross_unit A P p hp π hπ v w hw)
  let U : P → (LocalFiniteSums.LocalIntegers q)ˣ :=
    fun w => if hw : w = v then 1 else (hcross w hw).choose
  have hU (w : P) (hw : w ≠ v) :
      ((U w).val : LocalFiniteSums.LocalField q) =
        algebraMap F (LocalFiniteSums.LocalField q) (π w : F) := by
    simp only [U, dif_neg hw]
    exact (hcross w hw).choose_spec
  let E (e : P → ℕ) : (LocalFiniteSums.LocalIntegers q)ˣ :=
    ∏ w ∈ ({v}ᶜ : Finset P), U w ^ e w
  have hE (e : P → ℕ) :
      ((E e).val : LocalFiniteSums.LocalField q) =
        algebraMap F (LocalFiniteSums.LocalField q)
          ((∏ w ∈ ({v}ᶜ : Finset P), π w ^ e w : A.R) : F) := by
    simp only [E, Units.coe_prod, Units.val_pow_eq_pow_val, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow, map_prod, map_pow]
    apply Finset.prod_congr rfl
    intro w hw
    have hwv : w ≠ v := by simpa using hw
    rw [hU w hwv]
  have hχE (e : P → ℕ) :
      CompatiblePrimeRawLocal.chiOnUnits (σ := σ) q (E e) =
        ∏ w ∈ ({v}ᶜ : Finset P), σ (A.sexticResidue (p v) (π w)) ^ e w := by
    dsimp only [E]
    rw [chi_prod]
    apply Finset.prod_congr rfl
    intro w hw
    have hwv : w ≠ v := by simpa using hw
    rw [chi_pow, chi_embedded q (π w) (U w) (hU w hwv), hq]
  obtain ⟨Uu, hUu⟩ := unit_exists q (uPrimeFree v) (by rw [hq]; exact hPrimeUnit v)
  have hsrel : MaskedQuotientCRT.localUnitPart C q Is (∏ w : P, π w ^ k w) hs =
      b ^ k v * E k := by
    have he := transport A σ η hS C q (π v) hπq Is
      (∏ w : P, π w ^ k w) (∏ w ∈ ({v}ᶜ : Finset P), π w ^ k w) hs
      (by rw [(hdepth v).1]; exact Fintype.prod_eq_mul_prod_compl v _) (E k) (hE k)
    simpa only [q, (hdepth v).1] using he
  have harel : MaskedQuotientCRT.localUnitPart C q Ia (∏ w : P, π w ^ t w) ha =
      b ^ t v * E t := by
    have he := transport A σ η hS C q (π v) hπq Ia
      (∏ w : P, π w ^ t w) (∏ w ∈ ({v}ᶜ : Finset P), π w ^ t w) ha
      (by rw [(hdepth v).2.1]; exact Fintype.prod_eq_mul_prod_compl v _) (E t) (hE t)
    simpa only [q, (hdepth v).2.1] using he
  have hhrel : MaskedQuotientCRT.localUnitPart C q Ih
      (u * (∏ w : P, π w ^ l w) ^ 6) hh =
      b ^ (j v + 6 * l v) * (Uu * E l ^ 6) := by
    have he := transport A σ η hS C q (π v) hπq Ih
      (u * (∏ w : P, π w ^ l w) ^ 6)
      (uPrimeFree v * (∏ w ∈ ({v}ᶜ : Finset P), π w ^ l w) ^ 6) hh
      (by
        rw [(hdepth v).2.2, hPrimeFree v, Fintype.prod_eq_mul_prod_compl v,
          mul_pow, pow_add, pow_mul]
        ring)
      (Uu * E l ^ 6) (by
        simp only [Units.val_mul, Units.val_pow_eq_pow_val]
        change (Uu.val : LocalFiniteSums.LocalField q) *
          ((E l).val : LocalFiniteSums.LocalField q) ^ 6 = _
        rw [hUu, hE]
        change _ = algebraMap F (LocalFiniteSums.LocalField q)
          ((uPrimeFree v : F) * ((∏ w ∈ ({v}ᶜ : Finset P), π w ^ l w : A.R) : F) ^ 6)
        rw [map_mul, map_pow])
    simpa only [q, (hdepth v).2.2] using he
  change CompatiblePrimeRawLocal.R C q (t v) (k v) (j v + 6 * l v) _ _ _ = _
  rw [hsrel, harel, hhrel, CompatiblePrimeRawLocal.R_unit_rescale]
  have hχh : CompatiblePrimeRawLocal.chiOnUnits (σ := σ) q (Uu * E l ^ 6) =
      σ (A.sexticResidue (p v) (uPrimeFree v)) := by
    rw [chi_mul, chi_pow, CompatiblePrimeRawLocal.chiOnUnits_pow_six, mul_one,
      chi_embedded q (uPrimeFree v) Uu hUu, hq]
  rw [chi_mul q (b ^ (j v + 6 * l v)) (Uu * E l ^ 6), hχh,
    chi_mul q (b ^ k v) (E k), hχE,
    chi_mul q (b ^ t v) (E t), hχE]
  change _ = σ (A.sexticResidue (p v) (uPrimeFree v)) ^ ((k v : ℤ) - t v) *
    (∏ w ∈ ({v}ᶜ : Finset P), σ (A.sexticResidue (p v) (π w)) ^ k w) ^ (t v : ℤ) *
    (∏ w ∈ ({v}ᶜ : Finset P), σ (A.sexticResidue (p v) (π w)) ^ t w) ^ ((t v : ℤ) - k v) *
    CompatiblePrimeRawLocal.R C q (t v) (k v) (j v + 6 * l v) (b ^ k v) (b ^ t v) (b ^ (j v + 6 * l v))
  rw [CompatiblePrimeRawLocal.R_unit_rescale]
  simp only [mul_zpow]
  ring

end
end DedekindZetaZeroFree.MaskedProductAssembly

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.MaskedProductAssembly
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem cross_prime_residue_ne_zero
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal)
    (π : P → A.R) (hπ : ∀ v : P, A.Generates (p v) (π v))
    (v w : P) (hwv : w ≠ v) :
    σ (A.sexticResidue (p v) (π w)) ≠ 0 := by

  have hne : v.val ≠ w.val := fun h => hwv (Subtype.ext h).symm
  have hcop : IsCoprime (v.val.asIdeal) (w.val.asIdeal) :=
    HeightOneSpectrum.isCoprime_of_ne v.val w.val hne
  have hsup : (p v).val ⊔ (p w).val = ⊤ := by
    rw [hp v, hp w]
    exact hcop.sup_eq

  have hcopR : A.extendIdeal (p v) ⊔ A.extendIdeal (p w) = ⊤ := by
    rw [SArithmeticData.extendIdeal, SArithmeticData.extendIdeal, ← Ideal.map_sup, hsup,
      Ideal.map_top]
  obtain ⟨i, hi, j, hj, hij⟩ := (Ideal.isCoprime_iff_sup_eq.mpr hcopR).exists

  rw [← (hπ w).2] at hj
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hj

  have hunit : IsUnit (Ideal.Quotient.mk (A.extendIdeal (p v)) (π w)) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (A.extendIdeal (p v)) y) ?_
    rw [← map_mul, ← hy]
    have hj_eq : j = 1 - i := by rw [eq_sub_iff_add_eq, add_comm]; exact hij
    rw [hj_eq, RingHom.map_sub, RingHom.map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hi, sub_zero]

  have hne0 : A.sexticResidue (p v) (π w) ≠ 0 := by
    rw [SArithmeticData.sexticResidue, SArithmeticData.residueValue, ← hunit.unit_spec,
      MulChar.ofUnitHom_coe]
    exact Units.ne_zero _
  exact fun h => hne0 (σ.injective (by rw [h, map_zero]))

end
end DedekindZetaZeroFree.MaskedProductAssembly

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.GaussProductCancellation
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

 theorem coefficient_eq_masked_crt

    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (D : ComparisonPoissonCoefficientData F A)
    (hCharacter : ∀ (I : A.Exterior) (a : A.R) (ha : A.Generates I a),
      D.character a = GeneratorInvariance.transportCharacter _ _ ha.2.symm
        (A.sexticResiduePowerChar σ I 1))
    (hTrace : ∀ x : F, D.additiveCharacter x = (A.fieldTraceCharacter x : ℂ))
    (C : A.GeneralArithmeticContext σ η hS)
    (Is Ia : A.Exterior) (s a h : A.R)
    (hs : A.Generates Is s) (ha : A.Generates Ia a) :
    GeneratorInvariance.coefficient A D s a h hs.1 ha.1 =
      MaskedQuotientCRT.coefficient C Is Ia s a h hs ha := by
  unfold GeneratorInvariance.coefficient MaskedQuotientCRT.coefficient
  rw [hCharacter Is s hs, hCharacter Ia a ha]
  have he : D.additiveCharacter = Circle.coeHom.compAddChar A.fieldTraceCharacter := by
    ext x
    exact hTrace x
  rw [he]
  congr 1 <;> exact Subsingleton.elim _ _

theorem localUnitPart_primeFree_transport
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (p : LocalFiniteSums.ExteriorPrime A)
    (π : A.R) (hπ : A.Generates (LocalFiniteSums.primeIdeal p) π)
    (I : A.Exterior) (x x₀ : A.R) (hx : A.Generates I x)
    (hfree : x = π ^ MaskedQuotientCRT.primeExponent p I * x₀)
    (u₀ : (LocalFiniteSums.LocalIntegers p)ˣ)
    (hu₀ : (u₀.val : LocalFiniteSums.LocalField p) =
      algebraMap F (LocalFiniteSums.LocalField p) (x₀ : F)) :
    MaskedQuotientCRT.localUnitPart C p I x hx =
      MaskedQuotientCRT.localUnitPart C p (LocalFiniteSums.primeIdeal p) π hπ ^
        MaskedQuotientCRT.primeExponent p I * u₀ := by
  have hp : MaskedQuotientCRT.primeExponent p (LocalFiniteSums.primeIdeal p) = 1 := by
    simp [MaskedQuotientCRT.primeExponent, LocalFiniteSums.primeIdeal,
      idealPrimeExponent,
      UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible]
  apply Units.ext
  apply Subtype.ext
  change ((MaskedQuotientCRT.localUnitPart C p I x hx).val :
      LocalFiniteSums.LocalField p) = _
  rw [MaskedQuotientCRT.localUnitPart_spec]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  change _ = (((MaskedQuotientCRT.localUnitPart C p
    (LocalFiniteSums.primeIdeal p) π hπ).val : LocalFiniteSums.LocalField p) ^
      MaskedQuotientCRT.primeExponent p I) * (u₀.val : LocalFiniteSums.LocalField p)
  rw [MaskedQuotientCRT.localUnitPart_spec, hp, pow_one, hu₀, hfree]
  change algebraMap F (LocalFiniteSums.LocalField p)
      ((π : F) ^ MaskedQuotientCRT.primeExponent p I * (x₀ : F)) / _ = _
  simp only [map_mul, map_pow, div_pow]
  ring

theorem prime_product_allowed
    (A : SArithmeticData F) (B : Subgroup A.V)
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    (π : P → A.R) (aπ : P → Fˣ)
    (haπ : ∀ v : P, (aπ v : F) = (π v : F))
    (hπAllowed : ∀ v : P, A.IsAllowed B (aπ v)) (e : P → ℕ)
    (hne : (∏ v : P, π v ^ e v) ≠ 0) :
    A.IsAllowed B (Units.mk0 ((∏ v : P, π v ^ e v : A.R) : F)
      (by exact_mod_cast hne)) := by
  have he : Units.mk0 ((∏ v : P, π v ^ e v : A.R) : F)
      (by exact_mod_cast hne) = ∏ v : P, aπ v ^ e v := by
    apply Units.ext
    change ((∏ v : P, π v ^ e v : A.R) : F) =
      (Units.coeHom F) (∏ v : P, aπ v ^ e v)
    rw [map_prod]
    simp [haπ]
  rw [he]
  change A.sClass (∏ v : P, aπ v ^ e v) ∈ B
  rw [map_prod]
  have hall : ∀ T : Finset P, (∏ v ∈ T, A.sClass (aπ v ^ e v)) ∈ B := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using B.one_mem
    | @insert v T hv ih =>
      rw [Finset.prod_insert hv]
      exact B.mul_mem (by rw [map_pow]; exact B.pow_mem (hπAllowed v) _) ih
  exact hall Finset.univ

theorem masked_rescale_product_assembly
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ι → ℂ) (hβ : ∀ v w, w ≠ v → β v w ≠ 0)
    (θ C : ι → ℂ) (t k : ι → ℕ) :
    (∏ v : ι,
      θ v ^ ((k v : ℤ) - (t v : ℤ)) *
        (∏ w ∈ ({v}ᶜ : Finset ι), β v w ^ k w) ^ (t v : ℤ) *
        (∏ w ∈ ({v}ᶜ : Finset ι), β v w ^ t w) ^ ((t v : ℤ) - k v) * C v) =
      (∏ v : ι, θ v ^ ((k v : ℤ) - (t v : ℤ)) * C v) *
        (∏ v : ι, ∏ w ∈ ({v}ᶜ : Finset ι),
          β v w ^ ((t v : ℤ) * k w + ((t v : ℤ) - k v) * t w)) := by
  have hlocal (v : ι) :
      (∏ w ∈ ({v}ᶜ : Finset ι), β v w ^ k w) ^ (t v : ℤ) *
        (∏ w ∈ ({v}ᶜ : Finset ι), β v w ^ t w) ^ ((t v : ℤ) - k v) =
        ∏ w ∈ ({v}ᶜ : Finset ι),
          β v w ^ ((t v : ℤ) * k w + ((t v : ℤ) - k v) * t w) := by
    rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro w hw
    have hwv : w ≠ v := by simpa using hw
    rw [← zpow_natCast (β v w) (k w), ← zpow_natCast (β v w) (t w),
      ← zpow_mul, ← zpow_mul, ← zpow_add₀ (hβ v w hwv)]
    congr 1
    ring
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v hv
  rw [← hlocal v]
  ring

theorem comparisonData_principal (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) : IsPrincipalIdealRing A.R := by
  constructor
  intro J
  by_cases hJ : J = ⊥
  · subst J; exact bot_isPrincipal
  let I : A.Exterior := A.exteriorIdealEquiv.symm ⟨J, hJ⟩
  have he : A.extendIdeal I = J := by
    rw [← A.exteriorIdealEquiv_apply]
    exact congrArg Subtype.val (A.exteriorIdealEquiv.apply_symm_apply ⟨J, hJ⟩)
  rw [← he, ← (D.generates I).2]
  infer_instance

theorem comparisonData_classGroup_trivial (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) : Subsingleton (ClassGroup A.R) := by
  letI := comparisonData_principal A D
  exact Fintype.card_le_one_iff_subsingleton.mp (by rw [card_classGroup_eq_one])

section AssemblyHelpers
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

def comparisonData_context
    (G : A.GaussCorrectionOutput σ η hS)
    (D : ComparisonPoissonCoefficientData F A) :
    A.GeneralArithmeticContext σ η hS := by
  letI := comparisonData_classGroup_trivial A D
  obtain ⟨hE, htwo, hthree⟩ :=
    ArithmeticContext.actual_hilbert_lagrangian_properties
      A (comparisonData_classGroup_trivial A D) G.H G.B G.H_actual G.B_complement
  exact {
    principal := comparisonData_principal A D
    classGroup_trivial := comparisonData_classGroup_trivial A D
    fractional_principal := fun I hI => exists_unit_of_isPrincipal I
      (ClassGroup.isPrincipal_coeSubmodule_of_isUnit I hI) hI.ne_zero
    unit_injective := A.unitQuotientClass_injective (comparisonData_classGroup_trivial A D)
    unit_image := A.unitQuotientClass_range
    correction := G
    units_lagrangian := hE
    primary_two := htwo
    primary_three := hthree
    reciprocity := ArithmeticContext.actual_hilbert_sextic_reciprocity
      A G.H G.B G.H_actual G.B_complement
    allowed_integral := fun I => A.exists_allowed_integral_generator
      (comparisonData_classGroup_trivial A D) G.H G.B G.B_complement I
    allowed_unique := fun I a b ha hb => A.allowed_generator_unique_mod_sixth
      (comparisonData_classGroup_trivial A D) G.H G.B G.B_complement I a b ha hb
    normOne_compact := ArithmeticContext.normOne_sixth_unit_quotient_compact A
    prime_target := fun I v hIv p hp a ha hap x hx =>
      G.prime_theta I v hIv p hp a ha hap x hx }

private theorem assembly_power_generates (p : LocalFiniteSums.ExteriorPrime A)
    (π : A.R) (hπ : A.Generates (LocalFiniteSums.primeIdeal p) π) (n : ℕ) :
    A.Generates (LocalFiniteSums.powerIdeal p n) (π ^ n) := by
  refine ⟨pow_ne_zero _ hπ.1, ?_⟩
  rw [← Ideal.span_singleton_pow, hπ.2]
  exact (Ideal.map_pow _ _ _).symm
private theorem assembly_exponent_power (p q : LocalFiniteSums.ExteriorPrime A) (n : ℕ) :
    MaskedQuotientCRT.primeExponent q (LocalFiniteSums.powerIdeal p n) =
      if q = p then n else 0 := by
  change (UniqueFactorizationMonoid.normalizedFactors (p.val.asIdeal ^ n)).count q.val.asIdeal = _
  rw [UniqueFactorizationMonoid.normalizedFactors_pow]
  simp only [UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible,
    Multiset.count_nsmul, Multiset.count_singleton]
  by_cases h : q = p
  · simp [h]
  · have h' : q.val.asIdeal ≠ p.val.asIdeal := fun hh => h (Subtype.ext (HeightOneSpectrum.asIdeal_injective hh))
    simp [h, h', Ne.symm h']
private theorem assembly_power_allowed
    (C : A.GeneralArithmeticContext σ η hS) (p : LocalFiniteSums.ExteriorPrime A)
    (π : A.R) (hπ : A.Generates (LocalFiniteSums.primeIdeal p) π)
    (aπ : Fˣ) (haπ : (aπ : F) = (π : F)) (hAllowed : A.IsAllowed C.correction.B aπ)
    (n : ℕ) :
    A.IsAllowed C.correction.B (Units.mk0 ((π ^ n : A.R) : F)
      (by exact_mod_cast (assembly_power_generates p π hπ n).1)) := by
  have he : Units.mk0 ((π ^ n : A.R) : F)
      (by exact_mod_cast (assembly_power_generates p π hπ n).1) = aπ ^ n := by
    apply Units.ext
    simp [haπ]
  rw [he, SArithmeticData.IsAllowed, map_pow]
  exact C.correction.B.pow_mem hAllowed n
private theorem assembly_localUnit_power
    (C : A.GeneralArithmeticContext σ η hS) (p : LocalFiniteSums.ExteriorPrime A)
    (π : A.R) (hπ : A.Generates (LocalFiniteSums.primeIdeal p) π) (n : ℕ) :
    MaskedQuotientCRT.localUnitPart C p (LocalFiniteSums.powerIdeal p n) (π ^ n)
      (assembly_power_generates p π hπ n) =
      MaskedQuotientCRT.localUnitPart C p (LocalFiniteSums.primeIdeal p) π hπ ^ n := by
  have he := localUnitPart_primeFree_transport A σ η hS C p π hπ
    (LocalFiniteSums.powerIdeal p n) (π ^ n) 1 (assembly_power_generates p π hπ n)
    (by simp [assembly_exponent_power]) 1 (by simp)
  simpa [assembly_exponent_power] using he

theorem prime_generator_coefficient_eq_raw
    (C : A.GeneralArithmeticContext σ η hS)
    (D : ComparisonPoissonCoefficientData F A)
    (hCharacter : ∀ (I : A.Exterior) (a : A.R) (ha : A.Generates I a),
      D.character a = GeneratorInvariance.transportCharacter _ _ ha.2.symm
        (A.sexticResiduePowerChar σ I 1))
    (hTrace : ∀ x : F, D.additiveCharacter x = (A.fieldTraceCharacter x : ℂ))
    (p : LocalFiniteSums.ExteriorPrime A) (π : A.R)
    (hπ : A.Generates (LocalFiniteSums.primeIdeal p) π)
    (aπ : Fˣ) (haπ : (aπ : F) = (π : F)) (hAllowed : A.IsAllowed C.correction.B aπ)
    (t k J : ℕ) :
    GeneratorInvariance.coefficient A D (π ^ k) (π ^ t) (π ^ J)
      (pow_ne_zero _ hπ.1) (pow_ne_zero _ hπ.1) =
      let b := MaskedQuotientCRT.localUnitPart C p (LocalFiniteSums.primeIdeal p) π hπ
      CompatiblePrimeRawLocal.R C p t k J (b ^ k) (b ^ t) (b ^ J) := by
  rw [coefficient_eq_masked_crt A σ η hS D hCharacter hTrace C
    (LocalFiniteSums.powerIdeal p k) (LocalFiniteSums.powerIdeal p t)
    (π ^ k) (π ^ t) (π ^ J) (assembly_power_generates p π hπ k)
    (assembly_power_generates p π hπ t)]
  have hsupp : ∀ n : ℕ, ∀ q : LocalFiniteSums.ExteriorPrime A,
      MaskedQuotientCRT.primeExponent q (LocalFiniteSums.powerIdeal p n) ≠ 0 → q ∈ ({p} : Finset _) := by
    intro n q hq
    simp only [assembly_exponent_power] at hq
    split_ifs at hq with he
    · simpa using he
    · exact (hq rfl).elim
  have hc := MaskedQuotientCRT.full_prime_power_crt C
    (LocalFiniteSums.powerIdeal p k) (LocalFiniteSums.powerIdeal p t) (LocalFiniteSums.powerIdeal p J)
    (π ^ k) (π ^ t) (π ^ J) (assembly_power_generates p π hπ k)
    (assembly_power_generates p π hπ t) (assembly_power_generates p π hπ J)
    (assembly_power_allowed C p π hπ aπ haπ hAllowed k)
    (assembly_power_allowed C p π hπ aπ haπ hAllowed t) {p}
    (hsupp k) (hsupp t) (hsupp J)
  simp only [Finset.prod_singleton, assembly_exponent_power, ite_true] at hc
  rw [assembly_localUnit_power C p π hπ k, assembly_localUnit_power C p π hπ t,
    assembly_localUnit_power C p π hπ J] at hc
  exact hc

end AssemblyHelpers

theorem masked_product_assembly
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (G : A.GaussCorrectionOutput σ η hS)
    (D : ComparisonPoissonCoefficientData F A)
    (hCharacter : ∀ (I : A.Exterior) (a : A.R) (ha : A.Generates I a),
      D.character a = GeneratorInvariance.transportCharacter _ _ ha.2.symm
        (A.sexticResiduePowerChar σ I 1))
    (hTrace : ∀ x : F, D.additiveCharacter x = (A.fieldTraceCharacter x : ℂ))
    (Ic In Is Ir Iu : A.Exterior) (u : A.R) (hu : A.Generates Iu u)
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal)
    (π : P → A.R) (hπ : ∀ v : P, A.Generates (p v) (π v))
    (aπ : P → Fˣ) (haπ : ∀ v : P, (aπ v : F) = (π v : F))
    (hπAllowed : ∀ v : P, A.IsAllowed G.B (aπ v))
    (hSupport : ∀ I ∈ ({Ic, In, Is, Ir, Iu} : Finset A.Exterior),
      I.val = ∏ v : P, v.val.asIdeal ^ idealPrimeExponent v.val.asIdeal I.val)
    (uPrimeFree : P → A.R)
    (hPrimeFree : ∀ v : P,
      u = π v ^ idealPrimeExponent v.val.asIdeal Iu.val * uPrimeFree v)
    (hPrimeUnit : ∀ v : P,
      IsUnit (Ideal.Quotient.mk (A.extendIdeal (p v)) (uPrimeFree v))) :
    GeneratorInvariance.coefficient A D
        (∏ v : P, π v ^ idealPrimeExponent v.val.asIdeal Is.val)
        (∏ v : P, π v ^ (idealPrimeExponent v.val.asIdeal Ic.val +
          3 * idealPrimeExponent v.val.asIdeal In.val))
        (u * (∏ v : P, π v ^ idealPrimeExponent v.val.asIdeal Ir.val) ^ 6)
        (Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (hπ v).1))
        (Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (hπ v).1)) =
      (∏ v : P,
        let t := idealPrimeExponent v.val.asIdeal Ic.val +
          3 * idealPrimeExponent v.val.asIdeal In.val
        let k := idealPrimeExponent v.val.asIdeal Is.val
        let J := idealPrimeExponent v.val.asIdeal Iu.val +
          6 * idealPrimeExponent v.val.asIdeal Ir.val
        σ (A.sexticResidue (p v) (uPrimeFree v)) ^ ((k : ℤ) - (t : ℤ)) *
          GeneratorInvariance.coefficient A D (π v ^ k) (π v ^ t) (π v ^ J)
            (pow_ne_zero _ (hπ v).1) (pow_ne_zero _ (hπ v).1)) *
      (∏ v : P, ∏ w ∈ ({v}ᶜ : Finset P),
        σ (A.sexticResidue (p v) (π w)) ^
          (((idealPrimeExponent v.val.asIdeal Ic.val +
              3 * idealPrimeExponent v.val.asIdeal In.val : ℕ) : ℤ) *
              idealPrimeExponent w.val.asIdeal Is.val +
            (((idealPrimeExponent v.val.asIdeal Ic.val +
                3 * idealPrimeExponent v.val.asIdeal In.val : ℕ) : ℤ) -
                idealPrimeExponent v.val.asIdeal Is.val) *
              (idealPrimeExponent w.val.asIdeal Ic.val +
                3 * idealPrimeExponent w.val.asIdeal In.val))) := by
  let C := comparisonData_context G D
  let k := fun v : P => idealPrimeExponent v.val.asIdeal Is.val
  let t := fun v : P => idealPrimeExponent v.val.asIdeal Ic.val +
    3 * idealPrimeExponent v.val.asIdeal In.val
  let j := fun v : P => idealPrimeExponent v.val.asIdeal Iu.val
  let l := fun v : P => idealPrimeExponent v.val.asIdeal Ir.val
  let q := MaskedProductAssembly.indexedPrime A P p hp
  let β := fun v w : P => σ (A.sexticResidue (p v) (π w))
  let θ := fun v : P => σ (A.sexticResidue (p v) (uPrimeFree v))
  let L := fun v : P => GeneratorInvariance.coefficient A D
    (π v ^ k v) (π v ^ t v) (π v ^ (j v + 6 * l v))
    (pow_ne_zero _ (hπ v).1) (pow_ne_zero _ (hπ v).1)
  obtain ⟨Ia, Ih, hs, ha, hh, hdepth, hcoverage⟩ :=
    MaskedProductAssembly.prime_product_assembly_data
      A Ic In Is Ir Iu u hu P p hp π hπ hSupport 3 6
  have hsAllowed : A.IsAllowed C.correction.B
      (Units.mk0 ((∏ v : P, π v ^ k v : A.R) : F)
        (by exact_mod_cast hs.1)) :=
    prime_product_allowed A G.B P π aπ haπ hπAllowed k hs.1
  have haAllowed : A.IsAllowed C.correction.B
      (Units.mk0 ((∏ v : P, π v ^ t v : A.R) : F)
        (by exact_mod_cast ha.1)) :=
    prime_product_allowed A G.B P π aπ haπ hπAllowed t ha.1
  have hcrt := MaskedProductAssembly.indexed_coefficient_crt
    A σ η hS C D hCharacter hTrace Is Ia Ih
    (∏ v : P, π v ^ k v) (∏ v : P, π v ^ t v)
    (u * (∏ v : P, π v ^ l v) ^ 6) hs ha hh hsAllowed haAllowed
    P p hp hcoverage
  have hsingle (v : P) : L v =
      let b := MaskedQuotientCRT.localUnitPart C (q v)
        (LocalFiniteSums.primeIdeal (q v)) (π v)
        (by simpa [q] using hπ v)
      CompatiblePrimeRawLocal.R C (q v) (t v) (k v) (j v + 6 * l v)
        (b ^ k v) (b ^ t v) (b ^ (j v + 6 * l v)) := by
    exact prime_generator_coefficient_eq_raw C D hCharacter hTrace
      (q v) (π v) (by simpa [q] using hπ v) (aπ v) (haπ v)
      (hπAllowed v) (t v) (k v) (j v + 6 * l v)
  have hlocal (v : P) := MaskedProductAssembly.prime_product_local_rescale
    A σ η hS C P p hp π hπ t k j l u Is Ia Ih hs ha hh hdepth
    uPrimeFree hPrimeFree hPrimeUnit v
  change GeneratorInvariance.coefficient A D
      (∏ v : P, π v ^ k v) (∏ v : P, π v ^ t v)
      (u * (∏ v : P, π v ^ l v) ^ 6) _ _ =
    (∏ v : P, θ v ^ ((k v : ℤ) - t v) * L v) *
      (∏ v : P, ∏ w ∈ ({v}ᶜ : Finset P),
        β v w ^ ((t v : ℤ) * k w + ((t v : ℤ) - k v) * t w))
  rw [hcrt]
  calc
    _ = ∏ v : P,
        θ v ^ ((k v : ℤ) - t v) *
          (∏ w ∈ ({v}ᶜ : Finset P), β v w ^ k w) ^ (t v : ℤ) *
          (∏ w ∈ ({v}ᶜ : Finset P), β v w ^ t w) ^ ((t v : ℤ) - k v) * L v := by
      apply Finset.prod_congr rfl
      intro v _
      rw [(hdepth v).1, (hdepth v).2.1, (hdepth v).2.2]
      rw [hlocal v, hsingle v]
    _ = _ := masked_rescale_product_assembly β
      (MaskedProductAssembly.cross_prime_residue_ne_zero A σ P p hp π hπ) θ L t k

end
end DedekindZetaZeroFree.GaussProductCancellation

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.WeightedUnitShellIntegrals
section







section

open scoped Valued ValuativeRel ENNReal
open MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPExteriorWeightedShellIntegrals

noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Fintype 𝓀[K]]

def weightedIntegrand (f : 𝓀[K] → ℂ) (ψ : AddChar K ℂ)
    (π : 𝒪[K]) (n : ℤ) (x : K) : ℂ := by
  classical
  exact if hx : x ∈ (𝒪[K] : Set K) then
    f (IsLocalRing.residue 𝒪[K] ⟨x, hx⟩) * star (ψ ((π : K) ^ n * x))
  else 0

def weightedShellIntegral [MeasurableSpace K] (μ : Measure K)
    (f : 𝓀[K] → ℂ) (ψ : AddChar K ℂ) (π : 𝒪[K]) (n : ℤ) : ℂ :=
  ∫ x in KPTameGauss.integerUnitShell K, weightedIntegrand f ψ π n x ∂μ

theorem weightedShellIntegral_nonnegative [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (hμ : μ (𝒪[K] : Set K) = 1)
    (π : 𝒪[K]) (hπ : Irreducible π) (ψ : AddChar K ℂ)
    (hψO : ∀ u : 𝒪[K], ψ (u : K) = 1)
    (f : 𝓀[K] → ℂ) (hf : f 0 = 0) (n : ℤ) (hn : 0 ≤ n) :
    weightedShellIntegral μ f ψ π n =
      (∑ a : 𝓀[K], f a) / (Fintype.card 𝓀[K] : ℂ) := by
  classical
  let R := (valuation K).integer
  let k := IsLocalRing.ResidueField R
  let r : R →+* k := IsLocalRing.residue R
  letI : Fintype k := ‹Fintype 𝓀[K]›
  letI : MeasurableSpace k := ⊤
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  have hR : MeasurableSet (R : Set K) := (Valued.isClosed_integer K).measurableSet
  let ν : Measure R := μ.comap R.subtype
  haveI : ν.IsAddLeftInvariant := Measure.IsAddLeftInvariant.comap μ
    (f := R.subtype.toAddMonoidHom) (MeasurableEmbedding.subtype_coe hR)
  have hr : Measurable r := by
    apply measurable_to_countable
    intro y
    have he : r ⁻¹' {r y} = (fun u : R => u - y) ⁻¹' (IsLocalRing.maximalIdeal R : Set R) := by
      ext u
      change r u = r y ↔ u - y ∈ IsLocalRing.maximalIdeal R
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    rw [he]
    exact (IsNoetherianRing.isClosed_ideal _).measurableSet.preimage (by fun_prop)
  let ρ : Measure k := ν.map r
  haveI : ρ.IsAddLeftInvariant := isAddLeftInvariant_map r.toAddMonoidHom.toAddHom hr
    IsLocalRing.residue_surjective
  have hmass : ρ Set.univ = 1 := by
    rw [Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ]
    calc
      ν Set.univ = μ (Subtype.val '' (Set.univ : Set R)) := by
        exact comap_subtype_coe_apply hR μ Set.univ
      _ = μ (R : Set K) := by congr 1; ext x; simp
      _ = 1 := hμ
  haveI : IsFiniteMeasure ρ := ⟨by rw [hmass]; exact ENNReal.one_lt_top⟩
  have hsingle (x : k) : ρ {x} = ρ {0} := by
    have he : (fun y : k => -x + y) ⁻¹' {0} = {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h
      · linear_combination h
      · rw [h]; simp
    rw [← he, measure_preimage_add]
  have hsinglemass : (Fintype.card k : ℝ≥0∞) * ρ {0} = 1 := by
    have H := sum_measure_singleton (μ := ρ) (s := Finset.univ)
    simp only [hsingle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
    simpa [hmass] using H
  have hreal (x : k) : ρ.real {x} = 1 / (Fintype.card k : ℝ) := by
    have H := congrArg ENNReal.toReal hsinglemass
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at H
    change (ρ {x}).toReal = _
    rw [hsingle]
    exact (eq_div_iff (by exact_mod_cast Fintype.card_pos.ne')).mpr (by simpa [mul_comm] using H)
  let F : k → ℂ := f
  have hi : (∫ u : R, F (r u) ∂ν) =
      (∑ a : k, f a) / (Fintype.card k : ℂ) := by
    rw [← integral_map hr.aemeasurable ((measurable_of_countable F).aestronglyMeasurable),
      integral_fintype Integrable.of_finite]
    change (∑ x : k, ρ.real {x} • F x) = _
    simp only [hreal, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    simp only [one_div, ← Finset.mul_sum, ← div_eq_inv_mul]
    rw [← Finset.sum_div]
  have hzero : F 0 = 0 := by simp [F, hf]
  have hs : KPTameGauss.integerUnitShell K = R.subtype '' {u : R | IsUnit u} := by
    ext x
    simp [KPTameGauss.integerUnitShell, R, and_comm]
  have hS : MeasurableSet (KPTameGauss.integerUnitShell K) := by
    rw [hs]
    apply (MeasurableEmbedding.subtype_coe hR).measurableSet_image.mpr
    have he : {u : R | IsUnit u} = (r ⁻¹' {0})ᶜ := by
      ext u
      simpa only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff] using
          (IsLocalRing.residue_ne_zero_iff_isUnit u).symm
    rw [he]
    exact (hr (measurableSet_singleton _)).compl
  have he : (KPTameGauss.integerUnitShell K).indicator (weightedIntegrand f ψ π n) =
      (R : Set K).indicator (fun x => if hx : x ∈ (R : Set K) then F (r ⟨x,hx⟩) else 0) := by
    funext x
    by_cases hx : x ∈ (R : Set K)
    · let u : R := ⟨x,hx⟩
      by_cases hu : IsUnit u
      · have hxs : x ∈ KPTameGauss.integerUnitShell K := ⟨u,rfl,hu⟩
        have hcond : x ∈ ((valuation K).integer : Set K) := hx
        simp only [Set.indicator_of_mem hxs, Set.indicator_of_mem hx, dif_pos hx,
          weightedIntegrand, dif_pos hcond, F]
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
        have hp : ψ ((π : K) ^ n * x) = 1 := by
          simpa [hm] using hψO (π ^ m * u)
        rw [hp, star_one, mul_one]
      · have hxs : x ∉ KPTameGauss.integerUnitShell K := by
          rintro ⟨v,hv,hvu⟩
          have : v = u := Subtype.ext hv
          exact hu (this ▸ hvu)
        have hz : r u = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hu
        rw [Set.indicator_of_notMem hxs, Set.indicator_of_mem hx, dif_pos hx]
        change 0 = F (r u)
        rw [hz, hzero]
    · have hxs : x ∉ KPTameGauss.integerUnitShell K := by
        rintro ⟨v,rfl,-⟩
        exact hx v.property
      simp [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hx]
  rw [weightedShellIntegral, ← integral_indicator hS, he, integral_indicator hR,
    ← integral_subtype_comap hR]
  convert hi using 1
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [dif_pos x.property]
  rfl

end
end DedekindZetaZeroFree.KPExteriorWeightedShellIntegrals

end

section

namespace DedekindZetaZeroFree.KPExteriorWeightedShellIntegrals
noncomputable section
set_option autoImplicit false

theorem even_sextic_residue_sums
    {k : Type*} [Field k] [Fintype k] (χ : MulChar k ℂ)
    (hχ : orderOf χ = 6) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (l : ℤ) :
    (∑ a : k, (χ ^ (-2 * l)) a) =
      (if (3 : ℤ) ∣ l then (Fintype.card k : ℂ) - 1 else 0) ∧
    (∑ a : k, (χ ^ (-2 * l)) a * star (ψ a)) =
      (if (3 : ℤ) ∣ l then -1 else gaussSum (χ ^ (-2 * l)) ψ) := by
  classical
  have h3dvd : (3 : ℤ) ∣ l ↔ (6 : ℤ) ∣ (-2 * l) := by
    constructor <;> intro h <;> omega
  have hpow_one : χ ^ (-2 * l) = 1 ↔ (3 : ℤ) ∣ l := by
    rw [← orderOf_dvd_iff_zpow_eq_one, hχ]
    exact h3dvd.symm
  have hχn_neg_one : (χ ^ (-2 * l)) (-1) = 1 := by
    have h : (-1 : kˣ) ^ (-2 * l) = 1 := by
      rw [show (-2 * l : ℤ) = 2 * (-l) by ring, zpow_mul,
        show (-1 : kˣ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    have hcoe := MulChar.zpow_apply_coe χ (-2 * l) (-1 : kˣ)
    rw [h] at hcoe
    simpa using hcoe
  have hstar : ∀ a : k, star (ψ a) = ψ⁻¹ a := by
    intro a
    rw [AddChar.inv_apply, AddChar.map_neg_eq_conj]
    rfl
  have hmain : (∑ a : k, (χ ^ (-2 * l)) a * star (ψ a)) =
      gaussSum (χ ^ (-2 * l)) ψ := by
    have h1 : (∑ a : k, (χ ^ (-2 * l)) a * star (ψ a)) =
        ∑ a : k, (χ ^ (-2 * l)) a * ψ⁻¹ a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hstar a]
    have h2 : (∑ a : k, (χ ^ (-2 * l)) a * ψ⁻¹ a) =
        gaussSum (χ ^ (-2 * l)) ψ⁻¹ := by rw [gaussSum]
    have h3 : gaussSum (χ ^ (-2 * l)) ψ⁻¹ = gaussSum (χ ^ (-2 * l)) ψ := by
      have hh := mul_gaussSum_inv_eq_gaussSum (χ ^ (-2 * l)) ψ
      rwa [hχn_neg_one, one_mul] at hh
    rw [h1, h2, h3]
  constructor
  · by_cases h : (3 : ℤ) ∣ l
    · rw [if_pos h, hpow_one.mpr h, MulChar.sum_one_eq_card_units, Fintype.card_units,
        Nat.cast_sub (by have := Fintype.card_pos (α := k); omega)]
      norm_num
    · rw [if_neg h]
      exact MulChar.sum_eq_zero_of_ne_one (fun hc => h (hpow_one.mp hc))
  · rw [hmain]
    by_cases h : (3 : ℤ) ∣ l
    · rw [if_pos h, hpow_one.mpr h, gaussSum_one_left hψ]
    · rw [if_neg h]

end
end DedekindZetaZeroFree.KPExteriorWeightedShellIntegrals

end

section

open scoped Valued ValuativeRel ENNReal
open MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPExteriorWeightedShellIntegrals
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Fintype 𝓀[K]]

theorem weightedShellIntegral_terminal [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (hμ : μ (𝒪[K] : Set K) = 1)
    (π : 𝒪[K]) (hπ : Irreducible π) (ψ : AddChar K ℂ)
    (hψO : ∀ u : 𝒪[K], ψ (u : K) = 1)
    (ψbar : AddChar 𝓀[K] ℂ)
    (hbar : ∀ u : 𝒪[K], ψbar (IsLocalRing.residue 𝒪[K] u) =
      ψ ((π : K)⁻¹ * (u : K)))
    (f : 𝓀[K] → ℂ) (hf : f 0 = 0) :
    weightedShellIntegral μ f ψ π (-1) =
      (∑ a : 𝓀[K], f a * star (ψbar a)) / (Fintype.card 𝓀[K] : ℂ) := by
  classical
  let R := (valuation K).integer
  let k := IsLocalRing.ResidueField R
  let r : R →+* k := IsLocalRing.residue R
  letI : Fintype k := ‹Fintype 𝓀[K]›
  letI : MeasurableSpace k := ⊤
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  have hR : MeasurableSet (R : Set K) := (Valued.isClosed_integer K).measurableSet
  let ν : Measure R := μ.comap R.subtype
  haveI : ν.IsAddLeftInvariant := Measure.IsAddLeftInvariant.comap μ
    (f := R.subtype.toAddMonoidHom) (MeasurableEmbedding.subtype_coe hR)
  have hr : Measurable r := by
    apply measurable_to_countable
    intro y
    have he : r ⁻¹' {r y} = (fun u : R => u - y) ⁻¹' (IsLocalRing.maximalIdeal R : Set R) := by
      ext u
      change r u = r y ↔ u - y ∈ IsLocalRing.maximalIdeal R
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    rw [he]
    exact (IsNoetherianRing.isClosed_ideal _).measurableSet.preimage (by fun_prop)
  let ρ : Measure k := ν.map r
  haveI : ρ.IsAddLeftInvariant := isAddLeftInvariant_map r.toAddMonoidHom.toAddHom hr
    IsLocalRing.residue_surjective
  have hmass : ρ Set.univ = 1 := by
    rw [Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ]
    calc
      ν Set.univ = μ (Subtype.val '' (Set.univ : Set R)) := by
        exact comap_subtype_coe_apply hR μ Set.univ
      _ = μ (R : Set K) := by congr 1; ext x; simp
      _ = 1 := hμ
  haveI : IsFiniteMeasure ρ := ⟨by rw [hmass]; exact ENNReal.one_lt_top⟩
  have hsingle (x : k) : ρ {x} = ρ {0} := by
    have he : (fun y : k => -x + y) ⁻¹' {0} = {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h
      · linear_combination h
      · rw [h]; simp
    rw [← he, measure_preimage_add]
  have hsinglemass : (Fintype.card k : ℝ≥0∞) * ρ {0} = 1 := by
    have H := sum_measure_singleton (μ := ρ) (s := Finset.univ)
    simp only [hsingle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
    simpa [hmass] using H
  have hreal (x : k) : ρ.real {x} = 1 / (Fintype.card k : ℝ) := by
    have H := congrArg ENNReal.toReal hsinglemass
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at H
    change (ρ {x}).toReal = _
    rw [hsingle]
    exact (eq_div_iff (by exact_mod_cast Fintype.card_pos.ne')).mpr (by simpa [mul_comm] using H)
  let F : k → ℂ := fun x => f x * star (ψbar x)
  have hi : (∫ u : R, F (r u) ∂ν) =
      (∑ a : k, f a * star (ψbar a)) / (Fintype.card k : ℂ) := by
    rw [← integral_map hr.aemeasurable ((measurable_of_countable F).aestronglyMeasurable),
      integral_fintype Integrable.of_finite]
    change (∑ x : k, ρ.real {x} • F x) = _
    simp only [hreal, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    simp only [one_div, ← Finset.mul_sum, ← div_eq_inv_mul]
    rw [← Finset.sum_div]
  have hzero : F 0 = 0 := by simp [F, hf]
  have hs : KPTameGauss.integerUnitShell K = R.subtype '' {u : R | IsUnit u} := by
    ext x
    simp [KPTameGauss.integerUnitShell, R, and_comm]
  have hS : MeasurableSet (KPTameGauss.integerUnitShell K) := by
    rw [hs]
    apply (MeasurableEmbedding.subtype_coe hR).measurableSet_image.mpr
    have he : {u : R | IsUnit u} = (r ⁻¹' {0})ᶜ := by
      ext u
      simpa only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff] using
          (IsLocalRing.residue_ne_zero_iff_isUnit u).symm
    rw [he]
    exact (hr (measurableSet_singleton _)).compl
  have he : (KPTameGauss.integerUnitShell K).indicator (weightedIntegrand f ψ π (-1)) =
      (R : Set K).indicator (fun x => if hx : x ∈ (R : Set K) then F (r ⟨x,hx⟩) else 0) := by
    funext x
    by_cases hx : x ∈ (R : Set K)
    · let u : R := ⟨x,hx⟩
      by_cases hu : IsUnit u
      · have hxs : x ∈ KPTameGauss.integerUnitShell K := ⟨u,rfl,hu⟩
        have hcond : x ∈ ((valuation K).integer : Set K) := hx
        simp only [Set.indicator_of_mem hxs, Set.indicator_of_mem hx, dif_pos hx,
          weightedIntegrand, dif_pos hcond, F]
        rw [show (π : K) ^ (-1 : ℤ) * x = (π : K)⁻¹ * (u : K) by rw [zpow_neg_one]]
        rw [← hbar u]
      · have hxs : x ∉ KPTameGauss.integerUnitShell K := by
          rintro ⟨v,hv,hvu⟩
          have : v = u := Subtype.ext hv
          exact hu (this ▸ hvu)
        have hz : r u = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hu
        rw [Set.indicator_of_notMem hxs, Set.indicator_of_mem hx, dif_pos hx]
        change 0 = F (r u)
        rw [hz, hzero]
    · have hxs : x ∉ KPTameGauss.integerUnitShell K := by
        rintro ⟨v,rfl,-⟩
        exact hx v.property
      simp [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hx]
  rw [weightedShellIntegral, ← integral_indicator hS, he, integral_indicator hR,
    ← integral_subtype_comap hR]
  convert hi using 1
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [dif_pos x.property]
  rfl

end
end DedekindZetaZeroFree.KPExteriorWeightedShellIntegrals

end

section

open scoped Valued ValuativeRel
open MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPExteriorWeightedShellIntegrals
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Fintype 𝓀[K]]

theorem weightedShellIntegral_deep [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (hμ : μ (𝒪[K] : Set K) = 1)
    (π : 𝒪[K]) (hπ : Irreducible π) (ψ : AddChar K ℂ)
    (hψcont : Continuous ψ) (hψunitary : ∀ x : K, ‖ψ x‖ = 1)
    (hψO : ∀ u : 𝒪[K], ψ (u : K) = 1)
    (hψnontrivial : ∃ u : 𝒪[K], ψ ((π : K)⁻¹ * (u : K)) ≠ 1)
    (f : 𝓀[K] → ℂ) (n : ℤ) (hn : n < -1) :
    weightedShellIntegral μ f ψ π n = 0 := by
  classical
  have hπ0 : (π : K) ≠ 0 := by exact_mod_cast hπ.ne_zero
  obtain ⟨u₀, hu₀⟩ := hψnontrivial
  set kk : ℕ := (-n - 1).toNat with hkk
  have hkk_eq : (kk : ℤ) = -n - 1 := by
    rw [hkk]; exact Int.toNat_of_nonneg (by omega)
  let aR : 𝒪[K] := π ^ kk * u₀
  let a : K := (aR : K)
  have ha_def : a = (π : K) ^ kk * (u₀ : K) := by simp [a, aR]
  have haR_max : aR ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
    refine ⟨π ^ (kk - 1) * u₀, ?_⟩
    have hpow : π ^ kk = π * π ^ (kk - 1) := by
      conv_lhs => rw [show kk = (kk - 1) + 1 by omega]
      rw [pow_succ']
    show π ^ kk * u₀ = π * (π ^ (kk - 1) * u₀)
    rw [hpow]; ring
  have hres_a : IsLocalRing.residue 𝒪[K] aR = 0 :=
    (IsLocalRing.residue_eq_zero_iff aR).mpr haR_max
  have hpa : (π : K) ^ n * a = (π : K)⁻¹ * (u₀ : K) := by
    rw [ha_def, ← mul_assoc, ← zpow_natCast (π : K) kk, ← zpow_add₀ hπ0, hkk_eq]
    rw [show n + (-n - 1) = (-1 : ℤ) by omega, zpow_neg_one]
  set c : ℂ := star (ψ ((π : K) ^ n * a)) with hc
  have hc_ne : c ≠ 1 := by
    rw [hc, hpa]
    intro h
    exact hu₀ (by simpa using congrArg star h)
  set S : Set K := KPTameGauss.integerUnitShell K with hSdef
  set G : K → ℂ := weightedIntegrand f ψ π n with hGdef
  have hS_closed : IsClosed S := by
    rw [hSdef]
    have he : KPTameGauss.integerUnitShell K = {u | valuation K u = 1} := by
      ext u
      constructor
      · rintro ⟨u, rfl, hu⟩
        exact (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mp hu
      · intro hu
        exact ⟨⟨u, hu.le⟩, rfl,
          (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mpr hu⟩
    rw [he]
    letI : TopologicalSpace (ValueGroupWithZero K) := WithZeroTopology.topologicalSpace
    letI : T5Space (ValueGroupWithZero K) := WithZeroTopology.t5Space
    exact (isClosed_singleton (x := (1 : ValueGroupWithZero K))).preimage
      (IsValuativeTopology.continuous_valuation (R := K))
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hmem : ∀ x : K, x + a ∈ S ↔ x ∈ S := by
    intro x
    rw [hSdef]
    constructor
    · rintro ⟨v, hv, hvu⟩
      refine ⟨v - aR, ?_, ?_⟩
      · change (v : K) - (aR : K) = x
        rw [hv]; ring
      · rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, hres_a, sub_zero]
        exact (IsLocalRing.residue_ne_zero_iff_isUnit v).mpr hvu
    · rintro ⟨u, hu, huu⟩
      refine ⟨u + aR, ?_, ?_⟩
      · change (u : K) + (aR : K) = x + a
        rw [hu]
      · rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, hres_a, add_zero]
        exact (IsLocalRing.residue_ne_zero_iff_isUnit u).mpr huu
  have hrel : Set.EqOn (fun x => G (x + a)) (fun x => c * G x) S := by
    intro x hx
    rw [hSdef] at hx
    obtain ⟨u, hu, huu⟩ := hx
    have hxR : x ∈ (𝒪[K] : Set K) := by rw [← hu]; exact u.property
    have hxaR : x + a ∈ (𝒪[K] : Set K) := by
      have hh : x + a = ((u + aR : 𝒪[K]) : K) := by
        rw [← hu]
        change (u : K) + a = (u : K) + (aR : K)
        rfl
      rw [hh]; exact (u + aR).property
    have hres : IsLocalRing.residue 𝒪[K] ⟨x + a, hxaR⟩ =
        IsLocalRing.residue 𝒪[K] ⟨x, hxR⟩ := by
      have hsum : (⟨x + a, hxaR⟩ : 𝒪[K]) = ⟨x, hxR⟩ + aR := by
        apply Subtype.ext
        change x + a = x + (aR : K)
        rfl
      rw [hsum, map_add, hres_a, add_zero]
    have hphase : star (ψ ((π : K) ^ n * (x + a))) =
        star (ψ ((π : K) ^ n * x)) * c := by
      rw [mul_add, ψ.map_add_eq_mul, star_mul, hc]
      ring
    rw [hGdef]
    simp only [weightedIntegrand, dif_pos hxaR, dif_pos hxR]
    rw [hres, hphase]
    ring
  have hshift : (∫ x in S, G (x + a) ∂μ) = ∫ x in S, G x ∂μ := by
    have he : (fun x => S.indicator G (x + a)) = S.indicator (fun x => G (x + a)) := by
      funext x
      by_cases hx : x ∈ S <;> simp [Set.indicator, hx, hmem x]
    have hi := integral_add_right_eq_self (μ := μ) (S.indicator G) a
    rw [he, integral_indicator hS_meas, integral_indicator hS_meas] at hi
    exact hi
  have h2 : (∫ x in S, G (x + a) ∂μ) = ∫ x in S, c * G x ∂μ :=
    setIntegral_congr_fun hS_meas hrel
  have h3 : (∫ x in S, c * G x ∂μ) = c * ∫ x in S, G x ∂μ :=
    integral_const_mul c (fun x => G x)
  have h4 : ∫ x in S, G x ∂μ = c * ∫ x in S, G x ∂μ :=
    hshift.symm.trans (h2.trans h3)
  have h5 : (1 - c) * (∫ x in S, G x ∂μ) = 0 := by
    rw [sub_mul, one_mul, h4.symm, sub_self]
  have h1c : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc_ne)
  have hzero : ∫ x in S, G x ∂μ = 0 := (mul_eq_zero.mp h5).resolve_left h1c
  simpa [weightedShellIntegral, hSdef, hGdef] using hzero

end
end DedekindZetaZeroFree.KPExteriorWeightedShellIntegrals

end

section

open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPExteriorUnitShellIntegrals

noncomputable section
set_option autoImplicit false

section Local

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

def ConductorZero (ψ : AddChar K ℂ) (π : 𝒪[K]) : Prop :=
  (∀ u : 𝒪[K], ψ (u : K) = 1) ∧
    ∃ u : 𝒪[K], ψ ((π : K)⁻¹ * (u : K)) ≠ 1

theorem residuePhase_lift_independent
    (π : 𝒪[K]) (hπ : Irreducible π)
    (ψ : AddChar K ℂ) (hψcont : Continuous ψ)
    (hψunitary : ∀ x : K, ‖ψ x‖ = 1) (hcond : ConductorZero ψ π)
    (u v : 𝒪[K])
    (huv : IsLocalRing.residue 𝒪[K] u = IsLocalRing.residue 𝒪[K] v) :
    ψ ((π : K)⁻¹ * (u : K)) = ψ ((π : K)⁻¹ * (v : K)) := by
  obtain ⟨ψbar, hbar, _⟩ := KPTameGauss.exists_residue_addChar π hπ ψ hψcont
    hcond.1 (by simpa [div_eq_mul_inv, mul_comm] using hcond.2)
  simpa [div_eq_mul_inv, mul_comm] using (hbar.2 u).symm.trans
    ((congrArg ψbar huv).trans (hbar.2 v))

theorem exists_unique_residue_addChar
    (π : 𝒪[K]) (hπ : Irreducible π)
    (ψ : AddChar K ℂ) (hψcont : Continuous ψ)
    (hψunitary : ∀ x : K, ‖ψ x‖ = 1) (hcond : ConductorZero ψ π) :
    ∃! ψbar : AddChar 𝓀[K] ℂ,
      ψbar ≠ 1 ∧ ψbar.IsPrimitive ∧
        ∀ u : 𝒪[K], ψbar (IsLocalRing.residue 𝒪[K] u) =
          ψ ((π : K)⁻¹ * (u : K)) := by
  obtain ⟨ψbar, hbar, huniq⟩ := KPTameGauss.exists_residue_addChar π hπ ψ hψcont
    hcond.1 (by simpa [div_eq_mul_inv, mul_comm] using hcond.2)
  refine ⟨ψbar, ⟨hbar.1, AddChar.IsPrimitive.of_ne_one hbar.1, ?_⟩, ?_⟩
  · simpa [div_eq_mul_inv, mul_comm] using hbar.2
  · intro ψbar' hbar'
    apply huniq ψbar'
    exact ⟨hbar'.1, by simpa [div_eq_mul_inv, mul_comm] using hbar'.2.2⟩

variable [Fintype 𝓀[K]]

def qPower (r : ℝ) : ℂ :=
  (Real.rpow (Fintype.card 𝓀[K] : ℝ) r : ℂ)

def g (χκ : MulChar 𝓀[K] ℂ) (ψbar : AddChar 𝓀[K] ℂ) (j : ℤ) : ℂ :=
  qPower (K := K) (-(1 / 2 : ℝ)) * gaussSum (χκ ^ j) ψbar

theorem g_eq_normalizedGaussPower (χκ : MulChar 𝓀[K] ℂ)
    (ψbar : AddChar 𝓀[K] ℂ) (j : ℕ) :
    g χκ ψbar (j : ℤ) = FiniteGauss.normalizedGaussPower χκ ψbar j := by
  have hQ : (0 : ℝ) ≤ Fintype.card 𝓀[K] := by positivity
  unfold g qPower FiniteGauss.normalizedGaussPower FiniteGauss.gaussPower
  rw [Real.rpow_eq_pow, Real.rpow_neg hQ, ← Real.sqrt_eq_rpow]
  simp only [zpow_natCast, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

theorem g_periodic (χκ : MulChar 𝓀[K] ℂ) (hχκ : orderOf χκ = 6)
    (ψbar : AddChar 𝓀[K] ℂ) (j : ℤ) :
    g χκ ψbar (j + 6) = g χκ ψbar j := by
  have h6 : χκ ^ (6 : ℤ) = 1 := by
    have H := pow_orderOf_eq_one χκ
    rw [hχκ] at H
    exact_mod_cast H
  simp only [g, zpow_add, h6, mul_one]

theorem g_two_mul_four (χκ : MulChar 𝓀[K] ℂ) (hχκ : orderOf χκ = 6)
    (ψbar : AddChar 𝓀[K] ℂ) (hψbar : ψbar ≠ 1) :
    g χκ ψbar 2 * g χκ ψbar 4 = 1 := by
  have ho : orderOf (χκ ^ 2) = 3 := by
    rw [orderOf_pow' _ (by norm_num : (2 : ℕ) ≠ 0), hχκ]
    norm_num
  have hn : χκ ^ 2 ≠ 1 :=
    pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
  have hv : (χκ ^ 2) (-1) = 1 :=
    MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) (by
      rw [← pow_mul]
      norm_num
      exact hχκ ▸ pow_orderOf_eq_one χκ)
  have H := gaussSum_mul_gaussSum_pow_orderOf_sub_one hn
    (AddChar.IsPrimitive.of_ne_one hψbar)
  have hprod : FiniteGauss.gaussPower χκ ψbar 2 *
      FiniteGauss.gaussPower χκ ψbar 4 = (Fintype.card 𝓀[K] : ℂ) := by
    simpa [FiniteGauss.gaussPower, ho, ← pow_mul, hv] using H
  have hpos : (0 : ℝ) < Fintype.card 𝓀[K] := by exact_mod_cast Fintype.card_pos
  have hs2 : (Real.sqrt (Fintype.card 𝓀[K]) : ℂ) ^ 2 = Fintype.card 𝓀[K] := by
    norm_cast
    exact Real.sq_sqrt hpos.le
  rw [show (2 : ℤ) = (2 : ℕ) by rfl, show (4 : ℤ) = (4 : ℕ) by rfl,
    g_eq_normalizedGaussPower, g_eq_normalizedGaussPower]
  rw [FiniteGauss.normalizedGaussPower, FiniteGauss.normalizedGaussPower,
    div_mul_div_comm, hprod, ← pow_two, hs2]
  exact div_self (by exact_mod_cast Fintype.card_pos.ne')

def unitCharacter (χκ : MulChar 𝓀[K] ℂ) (u : 𝒪[K]ˣ) : ℂ :=
  χκ (IsLocalRing.residue 𝒪[K] (u : 𝒪[K]))

def shellIntegrand (χκ : MulChar 𝓀[K] ℂ) (ψ : AddChar K ℂ)
    (π : 𝒪[K]) (e : ℕ) (l : ℤ) (x : K) : ℂ := by
  classical
  exact if hx : x ∈ (𝒪[K] : Set K) then
    χκ (IsLocalRing.residue 𝒪[K] ⟨x, hx⟩) ^ (-2 * l) *
      star (ψ ((π : K) ^ ((e : ℤ) - l) * x))
  else 0

def A [MeasurableSpace K] (μ : Measure K) (χκ : MulChar 𝓀[K] ℂ)
    (ψ : AddChar K ℂ) (π : 𝒪[K]) (e : ℕ) (l : ℤ) : ℂ :=
  ∫ x in KPTameGauss.integerUnitShell K, shellIntegrand χκ ψ π e l x ∂μ

def shellValue (χκ : MulChar 𝓀[K] ℂ) (ψbar : AddChar 𝓀[K] ℂ)
    (e : ℕ) (l : ℤ) : ℂ :=
  if l ≤ (e : ℤ) then
    if (3 : ℤ) ∣ l then 1 - qPower (K := K) (-1) else 0
  else if l = (e : ℤ) + 1 then
    if (3 : ℤ) ∣ l then -qPower (K := K) (-1)
    else qPower (K := K) (-(1 / 2 : ℝ)) * g χκ ψbar (-2 * l)
  else 0

private theorem character_zpow_apply_nonzero (χ : MulChar 𝓀[K] ℂ)
    (j : ℤ) (a : 𝓀[K]) (hj : j ≠ 0) :
    (χ ^ j) a = χ a ^ j := by
  by_cases ha : a = 0
  · rw [ha, MulChar.map_zero, MulChar.map_zero, zero_zpow j hj]
  · let u := Units.mk0 a ha
    calc
      (χ ^ j) a = χ (u ^ j : 𝓀[K]ˣ) := MulChar.zpow_apply_coe χ j u
      _ = χ a ^ j := by
        have H := congrArg (fun z : ℂˣ => (z : ℂ)) (map_zpow χ.toUnitHom u j)
        simpa only [MulChar.coe_toUnitHom, Units.val_zpow_eq_zpow_val,
          Units.val_mk0, u] using H

private theorem A_eq_weightedShellIntegral [MeasurableSpace K]
    (μ : Measure K) (χ : MulChar 𝓀[K] ℂ) (ψ : AddChar K ℂ)
    (π : 𝒪[K]) (e : ℕ) (l : ℤ) (hl : 1 ≤ l) :
    A μ χ ψ π e l =
      KPExteriorWeightedShellIntegrals.weightedShellIntegral μ
        (fun a => (χ ^ (-2 * l) : MulChar 𝓀[K] ℂ) a) ψ π ((e : ℤ) - l) := by
  unfold A KPExteriorWeightedShellIntegrals.weightedShellIntegral
  congr 1
  funext x
  unfold shellIntegrand KPExteriorWeightedShellIntegrals.weightedIntegrand
  split_ifs with hx
  · dsimp only
    rw [character_zpow_apply_nonzero χ (-2 * l) _ (by omega)]
  · rfl

private theorem qPower_neg_one : qPower (K := K) (-1) =
    (Fintype.card 𝓀[K] : ℂ)⁻¹ := by
  simp [qPower, Real.rpow_neg_one]

private theorem qPower_neg_half_sq :
    qPower (K := K) (-(1 / 2 : ℝ)) * qPower (K := K) (-(1 / 2 : ℝ)) =
      (Fintype.card 𝓀[K] : ℂ)⁻¹ := by
  have hpos : (0 : ℝ) < Fintype.card 𝓀[K] := by
    exact_mod_cast Fintype.card_pos
  simp only [qPower, Real.rpow_eq_pow]
  rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]
  norm_num
  rw [Real.rpow_neg_one, Complex.ofReal_inv]
  simp

theorem unit_shell_integral [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (hμ : μ (𝒪[K] : Set K) = 1)
    (π : 𝒪[K]) (hπ : Irreducible π)
    (ψ : AddChar K ℂ) (hψcont : Continuous ψ)
    (hψunitary : ∀ x : K, ‖ψ x‖ = 1) (hcond : ConductorZero ψ π)
    (χκ : MulChar 𝓀[K] ℂ) (hχκ : orderOf χκ = 6)
    (ψbar : AddChar 𝓀[K] ℂ)
    (hbar : ∀ u : 𝒪[K], ψbar (IsLocalRing.residue 𝒪[K] u) =
      ψ ((π : K)⁻¹ * (u : K))) (e : ℕ) (l : ℤ) (hl : 1 ≤ l) :
    A μ χκ ψ π e l = shellValue χκ ψbar e l := by
  have hψbar : ψbar ≠ 1 := by
    intro H
    obtain ⟨u, hu⟩ := hcond.2
    apply hu
    rw [← hbar u, H]
    rfl
  obtain ⟨hsum, hgauss⟩ :=
    KPExteriorWeightedShellIntegrals.even_sextic_residue_sums χκ hχκ ψbar hψbar l
  rw [A_eq_weightedShellIntegral μ χκ ψ π e l hl]
  have hQ : (Fintype.card 𝓀[K] : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  by_cases hin : l ≤ (e : ℤ)
  · rw [KPExteriorWeightedShellIntegrals.weightedShellIntegral_nonnegative
      μ hμ π hπ ψ hcond.1 (fun a => (χκ ^ (-2 * l) : MulChar 𝓀[K] ℂ) a)
      ((χκ ^ (-2 * l)).map_zero) ((e : ℤ) - l) (by omega), hsum]
    by_cases hd : (3 : ℤ) ∣ l
    · simp only [shellValue, hin, hd, if_true, qPower_neg_one]
      field_simp
    · simp [shellValue, hin, hd]
  · by_cases hterminal : l = (e : ℤ) + 1
    · have hn : (e : ℤ) - l = -1 := by omega
      rw [hn, KPExteriorWeightedShellIntegrals.weightedShellIntegral_terminal
        μ hμ π hπ ψ hcond.1 ψbar hbar
        (fun a => (χκ ^ (-2 * l) : MulChar 𝓀[K] ℂ) a)
        ((χκ ^ (-2 * l)).map_zero), hgauss]
      by_cases hd : (3 : ℤ) ∣ l
      · rw [shellValue, if_neg hin, if_pos hterminal, if_pos hd, if_pos hd,
          qPower_neg_one]
        simp [div_eq_mul_inv]
      · rw [shellValue, if_neg hin, if_pos hterminal, if_neg hd, if_neg hd, g,
          ← mul_assoc, qPower_neg_half_sq]
        simp [div_eq_mul_inv, mul_comm]
    · rw [KPExteriorWeightedShellIntegrals.weightedShellIntegral_deep
        μ hμ π hπ ψ hψcont hψunitary hcond.1 hcond.2
        (fun a => (χκ ^ (-2 * l) : MulChar 𝓀[K] ℂ) a) ((e : ℤ) - l) (by omega)]
      simp [shellValue, hin, hterminal]

end Local

section Arithmetic

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : HeightOneSpectrum (𝓞 F))

def arithmeticUnitCharacter
    (hgood : valuation (KPLocalExceptionalConstruction.LocalField F v)
      (6 : KPLocalExceptionalConstruction.LocalField F v) = 1)
    (u : (valuation (KPLocalExceptionalConstruction.LocalField F v)).integerˣ) : ℂ :=
  (KPLocalCover.coefficientEmbedding F ζ hζ
    (KPHilbert.residueSixCharacter F v ζ hζ hgood u) : ℂ)

theorem exists_unique_arithmetic_residue_character
    (hgood : valuation (KPLocalExceptionalConstruction.LocalField F v)
      (6 : KPLocalExceptionalConstruction.LocalField F v) = 1) :
    ∃! χκ : MulChar (IsLocalRing.ResidueField (valuation (KPLocalExceptionalConstruction.LocalField F v)).integer) ℂ,
      orderOf χκ = 6 ∧
        ∀ u : (valuation (KPLocalExceptionalConstruction.LocalField F v)).integerˣ,
          unitCharacter χκ u = arithmeticUnitCharacter F ζ hζ v hgood u := by
  classical
  let K := KPLocalExceptionalConstruction.LocalField F v
  let k := IsLocalRing.ResidueField (valuation K).integer
  letI : Fintype k := Fintype.ofFinite k
  have hd : 6 ∣ Fintype.card k - 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact LocalClassFieldTheory.Kummer.dvd_residueCard_sub_one_of_primitiveRoots K 6
      hgood (KPHilbert.localRootsSix F v ζ hζ)
  let t : rootsOfUnity 6 k →* ℂˣ :=
    (KPLocalCover.coefficientEmbedding F ζ hζ).comp
      ((KPHilbert.finiteRootsSix F ζ hζ v).symm.toMonoidHom.comp
        ((KummerTheory.nthRootsSubgroupEquivRootsOfUnity K 6).toMonoidHom.comp
          (LocalClassFieldTheory.Kummer.localNthRootsReductionEquiv K 6 hgood
            (KPHilbert.localRootsSix F v ζ hζ)).symm.toMonoidHom))
  have ht : Function.Injective t := by
    exact (KPLocalCover.coefficientEmbedding_injective F ζ hζ).comp
      ((KPHilbert.finiteRootsSix F ζ hζ v).symm.injective.comp
        ((KummerTheory.nthRootsSubgroupEquivRootsOfUnity K 6).injective.comp
          (LocalClassFieldTheory.Kummer.localNthRootsReductionEquiv K 6 hgood
            (KPHilbert.localRootsSix F v ζ hζ)).symm.injective))
  let f := AlgebraicNumberTheory.PowerResidueSymbols.finiteFieldPowerResidueSymbol k 6 hd
  let χ := MulChar.ofUnitHom (t.comp f)
  have hχ6 : χ ^ 6 = 1 := by
    apply MulChar.ext
    intro u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    rw [show χ u = (t (f u) : ℂ) from MulChar.ofUnitHom_coe _ _]
    have H : (f u) ^ 6 = 1 := by
      apply Subtype.ext
      exact (f u).property
    exact congrArg (fun z : ℂˣ => (z : ℂ)) ((map_pow t (f u) 6).symm.trans
      ((congrArg t H).trans (map_one t)))
  have hχorder : orderOf χ = 6 := by
    obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := kˣ)
    have huorder : orderOf u = Fintype.card k - 1 := by
      rw [hu, Nat.card_units, Nat.card_eq_fintype_card]
    have hfu : orderOf (f u) = 6 := by
      have hp : orderOf (u ^ ((Fintype.card k - 1) / 6)) = 6 := by
        rw [← huorder]
        apply orderOf_pow_orderOf_div
        · rw [huorder]; exact Nat.ne_of_gt (by have := Fintype.one_lt_card (α := k); omega)
        · rwa [huorder]
      have H := orderOf_injective (rootsOfUnity 6 k).subtype Subtype.val_injective (f u)
      calc
        orderOf (f u) = orderOf ((f u).val) := H.symm
        _ = 6 := hp
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hχ6)
    have H : (t (f u)) ^ orderOf χ = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one,
        ← show χ u = (t (f u) : ℂ) from MulChar.ofUnitHom_coe _ _,
        ← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
    exact (hfu ▸ (orderOf_injective t ht (f u)) ▸ orderOf_dvd_of_pow_eq_one H)
  have hχactual (u : (valuation K).integerˣ) :
      unitCharacter χ u = arithmeticUnitCharacter F ζ hζ v hgood u := by
    change χ ((Units.map (IsLocalRing.residue (valuation K).integer).toMonoidHom u : kˣ) : k) = _
    rw [MulChar.ofUnitHom_coe]
    rfl
  refine ⟨χ, ⟨hχorder, hχactual⟩, ?_⟩
  intro χ' hχ'
  apply MulChar.ext
  intro x
  obtain ⟨u, hu⟩ := IsLocalRing.residue_surjective (R := (valuation K).integer) (x : k)
  have huunit : IsUnit u := (IsLocalRing.residue_ne_zero_iff_isUnit u).1
    (by rw [hu]; exact Units.ne_zero x)
  obtain ⟨u', rfl⟩ := huunit
  have H := (hχ'.2 u').trans (hχactual u').symm
  change χ' (IsLocalRing.residue (valuation K).integer u'.val) =
    χ (IsLocalRing.residue (valuation K).integer u'.val) at H
  rw [hu] at H
  exact H

theorem arithmetic_unit_shell_integrals
    [Fintype (IsLocalRing.ResidueField
      (valuation (KPLocalExceptionalConstruction.LocalField F v)).integer)]
    (hgood : valuation (KPLocalExceptionalConstruction.LocalField F v)
      (6 : KPLocalExceptionalConstruction.LocalField F v) = 1)
    (μ : Measure (KPLocalExceptionalConstruction.LocalField F v))
    [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (KPLocalExceptionalConstruction.LocalField F v)).integer :
      Set (KPLocalExceptionalConstruction.LocalField F v)) = 1)
    (π : (valuation (KPLocalExceptionalConstruction.LocalField F v)).integer)
    (hπ : Irreducible π)
    (ψ : AddChar (KPLocalExceptionalConstruction.LocalField F v) ℂ)
    (hψcont : Continuous ψ)
    (hψunitary : ∀ x, ‖ψ x‖ = 1) (hcond : ConductorZero ψ π)
    (χκ : MulChar (IsLocalRing.ResidueField
      (valuation (KPLocalExceptionalConstruction.LocalField F v)).integer) ℂ)
    (hactual : ∀ u, unitCharacter χκ u =
      arithmeticUnitCharacter F ζ hζ v hgood u) :
    orderOf χκ = 6 ∧
      ∃ ψbar : AddChar (IsLocalRing.ResidueField
        (valuation (KPLocalExceptionalConstruction.LocalField F v)).integer) ℂ,
        ψbar ≠ 1 ∧ ψbar.IsPrimitive ∧
        (∀ u, ψbar (IsLocalRing.residue _ u) =
          ψ ((π : KPLocalExceptionalConstruction.LocalField F v)⁻¹ *
            (u : KPLocalExceptionalConstruction.LocalField F v))) ∧
        (∀ j : ℤ, g χκ ψbar (j + 6) = g χκ ψbar j) ∧
        g χκ ψbar 2 * g χκ ψbar 4 = 1 ∧
        ∀ (e : ℕ) (l : ℤ), 1 ≤ l →
          A μ χκ ψ π e l = shellValue χκ ψbar e l := by
  obtain ⟨χ₀, hχ₀, huniq⟩ := exists_unique_arithmetic_residue_character F ζ hζ v hgood
  have hχeq : χκ = χ₀ := by
    apply MulChar.ext
    intro x
    obtain ⟨u, hu⟩ := IsLocalRing.residue_surjective (R :=
      (valuation (KPLocalExceptionalConstruction.LocalField F v)).integer) (x : _)
    have huunit : IsUnit u := (IsLocalRing.residue_ne_zero_iff_isUnit u).1
      (by rw [hu]; exact Units.ne_zero x)
    obtain ⟨u', rfl⟩ := huunit
    have H := (hactual u').trans (hχ₀.2 u').symm
    simpa only [unitCharacter, hu] using H
  have hχ : orderOf χκ = 6 := hχeq ▸ hχ₀.1
  obtain ⟨ψbar, hbar, _⟩ := exists_unique_residue_addChar π hπ ψ hψcont hψunitary hcond
  refine ⟨hχ, ψbar, hbar.1, hbar.2.1, hbar.2.2, ?_, ?_, ?_⟩
  · exact g_periodic χκ hχ ψbar
  · exact g_two_mul_four χκ hχ ψbar hbar.1
  · exact fun e l hl => unit_shell_integral μ hμ π hπ ψ hψcont hψunitary hcond
      χκ hχ ψbar hbar.2.2 e l hl

end Arithmetic

end
end DedekindZetaZeroFree.KPExteriorUnitShellIntegrals

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.FiniteSupportReciprocityCancellation
section







section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.GaussProductCancellation
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

 def assemblyPhase (A : SArithmeticData F) (σ : F →+* ℂ) (p : A.Exterior) (x : A.R) : ℂ :=
  σ (A.sexticResidue p x)
private theorem assemblyPhase_mul (A : SArithmeticData F) (σ : F →+* ℂ) (p : A.Exterior) (x y : A.R) :
    assemblyPhase A σ p (x * y) = assemblyPhase A σ p x * assemblyPhase A σ p y := by
  unfold assemblyPhase SArithmeticData.sexticResidue SArithmeticData.residueValue
  simp only [map_mul]

variable {ι : Type*}
 def productExterior (A : SArithmeticData F) (p : ι → A.Exterior)
    (T : Finset ι) : A.Exterior :=
  ⟨∏ v ∈ T, (p v).val, by
    refine ⟨Finset.prod_ne_zero_iff.mpr (fun v _ => (p v).property.1), ?_⟩
    exact Ideal.prod_sup_eq_top (fun v _ => (p v).property.2)⟩
private theorem productExterior_generates (A : SArithmeticData F) (p : ι → A.Exterior)
    (π : ι → A.R) (hπ : ∀ v, A.Generates (p v) (π v)) (T : Finset ι) :
    A.Generates (productExterior A p T) (∏ v ∈ T, π v) := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun v _ => (hπ v).1), ?_⟩
  rw [← Ideal.prod_span_singleton]
  simp_rw [(hπ _).2]
  change (∏ v ∈ T, A.extendIdeal (p v)) = _
  simp only [SArithmeticData.extendIdeal, productExterior]
  exact (map_prod (Ideal.mapHom (algebraMap (𝓞 F) A.R)) _ _).symm
private theorem assemblyPhase_modulus_prod (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ι → A.Exterior) (T : Finset ι) (x : A.R) :
    assemblyPhase A σ (productExterior A p T) x =
      ∏ v ∈ T, assemblyPhase A σ (p v) x := by
  induction T using Finset.induction_on with
  | empty =>
    unfold assemblyPhase SArithmeticData.sexticResidue
    rw [A.residueValue_top A.sexticResidueFamily _ (by simp [productExterior])]
    simp
  | @insert a T ha ih =>
    have hh : (productExterior A p (insert a T)).val =
        (p a).val * (productExterior A p T).val := by
      simp [productExterior, Finset.prod_insert, ha]
    change σ (A.residueValue A.sexticResidueFamily _ x) = _
    rw [A.sexticResidueFamily_normalized.2.2 (p a) (productExterior A p T) _ hh x,
      map_mul]
    change assemblyPhase A σ (p a) x * assemblyPhase A σ (productExterior A p T) x = _
    rw [ih, Finset.prod_insert ha]

private theorem assembly_finite_support_crt (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (p : ι → A.Exterior)
    (π : ι → A.R) (hπ : ∀ v, A.Generates (p v) (π v)) (T : Finset ι)
    (hSquare : Squarefree (∏ v ∈ T, (p v).val))
    (hcop : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → (p v).val ⊔ (p w).val = ⊤)
    (I : A.Exterior) (hI : I.val = ∏ v ∈ T, (p v).val)
    (hgen : A.Generates I (∏ v ∈ T, π v)) :
    A.idealGauss σ hS I (∏ v ∈ T, π v) hgen 2 =
      (∏ v ∈ T, A.idealGauss σ hS (p v) (π v) (hπ v) 2) *
      (∏ v ∈ T, assemblyPhase A σ (p v) (∏ w ∈ T.erase v, π w) ^ 2) := by
  have hIE : I = productExterior A p T := Subtype.ext hI
  subst I
  clear hI
  induction T using Finset.induction_on with
  | empty =>
    have ht : (productExterior A p ∅).val = ⊤ := by simp [productExterior]
    simpa using A.idealGauss_top σ hS (productExterior A p ∅) ht _ hgen 2
  | @insert a T ha ih =>
    have hPa : Squarefree (p a).val := hSquare.squarefree_of_dvd
      (by simp only [Finset.prod_insert ha]; exact dvd_mul_right _ _)
    have hPT : Squarefree (∏ v ∈ T, (p v).val) := hSquare.squarefree_of_dvd
      (by simp only [Finset.prod_insert ha]; exact dvd_mul_left _ _)
    have hcopT : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → (p v).val ⊔ (p w).val = ⊤ :=
      fun v hv w hw => hcop v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw)
    have hcopA : (p a).val ⊔ (productExterior A p T).val = ⊤ := by
      apply Ideal.sup_prod_eq_top
      intro v hv
      exact hcop a (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem hv)
        (fun he => ha (he ▸ hv))
    have hmul : (productExterior A p (insert a T)).val =
        (p a).val * (productExterior A p T).val := by
      simp [productExterior, Finset.prod_insert ha]
    have hgenT := productExterior_generates A p π hπ T
    have hgenAT : A.Generates (productExterior A p (insert a T))
        (π a * ∏ v ∈ T, π v) := by simpa only [Finset.prod_insert ha] using hgen
    have hcrt := A.idealGauss_squarefree_crt σ hS (p a) (productExterior A p T)
      (productExterior A p (insert a T)) hPa hPT hcopA hmul (π a) _ (hπ a) hgenT hgenAT 2
    norm_num [SArithmeticData.sexticExponent] at hcrt
    have hi := ih hPT hcopT hgenT
    have hexpand :
        (∏ v ∈ insert a T, assemblyPhase A σ (p v) (∏ w ∈ (insert a T).erase v, π w) ^ 2) =
        assemblyPhase A σ (p a) (∏ w ∈ T, π w) ^ 2 *
          ((∏ v ∈ T, assemblyPhase A σ (p v) (π a) ^ 2) *
            (∏ v ∈ T, assemblyPhase A σ (p v) (∏ w ∈ T.erase v, π w) ^ 2)) := by
      rw [Finset.prod_insert ha]
      simp only [Finset.erase_insert ha]
      congr 1
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v hv
      have hva : v ≠ a := fun he => ha (he ▸ hv)
      rw [Finset.erase_insert_of_ne hva.symm, Finset.prod_insert (fun hh => ha (Finset.mem_of_mem_erase hh)),
        assemblyPhase_mul, mul_pow]
    rw [hexpand]
    simp only [Finset.prod_insert ha]
    rw [hcrt, hi]
    change assemblyPhase A σ (p a) (∏ v ∈ T, π v) ^ 2 *
      assemblyPhase A σ (productExterior A p T) (π a) ^ 2 * _ * _ = _
    rw [assemblyPhase_modulus_prod]
    simp only [Finset.prod_pow]
    ring

private theorem assembly_finite_support_reciprocal
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] [LocallyFiniteOrderBot ι]
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (G : A.GaussCorrectionOutput σ η hS)
    (p : ι → A.Exterior) (π : ι → A.R)
    (hπ : ∀ v, A.Generates (p v) (π v))
    (aπ : ι → Fˣ) (haπ : ∀ v, (aπ v : F) = (π v : F))
    (hπAllowed : ∀ v, A.IsAllowed G.B (aπ v))
    (hcop : ∀ v w, v ≠ w → (p v).val ⊔ (p w).val = ⊤)
    (I : A.Exterior) (hI : I.val = ∏ v, (p v).val)
    (hSquare : Squarefree I.val)
    (hgen : A.Generates I (∏ v, π v)) :
    A.idealGauss σ hS I (∏ v, π v) hgen 2 =
      (∏ v, A.idealGauss σ hS (p v) (π v) (hπ v) 2) *
      (∏ v, ∏ w ∈ Finset.Ioi v, assemblyPhase A σ (p v) (π w) ^ 4) := by
  classical
  have hraw := assembly_finite_support_crt A σ hS p π hπ Finset.univ
    (hI ▸ hSquare) (fun v _ w _ => hcop v w) I hI hgen
  rw [hraw]
  congr 1
  letI : DecidableEq ι := Classical.decEq ι
  have hnum : ∀ v, assemblyPhase A σ (p v) (∏ w ∈ Finset.univ.erase v, π w) ^ 2 =
      ∏ w ∈ ({v}ᶜ : Finset ι), assemblyPhase A σ (p v) (π w) ^ 2 := by
    intro v
    unfold assemblyPhase SArithmeticData.sexticResidue SArithmeticData.residueValue
    simp only [map_prod, Finset.prod_pow]
    have hs : Finset.univ.erase v = ({v}ᶜ : Finset ι) := by ext w; simp
    rw [hs]
  calc
    (∏ v, assemblyPhase A σ (p v) (∏ w ∈ Finset.univ.erase v, π w) ^ 2) =
        (∏ v, ∏ w ∈ ({v}ᶜ : Finset ι), assemblyPhase A σ (p v) (π w) ^ 2) :=
      Finset.prod_congr rfl (fun v _ => hnum v)
    _ = _ := by
      have hcomb := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag
        (fun v w => assemblyPhase A σ (p w) (π v) ^ 2)
      have hcomb' :
          (∏ v, ∏ w ∈ Finset.Ioi v,
            assemblyPhase A σ (p v) (π w) ^ 2 * assemblyPhase A σ (p w) (π v) ^ 2) =
          (∏ v, ∏ w ∈ ({v}ᶜ : Finset ι), assemblyPhase A σ (p v) (π w) ^ 2) := by
        refine hcomb.trans ?_
        apply Finset.prod_congr rfl
        intro v _
        apply Finset.prod_congr
        · ext w; simp
        · intro w _; rfl
      rw [← hcomb']
      apply Finset.prod_congr rfl
      intro v _
      apply Finset.prod_congr rfl
      intro w hw
      have hvw : v ≠ w := ne_of_lt (Finset.mem_Ioi.mp hw)
      have hrec := (ArithmeticContext.actual_hilbert_sextic_reciprocity
        A G.H G.B G.H_actual G.B_complement).1 (p v) (p w) (π v) (π w)
        (aπ v) (aπ w) (hπ v) (hπ w) (haπ v) (haπ w)
        (hπAllowed v) (hπAllowed w) (hcop v w hvw)
      have he : assemblyPhase A σ (p v) (π w) = assemblyPhase A σ (p w) (π v) :=
        congrArg σ hrec
      rw [← he]
      ring

theorem gauss_product_assembly
    (A : SArithmeticData F) (hCl : Subsingleton (ClassGroup A.R)) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (G : A.GaussCorrectionOutput σ η hS)
    (c : ExteriorSquarefreeIdeal A.cS) (a : A.R) (ha : A.Generates c.val a)
    (ac : Fˣ) (hac : (ac : F) = (a : F)) (hcAllowed : A.IsAllowed G.B ac)
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    [LinearOrder P] [LocallyFiniteOrderTop P] [LocallyFiniteOrderBot P]
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal)
    (π : P → A.R) (hπ : ∀ v : P, A.Generates (p v) (π v))
    (aπ : P → Fˣ) (haπ : ∀ v : P, (aπ v : F) = (π v : F))
    (hπAllowed : ∀ v : P, A.IsAllowed G.B (aπ v))
    (hSupport : c.val.val =
      ∏ v : P, v.val.asIdeal ^ idealPrimeExponent v.val.asIdeal c.val.val) :
    A.idealGauss σ hS c.val a ha 2 =
      (∏ v : P, A.idealGauss σ hS (p v) (π v) (hπ v) 2 ^
        idealPrimeExponent v.val.asIdeal c.val.val) *
      (∏ v : P, ∏ w ∈ Finset.Ioi v,
        σ (A.sexticResidue (p v) (π w)) ^
          (4 * idealPrimeExponent v.val.asIdeal c.val.val *
            idealPrimeExponent w.val.asIdeal c.val.val)) := by
  classical
  let e : P → ℕ := fun v => idealPrimeExponent v.val.asIdeal c.val.val
  have he : ∀ v, e v = 0 ∨ e v = 1 := by
    intro v
    have hh := Multiset.nodup_iff_count_le_one.mp
      ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors c.val.property.1).mp
        c.property) v.val.asIdeal
    change e v ≤ 1 at hh
    omega
  let q : P → A.Exterior := fun v => if e v = 0 then (exteriorSquarefreeTop A.cS).val else p v
  let ρ : P → A.R := fun v => if e v = 0 then 1 else π v
  let b : P → Fˣ := fun v => if e v = 0 then 1 else aπ v
  have hρ : ∀ v, A.Generates (q v) (ρ v) := by
    intro v
    rcases he v with hz | ho
    · simp only [q, ρ, hz, ↓reduceIte]
      constructor
      · exact one_ne_zero
      · simp [SArithmeticData.extendIdeal, exteriorSquarefreeTop, Ideal.map_top]
    · simpa [q, ρ, ho] using hπ v
  have hb : ∀ v, (b v : F) = (ρ v : F) := by
    intro v
    rcases he v with hz | ho
    · simp [b, ρ, hz]
    · simpa [b, ρ, ho] using haπ v
  have hbAllowed : ∀ v, A.IsAllowed G.B (b v) := by
    intro v
    rcases he v with hz | ho
    · simp [b, hz, SArithmeticData.IsAllowed]
    · simpa [b, ho] using hπAllowed v
  have hq : c.val.val = ∏ v : P, (q v).val := by
    rw [hSupport]
    apply Finset.prod_congr rfl
    intro v _
    rcases he v with hz | ho
    · simp [q, ← show e v = idealPrimeExponent v.val.asIdeal c.val.val from rfl, hz,
        exteriorSquarefreeTop]
    · simp [q, ← show e v = idealPrimeExponent v.val.asIdeal c.val.val from rfl, ho, hp v]
  have hcop : ∀ v w, v ≠ w → (q v).val ⊔ (q w).val = ⊤ := by
    intro v w hvw
    rcases he v with hz | ho
    · simp [q, hz, exteriorSquarefreeTop]
    rcases he w with hz | ho'
    · simp [q, hz, exteriorSquarefreeTop]
    simp only [q, ho, ho', one_ne_zero, ↓reduceIte, hp]
    exact (v.val.isCoprime_of_ne w.val (fun h => hvw (Subtype.ext h))).sup_eq
  have hgen : A.Generates c.val (∏ v, ρ v) := by
    have hh := productExterior_generates A q ρ hρ Finset.univ
    have hi : productExterior A q Finset.univ = c.val := Subtype.ext hq.symm
    simpa only [hi] using hh
  have hbprod : ((∏ v, b v : Fˣ) : F) = ((∏ v, ρ v : A.R) : F) := by
    change (∏ v ∈ Finset.univ, b v : Fˣ).val =
      algebraMap A.R F (∏ v ∈ Finset.univ, ρ v)
    rw [Units.coe_prod, map_prod]
    exact Finset.prod_congr rfl (fun v _ => hb v)
  have hbprodAllowed : A.IsAllowed G.B (∏ v, b v) := by
    unfold SArithmeticData.IsAllowed
    rw [map_prod]
    apply prod_mem
    intro v _
    exact hbAllowed v
  have hchange := A.idealGauss_allowed_generator_independent σ hS hCl G.H G.B
    G.B_complement c.val (∏ v, ρ v) a hgen ha (∏ v, b v) ac hbprod hac
    hbprodAllowed hcAllowed 2
  rw [hchange, assembly_finite_support_reciprocal A σ η hS G q ρ hρ b hb hbAllowed
    hcop c.val hq c.property hgen]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    rcases he v with hz | ho
    · have ht : (q v).val = ⊤ := by simp [q, hz, exteriorSquarefreeTop]
      rw [A.idealGauss_top σ hS (q v) ht (ρ v) (hρ v) 2]
      simp [← show e v = idealPrimeExponent v.val.asIdeal c.val.val from rfl, hz]
    · simp only [← show e v = idealPrimeExponent v.val.asIdeal c.val.val from rfl, ho,
        pow_one]
      simp only [q, ρ, ho, one_ne_zero, ↓reduceIte]
  · apply Finset.prod_congr rfl
    intro v _
    apply Finset.prod_congr rfl
    intro w _
    rcases he v with hz | ho
    · have ht : (q v).val = ⊤ := by simp [q, hz, exteriorSquarefreeTop]
      unfold assemblyPhase SArithmeticData.sexticResidue
      rw [A.residueValue_top A.sexticResidueFamily _ ht]
      simp [← show e v = idealPrimeExponent v.val.asIdeal c.val.val from rfl, hz]
    rcases he w with hz | ho'
    · unfold assemblyPhase SArithmeticData.sexticResidue SArithmeticData.residueValue
      simp [ρ, hz, ← show e w = idealPrimeExponent w.val.asIdeal c.val.val from rfl]
    · simp [assemblyPhase, q, ρ, ho, ho',
        ← show e v = idealPrimeExponent v.val.asIdeal c.val.val from rfl,
        ← show e w = idealPrimeExponent w.val.asIdeal c.val.val from rfl]

end
end DedekindZetaZeroFree.GaussProductCancellation

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.GaussProductCancellation
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem prime_product_replacement
    (A : SArithmeticData F) (hCl : Subsingleton (ClassGroup A.R)) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (G : A.GaussCorrectionOutput σ η hS)
    (D : ComparisonPoissonCoefficientData F A)
    (hCompatible : GeneratorInvariance.HasCompatibleCharacters A D)
    (hGeneratorAllowed : ∀ I : A.Exterior, ∃ a : Fˣ,
      (a : F) = (D.generator I : F) ∧ A.IsAllowed G.B a)
    (c : ExteriorSquarefreeIdeal A.cS) (n s r : A.Exterior) (u : A.R)
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal)
    (π : P → A.R) (hπ : ∀ v : P, A.Generates (p v) (π v))
    (aπ : P → Fˣ) (haπ : ∀ v : P, (aπ v : F) = (π v : F))
    (hπAllowed : ∀ v : P, A.IsAllowed G.B (aπ v))
    (hSupport : ∀ I ∈ ({c.val, n, s, r} : Finset A.Exterior),
      I.val = ∏ v : P, v.val.asIdeal ^ idealPrimeExponent v.val.asIdeal I.val) :
    comparisonPoissonFiniteCoefficient F A D c n s (u * D.generator r ^ 6) =
      GeneratorInvariance.coefficient A D
        (∏ v : P, π v ^ idealPrimeExponent v.val.asIdeal s.val)
        (∏ v : P, π v ^ (idealPrimeExponent v.val.asIdeal c.val.val +
          3 * idealPrimeExponent v.val.asIdeal n.val))
        (u * (∏ v : P, π v ^ idealPrimeExponent v.val.asIdeal r.val) ^ 6)
        (Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (hπ v).1))
        (Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (hπ v).1)) := by
  let g : A.Exterior → A.R := fun I =>
    ∏ v : P, π v ^ idealPrimeExponent v.val.asIdeal I.val
  let ag : A.Exterior → Fˣ := fun I =>
    ∏ v : P, aπ v ^ idealPrimeExponent v.val.asIdeal I.val
  have hg (I : A.Exterior) (hI : I ∈ ({c.val, n, s, r} : Finset A.Exterior)) :
      A.Generates I (g I) := by
    refine ⟨Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (hπ v).1), ?_⟩
    dsimp only [g]
    rw [← Ideal.prod_span_singleton]
    simp_rw [← Ideal.span_singleton_pow, (hπ _).2]
    change (∏ v : P, Ideal.map (algebraMap (𝓞 F) A.R) (p v).val ^
      idealPrimeExponent v.val.asIdeal I.val) =
        Ideal.map (algebraMap (𝓞 F) A.R) I.val
    simp_rw [hp]
    simp only [← Ideal.map_pow]
    calc
      _ = Ideal.map (algebraMap (𝓞 F) A.R)
          (∏ v : P, v.val.asIdeal ^ idealPrimeExponent v.val.asIdeal I.val) :=
        (map_prod (Ideal.mapHom (algebraMap (𝓞 F) A.R)) _ _).symm
      _ = _ := congrArg (Ideal.map (algebraMap (𝓞 F) A.R)) (hSupport I hI).symm
  have hag (I : A.Exterior) : (ag I : F) = (g I : F) := by
    change (Units.coeHom F) (∏ v : P, aπ v ^ idealPrimeExponent v.val.asIdeal I.val) =
      A.R.subtype (∏ v : P, π v ^ idealPrimeExponent v.val.asIdeal I.val)
    simp only [map_prod, map_pow, Units.coeHom_apply]
    exact Finset.prod_congr rfl (fun v _ => congrArg (fun x : F => x ^
      idealPrimeExponent v.val.asIdeal I.val) (haπ v))
  have halg (I : A.Exterior) : A.IsAllowed G.B (ag I) := by
    change A.sClass (∏ v : P, aπ v ^ idealPrimeExponent v.val.asIdeal I.val) ∈ G.B
    rw [map_prod]
    apply _root_.prod_mem
    intro v _
    rw [map_pow]
    exact G.B.pow_mem (hπAllowed v) _
  obtain ⟨ac, hac, halc⟩ := hGeneratorAllowed c.val
  obtain ⟨an, han, haln⟩ := hGeneratorAllowed n
  obtain ⟨as_, has, hals⟩ := hGeneratorAllowed s
  obtain ⟨ar, har, halr⟩ := hGeneratorAllowed r
  have hc := hg c.val (by simp)
  have hn := hg n (by simp)
  have hs := hg s (by simp)
  have hr := hg r (by simp)
  have he := GeneratorInvariance.coefficient_allowed_generator_replacement A D
    hCompatible hCl G.H G.B G.B_complement c.val n s r
    (D.generator c.val) (D.generator n) (D.generator s) (D.generator r)
    (g c.val) (g n) (g s) (g r) u
    (D.generates c.val) (D.generates n) (D.generates s) (D.generates r)
    hc hn hs hr ac an as_ ar (ag c.val) (ag n) (ag s) (ag r)
    hac han has har (hag c.val) (hag n) (hag s) (hag r)
    ⟨halc, haln, hals, halr⟩ ⟨halg c.val, halg n, halg s, halg r⟩
  have hmod : g c.val * g n ^ 3 =
      ∏ v : P, π v ^ (idealPrimeExponent v.val.asIdeal c.val.val +
        3 * idealPrimeExponent v.val.asIdeal n.val) := by
    dsimp only [g]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    rw [pow_add, Nat.mul_comm 3, pow_mul]
  rw [← GeneratorInvariance.coefficient_eq_comparison]
  simpa only [hmod, g] using he.symm

end
end DedekindZetaZeroFree.GaussProductCancellation

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.GlobalPairCancel
noncomputable section
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

def principalCharacter (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (a : A.R) (ha : A.Generates I a) :
    MulChar (FiniteTransform.Residue A.R.toSubring a) ℂ :=
  GeneratorInvariance.transportCharacter _ _ ha.2.symm
    (A.sexticResiduePowerChar σ I 1)

def HasArithmeticRecipes (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (D : ComparisonPoissonCoefficientData F A) : Prop :=
  (∀ I : A.Exterior, ∃ a : Fˣ,
    (a : F) = (D.generator I : F) ∧ A.IsAllowed B a) ∧
  (∀ (I : A.Exterior) (a : A.R) (ha : A.Generates I a),
    D.character a = principalCharacter A σ I a ha) ∧
  (∀ x : F, D.additiveCharacter x = (A.fieldTraceCharacter x : ℂ)) ∧
  (∀ c : ExteriorSquarefreeIdeal A.cS,
    D.gammaTwo c = A.idealGauss σ hS c.val (D.generator c.val)
      (D.generates c.val) 2)

theorem principalCharacter_pow_six (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (a : A.R) (ha : A.Generates I a) :
    principalCharacter A σ I a ha ^ 6 = 1 := by
  have hχ : A.sexticResiduePowerChar σ I 1 ^ 6 = 1 := by
    apply MulChar.ext
    intro x
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    change (MulChar.ofUnitHom
      ((Units.map σ.toMonoidHom).comp (A.sexticResidueFamily I)) ^
        SArithmeticData.sexticExponent 1) (x : A.R ⧸ A.extendIdeal I) ^ 6 = 1
    rw [show SArithmeticData.sexticExponent 1 = 1 by decide, pow_one,
      MulChar.ofUnitHom_coe]
    change (σ (((A.sexticResidueFamily I) x : F))) ^ 6 = 1
    rw [← map_pow]
    have hh := congrArg (fun z : Fˣ => (z : F))
      (A.sexticResidueFamily_normalized.1 I x)
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at hh
    rw [hh, map_one]
  have transport : ∀ (J K : Ideal A.R) (h : J = K)
      (χ : MulChar (A.R ⧸ J) ℂ), χ ^ 6 = 1 →
      GeneratorInvariance.transportCharacter J K h χ ^ 6 = 1 := by
    intro J K h χ hχ
    subst K
    exact hχ
  exact transport _ _ ha.2.symm _ hχ

theorem HasArithmeticRecipes.compatible (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : HasArithmeticRecipes A σ hS B D) :
    GeneratorInvariance.HasCompatibleCharacters A D := by
  have hex : ∀ (a : A.R) (ha : a ≠ 0), ∃ I : A.Exterior, A.Generates I a := by
    intro a ha
    refine ⟨A.exteriorIdealEquiv.symm ⟨Ideal.span {a}, by simpa using ha⟩,
      ha, ?_⟩
    rw [← A.exteriorIdealEquiv_apply]
    exact (congrArg Subtype.val (A.exteriorIdealEquiv.apply_symm_apply
      ⟨Ideal.span {a}, by simpa using ha⟩)).symm
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hD.2.2.1]
    exact congrArg (fun z : Circle => (z : ℂ)) (A.eS_integer hS x)
  · intro a ha
    obtain ⟨I, hI⟩ := hex a ha
    rw [hD.2.1 I a hI]
    exact principalCharacter_pow_six A σ I a hI
  · intro a b ha hb hab
    obtain ⟨I, hI⟩ := hex a ha
    have hJ : A.Generates I b := ⟨hb, hab.symm.trans hI.2⟩
    rw [hD.2.1 I a hI, hD.2.1 I b hJ]
    have ht : ∀ (J K L : Ideal A.R) (hJK : J = K) (hKL : K = L)
        (hJL : J = L) (χ : MulChar (A.R ⧸ J) ℂ),
        GeneratorInvariance.transportCharacter J L hJL χ =
          GeneratorInvariance.transportCharacter K L hKL
            (GeneratorInvariance.transportCharacter J K hJK χ) := by
      intro J K L hJK hKL hJL χ
      subst K
      subst L
      rfl
    exact ht _ _ _ hI.2.symm hab hJ.2.symm _

theorem HasArithmeticRecipes.coefficient_eq_crt
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (B : Subgroup A.V) (D : ComparisonPoissonCoefficientData F A)
    (hD : HasArithmeticRecipes A σ hS B D)
    (C : A.GeneralArithmeticContext σ η hS)
    (Is Ia : A.Exterior) (s a h : A.R)
    (hs : A.Generates Is s) (ha : A.Generates Ia a) :
    GeneratorInvariance.coefficient A D s a h hs.1 ha.1 =
      MaskedQuotientCRT.coefficient C Is Ia s a h hs ha := by
  unfold GeneratorInvariance.coefficient MaskedQuotientCRT.coefficient
  rw [hD.2.1 Is s hs, hD.2.1 Ia a ha]
  have he : D.additiveCharacter = Circle.coeHom.compAddChar A.fieldTraceCharacter := by
    ext x
    exact hD.2.2.1 x
  rw [he]
  congr 1 <;> exact Subsingleton.elim _ _

theorem HasArithmeticRecipes.coefficient_prime_power_crt
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (B : Subgroup A.V) (D : ComparisonPoissonCoefficientData F A)
    (hD : HasArithmeticRecipes A σ hS B D)
    (C : A.GeneralArithmeticContext σ η hS)
    (Is Ia Ih : A.Exterior) (s a h : A.R)
    (hs : A.Generates Is s) (ha : A.Generates Ia a) (hh : A.Generates Ih h)
    (hsAllowed : A.IsAllowed C.correction.B
      (Units.mk0 (s : F) (by exact_mod_cast hs.1)))
    (haAllowed : A.IsAllowed C.correction.B
      (Units.mk0 (a : F) (by exact_mod_cast ha.1)))
    (P : Finset (LocalFiniteSums.ExteriorPrime A))
    (hSupportS : ∀ p, MaskedQuotientCRT.primeExponent p Is ≠ 0 → p ∈ P)
    (hSupportA : ∀ p, MaskedQuotientCRT.primeExponent p Ia ≠ 0 → p ∈ P)
    (hSupportH : ∀ p, MaskedQuotientCRT.primeExponent p Ih ≠ 0 → p ∈ P) :
    GeneratorInvariance.coefficient A D s a h hs.1 ha.1 =
      ∏ p ∈ P, CompatiblePrimeRawLocal.R C p
        (MaskedQuotientCRT.primeExponent p Ia) (MaskedQuotientCRT.primeExponent p Is)
        (MaskedQuotientCRT.primeExponent p Ih)
        (MaskedQuotientCRT.localUnitPart C p Is s hs)
        (MaskedQuotientCRT.localUnitPart C p Ia a ha)
        (MaskedQuotientCRT.localUnitPart C p Ih h hh) := by
  rw [hD.coefficient_eq_crt A σ η hS B D C Is Ia s a h hs ha]
  exact MaskedQuotientCRT.full_prime_power_crt C Is Ia Ih s a h hs ha hh
    hsAllowed haAllowed P hSupportS hSupportA hSupportH

def primePowerSum (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (π : A.R) (hπ : π ≠ 0) (t k J : ℕ) : ℂ :=
  GeneratorInvariance.coefficient A D (π ^ k) (π ^ t) (π ^ J)
    (pow_ne_zero k hπ) (pow_ne_zero t hπ)

def frequencyTheta (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : A.Exterior) (uPrimeFree : A.R) : ℂ :=
  σ (A.sexticResidue p uPrimeFree)

theorem frequencyTheta_unit (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : A.Exterior) (x : A.R)
    (hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal p) x)) :
    frequencyTheta A σ p x ≠ 0 ∧ frequencyTheta A σ p x ^ 6 = 1 := by
  let v := hx.unit
  have hv : (v : A.R ⧸ A.extendIdeal p) = Ideal.Quotient.mk (A.extendIdeal p) x :=
    hx.unit_spec
  have hroot := A.sexticResidueFamily_normalized.1 p v
  have hval : A.sexticResidue p x = (A.sexticResidueFamily p v : F) := by
    unfold SArithmeticData.sexticResidue SArithmeticData.residueValue
    rw [← hv, MulChar.ofUnitHom_coe]
  have hpow : frequencyTheta A σ p x ^ 6 = 1 := by
    unfold frequencyTheta
    rw [hval, ← map_pow]
    have hh := congrArg (fun z : Fˣ => (z : F)) hroot
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at hh
    rw [hh, map_one]
  exact ⟨fun hz => by simpa [hz] using hpow, hpow⟩

theorem frequencyTheta_mul (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : A.Exterior) (x y : A.R) :
    frequencyTheta A σ p (x * y) =
      frequencyTheta A σ p x * frequencyTheta A σ p y := by
  unfold frequencyTheta SArithmeticData.sexticResidue SArithmeticData.residueValue
  rw [map_mul, map_mul, map_mul]

theorem actual_pair_phase_cancel
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (G : A.GaussCorrectionOutput σ η hS)
    (I J : A.Exterior) (a b : A.R) (ha : A.Generates I a) (hb : A.Generates J b)
    (ua ub : Fˣ) (hua : (ua : F) = (a : F)) (hub : (ub : F) = (b : F))
    (hBa : A.IsAllowed G.B ua) (hBb : A.IsAllowed G.B ub)
    (hcop : I.val ⊔ J.val = ⊤) (e₁ e₂ l₁ l₂ k₁ k₂ : ℕ) :
    let t₁ := e₁ + 3 * l₁
    let t₂ := e₂ + 3 * l₂
    σ (A.sexticResidue I b) ^ (4 * e₁ * e₂) *
      (σ (A.sexticResidue I b) ^
          ((t₁ : ℤ) * k₂ + ((t₁ : ℤ) - k₁) * t₂) *
        σ (A.sexticResidue J a) ^
          ((t₂ : ℤ) * k₁ + ((t₂ : ℤ) - k₂) * t₁)) = 1 := by
  have hrec := (ArithmeticContext.actual_hilbert_sextic_reciprocity
    A G.H G.B G.H_actual G.B_complement).1
    I J a b ua ub ha hb hua hub hBa hBb hcop
  have hcopR : IsCoprime a b := by
    apply (Ideal.sup_eq_top_iff_isCoprime a b).mp
    rw [ha.2, hb.2]
    change Ideal.map (algebraMap (𝓞 F) A.R) I.val ⊔
      Ideal.map (algebraMap (𝓞 F) A.R) J.val = ⊤
    rw [← Ideal.map_sup, hcop, Ideal.map_top]
  have hbu : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) b) := by
    obtain ⟨r, s, hrs⟩ := hcopR
    have haz : Ideal.Quotient.mk (A.extendIdeal I) a = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [← ha.2]
      exact Ideal.subset_span (Set.mem_singleton a)
    apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk (A.extendIdeal I) s)
    have hh := congrArg (Ideal.Quotient.mk (A.extendIdeal I)) hrs
    simpa only [RingHom.map_add, RingHom.map_mul, RingHom.map_one, haz, zero_mul, zero_add, mul_comm] using hh
  have hroot := (frequencyTheta_unit A σ I b hbu).2
  dsimp only
  rw [SexticPairwiseExponent.raw_phase_cancel _ _ (congrArg σ hrec) hroot]
  rw [← pow_add, show 4 * e₁ * e₂ + 2 * (e₁ + 3 * l₁) * (e₂ + 3 * l₂) =
      6 * (e₁ * e₂ + e₁ * l₂ + e₂ * l₁ + 3 * l₁ * l₂) by
        have hh := SexticPairwiseExponent.exponent e₁ e₂ l₁ l₂
        omega, pow_mul]
  change (frequencyTheta A σ I b ^ 6) ^ _ = 1
  rw [hroot, one_pow]

theorem actual_cross_prime_product_cancel
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] [LocallyFiniteOrderBot ι]
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (G : A.GaussCorrectionOutput σ η hS)
    (p : ι → A.Exterior) (π : ι → A.R)
    (hπ : ∀ v, A.Generates (p v) (π v))
    (aπ : ι → Fˣ) (haπ : ∀ v, (aπ v : F) = (π v : F))
    (hπAllowed : ∀ v, A.IsAllowed G.B (aπ v))
    (hcop : ∀ v w, v ≠ w → (p v).val ⊔ (p w).val = ⊤)
    (e l k : ι → ℕ) :
    (∏ v, ∏ w ∈ Finset.Ioi v,
      σ (A.sexticResidue (p v) (π w)) ^ (4 * e v * e w)) *
    (∏ v, ∏ w ∈ ({v}ᶜ : Finset ι),
      σ (A.sexticResidue (p v) (π w)) ^
        (((e v + 3 * l v : ℕ) : ℤ) * k w +
          (((e v + 3 * l v : ℕ) : ℤ) - k v) * (e w + 3 * l w))) = 1 := by
  let raw : ι → ι → ℂ := fun v w =>
    σ (A.sexticResidue (p v) (π w)) ^
      (((e v + 3 * l v : ℕ) : ℤ) * k w +
        (((e v + 3 * l v : ℕ) : ℤ) - k v) * (e w + 3 * l w))
  change _ * (∏ v, ∏ w ∈ ({v}ᶜ : Finset ι), raw v w) = 1
  rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun v w => raw w v)]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro v _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro w hw
  have hvw : v ≠ w := ne_of_lt (Finset.mem_Ioi.mp hw)
  exact actual_pair_phase_cancel A σ η hS G (p v) (p w) (π v) (π w)
    (hπ v) (hπ w) (aπ v) (aπ w) (haπ v) (haπ w)
    (hπAllowed v) (hπAllowed w) (hcop v w hvw)
    (e v) (e w) (l v) (l w) (k v) (k w)

variable {ι : Type*}
 def productExterior (A : SArithmeticData F) (p : ι → A.Exterior)
    (T : Finset ι) : A.Exterior :=
  ⟨∏ v ∈ T, (p v).val, by
    refine ⟨Finset.prod_ne_zero_iff.mpr (fun v _ => (p v).property.1), ?_⟩
    exact Ideal.prod_sup_eq_top (fun v _ => (p v).property.2)⟩
private theorem productExterior_generates (A : SArithmeticData F) (p : ι → A.Exterior)
    (π : ι → A.R) (hπ : ∀ v, A.Generates (p v) (π v)) (T : Finset ι) :
    A.Generates (productExterior A p T) (∏ v ∈ T, π v) := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun v _ => (hπ v).1), ?_⟩
  rw [← Ideal.prod_span_singleton]
  simp_rw [(hπ _).2]
  change (∏ v ∈ T, A.extendIdeal (p v)) = _
  simp only [SArithmeticData.extendIdeal, productExterior]
  exact (map_prod (Ideal.mapHom (algebraMap (𝓞 F) A.R)) _ _).symm
private theorem frequencyTheta_modulus_prod (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ι → A.Exterior) (T : Finset ι) (x : A.R) :
    frequencyTheta A σ (productExterior A p T) x =
      ∏ v ∈ T, frequencyTheta A σ (p v) x := by
  induction T using Finset.induction_on with
  | empty =>
    unfold frequencyTheta SArithmeticData.sexticResidue
    rw [A.residueValue_top A.sexticResidueFamily _ (by simp [productExterior])]
    simp
  | @insert a T ha ih =>
    have hh : (productExterior A p (insert a T)).val =
        (p a).val * (productExterior A p T).val := by
      simp [productExterior, Finset.prod_insert, ha]
    change σ (A.residueValue A.sexticResidueFamily _ x) = _
    rw [A.sexticResidueFamily_normalized.2.2 (p a) (productExterior A p T) _ hh x,
      map_mul]
    change frequencyTheta A σ (p a) x * frequencyTheta A σ (productExterior A p T) x = _
    rw [ih, Finset.prod_insert ha]

theorem idealGauss_finite_support_crt (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (p : ι → A.Exterior)
    (π : ι → A.R) (hπ : ∀ v, A.Generates (p v) (π v)) (T : Finset ι)
    (hSquare : Squarefree (∏ v ∈ T, (p v).val))
    (hcop : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → (p v).val ⊔ (p w).val = ⊤)
    (I : A.Exterior) (hI : I.val = ∏ v ∈ T, (p v).val)
    (hgen : A.Generates I (∏ v ∈ T, π v)) :
    A.idealGauss σ hS I (∏ v ∈ T, π v) hgen 2 =
      (∏ v ∈ T, A.idealGauss σ hS (p v) (π v) (hπ v) 2) *
      (∏ v ∈ T, frequencyTheta A σ (p v) (∏ w ∈ T.erase v, π w) ^ 2) := by
  have hIE : I = productExterior A p T := Subtype.ext hI
  subst I
  clear hI
  induction T using Finset.induction_on with
  | empty =>
    have ht : (productExterior A p ∅).val = ⊤ := by simp [productExterior]
    simpa using A.idealGauss_top σ hS (productExterior A p ∅) ht _ hgen 2
  | @insert a T ha ih =>
    have hPa : Squarefree (p a).val := hSquare.squarefree_of_dvd
      (by simp only [Finset.prod_insert ha]; exact dvd_mul_right _ _)
    have hPT : Squarefree (∏ v ∈ T, (p v).val) := hSquare.squarefree_of_dvd
      (by simp only [Finset.prod_insert ha]; exact dvd_mul_left _ _)
    have hcopT : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → (p v).val ⊔ (p w).val = ⊤ :=
      fun v hv w hw => hcop v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw)
    have hcopA : (p a).val ⊔ (productExterior A p T).val = ⊤ := by
      apply Ideal.sup_prod_eq_top
      intro v hv
      exact hcop a (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem hv)
        (fun he => ha (he ▸ hv))
    have hmul : (productExterior A p (insert a T)).val =
        (p a).val * (productExterior A p T).val := by
      simp [productExterior, Finset.prod_insert ha]
    have hgenT := productExterior_generates A p π hπ T
    have hgenAT : A.Generates (productExterior A p (insert a T))
        (π a * ∏ v ∈ T, π v) := by simpa only [Finset.prod_insert ha] using hgen
    have hcrt := A.idealGauss_squarefree_crt σ hS (p a) (productExterior A p T)
      (productExterior A p (insert a T)) hPa hPT hcopA hmul (π a) _ (hπ a) hgenT hgenAT 2
    norm_num [SArithmeticData.sexticExponent] at hcrt
    have hi := ih hPT hcopT hgenT
    have hexpand :
        (∏ v ∈ insert a T, frequencyTheta A σ (p v) (∏ w ∈ (insert a T).erase v, π w) ^ 2) =
        frequencyTheta A σ (p a) (∏ w ∈ T, π w) ^ 2 *
          ((∏ v ∈ T, frequencyTheta A σ (p v) (π a) ^ 2) *
            (∏ v ∈ T, frequencyTheta A σ (p v) (∏ w ∈ T.erase v, π w) ^ 2)) := by
      rw [Finset.prod_insert ha]
      simp only [Finset.erase_insert ha]
      congr 1
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v hv
      have hva : v ≠ a := fun he => ha (he ▸ hv)
      rw [Finset.erase_insert_of_ne hva.symm, Finset.prod_insert (fun hh => ha (Finset.mem_of_mem_erase hh)),
        frequencyTheta_mul, mul_pow]
    rw [hexpand]
    simp only [Finset.prod_insert ha]
    rw [hcrt, hi]
    change frequencyTheta A σ (p a) (∏ v ∈ T, π v) ^ 2 *
      frequencyTheta A σ (productExterior A p T) (π a) ^ 2 * _ * _ = _
    rw [frequencyTheta_modulus_prod]
    simp only [Finset.prod_pow]
    ring

theorem global_pair_cancel
    (A : SArithmeticData F) (hCl : Subsingleton (ClassGroup A.R)) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (G : A.GaussCorrectionOutput σ η hS)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : HasArithmeticRecipes A σ hS G.B D)
    (c : ExteriorSquarefreeIdeal A.cS) (n s r Iu : A.Exterior)
    (u : A.R) (hu : A.Generates Iu u)
    (au : Fˣ) (hau : (au : F) = (u : F)) (huAllowed : A.IsAllowed G.B au)
    (huSixthFree : ∀ v : HeightOneSpectrum (𝓞 F),
      idealPrimeExponent v.asIdeal Iu.val ≤ 5)
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal)
    (π : P → A.R) (hπ : ∀ v : P, A.Generates (p v) (π v))
    (aπ : P → Fˣ) (haπ : ∀ v : P, (aπ v : F) = (π v : F))
    (hπAllowed : ∀ v : P, A.IsAllowed G.B (aπ v))
    (hSupport : ∀ I ∈ ({c.val, n, s, r, Iu} : Finset A.Exterior),
      I.val = ∏ v : P, v.val.asIdeal ^ idealPrimeExponent v.val.asIdeal I.val)
    (uPrimeFree : P → A.R)
    (hPrimeFree : ∀ v : P,
      u = π v ^ idealPrimeExponent v.val.asIdeal Iu.val * uPrimeFree v)
    (hPrimeUnit : ∀ v : P,
      IsUnit (Ideal.Quotient.mk (A.extendIdeal (p v)) (uPrimeFree v))) :
    (∀ v : P, frequencyTheta A σ (p v) (uPrimeFree v) ≠ 0 ∧
      frequencyTheta A σ (p v) (uPrimeFree v) ^ 6 = 1) ∧
    D.gammaTwo c * comparisonPoissonFiniteCoefficient F A D c n s
        (u * D.generator r ^ 6) =
      ∏ v : P,
        let e := idealPrimeExponent v.val.asIdeal c.val.val
        let l := idealPrimeExponent v.val.asIdeal n.val
        let t := e + 3 * l
        let k := idealPrimeExponent v.val.asIdeal s.val
        let j := idealPrimeExponent v.val.asIdeal Iu.val
        let m := idealPrimeExponent v.val.asIdeal r.val
        A.idealGauss σ hS (p v) (π v) (hπ v) 2 ^ e *
          frequencyTheta A σ (p v) (uPrimeFree v) ^ ((k : ℤ) - (t : ℤ)) *
          primePowerSum A D (π v) (hπ v).1 t k (j + 6 * m) := by
  refine ⟨fun v => frequencyTheta_unit A σ (p v) (uPrimeFree v) (hPrimeUnit v), ?_⟩
  classical

  letI : LinearOrder P := LinearOrder.lift' (Fintype.equivFin P)
    (Fintype.equivFin P).injective
  letI : LocallyFiniteOrderTop P := LocallyFiniteOrderTop.ofIci P
    (fun v => Finset.univ.filter (fun w => v ≤ w)) (by simp)
  letI : LocallyFiniteOrderBot P := LocallyFiniteOrderBot.ofIic P
    (fun v => Finset.univ.filter (fun w => w ≤ v)) (by simp)
  have hReplace := GaussProductCancellation.prime_product_replacement
    A hCl σ η hS G D (hD.compatible A σ hS G.B D) hD.1 c n s r u
    P p hp π hπ aπ haπ hπAllowed (by
      intro I hI
      apply hSupport I
      simp only [Finset.mem_insert, Finset.mem_singleton] at hI ⊢
      rcases hI with hI | hI | hI | hI <;> simp [hI])
  have hRaw := GaussProductCancellation.masked_product_assembly A σ η hS G D
    hD.2.1 hD.2.2.1 c.val n s r Iu u hu P p hp π hπ aπ haπ hπAllowed
    hSupport uPrimeFree hPrimeFree hPrimeUnit
  obtain ⟨ac, hac, hcAllowed⟩ := hD.1 c.val
  have hGauss := GaussProductCancellation.gauss_product_assembly
    A hCl σ η hS G c (D.generator c.val) (D.generates c.val)
    ac hac hcAllowed P p hp π hπ aπ haπ hπAllowed
    (hSupport c.val (by simp))
  have hcop : ∀ v w : P, v ≠ w → (p v).val ⊔ (p w).val = ⊤ := by
    intro v w hvw
    rw [hp v, hp w]
    exact Ideal.isCoprime_iff_sup_eq.mp
      (HeightOneSpectrum.isCoprime_of_ne v.val w.val
        (fun h => hvw (Subtype.ext h)))
  have hCancel := actual_cross_prime_product_cancel A σ η hS G p π hπ
    aπ haπ hπAllowed hcop
    (fun v => idealPrimeExponent v.val.asIdeal c.val.val)
    (fun v => idealPrimeExponent v.val.asIdeal n.val)
    (fun v => idealPrimeExponent v.val.asIdeal s.val)
  rw [hD.2.2.2 c, hGauss, hReplace, hRaw]
  dsimp only at hCancel ⊢
  simp only [frequencyTheta, primePowerSum]
  rw [mul_mul_mul_comm]
  have hCancel' :
      (∏ v : P, ∏ w ∈ Finset.Ioi v,
        σ (A.sexticResidue (p v) (π w)) ^
          (4 * idealPrimeExponent v.val.asIdeal c.val.val *
            idealPrimeExponent w.val.asIdeal c.val.val)) *
      (∏ v : P, ∏ w ∈ ({v}ᶜ : Finset P),
        σ (A.sexticResidue (p v) (π w)) ^
          (((idealPrimeExponent v.val.asIdeal c.val.val +
              3 * idealPrimeExponent v.val.asIdeal n.val : ℕ) : ℤ) *
              idealPrimeExponent w.val.asIdeal s.val +
            (((idealPrimeExponent v.val.asIdeal c.val.val +
                3 * idealPrimeExponent v.val.asIdeal n.val : ℕ) : ℤ) -
                idealPrimeExponent v.val.asIdeal s.val) *
              (idealPrimeExponent w.val.asIdeal c.val.val +
                3 * idealPrimeExponent w.val.asIdeal n.val))) = 1 := by
    convert hCancel using 1
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    apply Finset.prod_congr
    · ext w
      simp only [Finset.mem_compl, Finset.mem_singleton]
    · intro w _
      rfl
  rw [hCancel', mul_one, ← Finset.prod_mul_distrib]
  simp only [mul_assoc]

end
end DedekindZetaZeroFree.GlobalPairCancel

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.WeightedCoefficients
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.WeightedFiniteCoefficient
noncomputable section
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

abbrev ExteriorPrime (A : SArithmeticData F) :=
  {p : HeightOneSpectrum (𝓞 F) // p.asIdeal ⊔ A.cS = ⊤}

def primeIdeal (A : SArithmeticData F) (p : ExteriorPrime A) : A.Exterior :=
  ⟨p.val.asIdeal, p.val.ne_bot, p.property⟩

def fieldUnit (A : SArithmeticData F) (a : A.R) (ha : a ≠ 0) : Fˣ :=
  Units.mk0 (a : F) (by exact_mod_cast ha)

structure ArithmeticCompatibility (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (G : A.GaussCorrectionOutput σ η hS) : Prop where
  generator_allowed : ∀ I : A.Exterior,
    A.IsAllowed G.B (fieldUnit A (D.generator I) (D.generates I).1)
  additive_recipe : ∀ x : F,
    D.additiveCharacter x = (A.fieldTraceCharacter x : ℂ)
  character_recipe : ∀ (I : A.Exterior) (a : A.R) (ha : A.Generates I a),
    D.character a = GeneratorInvariance.transportCharacter _ _ ha.2.symm
      (A.sexticResiduePowerChar σ I 1)
  gammaTwo_recipe : ∀ c : ExteriorSquarefreeIdeal A.cS,
    D.gammaTwo c = A.idealGauss σ hS c.val (D.generator c.val) (D.generates c.val) 2
  theta_recipe : ∀ (a : A.R) (ha : a ≠ 0),
    D.theta a =
      (A.correctionLS G.Λ G.G G.η_id (A.diagonal (fieldUnit A a ha)) : ℂ)

namespace Proof
open UniqueFactorizationMonoid

theorem support_factor (A : SArithmeticData F) (I : A.Exterior)
    (P : Finset (ExteriorPrime A))
    (hP : ∀ p : ExteriorPrime A, p ∉ P → idealPrimeExponent p.val.asIdeal I.val = 0) :
    I.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val := by
  let Q := P.image (fun p => p.val.asIdeal)
  have hsub : idealPrimeSupport I.val ⊆ Q := by
    intro p hp
    have hp' : p ∈ normalizedFactors I.val := Multiset.mem_toFinset.mp hp
    have hprime := prime_of_normalized_factor p hp'
    let v : HeightOneSpectrum (𝓞 F) := ⟨p, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
    have hv : p ⊔ A.cS = ⊤ := by
      apply top_unique
      rw [← I.property.2]
      exact sup_le_sup_right (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hp')) _
    let ep : ExteriorPrime A := ⟨v, hv⟩
    have hep : ep ∈ P := by
      by_contra hn
      have hz := hP ep hn
      exact Multiset.count_ne_zero.mpr hp' hz
    exact Finset.mem_image.mpr ⟨ep, hep, rfl⟩
  have hq : I.val = ∏ p ∈ Q, p ^ idealPrimeExponent p I.val := by
    calc
      I.val = ∏ p ∈ idealPrimeSupport I.val, p ^ idealPrimeExponent p I.val :=
        ((Finset.prod_multiset_count (normalizedFactors I.val)).symm.trans
          (Ideal.prod_normalizedFactors_eq_self I.property.1)).symm
      _ = ∏ p ∈ Q, p ^ idealPrimeExponent p I.val := by
        apply Finset.prod_subset hsub
        intro p hp hpn
        rw [show idealPrimeExponent p I.val = 0 from Multiset.count_eq_zero.mpr
          (by simpa only [idealPrimeSupport, Multiset.mem_toFinset] using hpn), pow_zero]
  refine hq.trans ?_
  exact Finset.prod_image (f := fun p => p ^ idealPrimeExponent p I.val)
    (g := fun p : ExteriorPrime A => p.val.asIdeal) (fun a ha b hb hab => by
      apply Subtype.ext
      exact HeightOneSpectrum.asIdeal_injective hab)

theorem ls_mul (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle) (x y : A.G) :
    A.ideleSInverseProduct Φ (x * y) =
      A.ideleSInverseProduct Φ x * A.ideleSInverseProduct Φ y := by
  simp only [SArithmeticData.ideleSInverseProduct, Prod.fst_mul, Prod.snd_mul,
    Pi.mul_apply, map_mul, mul_inv, Finset.prod_mul_distrib]
  ac_rfl

def thetaHom (A : SArithmeticData F) (Φ : A.ArithmeticIdeleClasses →* Circle) : Fˣ →* ℂ :=
  Circle.coeHom.comp (({
    toFun := A.ideleSInverseProduct Φ
    map_one' := by simp [SArithmeticData.ideleSInverseProduct]
    map_mul' := ls_mul A Φ } : A.G →* Circle).comp A.diagonal)

theorem thetaHom_unit (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle)
    (hu : ∀ ε : A.U, A.ideleSInverseProduct Φ (A.diagonal ε.val) = 1)
    (v : A.Rˣ) : thetaHom A Φ (fieldUnit A (v : A.R) v.ne_zero) = 1 := by
  have he : fieldUnit A (v : A.R) v.ne_zero = (A.unitEquiv.symm v).val := by
    apply Units.ext
    rfl
  change (A.ideleSInverseProduct Φ (A.diagonal _) : ℂ) = 1
  rw [he, hu, Circle.coe_one]

theorem theta_associated (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle)
    (hu : ∀ ε : A.U, A.ideleSInverseProduct Φ (A.diagonal ε.val) = 1)
    (a b : A.R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Ideal.span {a} = Ideal.span {b}) :
    thetaHom A Φ (fieldUnit A a ha) = thetaHom A Φ (fieldUnit A b hb) := by
  obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hab
  have he : fieldUnit A b hb = fieldUnit A a ha * fieldUnit A (v : A.R) v.ne_zero := by
    apply Units.ext
    change (b : F) = (a : F) * (v : A.R)
    exact congrArg (fun t : A.R => (t : F)) hv.symm
  rw [he, map_mul, thetaHom_unit A Φ hu, mul_one]

theorem span_prod (A : SArithmeticData F) {ι : Type*} (P : Finset ι) (f : ι → A.R) :
    Ideal.span {∏ p ∈ P, f p} = ∏ p ∈ P, Ideal.span {f p} := by
  induction P using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_one, Ideal.one_eq_top]
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      ← Ideal.span_singleton_mul_span_singleton, ih]

theorem generator_prod_span (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (I : A.Exterior) (P : Finset (ExteriorPrime A))
    (hf : I.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val) :
    Ideal.span {D.generator I} = Ideal.span
      {∏ p ∈ P, D.generator (primeIdeal A p) ^ idealPrimeExponent p.val.asIdeal I.val} := by
  rw [(D.generates I).2, span_prod A]
  change Ideal.map (algebraMap (𝓞 F) A.R) I.val = _
  conv_lhs => rw [hf]
  rw [show Ideal.map (algebraMap (𝓞 F) A.R) = Ideal.mapHom (algebraMap (𝓞 F) A.R) from rfl,
    map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  change Ideal.map (algebraMap (𝓞 F) A.R) (p.val.asIdeal ^ _) = _
  rw [Ideal.map_pow, ← Ideal.span_singleton_pow, (D.generates (primeIdeal A p)).2]
  rfl

theorem fieldUnit_mul (A : SArithmeticData F) (a b : A.R) (ha : a ≠ 0) (hb : b ≠ 0) :
    fieldUnit A (a * b) (mul_ne_zero ha hb) = fieldUnit A a ha * fieldUnit A b hb := by
  apply Units.ext
  rfl

theorem fieldUnit_prod {ι : Type*} (A : SArithmeticData F) (P : Finset ι)
    (f : ι → A.R) (hf : ∀ p, f p ≠ 0) :
    fieldUnit A (∏ p ∈ P, f p) (Finset.prod_ne_zero_iff.mpr (fun p _ => hf p)) =
    ∏ p ∈ P, fieldUnit A (f p) (hf p) := by
  apply Units.ext
  change ((∏ p ∈ P, f p : A.R) : F) = _
  change ((∏ p ∈ P, f p : A.R) : F) =
    (Units.coeHom F) (∏ p ∈ P, fieldUnit A (f p) (hf p))
  rw [map_prod]
  simp [fieldUnit]

theorem theta_factor (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (G : A.GaussCorrectionOutput σ η hS) (hD : ArithmeticCompatibility A D σ η hS G)
    (I : A.Exterior) (P : Finset (ExteriorPrime A))
    (hf : I.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val) :
    D.theta (D.generator I) = ∏ p ∈ P,
      D.theta (D.generator (primeIdeal A p)) ^ idealPrimeExponent p.val.asIdeal I.val := by
  let Φ := A.correctionTheta G.Λ G.G G.η_id
  let π := fun p => D.generator (primeIdeal A p)
  let v := fun p : ExteriorPrime A => idealPrimeExponent p.val.asIdeal I.val
  have hn : ∀ p, π p ^ v p ≠ 0 := fun p => pow_ne_zero _ (D.generates _).1
  rw [hD.theta_recipe _ (D.generates I).1]
  change thetaHom A Φ (fieldUnit A (D.generator I) _) = _
  rw [theta_associated A Φ G.theta_unit _ _ (D.generates I).1
    (Finset.prod_ne_zero_iff.mpr (fun p _ => hn p)) (generator_prod_span A D I P hf),
    fieldUnit_prod A P _ hn, map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  have he : fieldUnit A (π p ^ v p) (hn p) = fieldUnit A (π p) (D.generates _).1 ^ v p := by
    apply Units.ext
    simp [fieldUnit]
  rw [he, map_pow, hD.theta_recipe _ (D.generates _).1]
  rfl

theorem norm_factor (A : SArithmeticData F) (I : A.Exterior) (P : Finset (ExteriorPrime A))
    (hf : I.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val) :
    A.exteriorNorm I = ∏ p ∈ P,
      A.exteriorNorm (primeIdeal A p) ^ idealPrimeExponent p.val.asIdeal I.val := by
  unfold SArithmeticData.exteriorNorm idealNorm
  conv_lhs => rw [hf]
  rw [map_prod]
  push_cast
  simp only [map_pow, Nat.cast_pow]
  rfl

theorem power_factor (A : SArithmeticData F) (I : A.Exterior) (P : Finset (ExteriorPrime A))
    (hf : I.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal I.val) (a : ℂ) :
    comparisonRealPower (A.exteriorNorm I) a = ∏ p ∈ P,
      comparisonRealPower (A.exteriorNorm (primeIdeal A p))
        ((idealPrimeExponent p.val.asIdeal I.val : ℂ) * a) := by
  rw [norm_factor A I P hf]
  unfold comparisonRealPower
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (ne_of_gt
    (lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ p.val.ne_bot))))]
  simp only [Real.log_pow, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro p hp
  congr 1
  ring

end Proof

end
end DedekindZetaZeroFree.WeightedFiniteCoefficient

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.SexticCharacterTable
section






namespace DedekindZetaZeroFree.FiniteGaussTable

variable {κ : Type*} [Field κ] [Fintype κ]

noncomputable def T (χ : MulChar κ ℂ) (ψ : AddChar κ ℂ)
    (a : ℕ) (y : κ) : ℂ :=
  ∑ x : κ, (χ ^ a) x * ψ (y * x)

noncomputable def tau (χ : MulChar κ ℂ) (ψ : AddChar κ ℂ) (a : ℕ) : ℂ :=
  T χ ψ a 1

theorem characterPower_mask (χ : MulChar κ ℂ) (a : ℕ) :
    (χ ^ a) (0 : κ) = 0 ∧ ∀ x : κ, x ≠ 0 → (χ ^ a) x = χ x ^ a := by
  constructor
  · exact MulChar.map_zero _
  · intro x hx
    simpa using χ.pow_apply_coe a (Units.mk0 x hx)

theorem T_zero (χ : MulChar κ ℂ) (ψ : AddChar κ ℂ)
    (hχ : orderOf χ = 6) (hψ : ψ ≠ 1) (a : ℕ) :
    T χ ψ a 0 = if 6 ∣ a then (Fintype.card κ : ℂ) - 1 else 0 := by
  classical
  have hp : χ ^ a = 1 ↔ 6 ∣ a := by
    rw [← orderOf_dvd_iff_pow_eq_one, hχ]
  simp only [T, zero_mul, AddChar.map_zero_eq_one, mul_one]
  split_ifs with ha
  · rw [hp.mpr ha, MulChar.sum_one_eq_card_units, Fintype.card_units]
    rw [Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos), Nat.cast_one]
  · exact MulChar.sum_eq_zero_of_ne_one (fun h => ha (hp.mp h))

theorem T_ne_zero (χ : MulChar κ ℂ) (ψ : AddChar κ ℂ)
    (hχ : orderOf χ = 6) (hψ : ψ ≠ 1) (a : ℕ) (y : κ) (hy : y ≠ 0) :
    T χ ψ a y = star (χ y) ^ a * tau χ ψ a := by
  classical
  have h := gaussSum_mulShift_eq (χ ^ a) ψ (Units.mk0 y hy)
  simpa [T, tau, gaussSum, AddChar.mulShift_apply,
    ← MulChar.star_apply', characterPower_mask χ a |>.2 y hy, star_pow] using h

theorem norm_tau_of_not_six_dvd (χ : MulChar κ ℂ) (ψ : AddChar κ ℂ)
    (hχ : orderOf χ = 6) (hψ : ψ ≠ 1) (a : ℕ) (ha : ¬6 ∣ a) :
    ‖tau χ ψ a‖ = Real.sqrt (Fintype.card κ) := by
  have hp : χ ^ a ≠ 1 := by
    intro h
    exact ha (hχ ▸ orderOf_dvd_of_pow_eq_one h)
  have h := gaussSum_mul_gaussSum_eq_card hp (AddChar.IsPrimitive.of_ne_one hψ)
  rw [← star_gaussSum_eq, Complex.star_def, Complex.mul_conj'] at h
  have hs : ‖tau χ ψ a‖ ^ 2 = (Fintype.card κ : ℝ) := by
    exact_mod_cast (show ‖tau χ ψ a‖ ^ 2 = (Fintype.card κ : ℂ) by
      simpa [tau, T, gaussSum] using h)
  exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hs.symm).symm

end DedekindZetaZeroFree.FiniteGaussTable

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.Sextic.LocalTable
section








open scoped NumberField Classical
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.CanonicalLocalGaussTable
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

instance primeResidueMaximal (p : ExteriorPrime A) :
    (A.extendIdeal (primeIdeal p)).IsMaximal := by
  letI : (primeIdeal p).val.IsMaximal := p.val.isPrime.isMaximal p.val.ne_bot
  letI := Ideal.Quotient.field (primeIdeal p).val
  exact Ideal.Quotient.maximal_of_isField _
    ((ArithGaussCRT.exteriorQuotientEquiv A (primeIdeal p)).symm.toMulEquiv.isField
      (Field.toIsField _))

local instance primeResidueField (p : ExteriorPrime A) :
    Field (A.R ⧸ A.extendIdeal (primeIdeal p)) := Ideal.Quotient.field _
local instance primeResidueFinite (p : ExteriorPrime A) :
    Finite (A.R ⧸ A.extendIdeal (primeIdeal p)) := A.exteriorResidue_finite _
local instance primeResidueFintype (p : ExteriorPrime A) :
    Fintype (A.R ⧸ A.extendIdeal (primeIdeal p)) := Fintype.ofFinite _

def depthOneEquiv (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) :
    Residue C p 1 ≃+* (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
  Ideal.quotEquivOfEq (by
    change Ideal.span {(generator C p ^ 1 : A.R)} = A.extendIdeal (primeIdeal p)
    simpa using (generator_generates C p).2)

def primeTrace (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) :
    AddChar (A.R ⧸ A.extendIdeal (primeIdeal p)) ℂ :=
  Circle.coeHom.compAddChar
    ((quotientTrace C p 1).compAddMonoidHom (depthOneEquiv C p).symm.toAddMonoidHom)

theorem primeTrace_ne_one (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) :
    primeTrace C p ≠ 1 := by
  have hx : (1 : Residue C p 1) ≠ 0 := by
    intro h
    have hh := congrArg (depthOneEquiv C p) h
    simpa using hh
  obtain ⟨y, hy⟩ := LocalFiniteSumCompatibility.quotientTrace_primitive C p 1 1 hx
  intro h
  apply hy
  have he := congrArg (fun f : AddChar (A.R ⧸ A.extendIdeal (primeIdeal p)) ℂ =>
    f (depthOneEquiv C p y)) h
  apply Circle.coe_injective
  change (quotientTrace C p 1 ((depthOneEquiv C p).symm (depthOneEquiv C p y)) : ℂ) = 1 at he
  simpa using he

theorem T_eq_finiteField (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (a : ℤ) (y : Residue C p 1) :
    T C p a y = FiniteGaussTable.T (chi (σ := σ) p) (primeTrace C p)
      (SArithmeticData.sexticExponent a) (depthOneEquiv C p y) := by
  have hr (x : Residue C p 1) : reduction C p 1 (by decide) x = depthOneEquiv C p x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  unfold T FiniteGaussTable.T
  apply Fintype.sum_equiv (depthOneEquiv C p).toEquiv
  intro x
  rw [LocalFiniteSumCompatibility.maskedPower_eq_reduction C p 1 (by decide), hr]
  congr 1
  change (quotientTrace C p 1 (y * x) : ℂ) =
    (quotientTrace C p 1 ((depthOneEquiv C p).symm
      (depthOneEquiv C p y * depthOneEquiv C p x)) : ℂ)
  rw [← map_mul, RingEquiv.symm_apply_apply]

private theorem exponent_dvd (a : ℤ) :
    (6 : ℕ) ∣ SArithmeticData.sexticExponent a ↔ (6 : ℤ) ∣ a := by
  have h₀ := Int.emod_nonneg a (by decide : (6 : ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 6)
  have he : SArithmeticData.sexticExponent a < 6 := by
    unfold SArithmeticData.sexticExponent
    omega
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt he]
  unfold SArithmeticData.sexticExponent
  rw [Int.toNat_eq_zero]
  constructor
  · intro h
    exact Int.dvd_of_emod_eq_zero (by omega)
  · intro h
    rw [Int.emod_eq_zero_of_dvd h]

private theorem prime_card (p : ExteriorPrime A) :
    (Fintype.card (A.R ⧸ A.extendIdeal (primeIdeal p)) : ℝ) = Q p := by
  rw [← Nat.card_eq_fintype_card, A.exteriorResidue_card]
  rfl

theorem T_zero (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (a : ℤ) :
    T C p a 0 = if (6 : ℤ) ∣ a then (Q p : ℂ) - 1 else 0 := by
  rw [T_eq_finiteField, map_zero, FiniteGaussTable.T_zero _ _
    (LocalFiniteSumCompatibility.chi_exact_order p) (primeTrace_ne_one C p)]
  have hc : (Fintype.card (A.R ⧸ A.extendIdeal (primeIdeal p)) : ℂ) = (Q p : ℂ) := by
    exact_mod_cast prime_card p
  simp only [exponent_dvd, hc]

theorem chi_unit_sixth (p : ExteriorPrime A)
    (x : A.R ⧸ A.extendIdeal (primeIdeal p)) (hx : IsUnit x) :
    chi (σ := σ) p x ^ 6 = 1 := by
  rw [← hx.unit_spec]
  unfold chi
  rw [SArithmeticData.sexticResiduePowerChar, show SArithmeticData.sexticExponent 1 = 1 by decide,
    pow_one, MulChar.ofUnitHom_coe]
  change σ ((A.sexticResidueFamily (primeIdeal p) hx.unit : Fˣ) : F) ^ 6 = 1
  rw [← map_pow]
  have h := congrArg (fun x : Fˣ => (x : F))
    (A.sexticResidueFamily_normalized.1 (primeIdeal p) hx.unit)
  simpa using congrArg σ h

theorem T_ne_zero (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
    (a : ℤ) (y : Residue C p 1) (hy : y ≠ 0) :
    T C p a y = (chi (σ := σ) p (depthOneEquiv C p y))⁻¹ ^ a * tau C p a := by
  have hy' : depthOneEquiv C p y ≠ 0 := by
    intro h
    apply hy
    exact (depthOneEquiv C p).injective (h.trans (map_zero _).symm)
  let u := Units.mk0 (depthOneEquiv C p y) hy'
  let v := (chi (σ := σ) p).toUnitHom u
  have hv : v ^ (6 : ℕ) = 1 := by
    apply Units.ext
    change (chi (σ := σ) p (depthOneEquiv C p y)) ^ 6 = 1
    exact
      chi_unit_sixth (σ := σ) p (depthOneEquiv C p y) (isUnit_iff_ne_zero.mpr hy')
  have hp : (chi (σ := σ) p (depthOneEquiv C p y))⁻¹ ^ SArithmeticData.sexticExponent a =
      (chi (σ := σ) p (depthOneEquiv C p y))⁻¹ ^ a := by
    have h := zpow_eq_zpow_emod' a (show (v⁻¹) ^ (6 : ℕ) = 1 by rw [inv_pow, hv, inv_one])
    have he : (SArithmeticData.sexticExponent a : ℤ) = a % 6 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    change v⁻¹ ^ a = v⁻¹ ^ (a % 6) at h
    rw [← he, zpow_natCast] at h
    have hh := congrArg (fun z : ℂˣ => (z : ℂ)) h
    simpa [v, u] using hh.symm
  rw [T_eq_finiteField, FiniteGaussTable.T_ne_zero _ _
    (LocalFiniteSumCompatibility.chi_exact_order p) (primeTrace_ne_one C p) _ _ hy',
    MulChar.star_apply', MulChar.inv_apply_eq_inv', hp]
  congr 1
  unfold tau FiniteGaussTable.tau
  rw [T_eq_finiteField, map_one]

theorem norm_tau_of_not_six_dvd (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (a : ℤ) (ha : ¬ (6 : ℤ) ∣ a) :
    ‖tau C p a‖ = Real.sqrt (Q p) := by
  unfold tau
  rw [T_eq_finiteField, map_one]
  change ‖FiniteGaussTable.tau (chi (σ := σ) p) (primeTrace C p)
    (SArithmeticData.sexticExponent a)‖ = Real.sqrt (Q p)
  rw [FiniteGaussTable.norm_tau_of_not_six_dvd _ _
    (LocalFiniteSumCompatibility.chi_exact_order p) (primeTrace_ne_one C p) _
    (fun h => ha ((exponent_dvd a).mp h)), prime_card]

theorem T_generator_power (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (a : ℤ) (n : ℕ) :
    T C p a (residueMap C p 1 (generator C p ^ n)) =
      if n = 0 then tau C p a
      else if (6 : ℤ) ∣ a then (Q p : ℂ) - 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [tau]
  · rw [if_neg hn]
    have hg : residueMap C p 1 (generator C p) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {generator C p ^ 1}) (generator C p) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      simpa using Ideal.subset_span (Set.mem_singleton (generator C p))
    rw [map_pow, hg, zero_pow hn, T_zero]

theorem chi_neg_one (p : ExteriorPrime A) : chi (σ := σ) p (-1) = 1 := by
  have h := congrArg σ (A.sexticResidue_neg_one (primeIdeal p))
  unfold SArithmeticData.sexticResidue SArithmeticData.residueValue at h
  rw [map_neg (Ideal.Quotient.mk _), map_one (Ideal.Quotient.mk _)] at h
  unfold chi SArithmeticData.sexticResiduePowerChar
  rw [show SArithmeticData.sexticExponent 1 = 1 by decide, pow_one]
  change (MulChar.ofUnitHom ((Units.map σ.toMonoidHom).comp
    (A.sexticResidueFamily (primeIdeal p)))) ((-1 : (A.R ⧸ A.extendIdeal (primeIdeal p))ˣ) : _) = 1
  rw [MulChar.ofUnitHom_coe]
  rw [show (-1 : A.R ⧸ A.extendIdeal (primeIdeal p)) =
    ((-1 : (A.R ⧸ A.extendIdeal (primeIdeal p))ˣ) : _) by simp, MulChar.ofUnitHom_coe] at h
  change σ ((A.sexticResidueFamily (primeIdeal p) (-1) : Fˣ) : F) = 1
  simpa only [map_one] using h

end DedekindZetaZeroFree.CanonicalLocalGaussTable

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.Sextic.InversePowerProduct
section






open scoped NumberField Classical
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.CanonicalGaussInversePower
open LocalFiniteSums CanonicalLocalGaussTable

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

local instance exteriorPrimeResidueField (p : ExteriorPrime A) :
    Field (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
  Ideal.Quotient.field _

local instance exteriorPrimeResidueFinite (p : ExteriorPrime A) :
    Finite (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
  A.exteriorResidue_finite (primeIdeal p)

local instance exteriorPrimeResidueFintype (p : ExteriorPrime A) :
    Fintype (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
  Fintype.ofFinite _

private theorem Q_nonneg (p : ExteriorPrime A) : 0 ≤ Q p := by
  change 0 ≤ (Ideal.absNorm (primeIdeal p).val : ℝ)
  exact_mod_cast Nat.zero_le _

private theorem tau_eq_gaussSum (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (a : ℤ) :
    tau C p a = gaussSum ((chi (σ := σ) p) ^ (SArithmeticData.sexticExponent a))
      (primeTrace C p) := by
  unfold tau
  rw [T_eq_finiteField, map_one]
  simp only [FiniteGaussTable.T, gaussSum, one_mul]

private theorem chi_inv_neg_one (p : ExteriorPrime A) :
    (chi (σ := σ) p)⁻¹ (-1) = 1 := by
  rw [MulChar.inv_apply]
  have : Ring.inverse (-1 : A.R ⧸ A.extendIdeal (primeIdeal p)) = -1 := by
    rw [Ring.inverse_eq_inv, inv_neg_one]
  rw [this, chi_neg_one (σ := σ) p]

theorem tau_five_eq_star_tau_one (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) :
    tau C p 5 = star (tau C p 1) := by
  have h1 : SArithmeticData.sexticExponent (1 : ℤ) = 1 := by decide
  have h5 : SArithmeticData.sexticExponent (5 : ℤ) = 5 := by decide
  have hχ6 : (chi (σ := σ) p) ^ 6 = 1 := by
    rw [← LocalFiniteSumCompatibility.chi_exact_order (σ := σ) p]
    exact pow_orderOf_eq_one _
  have hχ5 : (chi (σ := σ) p) ^ 5 = (chi (σ := σ) p)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← pow_succ', show (5 : ℕ) + 1 = 6 by norm_num]
    exact hχ6
  have hinvneg : (chi (σ := σ) p)⁻¹ (-1) = 1 := chi_inv_neg_one (σ := σ) p
  have hneg : ∀ x : A.R ⧸ A.extendIdeal (primeIdeal p),
      (chi (σ := σ) p)⁻¹ (-x) = (chi (σ := σ) p)⁻¹ x := by
    intro x
    rw [show -x = (-1) * x by ring, map_mul, hinvneg, one_mul]
  rw [tau_eq_gaussSum C p 5, tau_eq_gaussSum C p 1, h5, h1, pow_one,
    star_gaussSum_eq, hχ5]
  rw [gaussSum, gaussSum]
  simp only [AddChar.inv_apply]
  rw [← Equiv.sum_comp (Equiv.neg (A.R ⧸ A.extendIdeal (primeIdeal p)))
    (fun x => (chi (σ := σ) p)⁻¹ x * (primeTrace C p) (-x))]
  simp only [Equiv.neg_apply, neg_neg, hneg]

theorem tau_one_mul_tau_five (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) :
    tau C p 1 * tau C p 5 = (Q p : ℂ) := by
  rw [tau_five_eq_star_tau_one C p]
  have h : tau C p 1 * star (tau C p 1) = (↑(Q p) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj',
      norm_tau_of_not_six_dvd C p 1 (by norm_num), ← Complex.ofReal_pow,
      Real.sq_sqrt (Q_nonneg p)]
  exact h

end DedekindZetaZeroFree.CanonicalGaussInversePower

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.Sextic.WeilCorrection
section






open scoped NumberField Classical
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.CanonicalGaussCorrection
open LocalFiniteSums CanonicalLocalGaussTable
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem depth_one_mask_eq (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (a : ℤ) (x : Residue C p 1) :
    maskedPower C p 1 a x = A.sexticResiduePowerChar σ (primeIdeal p) a (depthOneEquiv C p x) := by
  have hr : reduction C p 1 (by decide) x = depthOneEquiv C p x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [reduction, depthOneEquiv, Ideal.quotEquivOfEq_mk]
  unfold maskedPower
  rw [dif_neg (show (1 : ℕ) ≠ 0 by decide), hr]
  split_ifs with hx
  · rfl
  · symm
    apply A.sexticResiduePowerChar_nonunit
    intro hu
    exact hx (by simpa using hu.map (depthOneEquiv C p).symm.toRingHom)
private theorem qPower_neg_half (p : ExteriorPrime A) : qPower p (-1 / 2) = (Real.sqrt (Q p) : ℂ)⁻¹ := by
  unfold qPower
  have heq : (-1 / 2 : ℂ) * (Real.log (Q p) : ℂ) = -((Real.log (Q p) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hpos : 0 < Q p := lt_of_lt_of_le zero_lt_one (idealNorm_ge_one p.val.asIdeal p.val.ne_bot)
  rw [heq, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_half, Real.exp_log hpos]
private theorem depth_one_trace_eq (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (x : Residue C p 1) :
    quotientTrace C p 1 x = A.residueTraceCharacter hS (primeIdeal p) (generator C p)
      (generator_generates C p) (depthOneEquiv C p x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  change quotientTrace C p 1 (residueMap C p 1 x) = _
  rw [LocalFiniteSumCompatibility.quotientTrace_mk]
  simp only [depthOneEquiv, Ideal.quotEquivOfEq_mk, A.residueTraceCharacter_apply]
  rw [← LocalFiniteSumCompatibility.fieldTrace_eq_negative_localTrace C p 1 x]
  simp

theorem tau_mul_qPower_eq_idealGauss (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (a : ℤ) :
    tau C p a * qPower p (-1 / 2) =
      A.idealGauss σ hS (primeIdeal p) (generator C p) (generator_generates C p) a := by
  rw [qPower_neg_half]
  unfold tau T
  simp only [one_mul]
  unfold SArithmeticData.idealGauss
  rw [mul_comm]
  congr 1
  letI : Finite (A.R ⧸ A.extendIdeal (primeIdeal p)) := A.exteriorResidue_finite _
  letI : Fintype (A.R ⧸ A.extendIdeal (primeIdeal p)) := Fintype.ofFinite _
  apply Fintype.sum_equiv (depthOneEquiv C p).toEquiv
  intro x
  rw [depth_one_mask_eq]
  unfold psi
  rw [depth_one_trace_eq]
  rfl

theorem gammaTwo_vartheta_tau_one (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) :
    gammaTwo C p * vartheta C p * tau C p 1 * qPower p (-1 / 2) =
      -η p.val.asIdeal := by
  obtain ⟨x, hx⟩ := A.exists_exterior_ideal_representative (primeIdeal p)
  let a := Units.mk0 (generator C p : F)
    (by exact_mod_cast (generator_generates C p).1)
  have hp := C.correction.prime_theta (primeIdeal p) p.val rfl
    (generator C p) (generator_generates C p) a (generator_allowed C p) rfl x hx
  have hv : vartheta C p =
      (A.correctionTheta C.correction.Λ C.correction.G C.correction.η_id
        (QuotientGroup.mk x) : ℂ) := by
    exact congrArg (fun t : Circle => (t : ℂ))
      (C.correction.theta_ideal_local (primeIdeal p) x a (generator C p) hx
        (generator_generates C p) rfl).symm
  calc
    _ = (tau C p 1 * qPower p (-1 / 2)) * gammaTwo C p * vartheta C p := by ring
    _ = _ := by rw [tau_mul_qPower_eq_idealGauss, hv]; exact hp

end DedekindZetaZeroFree.CanonicalGaussCorrection

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.PrimeFreeGenerators
section






noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.CorrectionFactors.LocalAlgebra
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F] {A : SArithmeticData F} {σ : F →+* ℂ}

theorem chi_norm (p : ExteriorPrime A)
    (x : A.R ⧸ A.extendIdeal (primeIdeal p)) (hx : IsUnit x) :
    ‖chi (σ := σ) p x‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one
    (CanonicalLocalGaussTable.chi_unit_sixth p x hx) (by decide)

theorem generator_residue_unit (J : A.Exterior) (v : A.R)
    (hv : A.Generates J v) (p : ExteriorPrime A) (hnot : ¬p.val.asIdeal ∣ J.val) :
    IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) v) := by
  letI : Field (A.R ⧸ A.extendIdeal (primeIdeal p)) := Ideal.Quotient.field _
  apply isUnit_iff_ne_zero.mpr
  intro hzero
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  have hle : A.extendIdeal J ≤ A.extendIdeal (primeIdeal p) := by
    rw [← hv.2]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  have hle' : J.val ≤ p.val.asIdeal := by
    have hh := Ideal.comap_mono (f := algebraMap (𝓞 F) A.R) hle
    change J.val ≤ (primeIdeal p).val
    simpa only [← Ideal.under_def, SArithmeticData.extendIdeal,
      SIntegerLocalization.under_map_exterior A.Sf J.val J.property.2,
      SIntegerLocalization.under_map_exterior A.Sf (primeIdeal p).val (primeIdeal p).property.2]
      using hh
  exact hnot (Ideal.dvd_iff_le.mpr hle')

end DedekindZetaZeroFree.CorrectionFactors.LocalAlgebra

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.ZeroDepthLocalSums
section






open scoped NumberField Classical

namespace DedekindZetaZeroFree.LocalFiniteSums
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem Ctk_zero_zero (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (J : ℕ) :
    Ctk C p 0 0 J = 1 := by
  classical
  have hI : Ideal.span ({generator C p ^ 0} : Set A.R) = ⊤ := by simp
  letI : Subsingleton (Residue C p 0) := by
    change Subsingleton (A.R ⧸ Ideal.span {generator C p ^ 0})
    rw [hI]
    infer_instance
  have hz (x : Residue C p 0) : x = 0 := Subsingleton.elim _ _
  letI : Unique (Residue C p 0) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  simp [Ctk, maskedPower, psi, hz, Fintype.card_unique]

theorem Ctk_zero_pos (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (k J : ℕ) (hk : 0 < k) :
    Ctk C p 0 k J = if J = 0 then 1 else 0 := by
  classical
  letI : Subsingleton (Residue C p 0) := by
    change Subsingleton (A.R ⧸ Ideal.span {generator C p ^ 0})
    simp only [pow_zero, Ideal.span_singleton_one]
    infer_instance
  letI : Unique (Residue C p 0) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  have hz (x : Residue C p 0) : x = 0 := Subsingleton.elim _ _
  have hphase (v : Residue C p 0) :
      psi C p k (residueMap C p k
        ((generator C p ^ J - (lifts C p k).val (residueMap C p k (generator C p ^ J))) *
          (lifts C p 0).val v)) = 1 := by
    have hl := (lifts C p k).property (residueMap C p k (generator C p ^ J))
    change residueMap C p k _ = _ at hl
    simp only [map_mul, map_sub, hl, sub_self, zero_mul, psi,
      AddChar.map_zero_eq_one]
    rfl
  simp only [Ctk, pow_zero, map_one, one_mul, Nat.add_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, hphase, maskedPower, dif_pos rfl,
    one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul, mul_one]
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  simp only [hk0, dif_neg, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_unique, one_smul, mul_one]
  by_cases hJ : J = 0
  · subst J
    simp
  · have hI : A.extendIdeal (primeIdeal p) ≠ ⊤ :=
      A.residue_extendIdeal_ne_top (primeIdeal p) p.val.isPrime.ne_top
    letI : Nontrivial (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
      Ideal.Quotient.nontrivial_iff.mpr hI
    have hg : reduction C p k hk0 (residueMap C p k (generator C p)) = 0 := by
      change Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (generator C p) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [← (generator_generates C p).2]
      exact Ideal.subset_span (by simp)
    have hnu : ¬ IsUnit (residueMap C p k (generator C p ^ J)) := by
      intro hu
      have hu' := hu.map (reduction C p k hk0)
      have hz' : reduction C p k hk0 (residueMap C p k (generator C p ^ J)) = 0 := by
        rw [map_pow, map_pow, hg, zero_pow hJ]
      rw [hz'] at hu'
      exact not_isUnit_zero hu'
    simp only [hnu, hJ]
    simp

private lemma cast_trace_character {R : Type*} [CommRing R]
    (I K : Ideal R) (h : I = K) (χ : AddChar (R ⧸ I) Circle) (x : R) :
    (cast (congrArg (fun I : Ideal R => AddChar (R ⧸ I) Circle) h) χ)
      (Ideal.Quotient.mk K x) = χ (Ideal.Quotient.mk I x) := by
  cases h
  rfl

theorem psi_residueMap (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x : A.R) :
    psi C p n (residueMap C p n x) =
      (A.fieldTraceCharacter ((x : F) / (generator C p ^ n : A.R)) : ℂ) := by
  unfold psi quotientTrace
  generalize_proofs h1 h2 hc heq
  have hcast := cast_trace_character (A.extendIdeal (powerIdeal p n))
    (Ideal.span {generator C p ^ n}) hc.2.symm
    (A.residueTraceCharacter hS (powerIdeal p n) (generator C p ^ n) hc) x
  change ((cast heq (A.residueTraceCharacter hS (powerIdeal p n)
    (generator C p ^ n) hc))
    (Ideal.Quotient.mk (Ideal.span {generator C p ^ n}) x) : ℂ) = _
  rw [hcast, A.residueTraceCharacter_apply]

theorem quotientTrace_isPrimitive (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) : (quotientTrace C p n).IsPrimitive := by
  intro x hx heq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hgen : A.Generates (powerIdeal p n) (generator C p ^ n) := by
    refine ⟨pow_ne_zero _ (generator_generates C p).1, ?_⟩
    rw [← Ideal.span_singleton_pow, (generator_generates C p).2]
    exact (Ideal.map_pow _ _ _).symm
  have hxI : x ∉ A.extendIdeal (powerIdeal p n) := by
    rw [← hgen.2]
    exact fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  obtain ⟨y, hy⟩ := ResidueTraceFactorProductFormula.principalResidue_separation
    ResidueTrace.baseEmbedding
    (fun v => (ResidueTrace.baseEmbedding_spec v).1)
    (fun v => (ResidueTrace.baseEmbedding_spec v).2) A hS
    (powerIdeal p n) (generator C p ^ n) hgen x hxI
  have h := congrArg (fun χ : AddChar (Residue C p n) Circle =>
    χ (residueMap C p n y)) heq
  rw [AddChar.mulShift_apply] at h
  have hcomplex := congrArg (fun z : Circle => (z : ℂ)) h
  change psi C p n (residueMap C p n x * residueMap C p n y) = 1 at hcomplex
  rw [← map_mul, psi_residueMap] at hcomplex
  have hone : A.fieldTraceCharacter ((x : F) * (y : F) /
      (generator C p ^ n : A.R)) = 1 := by
    apply Subtype.ext
    exact hcomplex
  apply hy
  change A.fieldTraceCharacter ((x : F) * (y : F) /
      (generator C p ^ n : A.R)) = 1
  exact hone

theorem psi_sum_mul (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (b : Residue C p n) :
    (∑ x : Residue C p n, psi C p n (x * b)) =
      if b = 0 then (Fintype.card (Residue C p n) : ℂ) else 0 := by
  classical
  let χ : AddChar (Residue C p n) ℂ :=
    Circle.coeHom.compAddChar (quotientTrace C p n)
  have hp : χ.IsPrimitive := by
    intro b hb h
    apply quotientTrace_isPrimitive C p n hb
    ext x
    exact congrArg (fun f : AddChar (Residue C p n) ℂ => f x) h
  have hh := AddChar.sum_mulShift b hp
  change (∑ x, psi C p n (x * b)) =
    (↑(if b = 0 then Fintype.card (Residue C p n) else 0) : ℂ) at hh
  simpa only [Nat.cast_ite, Nat.cast_zero] using hh

theorem Ctk_kzero_sum (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t J : ℕ) :
    Ctk C p t 0 J =
      ∑ v : Residue C p t, maskedPower C p t t v *
        psi C p t (residueMap C p t (generator C p ^ J) * v) := by
  classical
  letI : Subsingleton (Residue C p 0) := by
    change Subsingleton (A.R ⧸ Ideal.span {generator C p ^ 0})
    simp only [pow_zero, Ideal.span_singleton_one]
    infer_instance
  letI : Unique (Residue C p 0) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  have hpow : residueMap C p t (generator C p ^ t) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {generator C p ^ t}) _ = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hl (v : Residue C p t) : residueMap C p t ((lifts C p t).val v) = v :=
    (lifts C p t).property v
  unfold Ctk
  simp only [Nat.zero_add, Nat.cast_zero]
  rw [Fintype.sum_unique]
  have hm : maskedPower C p 0 (0 : ℤ) default = 1 := by
    simp [maskedPower]
  rw [hm, one_mul]
  have hcond : residueMap C p 0 (generator C p ^ J) =
      residueMap C p 0 (generator C p ^ t) * default := Subsingleton.elim _ _
  rw [if_pos hcond]
  apply Finset.sum_congr rfl
  intro v _
  congr 2
  · omega
  · rw [Nat.zero_add]
    apply heq_of_eq
    simp only [map_mul, map_sub, hpow, zero_mul, sub_zero, hl]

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
private theorem Ctk_succ_zero (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n J : ℕ) :
    Ctk C p (n+1) 0 J =
      if n ≤ J then (Q p : ℂ) ^ n *
        T C p (n+1 : ℕ) (residueMap C p 1 (generator C p ^ (J-n))) else 0 := by
  rw [Ctk_kzero_sum]
  rw [← Fintype.sum_bijective (fiberMap C p n) (fiberMap_bijective C p n)
    (fun z => maskedPower C p (n+1) (n+1 : ℕ) (fiberMap C p n z) *
      psi C p (n+1) (residueMap C p (n+1) (generator C p ^ J) * fiberMap C p n z))
    (fun v => maskedPower C p (n+1) (n+1 : ℕ) v *
      psi C p (n+1) (residueMap C p (n+1) (generator C p ^ J) * v)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [fiber_mask, fiber_phase, ← mul_assoc, ← Finset.mul_sum]
  have hs : (∑ y : Residue C p n, psi C p n (residueMap C p n (generator C p ^ J) * y)) =
      if n ≤ J then (Fintype.card (Residue C p n) : ℂ) else 0 := by
    simp_rw [mul_comm]
    rw [psi_sum_mul, residue_pow_zero]
    split_ifs <;> rfl
  simp_rw [hs]
  by_cases hJ : n ≤ J
  · simp only [hJ, if_true]
    simp_rw [phase_descend C p n J hJ]
    rw [residue_card]
    unfold T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  · simp [hJ]

theorem Ctk_pos_zero (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t J : ℕ) (ht : 0 < t) :
    Ctk C p t 0 J =
      if t - 1 ≤ J then
        (Q p : ℂ) ^ (t - 1) *
          T C p (t : ℤ) (residueMap C p 1 (generator C p ^ (J - (t - 1))))
      else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using Ctk_succ_zero C p n J

end DedekindZetaZeroFree.LocalFiniteSums

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.UniformLogarithmicDerivatives
section






namespace DedekindZetaZeroFree.ProbeLogarithmicRowCoefficients
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
open scoped NumberField
open NumberField IsDedekindDomain

def logRow {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (u : ℝ) (y : SLocalProduct F A.Sf) : ℂ :=
  ((Real.exp u) ^ (-(1 / 2 : ℝ)) : ℝ) * (W1 (Real.exp u) : ℂ) *
    W0 (y * (ProbeSheet.ell A (Real.exp u))⁻¹.val)

private lemma uniform_slices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℝ × E → ℂ) (hs : ContDiff ℝ (⊤ : ℕ∞) H) (hc : HasCompactSupport H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u z,
      ‖H (u,z)‖ + ‖iteratedDeriv 2 (fun t => H (t,z)) u‖ ≤ B := by
  let v : ℝ × E := (1,0)
  let g : ℝ × E → ℂ := fun p => fderiv ℝ H p v
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g :=
    (hs.fderiv_right (by simp)).clm_apply contDiff_const
  have hgc : HasCompactSupport g := (hc.fderiv ℝ).comp_left (g := fun L : (ℝ × E) →L[ℝ] ℂ => L v) (by simp)
  let d : ℝ × E → ℂ := fun p => fderiv ℝ g p v
  have hds : ContDiff ℝ (⊤ : ℕ∞) d :=
    (hgs.fderiv_right (by simp)).clm_apply contDiff_const
  have hdc : HasCompactSupport d := (hgc.fderiv ℝ).comp_left (g := fun L : (ℝ × E) →L[ℝ] ℂ => L v) (by simp)
  have hder (z : E) : deriv (fun t => H (t,z)) = fun t => g (t,z) := by
    funext t
    have hv : HasDerivAt (fun t : ℝ => (t,z)) v t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact ((hs.differentiable (by simp) (t,z)).hasFDerivAt.comp_hasDerivAt t hv).deriv
  have hdder (z : E) : deriv (fun t => g (t,z)) = fun t => d (t,z) := by
    funext t
    have hv : HasDerivAt (fun t : ℝ => (t,z)) v t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact ((hgs.differentiable (by simp) (t,z)).hasFDerivAt.comp_hasDerivAt t hv).deriv
  obtain ⟨B, hB⟩ := hs.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
  obtain ⟨D, hD⟩ := hds.continuous.norm.bddAbove_range_of_hasCompactSupport hdc.norm
  refine ⟨max B 0 + max D 0, by positivity, ?_⟩
  intro u z
  simp only [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero, hder, hdder]
  exact add_le_add ((hB (Set.mem_range_self _)).trans (le_max_left _ _))
    ((hD (Set.mem_range_self _)).trans (le_max_left _ _))

 def archRow {I : Type*} [Fintype I] (W : ProbeRealAnnularWeight)
    (f : I → ℂ → ℂ) (c : ℝ) (p : ℝ × (I → ℂ)) : ℂ :=
  (Real.exp (-p.1 / 2) : ℂ) * (W (Real.exp p.1) : ℂ) *
    ∏ i, f i (p.2 i * (Real.exp (-p.1 / c) : ℂ))

private lemma arch_smooth {I : Type*} [Fintype I] (W : ProbeRealAnnularWeight)
    (f : I → ℂ → ℂ) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (archRow W f c) := by
  apply ContDiff.mul
  · exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_fst.neg.div_const 2))).mul
      (Complex.ofRealCLM.contDiff.comp (W.smooth.comp (Real.contDiff_exp.comp contDiff_fst)))
  · apply contDiff_prod
    intro i hi
    exact (hf i).comp (((contDiff_pi.mp contDiff_id i).comp contDiff_snd).mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_fst.neg.div_const c))))

private lemma arch_compact {I : Type*} [Fintype I] (W : ProbeRealAnnularWeight)
    (f : I → ℂ → ℂ) (hf : ∀ i, HasCompactSupport (f i)) (c : ℝ) :
    HasCompactSupport (archRow W f c) := by
  let K : Set ℝ := Real.log '' tsupport W
  have hK : IsCompact K := W.compactSupport.image_of_continuousOn
    (Real.continuousOn_log.mono (fun x hx => (W.support_positive hx).ne'))
  let Z : Set (I → ℂ) := Set.pi Set.univ (fun i => tsupport (f i))
  have hZ : IsCompact Z := isCompact_univ_pi hf
  let T : ℝ × (I → ℂ) → ℝ × (I → ℂ) :=
    fun p => (p.1, fun i => p.2 i * (Real.exp (p.1 / c) : ℂ))
  have hT : Continuous T := by fun_prop
  have hC : IsCompact (T '' (K ×ˢ Z)) := (hK.prod hZ).image hT
  apply hC.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hC.isClosed)
  intro p hp
  have hn : archRow W f c p ≠ 0 := hp
  have hw : W (Real.exp p.1) ≠ 0 := by
    intro hw
    apply hn
    simp [archRow, hw]
  have hz : ∀ i, f i (p.2 i * (Real.exp (-p.1 / c) : ℂ)) ≠ 0 := by
    have hp' : (∏ i, f i (p.2 i * (Real.exp (-p.1 / c) : ℂ))) ≠ 0 := by
      intro he
      exact hn (by unfold archRow; rw [he, mul_zero])
    exact fun i => (Finset.prod_ne_zero_iff.mp hp') i (Finset.mem_univ i)
  refine ⟨(p.1, fun i => p.2 i * (Real.exp (-p.1 / c) : ℂ)), ?_, ?_⟩
  · exact ⟨⟨Real.exp p.1, subset_tsupport _ hw, Real.log_exp _⟩,
      fun i hi => subset_tsupport _ (hz i)⟩
  · dsimp [T]
    congr 1
    funext i
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp [show -p.1 / c + p.1 / c = 0 by ring]

private theorem row_coordinate {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
    (u : ℝ) (y : SLocalProduct F A.Sf) (w : {v : InfinitePlace F // v.IsComplex}) :
    (InfiniteAdeleRing.ringEquiv_mixedSpace F
      (y * (ProbeSheet.ell A (Real.exp u))⁻¹.val).1).2 w =
      (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1).2 w *
        (Real.exp (-u / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℂ) := by
  simp only [ProbeSheet.ell, dif_pos (Real.exp_pos u)]
  change InfinitePlace.Completion.extensionEmbedding w.1
    (y.1 w.1 * (((A.radialSection (Real.exp u) (Real.exp_pos u)).1 w.1)⁻¹).val) = _
  rw [map_mul]
  congr 1
  have hh : (A.radialSection (Real.exp u) (Real.exp_pos u)).1 w.1 =
      Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2).symm.toMonoidHom
        (Units.mk0 ((Real.exp u ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℝ) : ℂ)
          (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Real.exp_pos u) _).ne')) := by rfl
  rw [hh]
  change (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2)
    ((InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2).symm
      (((Real.exp u ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℝ) : ℂ)⁻¹)) = _
  rw [RingEquiv.apply_symm_apply, ← Complex.ofReal_inv, ← Real.exp_mul, ← Real.exp_neg]
  congr 2
  ring

theorem uniform_log_derivatives {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) (hannular : tsupport W0 ⊆ {x | IsUnit x}) :
    (∀ y, ContDiff ℝ (2 : ℕ∞) (fun u => logRow A W0 W1 u y)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u y,
      ‖logRow A W0 W1 u y‖ +
        ‖iteratedDeriv 2 (fun t => logRow A W0 W1 t y) u‖ ≤ B := by
  obtain ⟨fr, fc, ff, hr, hc, hf, heq⟩ := hW0
  have hreal : IsEmpty {v : InfinitePlace F // v.IsReal} := by
    refine ⟨fun v => ?_⟩
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place v.1)) v.2
  letI := hreal
  let c : ℝ := 2 * (InfinitePlace.nrComplexPlaces F : ℝ)
  let z : SLocalProduct F A.Sf → ({v : InfinitePlace F // v.IsComplex} → ℂ) :=
    fun y => (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1).2
  let fin : SLocalProduct F A.Sf → ℂ := fun y => ∏ v : ↥A.Sf, ff v (y.2 v)
  have hformula (y : SLocalProduct F A.Sf) : (fun u => logRow A W0 W1 u y) =
      fun u => archRow W1 fc c (u, z y) * fin y := by
    funext u
    rw [logRow, heq]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, row_coordinate]
    have hfinite : (y * (ProbeSheet.ell A (Real.exp u))⁻¹.val).2 = y.2 := by
      funext v
      simp only [ProbeSheet.ell, dif_pos (Real.exp_pos u)]
      change y.2 v * (((A.radialSection (Real.exp u) (Real.exp_pos u)).2 v)⁻¹).val = y.2 v
      simp [SArithmeticData.radialSection]
    rw [hfinite, ← Real.exp_mul]
    rw [show u * (-(1 / 2 : ℝ)) = -u / 2 by ring]
    dsimp [archRow, c, z, fin]
    ring
  have has : ContDiff ℝ (⊤ : ℕ∞) (archRow W1 fc c) :=
    arch_smooth W1 fc (fun i => (hc i).1) c
  have hs (y : SLocalProduct F A.Sf) :
      ContDiff ℝ (⊤ : ℕ∞) (fun u => archRow W1 fc c (u,z y)) :=
    has.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨fun y => ?_, ?_⟩
  · rw [hformula y]
    exact ((hs y).mul contDiff_const).of_le (by simp)
  · obtain ⟨B, hB, hb⟩ := uniform_slices (archRow W1 fc c) has
      (arch_compact W1 fc (fun i => (hc i).2.1) c)
    have hfb (v : ↥A.Sf) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖ff v x‖ ≤ D := by
      obtain ⟨D, hD⟩ := (hf v).1.continuous.norm.bddAbove_range_of_hasCompactSupport
        (hf v).2.1.norm
      exact ⟨max D 0, le_max_right _ _,
        fun x => (hD (Set.mem_range_self x)).trans (le_max_left _ _)⟩
    choose D hD hd using hfb
    let M : ℝ := ∏ v : ↥A.Sf, D v
    have hM : 0 ≤ M := Finset.prod_nonneg (fun v hv => hD v)
    have hm (y : SLocalProduct F A.Sf) : ‖fin y‖ ≤ M := by
      dsimp [fin, M]
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun v hv => norm_nonneg _) (fun v hv => hd v _)
    refine ⟨B * M, mul_nonneg hB hM, ?_⟩
    intro u y
    rw [hformula y, congrFun (hformula y) u, iteratedDeriv_mul_const_field]
    rw [norm_mul, norm_mul, ← add_mul]
    exact mul_le_mul (hb u (z y)) (hm y) (norm_nonneg _) hB

end
end DedekindZetaZeroFree.ProbeLogarithmicRowCoefficients

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.LogWeightFourierSeparation
section






section

namespace DedekindZetaZeroFree.ProbeLogarithmicRowCoefficients
noncomputable section
open MeasureTheory

def normalizedCoefficient (f : ℝ → ℂ) (a L : ℝ) (j : ℤ) : ℂ :=
  (L : ℂ)⁻¹ * ∫ u in Set.Icc a (a + L),
    f u * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) *
      (u : ℂ) / (L : ℂ))

private theorem local_norm_fourierCoeffOn_le {a b M : ℝ} (hab : a < b) (f : ℝ → ℂ)
    (hbound : ∀ u ∈ Set.Icc a b, ‖f u‖ ≤ M) :
    ∀ j : ℤ, ‖fourierCoeffOn hab f j‖ ≤ M := by
  intro j
  letI : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  rw [fourierCoeffOn_eq_integral, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (sub_pos.mpr hab))]
  have hh : ‖∫ u in a..b, fourier (-j) (u : AddCircle (b - a)) • f u‖ ≤ M * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact hbound u (Set.Ioc_subset_Icc_self (by simpa only [Set.uIoc_of_le hab.le] using hu))
  calc
    (1 / (b - a)) * ‖∫ u in a..b, fourier (-j) (u : AddCircle (b - a)) • f u‖
      ≤ (1 / (b - a)) * (M * |b - a|) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = M := by rw [abs_of_pos (sub_pos.mpr hab)]; field_simp [sub_pos.mpr hab |>.ne']

private theorem local_twice_integration_by_parts {a b : ℝ} (hab : a < b)
    (f f₁ f₂ : ℝ → ℂ)
    (h₁ : ∀ u ∈ Set.Icc a b, HasDerivAt f (f₁ u) u)
    (h₂ : ∀ u ∈ Set.Icc a b, HasDerivAt f₁ (f₂ u) u)
    (hi₁ : IntervalIntegrable f₁ volume a b)
    (hi₂ : IntervalIntegrable f₂ volume a b)
    (hz : f a = f b) (hz₁ : f₁ a = f₁ b)
    (j : ℤ) (hj : j ≠ 0) :
    fourierCoeffOn hab f j =
      (((b - a : ℝ) : ℂ) / (2 * Real.pi * Complex.I * (j : ℂ))) ^ 2 *
        fourierCoeffOn hab f₂ j := by
  have he := fourierCoeffOn_of_hasDerivAt hab hj (by simpa only [Set.uIcc_of_le hab.le] using h₁) hi₁
  have he₁ := fourierCoeffOn_of_hasDerivAt hab hj (by simpa only [Set.uIcc_of_le hab.le] using h₂) hi₂
  rw [← hz, sub_self, mul_zero, zero_sub] at he
  rw [← hz₁, sub_self, mul_zero, zero_sub] at he₁
  rw [he, he₁, Complex.ofReal_sub]
  ring

theorem quadratic_coefficient_bound {Y : Type*} (f : Y → ℝ → ℂ)
    (a L b0 b1 : ℝ) (hL : 0 < L) (ha : a < b0) (hb : b1 < a + L)
    (hsupport : ∀ y, tsupport (f y) ⊆ Set.Icc b0 b1)
    (hsmooth : ∀ y, ContDiff ℝ (2 : ℕ∞) (f y))
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ u y,
      ‖f y u‖ + ‖iteratedDeriv 2 (f y) u‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (y : Y),
      ‖normalizedCoefficient (f y) a L j‖ ≤ C / (1 + (j : ℝ) ^ 2) := by
  obtain ⟨B, hB, hbound⟩ := hbound
  have hab : a < a + L := lt_add_of_pos_right a hL
  have heq (g : ℝ → ℂ) (j : ℤ) :
      normalizedCoefficient g a L j = fourierCoeffOn hab g j := by
    letI : Fact (0 < L) := ⟨hL⟩
    rw [fourierCoeffOn_eq_integral]
    simp only [add_sub_cancel_left]
    rw [intervalIntegral.integral_of_le hab.le]
    rw [normalizedCoefficient, ← integral_Icc_eq_integral_Ioc]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, one_div,
      Complex.ofReal_inv]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    dsimp only
    rw [fourier_coe_apply, smul_eq_mul]
    simp only [Int.cast_neg, mul_neg, neg_mul, mul_comm, add_sub_cancel_left]
  let D : ℝ := ‖(L : ℂ) / (2 * Real.pi * Complex.I)‖ ^ 2 * B
  refine ⟨B + 2 * D, by dsimp [D]; positivity, ?_⟩
  intro j y
  rw [heq]
  have hf₀ (u : ℝ) : ‖f y u‖ ≤ B := (le_add_of_nonneg_right (norm_nonneg _)).trans (hbound u y)
  have hf₂ (u : ℝ) : ‖iteratedDeriv 2 (f y) u‖ ≤ B :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hbound u y)
  by_cases hj : j = 0
  · subst j
    simpa using (local_norm_fourierCoeffOn_le hab (f y) (fun u _ => hf₀ u) 0).trans
      (show B ≤ B + 2 * D from le_add_of_nonneg_right (by dsimp [D]; positivity))
  · have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast hj
    have hs : 1 ≤ (j : ℝ)^2 := by
      have h : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast (Int.one_le_abs hj)
      nlinarith [sq_nonneg (|(j : ℝ)| - 1), sq_abs (j : ℝ)]
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hd : Differentiable ℝ (f y) := (hsmooth y).differentiable (by norm_num)
    have hd₁ : Differentiable ℝ (deriv (f y)) := by
      simpa using (contDiff_nat_iff_iteratedDeriv.mp (show ContDiff ℝ (2 : ℕ) (f y) from hsmooth y)).2 1 (by norm_num)
    have h₁ (u : ℝ) (_ : u ∈ Set.Icc a (a + L)) :
        HasDerivAt (f y) (deriv (f y) u) u := (hd u).hasDerivAt
    have h₂ (u : ℝ) (_ : u ∈ Set.Icc a (a + L)) :
        HasDerivAt (deriv (f y)) (iteratedDeriv 2 (f y) u) u := by
      simpa [iteratedDeriv_succ] using (hd₁ u).hasDerivAt
    have hc₁ : Continuous (deriv (f y)) := by
      simpa using (hsmooth y).continuous_iteratedDeriv 1 (by norm_num)
    have hi₁ : IntervalIntegrable (deriv (f y)) volume a (a + L) :=
      hc₁.intervalIntegrable _ _
    have hi₂ : IntervalIntegrable (iteratedDeriv 2 (f y)) volume a (a + L) :=
      ((hsmooth y).continuous_iteratedDeriv 2 (by norm_num)).intervalIntegrable _ _
    have hza : a ∉ tsupport (f y) := fun h => (not_le.mpr ha) ((hsupport y h).1)
    have hzb : a + L ∉ tsupport (f y) := fun h => (not_le.mpr hb) ((hsupport y h).2)
    have hz : f y a = f y (a + L) := by
      rw [image_eq_zero_of_notMem_tsupport hza, image_eq_zero_of_notMem_tsupport hzb]
    have hz₁ : deriv (f y) a = deriv (f y) (a + L) := by
      rw [deriv_of_notMem_tsupport hza, deriv_of_notMem_tsupport hzb]
    have hcoef : ‖fourierCoeffOn hab (f y) j‖ ≤ D / (j : ℝ)^2 := by
      rw [local_twice_integration_by_parts hab (f y) (deriv (f y))
        (iteratedDeriv 2 (f y)) h₁ h₂ hi₁ hi₂ hz hz₁ j hj]
      simp only [add_sub_cancel_left]
      rw [show ((L : ℂ) / (2 * Real.pi * Complex.I * (j : ℂ))) =
        ((L : ℂ) / (2 * Real.pi * Complex.I)) / (j : ℂ) by ring]
      rw [norm_mul, norm_pow, norm_div, Complex.norm_intCast, div_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (local_norm_fourierCoeffOn_le hab (iteratedDeriv 2 (f y)) (fun u _ => hf₂ u) j)
        (by positivity) |>.trans_eq (by dsimp [D]; ring)
    apply hcoef.trans
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero hjR) (by positivity : 0 < 1 + (j : ℝ)^2)).mpr
    nlinarith [mul_nonneg hB (sq_nonneg (j : ℝ)), mul_nonneg hD (sub_nonneg.mpr hs)]

end
end DedekindZetaZeroFree.ProbeLogarithmicRowCoefficients

end

section

namespace DedekindZetaZeroFree.ProbeLogarithmicRowCoefficients
noncomputable section
open MeasureTheory

theorem hasSum_normalized_coefficients (f : ℝ → ℂ) (a L b0 b1 : ℝ)
    (hL : 0 < L) (ha : a < b0) (hb : b1 < a + L)
    (hf : Continuous f) (hsupport : tsupport f ⊆ Set.Icc b0 b1)
    (hsummable : Summable (fun j : ℤ => normalizedCoefficient f a L j)) :
    ∀ u ∈ Set.Icc a (a + L),
      HasSum (fun j : ℤ => normalizedCoefficient f a L j *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (u : ℂ) / (L : ℂ)))
        (f u) := by

  have hfzero : ∀ x, x < b0 ∨ b1 < x → f x = 0 := by
    intro x hx
    by_contra h
    have hxs : x ∈ Function.support f := by simpa [Function.mem_support] using h
    exact absurd (hsupport (subset_tsupport f hxs)) (by
      rintro ⟨h1, h2⟩; rcases hx with h | h <;> linarith)
  have hfa : f a = 0 := hfzero a (Or.inl ha)
  have hfb : f (a + L) = 0 := hfzero (a + L) (Or.inr (by linarith))
  haveI : Fact (0 < L) := ⟨hL⟩

  let g : C(AddCircle L, ℂ) :=
    ⟨AddCircle.liftIoc L a f,
      AddCircle.liftIoc_continuous (p := L) (a := a) (f := f)
        (by rw [hfa, hfb]) hf.continuousOn⟩

  have hcoeff : ∀ j : ℤ, fourierCoeff g j = normalizedCoefficient f a L j := by
    intro j
    have h1 : fourierCoeff g j =
        (L : ℂ)⁻¹ * ∫ x in Set.Ioc a (a + L),
          f x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (x : ℂ) / (L : ℂ)) := by
      rw [fourierCoeff_eq_intervalIntegral g j a, Complex.real_smul, one_div]
      congr 1
      · exact Complex.ofReal_inv L
      · rw [intervalIntegral.integral_of_le (le_of_lt (lt_add_of_pos_right a hL))]
        refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
        rw [smul_eq_mul]
        change fourier (-j) (x : AddCircle L) * AddCircle.liftIoc L a f (x : AddCircle L)
          = f x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (x : ℂ) / (L : ℂ))
        rw [AddCircle.liftIoc_coe_apply hx, fourier_coe_apply, mul_comm]
        congr 1
        push_cast
        ring_nf
    have h2 : normalizedCoefficient f a L j =
        (L : ℂ)⁻¹ * ∫ x in Set.Ioc a (a + L),
          f x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (x : ℂ) / (L : ℂ)) := by
      rw [normalizedCoefficient, integral_Icc_eq_integral_Ioc]
    rw [h1, h2]
  have hsumg : Summable (fourierCoeff g) := hsummable.congr fun j => (hcoeff j).symm
  intro u hu
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumg (u : AddCircle L)
  have hgu : g (u : AddCircle L) = f u := by
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h]
      have hper : (a : AddCircle L) = ((a + L : ℝ) : AddCircle L) :=
        (AddCircle.coe_add_period L a).symm
      rw [hper]
      change AddCircle.liftIoc L a f ((a + L : ℝ) : AddCircle L) = f a
      rw [AddCircle.liftIoc_coe_apply
        (show (a + L) ∈ Set.Ioc a (a + L) from ⟨lt_add_of_pos_right a hL, le_rfl⟩), hfb, hfa]
    · change AddCircle.liftIoc L a f (u : AddCircle L) = f u
      rw [AddCircle.liftIoc_coe_apply (show u ∈ Set.Ioc a (a + L) from ⟨h, hu.2⟩)]
  rw [hgu] at hpt
  simpa only [hcoeff, smul_eq_mul, fourier_coe_apply] using hpt

end
end DedekindZetaZeroFree.ProbeLogarithmicRowCoefficients

end

section

namespace DedekindZetaZeroFree
noncomputable section
open scoped Classical NumberField BoundedContinuousFunction
open NumberField IsDedekindDomain MeasureTheory

namespace ProbeLogWeight
variable {F : Type} [Field F] [NumberField F]

def row (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (v : ℝ) (y : SLocalProduct F A.Sf) : ℂ :=
  (v ^ (-(1 / 2 : ℝ)) : ℝ) * (W1 v : ℂ) *
    W0 (y * (ProbeSheet.ell A v)⁻¹.val)

def mode (L : ℝ) (j : ℤ) (v : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (Real.log v : ℂ) / (L : ℂ))

def truncatedSeries (A : SArithmeticData F) (v0 v1 L : ℝ)
    (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ) (v : ℝ) (y : SLocalProduct F A.Sf) : ℂ :=
  if v ∈ Set.Icc v0 v1 then ∑' j : ℤ, c j y * mode L j v else 0

def coefficient (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (a L : ℝ) (j : ℤ)
    (y : SLocalProduct F A.Sf) : ℂ :=
  (L : ℂ)⁻¹ * ∫ u in Set.Icc a (a + L),
    row A W0 W1 (Real.exp u) y *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (u : ℂ) / (L : ℂ))

def Separation (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (v0 v1 a L : ℝ)
    (K : Set (SLocalProduct F A.Sf))
    (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ) : Prop :=
  0 < v0 ∧ v0 < v1 ∧ 0 < L ∧
  a < Real.log v0 ∧ Real.log v1 < a + L ∧
  tsupport W1 ⊆ Set.Ioo v0 v1 ∧
  IsCompact K ∧ K ⊆ {x | IsUnit x} ∧
  (∀ v ∈ Set.Icc v0 v1, ∀ x ∈ tsupport W0,
    (ProbeSheet.ell A v).val * x ∈ K) ∧
  (∀ j : ℤ, tsupport (c j) ⊆ K) ∧
  (∀ (j : ℤ) (y : SLocalProduct F A.Sf), c j y = coefficient A W0 W1 a L j y) ∧
  Summable (fun j : ℤ => ‖c j‖) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℤ, ‖c j‖ ≤ C / (1 + (j : ℝ) ^ 2)) ∧
  (∀ (v : ℝ), 0 < v → Real.log v ∈ Set.Icc a (a + L) →
    ∀ y : SLocalProduct F A.Sf,
      Summable (fun j : ℤ => ‖c j y * mode L j v‖) ∧
      HasSum (fun j : ℤ => c j y * mode L j v) (row A W0 W1 v y)) ∧
  TendstoUniformlyOn
    (fun s : Finset ℤ => fun p : ℝ × SLocalProduct F A.Sf =>
      ∑ j ∈ s, c j p.2 * mode L j (Real.exp p.1))
    (fun p : ℝ × SLocalProduct F A.Sf => row A W0 W1 (Real.exp p.1) p.2)
    Filter.atTop (Set.Icc a (a + L) ×ˢ Set.univ) ∧
  (∀ (v : ℝ), 0 < v → ∀ y : SLocalProduct F A.Sf,
    row A W0 W1 v y = truncatedSeries A v0 v1 L c v y) ∧
  (∀ (I : A.Exterior) (y : SLocalProduct F A.Sf),
    row A W0 W1 (A.exteriorNorm I) y =
      truncatedSeries A v0 v1 L c (A.exteriorNorm I) y)

theorem norm_mode (L : ℝ) (j : ℤ) (v : ℝ) : ‖mode L j v‖ = 1 := by
  simp [mode, Complex.norm_exp, Complex.div_re, Complex.mul_re, Complex.mul_im]

theorem row_eq_zero_outside_range (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) {v0 v1 v : ℝ}
    (hsupport : tsupport W1 ⊆ Set.Ioo v0 v1) (hv : v ∉ Set.Icc v0 v1)
    (y : SLocalProduct F A.Sf) : row A W0 W1 v y = 0 := by
  have hz : W1 v = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hv (Set.Ioo_subset_Icc_self (hsupport h))
  simp [row, hz]

theorem summable_norm_modes (A : SArithmeticData F) (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ)
    (hc : Summable (fun j => ‖c j‖)) (L v : ℝ) (y : SLocalProduct F A.Sf) :
    Summable (fun j => ‖c j y * mode L j v‖) := by
  apply hc.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
  rw [norm_mul, norm_mode, mul_one]
  exact BoundedContinuousFunction.norm_coe_le_norm _ _

 theorem tendstoUniformlyOn_modes (A : SArithmeticData F) (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ)
    (hc : Summable (fun j => ‖c j‖)) (L : ℝ) (s : Set (ℝ × SLocalProduct F A.Sf)) :
    TendstoUniformlyOn
      (fun t : Finset ℤ => fun p : ℝ × SLocalProduct F A.Sf =>
        ∑ j ∈ t, c j p.2 * mode L j (Real.exp p.1))
      (fun p : ℝ × SLocalProduct F A.Sf => ∑' j, c j p.2 * mode L j (Real.exp p.1))
      Filter.atTop s := by
  apply tendstoUniformlyOn_tsum hc
  intro j p hp
  rw [norm_mul, norm_mode, mul_one]
  exact BoundedContinuousFunction.norm_coe_le_norm _ _

theorem row_eq_truncatedSeries_of_hasSum (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (v0 v1 a L : ℝ)
    (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ)
    (hsupport : tsupport W1 ⊆ Set.Ioo v0 v1)
    (hlog : ∀ v ∈ Set.Icc v0 v1, 0 < v → Real.log v ∈ Set.Icc a (a + L))
    (hsum : ∀ v, 0 < v → Real.log v ∈ Set.Icc a (a + L) → ∀ y,
      HasSum (fun j : ℤ => c j y * mode L j v) (row A W0 W1 v y)) :
    ∀ v, 0 < v → ∀ y, row A W0 W1 v y = truncatedSeries A v0 v1 L c v y := by
  intro v hv y
  by_cases hmem : v ∈ Set.Icc v0 v1
  · simpa [truncatedSeries, hmem] using (hsum v hv (hlog v hmem hv) y).tsum_eq.symm
  · simp [truncatedSeries, hmem, row_eq_zero_outside_range A W0 W1 hsupport hmem y]

theorem tendstoUniformlyOn_row_of_hasSum (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (a L : ℝ)
    (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ)
    (hc : Summable (fun j => ‖c j‖))
    (hsum : ∀ v, 0 < v → Real.log v ∈ Set.Icc a (a + L) → ∀ y,
      HasSum (fun j : ℤ => c j y * mode L j v) (row A W0 W1 v y)) :
    TendstoUniformlyOn
      (fun t : Finset ℤ => fun p : ℝ × SLocalProduct F A.Sf =>
        ∑ j ∈ t, c j p.2 * mode L j (Real.exp p.1))
      (fun p : ℝ × SLocalProduct F A.Sf => row A W0 W1 (Real.exp p.1) p.2)
      Filter.atTop (Set.Icc a (a + L) ×ˢ Set.univ) := by
  apply (tendstoUniformlyOn_modes A c hc L _).congr_right
  intro p hp
  exact (hsum _ (Real.exp_pos _) (by simpa only [Real.log_exp] using hp.1) _).tsum_eq

theorem continuous_ell_val_exp (A : SArithmeticData F) :
    Continuous (fun u : ℝ => (ProbeSheet.ell A (Real.exp u)).val) := by
  have hc := A.continuous_radialSection.comp
    (show Continuous (fun u : ℝ => (⟨Real.exp u, Real.exp_pos u⟩ : {T : ℝ // 0 < T})) from
      Real.continuous_exp.subtype_mk _)
  have hh : (fun u : ℝ => (ProbeSheet.ell A (Real.exp u)).val) =
    fun u => ((fun w => ((A.radialSection (Real.exp u) (Real.exp_pos u)).1 w).val),
      fun v => ((A.radialSection (Real.exp u) (Real.exp_pos u)).2 v).val) := by
    funext u
    simp only [ProbeSheet.ell, dif_pos (Real.exp_pos u)]
    rfl
  rw [hh]
  apply Continuous.prodMk
  · exact continuous_pi (fun w => Units.continuous_val.comp ((continuous_apply w).comp (continuous_fst.comp hc)))
  · exact continuous_pi (fun v => Units.continuous_val.comp ((continuous_apply v).comp (continuous_snd.comp hc)))

theorem exists_positive_support_range (W1 : ProbeRealAnnularWeight) :
    ∃ v0 v1 : ℝ, 0 < v0 ∧ v0 < v1 ∧ tsupport W1 ⊆ Set.Ioo v0 v1 := by
  obtain ⟨m, hm, hmin⟩ := W1.compactSupport.exists_forall_le' continuous_id.continuousOn
    (fun v hv => W1.support_positive hv)
  obtain ⟨M, hM⟩ := W1.compactSupport.bddAbove
  refine ⟨m / 2, max M m + 1, by linarith, ?_, ?_⟩
  · have := le_max_right M m
    linarith
  · intro v hv
    constructor
    · have h : m ≤ v := hmin v hv
      linarith
    · have h := hM hv
      have := le_max_left M m
      linarith

theorem exists_log_period {v0 v1 : ℝ} (hv0 : 0 < v0) (hv1 : v0 < v1) :
    ∃ a L : ℝ, 0 < L ∧ a < Real.log v0 ∧ Real.log v1 < a + L ∧
      ∀ v ∈ Set.Icc v0 v1, Real.log v ∈ Set.Icc a (a + L) := by
  have hlog : Real.log v0 < Real.log v1 := Real.log_lt_log hv0 hv1
  refine ⟨Real.log v0 - 1, Real.log v1 - Real.log v0 + 2, by linarith,
    by linarith, by linarith, ?_⟩
  intro v hv
  have hvpos : 0 < v := hv0.trans_le hv.1
  have hleft := Real.log_le_log hv0 hv.1
  have hright := Real.log_le_log hvpos hv.2
  constructor <;> linarith

theorem exists_compact_annulus (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (hcompact : HasCompactSupport W0) (hannular : tsupport W0 ⊆ {x | IsUnit x})
    {v0 v1 : ℝ} (hv0 : 0 < v0) (hv1 : v0 < v1) :
    ∃ K : Set (SLocalProduct F A.Sf), IsCompact K ∧ K ⊆ {x | IsUnit x} ∧
      ∀ v ∈ Set.Icc v0 v1, ∀ x ∈ tsupport W0, (ProbeSheet.ell A v).val * x ∈ K := by
  let f : ℝ × SLocalProduct F A.Sf → SLocalProduct F A.Sf :=
    fun p => (ProbeSheet.ell A (Real.exp p.1)).val * p.2
  have hf : Continuous f := ((continuous_ell_val_exp A).comp continuous_fst).mul continuous_snd
  let T := Set.Icc (Real.log v0) (Real.log v1) ×ˢ tsupport W0
  refine ⟨f '' T, (isCompact_Icc.prod hcompact).image hf, ?_, ?_⟩
  · rintro y ⟨⟨u, x⟩, hx, rfl⟩
    exact (ProbeSheet.ell A (Real.exp u)).isUnit.mul (hannular hx.2)
  · intro v hv x hx
    have hvpos := hv0.trans_le hv.1
    refine ⟨(Real.log v, x), ⟨?_, hx⟩, ?_⟩
    · exact ⟨Real.log_le_log hv0 hv.1, Real.log_le_log hvpos hv.2⟩
    · simp [f, Real.exp_log hvpos]

theorem row_eq_zero_outside_annulus (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) {v0 v1 : ℝ} (K : Set (SLocalProduct F A.Sf))
    (hsupport : tsupport W1 ⊆ Set.Ioo v0 v1)
    (hK : ∀ v ∈ Set.Icc v0 v1, ∀ x ∈ tsupport W0, (ProbeSheet.ell A v).val * x ∈ K)
    {v : ℝ} {y : SLocalProduct F A.Sf} (hy : y ∉ K) : row A W0 W1 v y = 0 := by
  by_cases hv : W1 v = 0
  · simp [row, hv]
  have hvinterval : v ∈ Set.Icc v0 v1 :=
    Set.Ioo_subset_Icc_self (hsupport (subset_tsupport W1 hv))
  have hw : W0 (y * (ProbeSheet.ell A v)⁻¹.val) = 0 := by
    by_contra hw
    have hx := hK v hvinterval _ (subset_tsupport W0 hw)
    apply hy
    convert hx using 1
    simp [mul_left_comm, mul_assoc]
  simp [row, hw]

theorem coefficient_tsupport_subset (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) {v0 v1 : ℝ} (K : Set (SLocalProduct F A.Sf))
    (hsupport : tsupport W1 ⊆ Set.Ioo v0 v1) (hclosed : IsClosed K)
    (hK : ∀ v ∈ Set.Icc v0 v1, ∀ x ∈ tsupport W0, (ProbeSheet.ell A v).val * x ∈ K)
    (a L : ℝ) (j : ℤ) : tsupport (coefficient A W0 W1 a L j) ⊆ K := by
  apply closure_minimal _ hclosed
  intro y hy
  by_contra hyK
  have hz : coefficient A W0 W1 a L j y = 0 := by
    simp only [coefficient, row_eq_zero_outside_annulus A W0 W1 K hsupport hK hyK, zero_mul,
      integral_zero, mul_zero]
  exact hy hz

theorem separation_of_coefficients (A : SArithmeticData F)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (v0 v1 a L : ℝ) (K : Set (SLocalProduct F A.Sf))
    (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ)
    (hv0 : 0 < v0) (hv1 : v0 < v1) (hL : 0 < L)
    (ha : a < Real.log v0) (hb : Real.log v1 < a + L)
    (hsupport : tsupport W1 ⊆ Set.Ioo v0 v1)
    (hcompact : IsCompact K) (hannular : K ⊆ {x | IsUnit x})
    (hK : ∀ v ∈ Set.Icc v0 v1, ∀ x ∈ tsupport W0, (ProbeSheet.ell A v).val * x ∈ K)
    (hcoeff : ∀ j y, c j y = coefficient A W0 W1 a L j y)
    (hc : Summable (fun j => ‖c j‖))
    (hdecay : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℤ, ‖c j‖ ≤ C / (1 + (j : ℝ) ^ 2))
    (hsum : ∀ v, 0 < v → Real.log v ∈ Set.Icc a (a + L) → ∀ y,
      HasSum (fun j : ℤ => c j y * mode L j v) (row A W0 W1 v y)) :
    Separation A W0 W1 v0 v1 a L K c := by
  have hlog : ∀ v ∈ Set.Icc v0 v1, 0 < v → Real.log v ∈ Set.Icc a (a + L) := by
    intro v hv hvpos
    exact ⟨ha.le.trans (Real.log_le_log hv0 hv.1),
      (Real.log_le_log hvpos hv.2).trans hb.le⟩
  have hcut := row_eq_truncatedSeries_of_hasSum A W0 W1 v0 v1 a L c hsupport hlog hsum
  refine ⟨hv0, hv1, hL, ha, hb, hsupport, hcompact, hannular, hK, ?_, hcoeff,
    hc, hdecay, ?_, tendstoUniformlyOn_row_of_hasSum A W0 W1 a L c hc hsum, hcut, ?_⟩
  · intro j
    have heq : ⇑(c j) = coefficient A W0 W1 a L j := funext (hcoeff j)
    rw [heq]
    exact coefficient_tsupport_subset A W0 W1 K hsupport hcompact.isClosed hK a L j
  · intro v hv hvl y
    exact ⟨summable_norm_modes A c hc L v y, hsum v hv hvl y⟩
  · intro I y
    exact hcut _ (A.exteriorNorm_pos I) y

theorem summable_quadratic_majorant : Summable (fun j : ℤ => 1 / (1 + (j : ℝ) ^ 2)) := by
  have hs : Summable (fun j : ℤ => 1 / (j : ℝ) ^ 2) := Real.summable_one_div_int_pow.mpr (by norm_num)
  apply Summable.of_norm_bounded_eventually hs
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with j hj
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply one_div_le_one_div_of_le
  · positivity
  · linarith

theorem summable_norm_coefficients_of_quadratic_bound (A : SArithmeticData F)
    (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j : ℤ, ‖c j‖ ≤ C / (1 + (j : ℝ) ^ 2)) :
    Summable (fun j => ‖c j‖) := by
  apply (summable_quadratic_majorant.mul_left C).of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
  simpa only [mul_one_div] using hbound j

theorem continuous_weight (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0) : Continuous W0 := by
  obtain ⟨fr, fc, ff, hr, hc, hf, heq⟩ := hW0
  have hm : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
        (continuous_apply v.1)
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp
        (continuous_apply v.1)
  have he : W0 = (fun x =>
      (∏ v, fr v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).1 v)) *
      (∏ v, fc v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)) *
      ∏ v : ↥A.Sf, ff v (x.2 v)) := funext heq
  rw [he]
  apply Continuous.mul
  · apply Continuous.mul
    · apply continuous_finsetProd
      intro v hv
      exact (hr v).1.continuous.comp ((continuous_apply v).comp (continuous_fst.comp (hm.comp continuous_fst)))
    · apply continuous_finsetProd
      intro v hv
      exact (hc v).1.continuous.comp ((continuous_apply v).comp (continuous_snd.comp (hm.comp continuous_fst)))
  · apply continuous_finsetProd
    intro v hv
    exact (hf v).1.continuous.comp ((continuous_apply v).comp continuous_snd)

theorem continuous_ell_inv_exp (A : SArithmeticData F) :
    Continuous (fun u : ℝ => ((ProbeSheet.ell A (Real.exp u))⁻¹).val) := by
  have hc := A.continuous_radialSection.comp
    (show Continuous (fun u : ℝ => (⟨Real.exp u, Real.exp_pos u⟩ : {T : ℝ // 0 < T})) from
      Real.continuous_exp.subtype_mk _)
  have hh : (fun u : ℝ => ((ProbeSheet.ell A (Real.exp u))⁻¹).val) =
    fun u => ((fun w => (((A.radialSection (Real.exp u) (Real.exp_pos u)).1 w)⁻¹).val),
      fun v => (((A.radialSection (Real.exp u) (Real.exp_pos u)).2 v)⁻¹).val) := by
    funext u
    simp only [ProbeSheet.ell, dif_pos (Real.exp_pos u)]
    rfl
  rw [hh]
  apply Continuous.prodMk
  · exact continuous_pi (fun w => Units.continuous_coe_inv.comp ((continuous_apply w).comp (continuous_fst.comp hc)))
  · exact continuous_pi (fun v => Units.continuous_coe_inv.comp ((continuous_apply v).comp (continuous_snd.comp hc)))

local instance instMeasurableSpaceLogWeightSLocalProduct (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) := borel _

local instance instBorelSpaceLogWeightSLocalProduct (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

theorem continuous_row_exp (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (hW0 : Continuous W0) :
    Continuous (fun p : ℝ × SLocalProduct F A.Sf => row A W0 W1 (Real.exp p.1) p.2) := by
  have hexp : Continuous (fun p : ℝ × SLocalProduct F A.Sf => Real.exp p.1) :=
    Real.continuous_exp.comp continuous_fst
  exact ((Complex.continuous_ofReal.comp
    (hexp.rpow_const (p := -(1 / 2 : ℝ)) (fun p => Or.inl (Real.exp_ne_zero _)))).mul
    (Complex.continuous_ofReal.comp (W1.smooth.continuous.comp hexp))).mul
    (hW0.comp (continuous_snd.mul ((continuous_ell_inv_exp A).comp continuous_fst)))

theorem continuous_coefficient_of_continuous (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (hW0 : Continuous W0) (a L : ℝ) (j : ℤ) :
    Continuous (coefficient A W0 W1 a L j) := by
  change Continuous (fun y => (L : ℂ)⁻¹ * ∫ u in Set.Icc a (a + L),
    row A W0 W1 (Real.exp u) y *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (u : ℂ) / (L : ℂ)))
  have hr : Continuous (fun p : SLocalProduct F A.Sf × ℝ =>
      row A W0 W1 (Real.exp p.2) p.1) :=
    (continuous_row_exp A W0 W1 hW0).comp (continuous_snd.prodMk continuous_fst)
  have hf : Continuous (Function.uncurry (fun y u => row A W0 W1 (Real.exp u) y *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (u : ℂ) / (L : ℂ)))) :=
    hr.mul (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).div_const _))
  by_cases hL : 0 ≤ L
  · have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := a) hf (continuous_const : Continuous (fun _ : SLocalProduct F A.Sf => a + L))
    have hab : a ≤ a + L := le_add_of_nonneg_right hL
    have hi' : Continuous (fun y => (L : ℂ)⁻¹ *
        ∫ u in a..(a + L), row A W0 W1 (Real.exp u) y *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (u : ℂ) / (L : ℂ)) ∂volume) :=
      continuous_const.mul hi
    simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hi'
    exact hi'
  · have hempty : Set.Icc a (a + L) = ∅ := Set.Icc_eq_empty_of_lt (by linarith)
    simpa only [coefficient, hempty, Measure.restrict_empty, integral_zero_measure, mul_zero]
      using (continuous_const : Continuous (fun _ : SLocalProduct F A.Sf => (0 : ℂ)))

theorem exists_bounded_coefficients_on_annulus (A : SArithmeticData F)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (hW0 : Continuous W0) {v0 v1 : ℝ} (K : Set (SLocalProduct F A.Sf))
    (hsupport : tsupport W1 ⊆ Set.Ioo v0 v1) (hcompact : IsCompact K)
    (hK : ∀ v ∈ Set.Icc v0 v1, ∀ x ∈ tsupport W0, (ProbeSheet.ell A v).val * x ∈ K)
    (a L : ℝ) :
    ∃ c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ,
      (∀ j y, c j y = coefficient A W0 W1 a L j y) ∧
      (∀ j, tsupport (c j) ⊆ K) := by
  have hs (j : ℤ) := coefficient_tsupport_subset A W0 W1 K hsupport hcompact.isClosed hK a L j
  have hc (j : ℤ) := continuous_coefficient_of_continuous A W0 W1 hW0 a L j
  have hb (j : ℤ) : ∃ C, ∀ y, ‖coefficient A W0 W1 a L j y‖ ≤ C := by
    have hcs : HasCompactSupport (coefficient A W0 W1 a L j) :=
      hcompact.of_isClosed_subset (isClosed_tsupport _) (hs j)
    exact hcs.exists_bound_of_continuous (hc j)
  choose C hC using hb
  let c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ := fun j =>
    BoundedContinuousFunction.ofNormedAddCommGroup _ (hc j) (C j) (hC j)
  exact ⟨c, fun j y => rfl, hs⟩

end ProbeLogWeight

theorem probe_logweight_separation (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) (hannular : tsupport W0 ⊆ {x | IsUnit x}) :
    ∃ (v0 v1 a L : ℝ) (K : Set (SLocalProduct F A.Sf))
      (c : ℤ → SLocalProduct F A.Sf →ᵇ ℂ),
      ProbeLogWeight.Separation A W0 W1 v0 v1 a L K c := by
  obtain ⟨v0, v1, hv0, hv1, hs⟩ := ProbeLogWeight.exists_positive_support_range W1
  obtain ⟨a, L, hL, ha, hb, hlog⟩ := ProbeLogWeight.exists_log_period hv0 hv1
  obtain ⟨K, hKcompact, hKannular, hK⟩ :=
    ProbeLogWeight.exists_compact_annulus A W0 hcompact hannular hv0 hv1
  obtain ⟨c, hcoeff, _⟩ := ProbeLogWeight.exists_bounded_coefficients_on_annulus
    A W0 W1 (ProbeLogWeight.continuous_weight A W0 hW0) K hs hKcompact hK a L
  let f : SLocalProduct F A.Sf → ℝ → ℂ :=
    fun y u => ProbeLogarithmicRowCoefficients.logRow A W0 W1 u y
  have hfrow (y : SLocalProduct F A.Sf) (u : ℝ) :
      f y u = ProbeLogWeight.row A W0 W1 (Real.exp u) y := rfl
  have hfsupport : ∀ y, tsupport (f y) ⊆ Set.Icc (Real.log v0) (Real.log v1) := by
    intro y
    apply closure_minimal _ isClosed_Icc
    intro u hu
    have hv : Real.exp u ∈ Set.Icc v0 v1 := by
      by_contra hv
      exact hu (ProbeLogWeight.row_eq_zero_outside_range A W0 W1 hs hv y)
    simpa only [Real.log_exp] using
      (show Real.log (Real.exp u) ∈ Set.Icc (Real.log v0) (Real.log v1) from
        ⟨Real.log_le_log hv0 hv.1, Real.log_le_log (Real.exp_pos _) hv.2⟩)
  obtain ⟨hfsmooth, hfbound⟩ :=
    ProbeLogarithmicRowCoefficients.uniform_log_derivatives A W0 W1 hW0 hcompact hannular
  have hcf (j : ℤ) (y : SLocalProduct F A.Sf) :
      c j y = ProbeLogarithmicRowCoefficients.normalizedCoefficient (f y) a L j := hcoeff j y
  obtain ⟨C, hC, hCb⟩ := ProbeLogarithmicRowCoefficients.quadratic_coefficient_bound f a L
    (Real.log v0) (Real.log v1) hL ha hb hfsupport hfsmooth hfbound
  have hdecay (j : ℤ) : ‖c j‖ ≤ C / (1 + (j : ℝ) ^ 2) := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro y
    rw [hcf]
    exact hCb j y
  have hc : Summable (fun j : ℤ => ‖c j‖) :=
    ProbeLogWeight.summable_norm_coefficients_of_quadratic_bound A c hC hdecay
  have hsum : ∀ v, 0 < v → Real.log v ∈ Set.Icc a (a + L) → ∀ y,
      HasSum (fun j : ℤ => c j y * ProbeLogWeight.mode L j v)
        (ProbeLogWeight.row A W0 W1 v y) := by
    intro v hv hvl y
    have hsc : Summable (fun j : ℤ => ProbeLogarithmicRowCoefficients.normalizedCoefficient (f y) a L j) := by
      apply hc.of_norm_bounded
      intro j
      rw [← hcf]
      exact BoundedContinuousFunction.norm_coe_le_norm _ _
    have hh := ProbeLogarithmicRowCoefficients.hasSum_normalized_coefficients (f y) a L
      (Real.log v0) (Real.log v1) hL ha hb (hfsmooth y).continuous
      (hfsupport y) hsc (Real.log v) hvl
    simpa only [← hcf, ProbeLogWeight.mode, hfrow, Real.exp_log hv] using hh
  exact ⟨v0, v1, a, L, K, c, ProbeLogWeight.separation_of_coefficients A W0 W1
    v0 v1 a L K c hv0 hv1 hL ha hb hs hKcompact hKannular hK hcoeff hc
    ⟨C, hC, hdecay⟩ hsum⟩

end
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.GaussianRowDomination
section






namespace DedekindZetaZeroFree.ProbePoissonGaussianRowBound

noncomputable section
open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

theorem gaussian_power_bound (L x : ℝ) (hx : 0 < x) :
    x ^ L * |thetaReflectionGaussian x| ≤
      Real.exp (L ^ 2) / (2 * Real.sqrt Real.pi) := by
  rw [thetaReflectionGaussian_of_pos x hx,
    abs_of_pos (div_pos (Real.exp_pos _) (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))),
    Real.rpow_def_of_pos hx, ← mul_div_assoc, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (Real.log x - 2 * L)]

def rowMass (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (σ Z : ℝ) (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) : ℝ :=
  ‖ThetaReflectionData.forwardArithmeticWeight A D c n‖ /
      (Real.sqrt (A.exteriorNorm c.val) * A.exteriorNorm n) *
    (A.exteriorNorm c.val * A.exteriorNorm n ^ 3) ^ σ *
    |thetaReflectionGaussian (A.exteriorNorm c.val * A.exteriorNorm n ^ 3 / Z)|

private theorem mulChar_bound {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (r : R) : ‖χ r‖ ≤ 1 := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    exact (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)).le
  · simp [χ.map_nonunit hr]
private theorem phase_norm (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (x : SLocalProduct F A.Sf) : ‖ProbeAdditive.phase F A.Sf e x‖ = 1 := by
  simp [ProbeAdditive.phase, ProbeAdditive.archPhase, norm_mul, norm_prod,
    Complex.norm_exp]
private theorem gamma_bound (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (c : ExteriorSquarefreeIdeal A.cS) :
    ‖P.coefficients.gammaTwo c‖ ≤ Real.sqrt (A.exteriorNorm c.val) := by
  let D := P.coefficients
  letI := D.finiteResidue (D.generator c.val) (D.generates c.val).1
  have hc : (Fintype.card (FiniteTransform.Residue A.R.toSubring (D.generator c.val)) : ℝ) =
      A.exteriorNorm c.val := by
    rw [Fintype.card_eq_nat_card]
    change (Nat.card (A.R ⧸ Ideal.span {D.generator c.val}) : ℝ) = _
    rw [(D.generates c.val).2, A.exteriorResidue_card]
    rfl
  have hsum : ‖FiniteTransform.gaussSum A.R.toSubring (D.generator c.val)
      (D.character (D.generator c.val) ^ 2) D.additiveCharacter 1‖ ≤ A.exteriorNorm c.val := by
    unfold FiniteTransform.gaussSum FiniteTransform.gaussSumWithLifts
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : FiniteTransform.Residue A.R.toSubring (D.generator c.val), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [norm_mul, P.sameTrace, phase_norm, mul_one]
        exact mulChar_bound _ _
      _ = _ := by simpa using hc
  rw [P.gammaTwo_recipe c]
  change ‖(Real.sqrt (A.exteriorNorm c.val) : ℂ)⁻¹ * _‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hq := A.exteriorNorm_pos c.val
  have hsq := Real.sqrt_pos.mpr hq
  calc
    _ ≤ (Real.sqrt (A.exteriorNorm c.val))⁻¹ * A.exteriorNorm c.val :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hsq.le)
    _ = _ := by
      apply (inv_mul_eq_iff_eq_mul₀ hsq.ne').mpr
      exact (Real.sq_sqrt hq.le).symm.trans (by ring)
private theorem numeric_bound (σ Z qc qn : ℝ) (hZ : 0 < Z)
    (hc : 1 ≤ qc) (hn : 1 ≤ qn) :
    (1 / qn) * (qc * qn ^ 3) ^ σ *
      |thetaReflectionGaussian (qc * qn ^ 3 / Z)| ≤
    (Real.exp ((σ + 3) ^ 2) / (2 * Real.sqrt Real.pi) * Z ^ (σ + 3)) *
      qc ^ (-(5 / 2 : ℝ)) * qn ^ (-(7 : ℝ)) := by
  have hc0 : 0 < qc := by linarith
  have hn0 : 0 < qn := by linarith
  have hq : 0 < qc * qn ^ 3 := by positivity
  have hg := gaussian_power_bound (σ + 3) (qc * qn ^ 3 / Z) (div_pos hq hZ)
  have hb : |thetaReflectionGaussian (qc * qn ^ 3 / Z)| ≤
      (Real.exp ((σ + 3) ^ 2) / (2 * Real.sqrt Real.pi) * Z ^ (σ + 3)) /
        (qc * qn ^ 3) ^ (σ + 3) := by
    rw [Real.div_rpow hq.le hZ.le] at hg
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hq _)).mpr
    have hh := (mul_le_mul_of_nonneg_right hg (Real.rpow_pos_of_pos hZ (σ + 3)).le)
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hZ (σ + 3)).ne'] at hh
    simpa [mul_comm] using hh
  let C := Real.exp ((σ + 3) ^ 2) / (2 * Real.sqrt Real.pi) * Z ^ (σ + 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ (1 / qn) * (qc * qn ^ 3) ^ σ * (C / (qc * qn ^ 3) ^ (σ + 3)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * qc ^ (-(3 : ℝ)) * qn ^ (-(10 : ℝ)) := by
      rw [show (1 / qn) * (qc * qn ^ 3) ^ σ * (C / (qc * qn ^ 3) ^ (σ + 3)) =
        C * ((qc * qn ^ 3) ^ σ / (qc * qn ^ 3) ^ (σ + 3)) / qn by ring,
        ← Real.rpow_sub hq, show σ - (σ + 3) = (-3 : ℝ) by ring,
        Real.mul_rpow hc0.le (by positivity)]
      rw [← Real.rpow_natCast qn 3, ← Real.rpow_mul hn0.le,
        show ((3 : ℕ) : ℝ) * -3 = -9 by norm_num,
        show C * (qc ^ (-3 : ℝ) * qn ^ (-9 : ℝ)) / qn =
          C * qc ^ (-3 : ℝ) * (qn ^ (-9 : ℝ) / qn ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_sub hn0]
      norm_num
    _ ≤ _ := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hc (by norm_num)) hC
      · exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      · positivity
      · positivity
private theorem row_bound (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (σ Z : ℝ) (hZ : 0 < Z) (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) :
    rowMass A P.coefficients σ Z c n ≤
      (Real.exp ((σ + 3) ^ 2) / (2 * Real.sqrt Real.pi) * Z ^ (σ + 3)) *
        (A.exteriorNorm c.val) ^ (-(5 / 2 : ℝ)) * (A.exteriorNorm n) ^ (-(7 : ℝ)) := by
  have htheta : ‖P.coefficients.theta (ThetaReflectionData.forwardModulus A P.coefficients c n)‖ = 1 := by
    let m : ThetaReflectionData.Row A :=
      ⟨ThetaReflectionData.forwardModulus A P.coefficients c n,
        mul_ne_zero (P.coefficients.generates c.val).1 (pow_ne_zero _ (P.coefficients.generates n).1)⟩
    exact (congrArg norm (P.theta_principal m)).trans (Circle.norm_coe _)
  have hw : ‖ThetaReflectionData.forwardArithmeticWeight A P.coefficients c n‖ ≤
      Real.sqrt (A.exteriorNorm c.val) := by
    rw [ThetaReflectionData.forwardArithmeticWeight, norm_mul, htheta, mul_one]
    exact gamma_bound A ι η hS P c
  have hc := A.exteriorNorm_pos c.val
  have hn := A.exteriorNorm_pos n
  have hd : ‖ThetaReflectionData.forwardArithmeticWeight A P.coefficients c n‖ /
      (Real.sqrt (A.exteriorNorm c.val) * A.exteriorNorm n) ≤ 1 / A.exteriorNorm n := by
    apply (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hc) hn)).mpr
    convert hw using 1 <;> field_simp
  calc
    _ ≤ (1 / A.exteriorNorm n) *
        (A.exteriorNorm c.val * A.exteriorNorm n ^ 3) ^ σ *
        |thetaReflectionGaussian (A.exteriorNorm c.val * A.exteriorNorm n ^ 3 / Z)| := by
      unfold rowMass
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity)) (abs_nonneg _)
    _ ≤ _ := numeric_bound σ Z _ _ hZ
      (idealNorm_ge_one _ c.val.property.1) (idealNorm_ge_one _ n.property.1)

theorem gaussian_row_domination
    (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (σ Z : ℝ) (hσ : 1 < σ) (hZ : 0 < Z) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : NormalizedProbe.PrincipalData A ι η hS,
        (∀ (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior),
          rowMass A P.coefficients σ Z c n ≤
            C * (A.exteriorNorm c.val) ^ (-(5 / 2 : ℝ)) *
              (A.exteriorNorm n) ^ (-(7 : ℝ))) ∧
        Summable (fun c : ExteriorSquarefreeIdeal A.cS =>
          (A.exteriorNorm c.val) ^ (-(5 / 2 : ℝ))) ∧
        Summable (fun n : A.Exterior => (A.exteriorNorm n) ^ (-(7 : ℝ))) ∧
        Summable (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
          rowMass A P.coefficients σ Z i.1 i.2) ∧
        (∑' i : ExteriorSquarefreeIdeal A.cS × A.Exterior,
          rowMass A P.coefficients σ Z i.1 i.2) ≤
          C * (∑' c : ExteriorSquarefreeIdeal A.cS,
            (A.exteriorNorm c.val) ^ (-(5 / 2 : ℝ))) *
            (∑' n : A.Exterior, (A.exteriorNorm n) ^ (-(7 : ℝ))) := by
  let C := Real.exp ((σ + 3) ^ 2) / (2 * Real.sqrt Real.pi) * Z ^ (σ + 3)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro P
  have hb := row_bound A ι η hS P σ Z hZ
  let f : ExteriorSquarefreeIdeal A.cS → ℝ := fun c => (A.exteriorNorm c.val) ^ (-(5 / 2 : ℝ))
  let g : A.Exterior → ℝ := fun n => (A.exteriorNorm n) ^ (-(7 : ℝ))
  have hf : Summable f :=
    (ProbeExteriorIdealCount.ideal_norm_summable F A.cS (5 / 2) (by norm_num)).comp_injective
      Subtype.val_injective
  have hg : Summable g := ProbeExteriorIdealCount.ideal_norm_summable F A.cS 7 (by norm_num)
  have hf0 : ∀ c, 0 ≤ f c := fun c => Real.rpow_nonneg (A.exteriorNorm_pos c.val).le _
  have hg0 : ∀ n, 0 ≤ g n := fun n => Real.rpow_nonneg (A.exteriorNorm_pos n).le _
  have hfg : Summable (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior => f i.1 * g i.2) :=
    summable_mul_of_summable_norm
      (by simpa only [Real.norm_of_nonneg (hf0 _)] using hf)
      (by simpa only [Real.norm_of_nonneg (hg0 _)] using hg)
  have hmajor : Summable (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior => C * f i.1 * g i.2) := by
    simpa only [mul_assoc] using hfg.mul_left C
  have hm0 : ∀ i : ExteriorSquarefreeIdeal A.cS × A.Exterior,
      0 ≤ rowMass A P.coefficients σ Z i.1 i.2 := by
    intro i
    unfold rowMass
    have hc := A.exteriorNorm_pos i.1.val
    have hn := A.exteriorNorm_pos i.2
    positivity
  have hm := hmajor.of_nonneg_of_le hm0 (fun i => hb i.1 i.2)
  refine ⟨hb, hf, hg, hm, ?_⟩
  calc
    _ ≤ ∑' i : ExteriorSquarefreeIdeal A.cS × A.Exterior, C * f i.1 * g i.2 :=
      hm.tsum_le_tsum (fun i => hb i.1 i.2) hmajor
    _ = _ := by
      simp_rw [mul_assoc, tsum_mul_left]
      rw [← hf.tsum_mul_tsum hg hfg]

end
end DedekindZetaZeroFree.ProbePoissonGaussianRowBound

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.QuotientMeasureAndArithmeticInvariance
section










section

namespace DedekindZetaZeroFree
namespace NormalizedProbe
noncomputable section
open scoped NumberField Classical
open NumberField
open MeasureTheory

variable {F : Type} [Field F] [NumberField F]

local instance (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _
local instance (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩

local instance (A : SArithmeticData F) : MeasurableSpace (A.G1 ⧸ A.Gamma1) := borel _

local instance (A : SArithmeticData F) : BorelSpace (A.G1 ⧸ A.Gamma1) := ⟨rfl⟩

theorem exterior_weight_finite (A : SArithmeticData F)
    (W1 : ProbeRealAnnularWeight) (Y : ℝ) (hY : 0 < Y) :
    Set.Finite {s : A.Exterior | W1 (A.exteriorNorm s / Y) ≠ 0} := by
  obtain ⟨M, hM⟩ := W1.compactSupport.bddAbove
  let f : A.Exterior → Ideal (𝓞 F) := fun s => s.val
  have hf : Function.Injective f := fun a b h => Subtype.ext h
  refine ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌈M * Y⌉₊).preimage
    hf.injOn).subset ?_
  intro s hs
  have hb : A.exteriorNorm s / Y ≤ M := hM (subset_tsupport W1 hs)
  have hn : A.exteriorNorm s ≤ M * Y := (div_le_iff₀ hY).mp hb
  have hn' : (Ideal.absNorm s.val : ℝ) ≤ (⌈M * Y⌉₊ : ℝ) :=
    hn.trans (Nat.le_ceil _)
  exact_mod_cast hn'

def scaledIntegralRows (A : SArithmeticData F) (T : ℝ) (K : Set A.G) : Set A.R :=
  {m | ∃ k ∈ K, sLocalDiagonal F A.Sf (m : F) =
    asLocalPoint A (radialSection A T * k)}

private theorem localPoint_mul (A : SArithmeticData F) (x y : A.G) :
    asLocalPoint A (x * y) = asLocalPoint A x * asLocalPoint A y := by
  ext <;> rfl

private theorem localPoint_continuous (A : SArithmeticData F) :
    Continuous (asLocalPoint A) := by
  unfold asLocalPoint SArithmeticData.localToAdditive
  apply Continuous.prodMk
  · exact continuous_pi (fun w => Units.continuous_val.comp
      ((continuous_apply w).comp continuous_fst))
  · exact continuous_pi (fun v => Units.continuous_val.comp
      ((continuous_apply v).comp continuous_snd))

private theorem localPoint_embedding (A : SArithmeticData F) :
    Topology.IsEmbedding (asLocalPoint A) :=
  (Topology.IsEmbedding.piMap (fun _ => Units.isEmbedding_val₀)).prodMap
    (Topology.IsEmbedding.piMap (fun _ => Units.isEmbedding_val₀))

private theorem radial_continuousOn (A : SArithmeticData F) (L : Set ℝ)
    (hL : L ⊆ Set.Ioi 0) : ContinuousOn (radialSection A) L := by
  rw [continuousOn_iff_continuous_restrict]
  have hc := A.continuous_radialSection.comp
    (continuous_subtype_val.subtype_mk (fun r : L => hL r.property))
  convert hc using 1
  funext r
  change radialSection A r.val = A.radialSection r.val (hL r.property)
  exact dif_pos (hL r.property)

theorem common_finite_row_support (A : SArithmeticData F)
    (Ω : Set A.G1) (hΩ : IsCompact (closure Ω))
    (W0 : SLocalProduct F A.Sf → ℂ) (hW0 : HasCompactSupport W0)
    (hUnits : tsupport W0 ⊆ {x | IsUnit x})
    (L : Set ℝ) (hL : IsCompact L) (hLpos : L ⊆ Set.Ioi 0) :
    ∃ K : Set A.G, IsCompact K ∧
      ∀ (W1 : ProbeRealAnnularWeight), tsupport (W1 : ℝ → ℝ) ⊆ L →
      ∀ (X Y : ℝ), 0 < X → 0 < Y →
        Set.Finite (scaledIntegralRows A (X * Y) K) ∧
        ∀ (t : A.G1), t ∈ Ω → ∀ (s : A.Exterior) (m : A.R),
          W1 (A.exteriorNorm s / Y) ≠ 0 →
          W0 (sLocalDiagonal F A.Sf (m : F) *
            asLocalPoint A (((t : A.G) *
              radialSection A (A.exteriorNorm s * X))⁻¹)) ≠ 0 →
          m ∈ scaledIntegralRows A (X * Y) K := by
  let C : Set A.G := (asLocalPoint A) ⁻¹' tsupport W0
  have hCimage : asLocalPoint A '' C = tsupport W0 := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy
    · intro x hx
      let u := (hUnits hx).unit
      refine ⟨(ProbeSheet.localUnits A).symm u, ?_, ?_⟩
      · change asLocalPoint A ((ProbeSheet.localUnits A).symm u) ∈ tsupport W0
        have hu : asLocalPoint A ((ProbeSheet.localUnits A).symm u) = x := by
          change (((ProbeSheet.localUnits A) ((ProbeSheet.localUnits A).symm u) :
            (SLocalProduct F A.Sf)ˣ) : SLocalProduct F A.Sf) = x
          rw [MulEquiv.apply_symm_apply]
          exact (hUnits hx).unit_spec
        exact hu ▸ hx
      · change (((ProbeSheet.localUnits A) ((ProbeSheet.localUnits A).symm u) :
          (SLocalProduct F A.Sf)ˣ) : SLocalProduct F A.Sf) = x
        rw [MulEquiv.apply_symm_apply]
        exact (hUnits hx).unit_spec
  have hC : IsCompact C := (localPoint_embedding A).isCompact_iff.mpr
    (hCimage ▸ hW0.isCompact)
  let K : Set A.G := (Set.range fun p : (closure Ω) × L × C =>
    (p.1.val : A.G) * radialSection A p.2.1.val * p.2.2.val)
  have hK : IsCompact K := by
    have hc : Continuous (fun p : (closure Ω) × L × C =>
        (p.1.val : A.G) * radialSection A p.2.1.val * p.2.2.val) := by
      exact ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuousOn_iff_continuous_restrict.mp (radial_continuousOn A L hLpos)).comp
          (continuous_fst.comp continuous_snd))).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    letI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩ
    letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
    letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
    exact isCompact_range hc
  refine ⟨K, hK, ?_⟩
  intro W1 hW1 X Y hX hY
  have hfinite : Set.Finite (scaledIntegralRows A (X * Y) K) := by
    have hf := probe_additive_box_rows_finite F A.Sf (X * Y)
      (asLocalPoint A '' K) (hK.image (localPoint_continuous A))
    apply hf.subset
    rintro m ⟨k, hk, he⟩
    change sLocalDiagonal F A.Sf (m : F) ∈
      (fun x => ProbeAdditive.balancedDilation F A.Sf (X * Y) * x) ''
        (asLocalPoint A '' K)
    refine ⟨asLocalPoint A k, ⟨k, hk, rfl⟩, ?_⟩
    rw [he, localPoint_mul]
    simp only [radialSection, dif_pos (mul_pos hX hY), asLocalPoint,
      SArithmeticData.localToAdditive_radialSection]
  refine ⟨hfinite, ?_⟩
  intro t ht s m hs hm
  let r := A.exteriorNorm s / Y
  have hr : r ∈ L := hW1 (subset_tsupport W1 hs)
  have hrpos : 0 < r := hLpos hr
  let x := sLocalDiagonal F A.Sf (m : F) *
    asLocalPoint A (((t : A.G) * radialSection A (A.exteriorNorm s * X))⁻¹)
  have hx : x ∈ tsupport W0 := subset_tsupport W0 hm
  let u := (hUnits hx).unit
  let c := (ProbeSheet.localUnits A).symm u
  have hc : asLocalPoint A c = x := by
    change (((ProbeSheet.localUnits A) ((ProbeSheet.localUnits A).symm u) :
      (SLocalProduct F A.Sf)ˣ) : SLocalProduct F A.Sf) = x
    rw [MulEquiv.apply_symm_apply]
    exact (hUnits hx).unit_spec
  have hcC : c ∈ C := by
    change asLocalPoint A c ∈ tsupport W0
    rw [hc]
    exact hx
  refine ⟨(t : A.G) * radialSection A r * c, ?_, ?_⟩
  · exact ⟨(⟨t, subset_closure ht⟩, ⟨r, hr⟩, ⟨c, hcC⟩), rfl⟩
  · have hscale : radialSection A (X * Y) * radialSection A r =
        radialSection A (A.exteriorNorm s * X) := by
      simp only [radialSection, dif_pos (mul_pos hX hY), dif_pos hrpos,
        dif_pos (mul_pos (A.exteriorNorm_pos s) hX)]
      rw [← A.radialSection_mul]
      congr 1
      dsimp [r]
      field_simp
    have he : radialSection A (X * Y) * ((t : A.G) * radialSection A r * c) =
        ((t : A.G) * radialSection A (A.exteriorNorm s * X)) * c := by
      calc
        _ = (t : A.G) * (radialSection A (X * Y) * radialSection A r) * c := by ac_rfl
        _ = _ := by rw [hscale]
    rw [he, localPoint_mul, hc]
    dsimp [x]
    have hinv : asLocalPoint A ((t : A.G) * radialSection A (A.exteriorNorm s * X)) *
        asLocalPoint A (((t : A.G) * radialSection A (A.exteriorNorm s * X))⁻¹) = 1 := by
      rw [← localPoint_mul, mul_inv_cancel]
      rfl
    calc
      _ = sLocalDiagonal F A.Sf (m : F) * 1 := (mul_one _).symm
      _ = _ := by rw [← hinv]; ac_rfl

theorem original_zero_row (A : SArithmeticData F)
    (W0 : SLocalProduct F A.Sf → ℂ) (hUnits : tsupport W0 ⊆ {x | IsUnit x})
    (t : A.G1) (T : ℝ) :
    W0 (sLocalDiagonal F A.Sf (0 : F) *
      asLocalPoint A (((t : A.G) * radialSection A T)⁻¹)) = 0 := by
  have hz : W0 (0 : SLocalProduct F A.Sf) = 0 := by
    by_contra h
    have hu := hUnits (subset_tsupport W0 (show (0 : SLocalProduct F A.Sf) ∈
      Function.support W0 from h))
    exact not_isUnit_zero hu
  have hd : sLocalDiagonal F A.Sf (0 : F) = 0 := by
    ext <;> simp [sLocalDiagonal]
  rw [hd, zero_mul, hz]

set_option maxHeartbeats 800000

private theorem annular_weight_continuous (A : SArithmeticData F)
    (W : SLocalProduct F A.Sf → ℂ)
    (hW : ProbeWeight.IsAnnularTensor F A.Sf W) : Continuous W := by
  obtain ⟨fr, fc, ff, hr, hc, hf, heq⟩ := hW
  have hm : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
        (continuous_apply v.1)
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp
        (continuous_apply v.1)
  rw [show W = _ from funext heq]
  apply Continuous.mul
  · apply Continuous.mul
    · apply continuous_finsetProd
      intro v hv
      exact (hr v).1.continuous.comp ((continuous_apply v).comp
        (continuous_fst.comp (hm.comp continuous_fst)))
    · apply continuous_finsetProd
      intro v hv
      exact (hc v).1.continuous.comp ((continuous_apply v).comp
        (continuous_snd.comp (hm.comp continuous_fst)))
  · apply continuous_finsetProd
    intro v hv
    exact (hf v).1.continuous.comp ((continuous_apply v).comp continuous_snd)

private theorem residue_character_norm_le_one {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (r : R) : ‖χ r‖ ≤ 1 := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    exact (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)).le
  · simp [χ.map_nonunit hr]

theorem principal_rowB_absolutely_convergent (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (m : ThetaReflectionData.Row A)
    (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
      ‖ThetaReflectionData.forwardSummand A P.coefficients m Z i.1 i.2‖) := by
  obtain ⟨C, hC, hdom⟩ := ProbePoissonGaussianRowBound.gaussian_row_domination
    A σ η hS 2 Z (by norm_num) hZ
  have hs := (hdom P).2.2.2.1
  refine hs.of_nonneg_of_le (fun i => norm_nonneg _) ?_
  intro i
  let D := P.coefficients
  letI := D.finiteResidue (ThetaReflectionData.forwardModulus A D i.1 i.2)
    (mul_ne_zero (D.generates i.1.val).1 (pow_ne_zero _ (D.generates i.2).1))
  have hc : ‖ThetaReflectionData.forwardRowCharacter A D i.1 i.2 m.val‖ ≤ 1 :=
    residue_character_norm_le_one _ _
  have hq : 1 ≤ A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3 :=
    one_le_mul_of_one_le_of_one_le (idealNorm_ge_one _ i.1.val.property.1)
      (one_le_pow₀ (idealNorm_ge_one _ i.2.property.1))
  have hp : 1 ≤ (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3) ^ (2 : ℝ) :=
    Real.one_le_rpow hq (by norm_num)
  have hd : 0 ≤ Real.sqrt (A.exteriorNorm i.1.val) * A.exteriorNorm i.2 := by
    have := A.exteriorNorm_pos i.2
    positivity
  have hn := norm_nonneg (ThetaReflectionData.forwardArithmeticWeight A D i.1 i.2)
  have hg := abs_nonneg (thetaReflectionGaussian
    (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3 / Z))
  change _ ≤ ProbePoissonGaussianRowBound.rowMass A D 2 Z i.1 i.2
  rw [ThetaReflectionData.forwardSummand, norm_div, norm_mul, norm_mul,
    norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (A.exteriorNorm_pos i.2)]
  unfold ProbePoissonGaussianRowBound.rowMass
  calc
    _ ≤ ‖ThetaReflectionData.forwardArithmeticWeight A D i.1 i.2‖ *
        |thetaReflectionGaussian (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3 / Z)| /
        (Real.sqrt (A.exteriorNorm i.1.val) * A.exteriorNorm i.2) := by
      apply div_le_div_of_nonneg_right _ hd
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc hn) hg
    _ = (‖ThetaReflectionData.forwardArithmeticWeight A D i.1 i.2‖ /
        (Real.sqrt (A.exteriorNorm i.1.val) * A.exteriorNorm i.2)) *
        |thetaReflectionGaussian (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3 / Z)| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (div_nonneg hn hd) hp) hg

def expandedProbeSummand (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (X Y Z : ℝ) (t : A.G1) (s : A.Exterior) (m : A.R)
    (i : ExteriorSquarefreeIdeal A.cS × A.Exterior) : ℂ :=
  if hm : m = 0 then 0 else
    (Y⁻¹ : ℂ) * (W1 (A.exteriorNorm s / Y) : ℂ) *
      (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹ * gaussRow A D s m *
      W0 (sLocalDiagonal F A.Sf (m : F) *
        asLocalPoint A (((t : A.G) * radialSection A (A.exteriorNorm s * X))⁻¹)) *
      ThetaReflectionData.forwardSummand A D ⟨m, hm⟩ Z i.1 i.2

set_option synthInstance.maxHeartbeats 200000 in
theorem principal_inserted_absolutely_convergent (A : SArithmeticData F)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (X Y Z : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (t : A.G1) :
    Summable (fun j : A.Exterior × A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior) =>
      ‖expandedProbeSummand A P.coefficients P.W0 P.W1 X Y Z t
        j.1 j.2.1 j.2.2‖) := by
  obtain ⟨K, hK, hrows⟩ := common_finite_row_support A {t}
    (by rw [isClosed_singleton.closure_eq]; exact isCompact_singleton) P.W0 P.compactSupport P.supportUnits
    (tsupport (P.W1 : ℝ → ℝ)) P.W1.compactSupport P.W1.support_positive
  obtain ⟨hfinite, hsupport⟩ := hrows P.W1 (Set.Subset.refl _) X Y hX hY
  let f := fun j : A.Exterior × A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior) =>
    ‖expandedProbeSummand A P.coefficients P.W0 P.W1 X Y Z t j.1 j.2.1 j.2.2‖
  have hinner : ∀ s m, Summable (fun i => f (s, m, i)) := by
    intro s m
    by_cases hm : m = 0
    · simp [f, expandedProbeSummand, hm]
    · simpa only [f, expandedProbeSummand, dif_neg hm, norm_mul] using
        (principal_rowB_absolutely_convergent A σ η hS P ⟨m, hm⟩ Z hZ).mul_left
          ‖(Y⁻¹ : ℂ) * (P.W1 (A.exteriorNorm s / Y) : ℂ) *
            (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹ *
            gaussRow A P.coefficients s m * P.W0
              (sLocalDiagonal F A.Sf (m : F) *
                asLocalPoint A (((t : A.G) * radialSection A (A.exteriorNorm s * X))⁻¹))‖
  have hzero : ∀ s m, P.W1 (A.exteriorNorm s / Y) = 0 ∨
      m ∉ scaledIntegralRows A (X * Y) K → ∀ i, f (s, m, i) = 0 := by
    intro s m h i
    have hw : P.W1 (A.exteriorNorm s / Y) = 0 ∨
        P.W0 (sLocalDiagonal F A.Sf (m : F) *
          asLocalPoint A (((t : A.G) * radialSection A (A.exteriorNorm s * X))⁻¹)) = 0 := by
      rcases h with h | h
      · exact Or.inl h
      · by_cases hs : P.W1 (A.exteriorNorm s / Y) = 0
        · exact Or.inl hs
        · exact Or.inr (by by_contra hn; exact h (hsupport t (by simp) s m hs hn))
    rcases hw with hw | hw <;>
      simp only [f, expandedProbeSummand, hw, Complex.ofReal_zero, mul_zero,
        zero_mul, dite_eq_ite, ite_self, norm_zero]
  apply (summable_prod_of_nonneg (fun j => norm_nonneg _)).mpr
  refine ⟨?_, ?_⟩
  · intro s
    apply (summable_prod_of_nonneg (fun j => norm_nonneg _)).mpr
    refine ⟨hinner s, ?_⟩
    apply summable_of_hasFiniteSupport
    apply hfinite.subset
    intro m hm
    by_contra hn
    apply hm
    change (∑' i, f (s, m, i)) = 0
    simp only [hzero s m (Or.inr hn), tsum_zero]
  · apply summable_of_hasFiniteSupport
    apply (exterior_weight_finite A P.W1 Y hY).subset
    intro s hs
    by_contra hn
    apply hs
    change (∑' j : A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior), f (s, j)) = 0
    have hz : ∀ j : A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior), f (s, j) = 0 :=
      fun j => hzero s j.1 (Or.inl (not_ne_iff.mp hn)) j.2
    simp only [hz, tsum_zero]

set_option maxHeartbeats 800000 in

theorem principal_integrated_absolutely_convergent (A : SArithmeticData F)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (X Y Z : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    (∑' j : A.Exterior × A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior),
      ∫⁻ t in P.domain.domain,
        ENNReal.ofReal ‖expandedProbeSummand A P.coefficients P.W0 P.W1 X Y Z t
          j.1 j.2.1 j.2.2‖ ∂P.domain.measure) < ⊤ := by
  letI := P.domain.haar
  have hmass : P.domain.measure P.domain.domain < ⊤ :=
    (measure_mono subset_closure).trans_lt P.domain.relativelyCompact.measure_lt_top
  obtain ⟨K, _, hK⟩ := common_finite_row_support A P.domain.domain
    P.domain.relativelyCompact P.W0 P.compactSupport P.supportUnits
    (tsupport (P.W1 : ℝ → ℝ)) P.W1.compactSupport P.W1.support_positive
  obtain ⟨hM, hsupp⟩ := hK P.W1 (Set.Subset.refl _) X Y hX hY
  let M := hM.toFinset
  let S := (exterior_weight_finite A P.W1 Y hY).toFinset
  let f := fun (s : A.Exterior) (m : A.R)
      (i : ExteriorSquarefreeIdeal A.cS × A.Exterior) =>
    ∫⁻ t in P.domain.domain,
      ENNReal.ofReal ‖expandedProbeSummand A P.coefficients P.W0 P.W1 X Y Z t s m i‖
      ∂P.domain.measure
  have hz : ∀ s m, s ∉ S ∨ m ∉ M → ∀ i, f s m i = 0 := by
    intro s m h i
    apply setLIntegral_eq_zero P.domain.measurable
    intro t ht
    have hw : P.W1 (A.exteriorNorm s / Y) = 0 ∨
        P.W0 (sLocalDiagonal F A.Sf (m : F) *
          asLocalPoint A (((t : A.G) * radialSection A (A.exteriorNorm s * X))⁻¹)) = 0 := by
      rcases h with h | h
      · exact Or.inl (not_ne_iff.mp (fun hn => h
          ((exterior_weight_finite A P.W1 Y hY).mem_toFinset.mpr hn)))
      · by_cases hs : P.W1 (A.exteriorNorm s / Y) = 0
        · exact Or.inl hs
        · apply Or.inr
          by_contra hn
          exact h (hM.mem_toFinset.mpr (hsupp t ht s m hs hn))
    rcases hw with hw | hw <;>
      simp only [expandedProbeSummand, hw, Complex.ofReal_zero, mul_zero, zero_mul,
        dite_eq_ite, ite_self, norm_zero, ENNReal.ofReal_zero, Pi.zero_apply]
  obtain ⟨B, hB⟩ := (annular_weight_continuous A P.W0 P.annular).norm.bddAbove_range_of_hasCompactSupport P.compactSupport.norm
  have hbound : ∀ x, ‖P.W0 x‖ ≤ B := fun x => hB ⟨x, rfl⟩
  have hBpos : 0 ≤ B := (norm_nonneg (P.W0 0)).trans (hbound 0)
  have hi : ∀ s m, (∑' i, f s m i) < ⊤ := by
    intro s m
    by_cases hm : m = 0
    · subst m
      simp [f, expandedProbeSummand]
    · let C : ℝ := ‖(Y⁻¹ : ℂ) * (P.W1 (A.exteriorNorm s / Y) : ℂ) *
          (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹ * gaussRow A P.coefficients s m‖ * B
      have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hBpos
      have hd : ∀ i, f s m i ≤ ENNReal.ofReal
          (C * ‖ThetaReflectionData.forwardSummand A P.coefficients ⟨m, hm⟩ Z i.1 i.2‖) *
            P.domain.measure P.domain.domain := by
        intro i
        calc
          f s m i ≤ ∫⁻ t in P.domain.domain, ENNReal.ofReal
              (C * ‖ThetaReflectionData.forwardSummand A P.coefficients ⟨m, hm⟩ Z i.1 i.2‖)
              ∂P.domain.measure := by
            apply lintegral_mono
            intro t
            apply ENNReal.ofReal_le_ofReal
            simp only [expandedProbeSummand, dif_neg hm, norm_mul]
            simp only [C, norm_mul]
            gcongr
            exact hbound _
          _ = _ := by simp
      calc
        (∑' i, f s m i) ≤ ∑' i : ExteriorSquarefreeIdeal A.cS × A.Exterior, ENNReal.ofReal
            (C * ‖ThetaReflectionData.forwardSummand A P.coefficients ⟨m, hm⟩ Z i.1 i.2‖) *
              P.domain.measure P.domain.domain := by
                exact ENNReal.tsum_le_tsum (f := fun i => f s m i) hd
        _ = (∑' i : ExteriorSquarefreeIdeal A.cS × A.Exterior, ENNReal.ofReal
            (C * ‖ThetaReflectionData.forwardSummand A P.coefficients ⟨m, hm⟩ Z i.1 i.2‖)) *
              P.domain.measure P.domain.domain := ENNReal.tsum_mul_right
        _ < ⊤ := ENNReal.mul_lt_top
          (((principal_rowB_absolutely_convergent A σ η hS P ⟨m, hm⟩ Z hZ).mul_left C).tsum_ofReal_lt_top) hmass
  change (∑' j : A.Exterior × A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior),
    f j.1 j.2.1 j.2.2) < ⊤
  rw [ENNReal.tsum_prod (f := fun (s : A.Exterior) (j : A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior)) => f s j.1 j.2)]
  rw [tsum_eq_sum (s := S)]
  · apply ENNReal.sum_lt_top.mpr
    intro s hs
    rw [ENNReal.tsum_prod (f := fun m i => f s m i)]
    rw [tsum_eq_sum (s := M)]
    · exact ENNReal.sum_lt_top.mpr (fun m hm => hi s m)
    · intro m hm
      simp only [hz s m (Or.inr hm), tsum_zero]
  · intro s hs
    have he : ∀ j : A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior),
        f s j.1 j.2 = 0 := fun j => hz s j.1 (Or.inl hs) j.2
    simp only [he, tsum_zero]

theorem principal_expansion_valid (A : SArithmeticData F)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (X Y Z : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    (∀ j : A.Exterior × A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior),
      IntegrableOn (fun t => expandedProbeSummand A P.coefficients P.W0 P.W1 X Y Z t
        j.1 j.2.1 j.2.2) P.domain.domain P.domain.measure) ∧
    (∀ t, integrand A P.coefficients P.domain P.W0 P.W1 X Y Z t =
      ∑' j : A.Exterior × A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior),
        expandedProbeSummand A P.coefficients P.W0 P.W1 X Y Z t
          j.1 j.2.1 j.2.2) ∧
    probe A P.coefficients P.domain P.W0 P.W1 X Y Z =
      ∑' j : A.Exterior × A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior),
        ∫ t in P.domain.domain,
          expandedProbeSummand A P.coefficients P.W0 P.W1 X Y Z t
            j.1 j.2.1 j.2.2 ∂P.domain.measure := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have hcount := (ProbeExteriorIdealCount.ideal_norm_summable F A.cS 2
    (by norm_num)).countable_support
  have hall : Function.support (fun I : A.Exterior =>
      (idealNorm I.val) ^ (-(2 : ℝ))) = Set.univ := by
    ext I
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (Real.rpow_pos_of_pos (A.exteriorNorm_pos I) _).ne'
  rw [hall] at hcount
  letI : Countable A.Exterior := Set.countable_univ_iff.mp hcount
  letI : Countable (ExteriorSquarefreeIdeal A.cS) :=
    inferInstanceAs (Countable {I : A.Exterior // Squarefree I.val})
  letI := P.domain.haar
  let f := fun (j : A.Exterior × A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior))
    (t : A.G1) => expandedProbeSummand A P.coefficients P.W0 P.W1 X Y Z t
      j.1 j.2.1 j.2.2
  have hw : ∀ s m, Continuous (fun t : A.G1 => P.W0
      (sLocalDiagonal F A.Sf (m : F) *
        asLocalPoint A (((t : A.G) * radialSection A (A.exteriorNorm s * X))⁻¹))) := by
    intro s m
    have hc : Continuous (asLocalPoint A) := by
      unfold asLocalPoint SArithmeticData.localToAdditive
      apply Continuous.prodMk
      · exact continuous_pi (fun w => Units.continuous_val.comp
          ((continuous_apply w).comp continuous_fst))
      · exact continuous_pi (fun v => Units.continuous_val.comp
          ((continuous_apply v).comp continuous_snd))
    exact (ProbeLogWeight.continuous_weight A P.W0 P.annular).comp
      (continuous_const.mul (hc.comp ((continuous_subtype_val.mul continuous_const).inv)))
  have hc : ∀ j, Continuous (f j) := by
    intro j
    dsimp [f]
    unfold expandedProbeSummand
    split
    · exact continuous_const
    · exact (continuous_const.mul (hw j.1 j.2.1)).mul continuous_const
  have hi : ∀ j, IntegrableOn (f j) P.domain.domain P.domain.measure := fun j =>
    ((hc j).continuousOn.integrableOn_compact P.domain.relativelyCompact).mono_set
      subset_closure
  have heq : ∀ t, integrand A P.coefficients P.domain P.W0 P.W1 X Y Z t =
      ∑' j, f j t := by
    intro t
    have hs : Summable (fun j => f j t) :=
      (principal_inserted_absolutely_convergent A σ η hS P X Y Z hX hY hZ t).of_norm
    rw [hs.tsum_prod]
    unfold integrand
    rw [← tsum_mul_left]
    apply tsum_congr
    intro s
    rw [(hs.prod_factor s).tsum_prod]
    simp only [← tsum_mul_left]
    apply tsum_congr
    intro m
    by_cases hm : m = 0
    · subst m
      simp [f, expandedProbeSummand, rowB]
    · simp only [f, expandedProbeSummand, dif_neg hm, rowB,
        ThetaReflectionData.forwardB]
      simp only [← tsum_mul_left]
      congr 1
      ring
  refine ⟨hi, heq, ?_⟩
  unfold probe
  simp only [heq]
  apply integral_tsum (fun j => (hi j).aestronglyMeasurable)
  simpa only [f, ofReal_norm_eq_enorm] using
    (principal_integrated_absolutely_convergent A σ η hS P X Y Z hX hY hZ).ne

end
end NormalizedProbe
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.GaussianDoubleMomentSummability
section






namespace DedekindZetaZeroFree
namespace NormalizedProbe

noncomputable section
open scoped NumberField

variable {F : Type} [Field F] [NumberField F]

def gaussianDoubleMomentSummand (A : SArithmeticData F) (β Z : ℝ)
    (i : ExteriorSquarefreeIdeal A.cS × A.Exterior) : ℝ :=
  (A.exteriorNorm i.1.val).rpow (β - 1 / 2) *
    (A.exteriorNorm i.2).rpow (3 * β - 1) *
    thetaReflectionGaussian (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3 / Z)

private theorem thetaReflectionGaussian_nonneg (x : ℝ) : 0 ≤ thetaReflectionGaussian x := by
  unfold thetaReflectionGaussian
  split
  · positivity
  · exact le_refl 0

private theorem gauss_pow_bound (B Z x : ℝ) (hZ : 0 < Z) (hx : 0 < x) :
    thetaReflectionGaussian (x / Z) ≤
      Real.exp (B ^ 2) * Z ^ B / (2 * Real.sqrt Real.pi) * x ^ (-B) := by
  rw [thetaReflectionGaussian_of_pos _ (div_pos hx hZ)]
  have hnum : Real.exp (-(Real.log (x / Z)) ^ 2 / 4) ≤
      Real.exp (B ^ 2) * Z ^ B * x ^ (-B) := by
    rw [Real.log_div hx.ne' hZ.ne']
    have e1 : Real.exp (-(Real.log x - Real.log Z) ^ 2 / 4) ≤
        Real.exp (B ^ 2) * Real.exp (-B * (Real.log x - Real.log Z)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (B - (Real.log x - Real.log Z) / 2)]
    have hxa : Real.exp ((-B) * Real.log x) = x ^ (-B) := by
      rw [show (-B) * Real.log x = Real.log x * (-B) by ring,
        ← Real.rpow_def_of_pos hx (-B)]
    have hZb : Real.exp (B * Real.log Z) = Z ^ B := by
      rw [show B * Real.log Z = Real.log Z * B by ring,
        ← Real.rpow_def_of_pos hZ B]
    have e2 : Real.exp (-B * (Real.log x - Real.log Z)) = Z ^ B * x ^ (-B) := by
      rw [show -B * (Real.log x - Real.log Z) = (-B) * Real.log x + B * Real.log Z by ring]
      rw [Real.exp_add, hxa, hZb]
      ring
    calc Real.exp (-(Real.log x - Real.log Z) ^ 2 / 4)
        ≤ Real.exp (B ^ 2) * Real.exp (-B * (Real.log x - Real.log Z)) := e1
      _ = Real.exp (B ^ 2) * (Z ^ B * x ^ (-B)) := by rw [e2]
      _ = Real.exp (B ^ 2) * Z ^ B * x ^ (-B) := by ring
  calc Real.exp (-(Real.log (x / Z)) ^ 2 / 4) / (2 * Real.sqrt Real.pi)
      ≤ (Real.exp (B ^ 2) * Z ^ B * x ^ (-B)) / (2 * Real.sqrt Real.pi) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = Real.exp (B ^ 2) * Z ^ B / (2 * Real.sqrt Real.pi) * x ^ (-B) := by ring

private theorem rpow_three {x B : ℝ} (hx : 0 ≤ x) :
    (x ^ 3) ^ (-B) = x ^ (-(3 * B)) := by
  rw [← Real.rpow_natCast_mul hx 3 (-B)]
  congr 1
  ring

private theorem summand_le (A : SArithmeticData F) (β Z B : ℝ) (hZ : 0 < Z)
    (i : ExteriorSquarefreeIdeal A.cS × A.Exterior) :
    gaussianDoubleMomentSummand A β Z i ≤
      Real.exp (B ^ 2) * Z ^ B / (2 * Real.sqrt Real.pi) *
        (A.exteriorNorm i.1.val) ^ (β - 1 / 2 - B) *
        (A.exteriorNorm i.2) ^ (3 * β - 1 - 3 * B) := by
  have hqc : 0 < A.exteriorNorm i.1.val :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ i.1.val.property.1)
  have hqn : 0 < A.exteriorNorm i.2 :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ i.2.property.1)
  have hx : 0 < A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3 := by positivity
  have hg := gauss_pow_bound B Z (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3) hZ hx
  have hab : 0 ≤ (A.exteriorNorm i.1.val) ^ (β - 1 / 2) *
      (A.exteriorNorm i.2) ^ (3 * β - 1) :=
    mul_nonneg (Real.rpow_nonneg hqc.le _) (Real.rpow_nonneg (by positivity) _)
  have hsplit : (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3) ^ (-B) =
      (A.exteriorNorm i.1.val) ^ (-B) * (A.exteriorNorm i.2) ^ (-(3 * B)) := by
    rw [Real.mul_rpow hqc.le (by positivity : (0:ℝ) ≤ A.exteriorNorm i.2 ^ 3),
      rpow_three hqn.le]
  calc gaussianDoubleMomentSummand A β Z i
      = (A.exteriorNorm i.1.val) ^ (β - 1 / 2) * (A.exteriorNorm i.2) ^ (3 * β - 1) *
          thetaReflectionGaussian (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3 / Z) :=
        rfl
    _ ≤ (A.exteriorNorm i.1.val) ^ (β - 1 / 2) * (A.exteriorNorm i.2) ^ (3 * β - 1) *
          (Real.exp (B ^ 2) * Z ^ B / (2 * Real.sqrt Real.pi) *
            (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3) ^ (-B)) :=
        mul_le_mul_of_nonneg_left hg hab
    _ = Real.exp (B ^ 2) * Z ^ B / (2 * Real.sqrt Real.pi) *
          ((A.exteriorNorm i.1.val) ^ (β - 1 / 2) * (A.exteriorNorm i.1.val) ^ (-B)) *
          ((A.exteriorNorm i.2) ^ (3 * β - 1) * (A.exteriorNorm i.2) ^ (-(3 * B))) := by
        rw [hsplit]; ring
    _ = Real.exp (B ^ 2) * Z ^ B / (2 * Real.sqrt Real.pi) *
          (A.exteriorNorm i.1.val) ^ (β - 1 / 2 - B) *
          (A.exteriorNorm i.2) ^ (3 * β - 1 - 3 * B) := by
        rw [← Real.rpow_add hqc (β - 1 / 2) (-B),
          ← Real.rpow_add hqn (3 * β - 1) (-(3 * B))]
        rw [show β - 1 / 2 + -B = β - 1 / 2 - B by ring,
          show 3 * β - 1 + -(3 * B) = 3 * β - 1 - 3 * B by ring]

theorem gaussianDoubleMomentSummand_nonneg (A : SArithmeticData F)
    (β Z : ℝ) (hZ : 0 < Z)
    (i : ExteriorSquarefreeIdeal A.cS × A.Exterior) :
    0 ≤ gaussianDoubleMomentSummand A β Z i := by
  have hqc : 0 ≤ A.exteriorNorm i.1.val :=
    le_of_lt (lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ i.1.val.property.1))
  have hqn : 0 ≤ A.exteriorNorm i.2 :=
    le_of_lt (lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ i.2.property.1))
  unfold gaussianDoubleMomentSummand
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hqc _) (Real.rpow_nonneg hqn _))
    (thetaReflectionGaussian_nonneg _)

theorem gaussian_double_moments_summable (A : SArithmeticData F)
    (β Z : ℝ) (hZ : 0 < Z) :
    Summable (gaussianDoubleMomentSummand A β Z) := by
  set B := β + 2 with hB
  have hαc : β - 1 / 2 - B = -(5 / 2) := by rw [hB]; ring
  have hαn : 3 * β - 1 - 3 * B = -(7) := by rw [hB]; ring
  have hqc : ∀ c : ExteriorSquarefreeIdeal A.cS, 0 ≤ A.exteriorNorm c.val :=
    fun c => le_of_lt (lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ c.val.property.1))
  have hqn : ∀ n : A.Exterior, 0 ≤ A.exteriorNorm n :=
    fun n => le_of_lt (lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ n.property.1))
  have hfc : Summable (fun c : ExteriorSquarefreeIdeal A.cS =>
      (A.exteriorNorm c.val) ^ (β - 1 / 2 - B)) := by
    have hbase : Summable (fun c : ExteriorSquarefreeIdeal A.cS =>
        (A.exteriorNorm c.val) ^ (-(5 / 2) : ℝ)) :=
      (ideal_norm_rpow_summable F (5 / 2) (by norm_num)).comp_injective
        (i := fun c : ExteriorSquarefreeIdeal A.cS =>
          (⟨c.val.val, c.val.property.1⟩ : NonzeroIdeal F))
        (fun c d he => by
          have h1 : c.val.val = d.val.val := by
            simpa using congrArg (fun x : NonzeroIdeal F => x.val) he
          exact Subtype.ext (Subtype.ext h1))
    simpa only [hαc] using hbase
  have hgn : Summable (fun n : A.Exterior =>
      (A.exteriorNorm n) ^ (3 * β - 1 - 3 * B)) := by
    have hbase : Summable (fun n : A.Exterior =>
        (A.exteriorNorm n) ^ (-(7) : ℝ)) :=
      (ideal_norm_rpow_summable F 7 (by norm_num)).comp_injective
        (i := fun n : A.Exterior => (⟨n.val, n.property.1⟩ : NonzeroIdeal F))
        (fun n m he => by
          have h1 : n.val = m.val := by
            simpa using congrArg (fun x : NonzeroIdeal F => x.val) he
          exact Subtype.ext h1)
    simpa only [hαn] using hbase
  have hprod : Summable (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
      (A.exteriorNorm i.1.val) ^ (β - 1 / 2 - B) *
        (A.exteriorNorm i.2) ^ (3 * β - 1 - 3 * B)) :=
    Summable.mul_of_nonneg hfc hgn
      (fun c => Real.rpow_nonneg (hqc c) _) (fun n => Real.rpow_nonneg (hqn n) _)
  have hmaj : Summable (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
      Real.exp (B ^ 2) * Z ^ B / (2 * Real.sqrt Real.pi) *
        ((A.exteriorNorm i.1.val) ^ (β - 1 / 2 - B) *
          (A.exteriorNorm i.2) ^ (3 * β - 1 - 3 * B))) :=
    hprod.mul_left _
  refine Summable.of_nonneg_of_le
    (fun i => gaussianDoubleMomentSummand_nonneg A β Z hZ i) (fun i => ?_) hmaj
  simpa only [mul_assoc] using summand_le A β Z B hZ i

end
end NormalizedProbe
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.TripleMellin.KernelDefinitions
section







namespace DedekindZetaZeroFree
namespace NormalizedProbe
namespace TripleMellinRaw
noncomputable section
open scoped NumberField Classical
open MeasureTheory

variable {F : Type} [Field F] [NumberField F]

local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) :=
  borel _

local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

def poissonLocalEquiv (A : SArithmeticData F) :
    PoissonS.Space F A.Sf ≃+ SLocalProduct F A.Sf :=
  (((NumberField.mixedEmbedding.euclidean.toMixed F).toAddEquiv.trans
    (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.toAddEquiv).prodCongr
      (AddEquiv.refl _))

def poissonAdditiveMeasure (A : SArithmeticData F)
    (μ : (v : ↥A.Sf) → @Measure (v.val.adicCompletion F) (borel _)) :
    @Measure (SLocalProduct F A.Sf) (borel _) :=
  Measure.map (poissonLocalEquiv A) (PoissonS.productMeasure F A.Sf μ)

structure MellinNormalizationData (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) where
  finiteMeasure : (v : ↥A.Sf) → @Measure (v.val.adicCompletion F) (borel _)
  finiteHaar : ∀ v, @Measure.IsAddHaarMeasure (v.val.adicCompletion F) _ _
    (borel _) (finiteMeasure v)
  localNormalization : PoissonS.LocalNormalization F A.Sf finiteMeasure
  containsDifferent : PoissonS.ContainsDifferent F A.Sf
  sameAdditiveMeasure : P.additiveMeasure = poissonAdditiveMeasure A finiteMeasure
  sameFiniteTrace : ∀ v, P.finiteTrace v = ResidueTrace.localTraceCharacter v.val

  disintegration : @ProbeSheet.HaarDisintegration F _ _ A
    P.multiplicativeMeasure P.domain.measure

def principalMellinWeights (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) : ComparisonMellinWeights :=
  comparisonMellinWeightsFromProbe F A P.finiteTrace P.additiveMeasure
    P.multiplicativeMeasure P.W0 P.W1

def principalMellinFrequencySum (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (ξ w z : ℂ) : ℂ :=
  ∑' u : {u // u ∈ P.frequencies.reps},
    comparisonRealPower
      (FiniteTransform.exteriorNorm A.R.toSubring u.val.val : ℝ) (-z) *
      principalSeparatedMellinSeries A σ η hS P u ξ w z

def principalTripleMellinKernel (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (X Y Z : ℝ) (ξ w z : ℂ) : ℂ :=
  comparisonRealPower X (1 / 2 - z) *
    comparisonRealPower Z (ξ + z - 1) * comparisonRealPower Y (w - 1) *
    Complex.exp ((ξ + z - 1) ^ 2) * (principalMellinWeights A σ η hS P).M z *
    (principalMellinWeights A σ η hS P).W1Hat w *
    principalMellinFrequencySum A σ η hS P ξ w z

def principalTripleMellinHeights (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (X Y Z : ℝ) (t : Fin 3 → ℝ) : ℂ :=
  principalTripleMellinKernel A σ η hS P X Y Z
    (4 + (t 0 : ℂ) * Complex.I) (4 + (t 1 : ℂ) * Complex.I)
    (2 + (t 2 : ℂ) * Complex.I)

def tripleMellinNormalization : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ 3

def principalTripleMellinIntegral (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (X Y Z : ℝ) : ℂ :=
  tripleMellinNormalization *
    ∫ t : Fin 3 → ℝ, principalTripleMellinHeights A σ η hS P X Y Z t

def iteratedTripleMellinIntegral (f : (Fin 3 → ℝ) → ℂ)
    (order : Equiv.Perm (Fin 3)) : ℂ :=
  tripleMellinNormalization *
    ∫ t0 : ℝ, ∫ t1 : ℝ, ∫ t2 : ℝ,
      f (fun i => (![t0, t1, t2] : Fin 3 → ℝ) (order.symm i))

end
end TripleMellinRaw
end NormalizedProbe
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.TripleMellin.HeightPermutationFubini
section






namespace DedekindZetaZeroFree.NormalizedProbe.TripleMellin
open TripleMellinRaw
noncomputable section
open MeasureTheory

def heightEquiv : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ)))

theorem heightEquiv_apply (t : Fin 3 → ℝ) : heightEquiv t = (t 0, t 1, t 2) := by
  rfl

theorem heightEquiv_symm_apply (t : ℝ × ℝ × ℝ) :
    heightEquiv.symm t = ![t.1, t.2.1, t.2.2] := by
  ext i
  fin_cases i <;> rfl

theorem heightEquiv_preserving : MeasurePreserving heightEquiv volume volume := by
  exact ((MeasurePreserving.id volume).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

theorem integral_eq_initial_order (f : (Fin 3 → ℝ) → ℂ) (hf : Integrable f) :
    (∫ t, f t) = ∫ t0 : ℝ, ∫ t1 : ℝ, ∫ t2 : ℝ, f ![t0, t1, t2] := by
  have hp : Integrable (fun t : ℝ × ℝ × ℝ => f (heightEquiv.symm t)) :=
    (heightEquiv_preserving.symm heightEquiv).integrable_comp_emb
      heightEquiv.symm.measurableEmbedding |>.mpr hf
  rw [← (heightEquiv_preserving.symm heightEquiv).integral_comp' f]
  simp only [Measure.volume_eq_prod] at hp ⊢
  rw [integral_prod _ hp]
  apply integral_congr_ae
  filter_upwards [hp.prod_right_ae] with t0 ht0
  rw [integral_prod _ ht0]
  simp only [heightEquiv_symm_apply]

theorem integral_eq_order (f : (Fin 3 → ℝ) → ℂ) (hf : Integrable f)
    (order : Equiv.Perm (Fin 3)) :
    (∫ t, f t) = ∫ t0 : ℝ, ∫ t1 : ℝ, ∫ t2 : ℝ,
      f (fun i => (![t0, t1, t2] : Fin 3 → ℝ) (order.symm i)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) order
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) order
  have hg : Integrable (fun t => f (e t)) :=
    he.integrable_comp_emb e.measurableEmbedding |>.mpr hf
  rw [← he.integral_comp' f]
  convert integral_eq_initial_order (fun t => f (e t)) hg using 1
  congr 1
  ext t0
  congr 1
  ext t1
  congr 1
  ext t2
  congr 1
  ext i
  simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

end
end DedekindZetaZeroFree.NormalizedProbe.TripleMellin

end
