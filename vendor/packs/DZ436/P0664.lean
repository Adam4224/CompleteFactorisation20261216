-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0655
public import DZ436.P0645
public import DZ436.P0653
public import DZ436.P0649
public import DZ436.P0501
public import DZ436.P0447
public import DZ436.P0503
public import DZ436.P0483
public import DZ436.P0460
public import DZ436.P0434

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerCorrectionsAndDoubleResidue
section

















open scoped NumberField Classical Topology

noncomputable section
namespace DedekindZetaZeroFree.PrincipalCorrection
set_option autoImplicit false

open LocalFiniteSums CorrectionFactors InitialSeparatedEuler
open FrequencyCharacterMasks MaskedHeckeMeromorphic MeromorphicSeparationGluing

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem probe_arithmetic_compatibility
    (C : A.GeneralArithmeticContext σ η hS)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (hPC : P.correction = C.correction)
    (B : PrincipalProbeConstruction.ArithmeticBinding A σ η hS
      C P.allowed P.coefficients) :
    WeightedFiniteCoefficient.ArithmeticCompatibility A P.coefficients σ η hS
      C.correction := by
  refine ⟨?_, B.fieldTrace, ?_, ?_, ?_⟩
  · intro I
    have hu : WeightedFiniteCoefficient.fieldUnit A (P.coefficients.generator I)
        (P.coefficients.generates I).1 = P.allowed.generator I := by
      apply Units.ext
      exact (B.sameGenerator I).symm
    rw [hu]
    change ThetaReflectionData.rationalClass A (P.allowed.generator I) ∈ C.correction.B
    rw [← B.sameComplement]
    exact P.allowed.allowed I
  · intro I a ha
    ext x
    rw [NormalizedProbe.PrincipalData.character_eq_sexticResiduePowerChar A σ η hS P I a ha]
    have ht {J K : Ideal A.R} (h : J = K) (χ : MulChar (A.R ⧸ J) ℂ)
        (x : A.R ⧸ K) :
        GeneratorInvariance.transportCharacter J K h χ x =
          χ (Ideal.quotientEquivAlgOfEq A.R h.symm x) := by
      subst K
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    exact (ht ha.2.symm _ x).symm
  · intro c
    letI := P.coefficients.finiteResidue (P.coefficients.generator c.val)
      (P.coefficients.generates c.val).1
    letI := A.exteriorResidue_finite c.val
    letI := Fintype.ofFinite (A.R ⧸ A.extendIdeal c.val)
    rw [B.gammaTwo c]
    unfold ThetaReflectionData.gammaTwoRecipe SArithmeticData.idealGauss
    congr 1
    let a := P.coefficients.generator c.val
    let ha := P.coefficients.generates c.val
    let E := Ideal.quotientEquivAlgOfEq A.R ha.2
    unfold FiniteTransform.gaussSum FiniteTransform.gaussSumWithLifts
    apply Fintype.sum_equiv E.toEquiv
    intro x
    have hχ : (P.coefficients.character a ^ 2) x =
        A.sexticResiduePowerChar σ c.val 2 (E x) := by
      rw [MulChar.pow_apply' _ (by norm_num)]
      rw [NormalizedProbe.PrincipalData.character_eq_sexticResiduePowerChar A σ η hS P c.val a ha]
      simp [SArithmeticData.sexticResiduePowerChar, SArithmeticData.sexticExponent,
        MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0), E]
    rw [hχ]
    congr 1
    rw [B.fieldTrace]
    have hout : Ideal.Quotient.mk (Ideal.span {a})
        ((FiniteTransform.canonicalLifts A.R.toSubring a).val x) = x :=
      (FiniteTransform.canonicalLifts A.R.toSubring a).property x
    have hE : E.toEquiv x = Ideal.Quotient.mk (A.extendIdeal c.val)
        ((FiniteTransform.canonicalLifts A.R.toSubring a).val x) := by
      conv_lhs => rw [← hout]
      exact Ideal.quotientEquivAlgOfEq_mk A.R ha.2 _
    rw [hE, SArithmeticData.residueTraceCharacter_apply]
    change (A.fieldTraceCharacter ((1 : F) *
      ((FiniteTransform.canonicalLifts A.R.toSubring a).val x : F) / (a : F)) : ℂ) = _
    rw [one_mul]
  · intro a ha
    rw [B.theta ⟨a, ha⟩]
    have hηid : C.correction.η_id = 1 := by
      rw [← hPC]
      exact P.principalIdele
    rw [hηid]
    rfl

theorem principal_specialization (C : A.GeneralArithmeticContext σ η hS)
    (U : Frequency C) (hU : U.u = 1) :
    (∀ (p : ExteriorPrime A) (s : ℂ), s ∈ principalRegion →
      localFactor C U p s 1 (1 / 6) = h_p C p s ∧
      h_p C p s =
        (1 - qPower p (-2)) *
          (1 - (1 - qPower p (-1)) * η p.val.asIdeal * qPower p (-s) -
            vartheta C p ^ 6 * qPower p (2 - 6 * s)) /
          ((1 - vartheta C p ^ 6 * qPower p (3 - 6 * s)) *
            (1 - η p.val.asIdeal * qPower p (-s)))) ∧
    (∀ s : ℂ, (499 / 500 : ℝ) - 1 / 100000 < s.re →
      ∃ hm : Multipliable (fun p : ExteriorPrime A => localFactor C U p s 1 (1 / 6)),
        H_u C U s 1 (1 / 6) hm = H_eta C s) := by
  refine ⟨fun p s hs => ⟨principal_localFactor_eq_h_p C U hU p s hs, rfl⟩, ?_⟩
  intro s hs
  exact principal_product_specialization C U hU s hs

end DedekindZetaZeroFree.PrincipalCorrection

end

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.PrincipalInitialEulerSeparation
section








namespace DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs
noncomputable section
open scoped Classical NumberField Topology
open IsDedekindDomain Filter
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def correction (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : CorrectionFactors.Frequency C) (ξ w z : ℂ) : ℂ :=
  ∏' p : LocalFiniteSums.ExteriorPrime R.A, CorrectionFactors.localFactor C U p ξ w z

def regularization (R : PrincipalMellin.ActualRecipe S η) (s : ℂ) : ℂ :=
  R.continuation.R s * ∏ v ∈ R.A.Sf,
    (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))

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

private theorem exterior_coprime (R : PrincipalMellin.ActualRecipe S η) (I : R.A.Exterior) :
    I.val ⊔ R.A.modulus = ⊤ := by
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

private theorem plus_one (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : CorrectionFactors.Frequency C) (hU : U.u = 1) (I : R.A.Exterior) :
    FrequencyCharacterMasks.plusExteriorCoefficient U I = 1 := by
  simp [FrequencyCharacterMasks.plusExteriorCoefficient, hU]

private theorem rows_eq (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : CorrectionFactors.Frequency C) (hU : U.u = 1) (s : ℂ) :
    InitialSeparatedEuler.plusL U s = InitialSeparatedEuler.zetaS R.A s ∧
    InitialSeparatedEuler.minusL U s = InitialSeparatedEuler.zetaS R.A s := by
  constructor
  · unfold InitialSeparatedEuler.plusL InitialSeparatedEuler.dirichletSeries InitialSeparatedEuler.zetaS
    apply tsum_congr
    intro I
    rw [ExteriorIdealEuler.summand, plus_one R C U hU, one_mul]
  · unfold InitialSeparatedEuler.minusL InitialSeparatedEuler.dirichletSeries InitialSeparatedEuler.zetaS
    apply tsum_congr
    intro I
    rw [ExteriorIdealEuler.summand, FrequencyCharacterMasks.minusExteriorCoefficient,
      plus_one R C U hU, star_one, mul_one,
      R.probe.principal I.val I.property.1 (exterior_coprime R I), one_mul]

private theorem euler_open (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (hC : R.probe.correction = C.correction)
    (U : CorrectionFactors.Frequency C) (hU : U.u = 1)
    (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re) (hz : 2 < z.re) :
    separatedSeries R (principalFrequency R) ξ w z * R.L ξ =
      (R.L (6*z) * R.L w) * correction R C U ξ w z := by
  have h := (InitialSeparatedEuler.initial_separated_euler U R.probe.coefficients
    (principal_arithmetic_compatibility R C hC) ξ w z hξ hw hz).2
  rw [(rows_eq R C U hU ξ).2, (rows_eq R C U hU w).1] at h
  rw [← L_eq_zeta R ξ (by linarith), ← L_eq_zeta R w (by linarith),
    ← L_eq_zeta R (6*z) (by simp; linarith)] at h
  simpa only [separatedSeries, principalFrequency, NormalizedProbe.principalSeparatedMellinSeries,
    NormalizedProbe.separatedMellinSeries, hU, CorrectionFactors.H_u, correction] using h

private theorem majorant_antitone {A : SArithmeticData F} {σ : F →+* ℂ}
    {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (i : NormalizedProbe.MellinSeriesIndex P) {a b c a' b' c' : ℝ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    NormalizedProbe.separatedSeriesMajorant P i a' b' c' ≤ NormalizedProbe.separatedSeriesMajorant P i a b c := by
  have hn : ∀ I : A.Exterior, 1 ≤ A.exteriorNorm I := by
    intro I
    have hpos := A.exteriorNorm_pos I
    change 0 < (Ideal.absNorm I.val : ℝ) at hpos
    change (1 : ℝ) ≤ (Ideal.absNorm I.val : ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
      (show Ideal.absNorm I.val ≠ 0 by exact_mod_cast ne_of_gt hpos))
  letI := P.coefficients.finiteResidue i.1.val.val i.1.val.property
  have hu : (1 : ℝ) ≤ (FiniteTransform.exteriorNorm A.R.toSubring i.1.val.val : ℝ) := by
    simp only [FiniteTransform.exteriorNorm, Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty
      (FiniteTransform.Residue A.R.toSubring i.1.val.val))
  unfold NormalizedProbe.separatedSeriesMajorant
  apply mul_le_mul
  · apply mul_le_mul
    · apply mul_le_mul
      · apply mul_le_mul
        · exact Real.rpow_le_rpow_of_exponent_le (hn _) (by linarith)
        · exact Real.rpow_le_rpow_of_exponent_le (hn _) (by linarith)
        · exact Real.rpow_nonneg (A.exteriorNorm_pos _).le _
        · exact Real.rpow_nonneg (A.exteriorNorm_pos _).le _
      · exact Real.rpow_le_rpow_of_exponent_le (hn _) (by linarith)
      · exact Real.rpow_nonneg (A.exteriorNorm_pos _).le _
      · exact mul_nonneg (Real.rpow_nonneg (A.exteriorNorm_pos _).le _)
          (Real.rpow_nonneg (A.exteriorNorm_pos _).le _)
    · exact Real.rpow_le_rpow_of_exponent_le (hn _) (by linarith)
    · exact Real.rpow_nonneg (A.exteriorNorm_pos _).le _
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (A.exteriorNorm_pos _).le _)
        (Real.rpow_nonneg (A.exteriorNorm_pos _).le _))
        (Real.rpow_nonneg (A.exteriorNorm_pos _).le _)
  · exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (A.exteriorNorm_pos _).le _)
      (Real.rpow_nonneg (A.exteriorNorm_pos _).le _))
      (Real.rpow_nonneg (A.exteriorNorm_pos _).le _))
      (Real.rpow_nonneg (A.exteriorNorm_pos _).le _)

private theorem row_continuous (R : PrincipalMellin.ActualRecipe S η) :
    ContinuousOn (fun p : ℂ × ℂ × ℂ => separatedSeries R (principalFrequency R) p.1 p.2.1 p.2.2)
      {p | 3 < p.1.re ∧ 3 < p.2.1.re ∧ 3/2 < p.2.2.re} := by
  let f := fun (i : CRTAbsoluteSeries.ExteriorIndex R.A) (p : ℂ × ℂ × ℂ) =>
    NormalizedProbe.weightedSeparatedSummand R.probe (principalFrequency R, i) p.1 p.2.1 p.2.2
  have hsum := (NormalizedProbe.separatedSeriesMajorant_summable R.probe 3 3 (3/2)
    (by norm_num) (by norm_num) (by norm_num)).comp_injective
      (show Function.Injective (fun i : CRTAbsoluteSeries.ExteriorIndex R.A => (principalFrequency R,i)) from
        fun _ _ h => congrArg Prod.snd h)
  have hc : ContinuousOn (fun p => ∑' i, f i p)
      {p : ℂ × ℂ × ℂ | 3 < p.1.re ∧ 3 < p.2.1.re ∧ 3/2 < p.2.2.re} := by
    refine continuousOn_tsum ?_ hsum ?_
    · intro i
      dsimp [f, NormalizedProbe.weightedSeparatedSummand, comparisonEulerPoissonSummand,
        comparisonRealPower]
      fun_prop
    · intro i p hp
      exact (NormalizedProbe.weightedSeparatedSummand_norm_le R.probe (principalFrequency R,i)
        p.1 p.2.1 p.2.2).trans (majorant_antitone R.probe _ hp.1.le hp.2.1.le hp.2.2.le)
  convert hc using 1
  funext p
  simp only [f, NormalizedProbe.weightedSeparatedSummand, principalFrequency,
    FiniteTransform.exteriorNorm, FiniteTransform.Residue, Ideal.span_singleton_one]
  haveI : Subsingleton (R.A.R.toSubring ⧸ (⊤ : Ideal R.A.R.toSubring)) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  simp [comparisonRealPower, separatedSeries, NormalizedProbe.principalSeparatedMellinSeries,
    NormalizedProbe.separatedMellinSeries, comparisonEulerPoissonSeries]

private theorem L_continuous (R : PrincipalMellin.ActualRecipe S η)
    (s : ℂ) (hs : 1 < s.re) : ContinuousAt R.L s := by
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_compl_singleton)
  have hh : s ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    ⟨by linarith, by intro h; simp [h] at hs⟩
  have hc := (R.continuation.L_holo.differentiableAt (hopen.mem_nhds hh)).continuousAt
  unfold PrincipalMellin.ActualRecipe.L comparisonPrincipalIncompleteL
  apply hc.mul
  apply Continuous.continuousAt
  apply continuous_finsetProd
  intro v hv
  unfold comparisonRealPower
  fun_prop

theorem initial_line_euler
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (hC : R.probe.correction = C.correction)
    (U : CorrectionFactors.Frequency C) (hU : U.u = 1)
    (ξ w z : ℂ) (hξ : ξ.re = 4) (hw : w.re = 4) (hz : z.re = 2) :
    separatedSeries R (principalFrequency R) ξ w z =
      (R.L (6 * z) * R.L w / R.L ξ) * correction R C U ξ w z := by
  let p : ℂ × ℂ × ℂ := (ξ,w,z)
  let q : ℝ → ℂ × ℂ × ℂ := fun t => (ξ + (t : ℂ), w + (t : ℂ), z + (t : ℂ))
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hlim : Tendsto q (𝓝[>] 0) (𝓝 p) := by
    convert hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1 <;> simp [q,p]
  have hopen : IsOpen {p : ℂ × ℂ × ℂ | 3 < p.1.re ∧ 3 < p.2.1.re ∧ 3/2 < p.2.2.re} := by
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      ((isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_fst.comp continuous_snd))).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_snd.comp continuous_snd))))
  have hp : p ∈ {p : ℂ × ℂ × ℂ | 3 < p.1.re ∧ 3 < p.2.1.re ∧ 3/2 < p.2.2.re} := by
    dsimp [p]; rw [hξ,hw,hz]; norm_num
  have hc := (row_continuous R p hp).continuousAt (hopen.mem_nhds hp)
  have hl : ContinuousAt (fun p : ℂ × ℂ × ℂ => R.L p.1) p :=
    (L_continuous R ξ (by linarith)).comp continuous_fst.continuousAt
  have h6 : ContinuousAt (fun p : ℂ × ℂ × ℂ => R.L (6*p.2.2)) p :=
    (L_continuous R (6*z) (by norm_num [hz])).comp (f := fun p : ℂ × ℂ × ℂ => 6*p.2.2) (by fun_prop)
  have hwc : ContinuousAt (fun p : ℂ × ℂ × ℂ => R.L p.2.1) p :=
    (L_continuous R w (by linarith)).comp (by fun_prop)
  have hOmega : p ∈ CorrectionFactors.Omega := by
    apply Or.inl
    dsimp [p,CorrectionFactors.omegaFirst]
    rw [hξ,hw,hz]; norm_num
  have hh : ContinuousOn (fun x : ℂ × ℂ × ℂ => correction R C U x.1 x.2.1 x.2.2)
      CorrectionFactors.Omega := by
    exact continuousOn_iff_continuous_restrict.mpr (CorrectionFactors.continuous_H_u C U)
  have hhc := (hh p hOmega).continuousAt (CorrectionFactors.isOpen_Omega.mem_nhds hOmega)
  have heq : separatedSeries R (principalFrequency R) ξ w z * R.L ξ =
      (R.L (6*z) * R.L w) * correction R C U ξ w z := by
    apply tendsto_nhds_unique ((hc.mul hl).tendsto.comp hlim)
    apply (((h6.mul hwc).mul hhc).tendsto.comp hlim).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    exact (euler_open R C hC U hU _ _ _
      (by simp [q,hξ]; linarith) (by simp [q,hw]; linarith)
      (by simp [q,hz]; linarith)).symm
  have hne : R.L ξ ≠ 0 := by
    rw [L_eq_zeta R ξ (by linarith)]
    simpa only [ExteriorIdealEuler.summand, one_mul, InitialSeparatedEuler.zetaS] using
      (ExteriorIdealEuler.exterior_ideal_euler _
        (ExteriorIdealEuler.constant_one_isCoefficient R.A.cS) ξ (by linarith)).2.2.1
  apply (mul_right_cancel₀ hne)
  rw [heq]
  field_simp

end
end DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.PrincipalInitialContourRegularity
section







namespace DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
private theorem L_holo (R : PrincipalMellin.ActualRecipe S η) :
    DifferentiableOn ℂ R.L {s : ℂ | 1 < s.re} := by
  have hP := R.continuation.L_holo.mono (show {s : ℂ | 1 < s.re} ⊆
      {s : ℂ | 0 < s.re ∧ s ≠ 1} from fun s hs => ⟨by
        dsimp at hs ⊢; linarith, by intro h; simp [h] at hs⟩)
  apply hP.mul
  apply DifferentiableOn.fun_finsetProd
  intro v hv
  exact ((((differentiable_id.neg).mul_const
    (Real.log (idealNorm v.asIdeal) : ℂ)).cexp).const_mul
      (R.target v.asIdeal)).differentiableOn.const_sub 1
private theorem fullL_exp (R : PrincipalMellin.ActualRecipe S η)
    (s : ℂ) (hs : 1 < s.re) :
    Complex.exp (HeckeLogProof.eulerLog
      (fun I : ExteriorIdeal (⊤ : Ideal (NumberField.RingOfIntegers F)) => R.target I.val) s) =
      R.continuation.L s := by
  rw [HeckeLogProof.exp_eulerLog _
    (HeckeLogProof.ray_isCoefficient R.A.modulus R.A.modulus_ne_zero R.target) s hs]
  have hsupport : Function.support (fun I : Ideal (NumberField.RingOfIntegers F) =>
      R.target I * (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
      {I : Ideal (NumberField.RingOfIntegers F) | I ≠ ⊥ ∧ I ⊔ ⊤ = ⊤} := by
    intro I hI
    refine ⟨?_, by simp⟩
    intro hzero
    have hη : R.target I = 0 := (R.target.eq_zero_iff' I).mpr (Or.inl hzero)
    exact hI (by simpa only [hη, zero_mul])
  exact ((hasSum_subtype_iff_of_support_subset hsupport).mpr
    (R.continuation.series s hs)).tsum_eq
private theorem L_bounds (R : PrincipalMellin.ActualRecipe S η) (a : ℝ) (ha : 1 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, a ≤ s.re → ‖R.L s‖ ≤ B ∧ ‖(R.L s)⁻¹‖ ≤ B := by
  let M := Real.exp ((3 / 2 : ℝ) *
    ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-a))
  have hM : 0 < M := Real.exp_pos _
  have hfull (s : ℂ) (hs : a ≤ s.re) :
      ‖R.continuation.L s‖ ≤ M ∧ ‖(R.continuation.L s)⁻¹‖ ≤ M := by
    rw [← fullL_exp R s (ha.trans_le hs), ← Complex.exp_neg]
    have h := HeckeLogProof.eulerLog_norm_le
      (fun I : ExteriorIdeal (⊤ : Ideal (NumberField.RingOfIntegers F)) => R.target I.val)
      (HeckeLogProof.ray_isCoefficient R.A.modulus R.A.modulus_ne_zero R.target) a ha s hs
    constructor
    · rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      exact (Complex.re_le_norm _).trans h
    · rw [Complex.norm_exp, Complex.neg_re]; apply Real.exp_le_exp.mpr
      exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans h
  let u : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) → ℝ := fun v =>
    (1 - Real.exp (-a * Real.log (idealNorm v.asIdeal)))⁻¹
  have hupos (v) : 0 < u v := by
    have hQ : 1 < idealNorm v.asIdeal := by
      dsimp [idealNorm]
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hlog := Real.log_pos hQ
    dsimp [u]; apply inv_pos.mpr; apply sub_pos.mpr
    rw [Real.exp_lt_one_iff]; nlinarith
  have hlocal (s : ℂ) (hs : a ≤ s.re) (v) :
      ‖1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)‖ ≤ 2 ∧
      ‖(1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))⁻¹‖ ≤ u v := by
    have hQ : 1 < idealNorm v.asIdeal := by
      dsimp [idealNorm]
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hlog := Real.log_pos hQ
    have hpow : ‖R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)‖ ≤
        Real.exp (-a * Real.log (idealNorm v.asIdeal)) := by
      rw [norm_mul]
      have hn := RayUnitary.ray_character_norm_le_one F R.A.modulus
        R.A.modulus_ne_zero R.target v.asIdeal
      calc
        _ ≤ 1 * ‖comparisonRealPower (idealNorm v.asIdeal) (-s)‖ :=
          mul_le_mul_of_nonneg_right hn (norm_nonneg _)
        _ = Real.exp (-s.re * Real.log (idealNorm v.asIdeal)) := by
          rw [one_mul, MellinZeroFree.norm_comparisonRealPower, Complex.neg_re]
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
    constructor
    · have h := norm_sub_le (1 : ℂ)
        (R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))
      rw [norm_one] at h
      have he : Real.exp (-a * Real.log (idealNorm v.asIdeal)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      linarith
    · rw [norm_inv]
      apply inv_anti₀ (inv_pos.mp (hupos v))
      have ht := norm_sub_norm_le (1 : ℂ)
        (R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))
      rw [norm_one] at ht
      dsimp [u] at *
      linarith
  let B1 : ℝ := M * ∏ v ∈ R.A.Sf, (2 : ℝ)
  let B2 : ℝ := M * ∏ v ∈ R.A.Sf, u v
  have hB1 : 0 < B1 := mul_pos hM (Finset.prod_pos (by intros; norm_num))
  have hB2 : 0 < B2 := mul_pos hM (Finset.prod_pos (fun v _ => hupos v))
  refine ⟨B1 + B2, by positivity, ?_⟩
  intro s hs
  have hb1 : ‖R.L s‖ ≤ B1 := by
    change ‖R.continuation.L s * ∏ v ∈ R.A.Sf,
      (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))‖ ≤ _
    rw [norm_mul, norm_prod]
    exact mul_le_mul (hfull s hs).1
      (Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) (fun v _ => (hlocal s hs v).1))
      (by positivity) hM.le
  have hb2 : ‖(R.L s)⁻¹‖ ≤ B2 := by
    change ‖(R.continuation.L s * ∏ v ∈ R.A.Sf,
      (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)))⁻¹‖ ≤ _
    rw [mul_inv, norm_mul, ← Finset.prod_inv_distrib, norm_prod]
    exact mul_le_mul (hfull s hs).2
      (Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) (fun v _ => (hlocal s hs v).2))
      (by positivity) hM.le
  exact ⟨by linarith, by linarith⟩
 def box (a : ℝ) : Set (ℂ × ℂ × ℂ) :=
  {x | a < x.1.re ∧ x.1.re < 5 ∧ a < x.2.1.re ∧ x.2.1.re < 5 ∧
    a / 6 < x.2.2.re ∧ x.2.2.re < 3}
private theorem box_omega (a : ℝ) (ha : 1 < a) : box a ⊆ CorrectionFactors.Omega := by
  intro x hx
  apply Or.inr
  dsimp [box, CorrectionFactors.omegaSecond] at *
  refine ⟨by linarith [hx.1], by linarith [hx.2.2.1], by linarith [hx.2.2.2.2.1]⟩
private theorem kernel_holo
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : CorrectionFactors.Frequency C) (Z a : ℝ) (ha : 1 < a) :
    MeromorphicSeparationGluing.SeparatelyHolomorphicOn
      (fun x => PrincipalWShift.kernel Z R.W.M R.W.W1Hat R.L R.L (correction R C U)
        x.1 x.2.1 x.2.2) (box a) := by
  have hH := ((ThreeVariableProduct.three_variable_product C).1 U).2.2.2
  have hL := L_holo R
  have hLzero := (PrincipalMellin.actual_principal_spectral_properties S η R).2.2.2.2
  have hne : ∀ v, R.probe.finiteTrace v ≠ 1 := by
    intro v he
    obtain ⟨x, hx⟩ := R.probe.finiteTrace_ne_one R.A R.σ R.target R.traceBad v
    exact hx (by rw [he]; rfl)
  obtain ⟨dt, hdt, hdis, hsheet⟩ := probe_sheet_mellin_estimates F R.A
    R.probe.finiteTrace R.probe.continuousTrace R.probe.traceCompatible hne
    R.probe.additiveMeasure R.probe.multiplicativeMeasure
    R.probe.additiveHaar R.probe.multiplicativeHaar (Classical.choice inferInstance)
    R.probe.W0 R.probe.W1 R.probe.annular R.probe.compactSupport R.probe.supportUnits
  rcases hsheet with ⟨_, _, _, hM, _, hW, _, _⟩
  change DifferentiableOn ℂ R.W.M {z : ℂ | 0 < z.re} at hM
  change Differentiable ℂ R.W.W1Hat at hW
  constructor
  · intro w z
    have hHx := (hH.1 w z).mono (fun ξ (hx : ξ ∈ {ξ : ℂ | (ξ, w, z) ∈ box a}) => box_omega a ha hx)
    change DifferentiableOn ℂ (fun ξ => correction R C U ξ w z) _ at hHx
    have hLx := hL.mono (show {ξ : ℂ | (ξ, w, z) ∈ box a} ⊆ {s | 1 < s.re} from
      fun ξ hx => ha.trans hx.1)
    dsimp only
    unfold PrincipalWShift.kernel comparisonRealPower
    apply DifferentiableOn.mul _ hHx
    apply DifferentiableOn.mul
    · apply Differentiable.differentiableOn
      fun_prop
    · exact (differentiableOn_const _).div hLx
        (fun ξ hx => hLzero ξ (ha.trans hx.1))
  constructor
  · intro ξ z
    have hHw := (hH.2.1 ξ z).mono (fun w (hx : w ∈ {w : ℂ | (ξ, w, z) ∈ box a}) => box_omega a ha hx)
    change DifferentiableOn ℂ (fun w => correction R C U ξ w z) _ at hHw
    have hLw := hL.mono (show {w : ℂ | (ξ, w, z) ∈ box a} ⊆ {s | 1 < s.re} from
      fun w hx => ha.trans hx.2.2.1)
    dsimp only
    unfold PrincipalWShift.kernel comparisonRealPower
    apply DifferentiableOn.mul _ hHw
    apply DifferentiableOn.mul
    · apply DifferentiableOn.mul _ hW.differentiableOn
      apply Differentiable.differentiableOn
      fun_prop
    · exact (hLw.const_mul _).div_const _
  · intro ξ w
    have hHz := (hH.2.2 ξ w).mono (fun z (hx : z ∈ {z : ℂ | (ξ, w, z) ∈ box a}) => box_omega a ha hx)
    change DifferentiableOn ℂ (fun z => correction R C U ξ w z) _ at hHz
    have hMz := hM.mono (show {z : ℂ | (ξ, w, z) ∈ box a} ⊆ {s | 0 < s.re} from
      fun z hx => by dsimp [box] at hx; dsimp; linarith [hx.2.2.2.2.1])
    have hLz : DifferentiableOn ℂ (fun z => R.L (6 * z)) {z | (ξ,w,z) ∈ box a} :=
      hL.comp (by fun_prop) (by
        intro z hz
        simp only [Set.mem_setOf_eq, Complex.mul_re]
        norm_num
        dsimp [box] at hz
        linarith [hz.2.2.2.2.1])
    dsimp only
    unfold PrincipalWShift.kernel comparisonRealPower
    apply DifferentiableOn.mul _ hHz
    apply DifferentiableOn.mul
    · apply DifferentiableOn.mul _ (differentiableOn_const _)
      apply DifferentiableOn.mul _ hMz
      apply Differentiable.differentiableOn
      fun_prop
    · exact (hLz.mul_const _).div_const _
private theorem envelope_bound (t τ ν : ℝ) :
    comparisonHeightEnvelope 4 t τ ν ≤ Real.exp 2 *
      (1 + |t|) ^ (-2 : ℝ) * (1 + |τ|) ^ (-2 : ℝ) * (1 + |ν|) ^ (-2 : ℝ) := by
  have hs : (1+|ν|)^(-2 : ℝ) ≤ (1+|t|)^(-2 : ℝ) * (1+|t+ν|)^(2 : ℝ) := by
    have ht : 1+|t| ≤ (1+|t+ν|)*(1+|ν|) := by
      have hh : |t| ≤ |t+ν|+|ν| := by simpa using abs_sub (t+ν) ν
      nlinarith [abs_nonneg (t+ν), abs_nonneg ν]
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1+|t|) ht (by norm_num : (0:ℝ) ≤ 2)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hh
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    have hd : (1+|t|)^(2 : ℝ) / (1+|ν|)^(2 : ℝ) ≤ (1+|t+ν|)^(2 : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr hh
    have hi := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ((1+|t|)^(2 : ℝ))⁻¹)
    have ht0 : (1+|t|) ^ (2 : ℕ) ≠ 0 := by positivity
    simpa [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ ht0] using hi
  have hg (x : ℝ) : Real.exp (-x^2) * (1+|x|)^(2 : ℝ) ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+|x|)
    nlinarith [sq_nonneg (|x|-1), sq_abs x]
  have hmain : Real.exp (-(t+ν)^2) * (1+|ν|)^(-2 : ℝ) ≤
      Real.exp 2 * (1+|t|)^(-2 : ℝ) := by
    calc
      _ ≤ Real.exp (-(t+ν)^2) * ((1+|t|)^(-2 : ℝ) * (1+|t+ν|)^(2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)
      _ = (Real.exp (-(t+ν)^2) * (1+|t+ν|)^(2 : ℝ)) * (1+|t|)^(-2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hg _) (by positivity)
  have hw : (1+|τ|)^(-4 : ℝ) ≤ (1+|τ|)^(-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by have := abs_nonneg τ; linarith) (by norm_num)
  have hz : (1+|ν|)^(-4 : ℝ) = (1+|ν|)^(-2 : ℝ) * (1+|ν|)^(-2 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  unfold comparisonHeightEnvelope
  rw [hz, ← mul_assoc]
  calc
    _ ≤ (Real.exp 2 * (1+|t|)^(-2 : ℝ)) * (1+|ν|)^(-2 : ℝ) * (1+|τ|)^(-4 : ℝ) := by
      gcongr
    _ ≤ (Real.exp 2 * (1+|t|)^(-2 : ℝ)) * (1+|ν|)^(-2 : ℝ) * (1+|τ|)^(-2 : ℝ) := by
      gcongr
    _ = _ := by ring
private theorem weight_decay (R : PrincipalMellin.ActualRecipe S η)
    (a : ℝ) (ha : 1 < a) (ha5 : a < 5) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ w z : ℂ, (ξ,w,z) ∈ box a →
      ‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat ξ w z‖ ≤
        B * (1 + |ξ.im|) ^ (-2 : ℝ) * (1 + |w.im|) ^ (-2 : ℝ) * (1 + |z.im|) ^ (-2 : ℝ) := by
  have hne : ∀ v, R.probe.finiteTrace v ≠ 1 := by
    intro v he
    obtain ⟨x, hx⟩ := R.probe.finiteTrace_ne_one R.A R.σ R.target R.traceBad v
    exact hx (by rw [he]; rfl)
  obtain ⟨dt, hdt, hdis, hsheet⟩ := probe_sheet_mellin_estimates F R.A
    R.probe.finiteTrace R.probe.continuousTrace R.probe.traceCompatible hne
    R.probe.additiveMeasure R.probe.multiplicativeMeasure
    R.probe.additiveHaar R.probe.multiplicativeHaar (Classical.choice inferInstance)
    R.probe.W0 R.probe.W1 R.probe.annular R.probe.compactSupport R.probe.supportUnits
  rcases hsheet with ⟨_, _, _, _, hMd, _, hWd, _⟩
  have rapid (f : ℂ → ℂ) (c d : ℝ)
      (h : ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc c d, ∀ τ : ℝ,
        ‖f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-B)) :
      comparisonRapidStripDecay f c d := by
    intro B hB
    obtain ⟨C, hC, hb⟩ := h B hB
    refine ⟨C + 1, by linarith, ?_⟩
    intro s hs
    have hp := hb s.re hs s.im
    rw [Complex.re_add_im] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hM : comparisonRapidStripDecay R.W.M (a/6) 3 := by
    apply rapid
    intro B hB
    exact hMd (a/6) 3 B (by linarith) (by linarith) hB
  have hW : comparisonRapidStripDecay R.W.W1Hat a 5 := by
    apply rapid
    intro B hB
    exact hWd a 5 B (by linarith) hB
  obtain ⟨B, hB, hb⟩ := comparisonGaussianMellinWeight_polynomial_bound R.W.M R.W.W1Hat
    a 5 a 5 (a/6) 3 4 0 0 (by linarith) (by linarith) (by linarith)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) hM hW
  refine ⟨B * Real.exp 2, mul_pos hB (Real.exp_pos _), ?_⟩
  intro ξ w z hx
  have hh := hb ξ w z ⟨hx.1.le, hx.2.1.le⟩ ⟨hx.2.2.1.le, hx.2.2.2.1.le⟩
    ⟨hx.2.2.2.2.1.le, hx.2.2.2.2.2.le⟩
  simp only [Real.rpow_zero, mul_one] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (envelope_bound ξ.im w.im z.im) hB.le).trans_eq (by ring))
private theorem kernel_decay
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : CorrectionFactors.Frequency C) (Z a : ℝ) (ha : 1 < a) (ha5 : a < 5) (hZ : 1 ≤ Z) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ w z : ℂ, (ξ,w,z) ∈ box a →
      ‖PrincipalWShift.kernel Z R.W.M R.W.W1Hat R.L R.L (correction R C U) ξ w z‖ ≤
        B * (1 + |ξ.im|) ^ (-2 : ℝ) * (1 + |w.im|) ^ (-2 : ℝ) * (1 + |z.im|) ^ (-2 : ℝ) := by
  obtain ⟨BW, hBW, hweight⟩ := weight_decay R a ha ha5
  obtain ⟨BL, hBL, hL⟩ := L_bounds R a ha
  obtain ⟨BH, hBH, hbH⟩ := (ThreeVariableProduct.three_variable_product C).2.1 1 (by norm_num)
  let CH := BH * (R.A.exteriorNorm U.ideal) ^ (1 : ℝ)
  have hCH : 0 ≤ CH := mul_nonneg hBH.le (Real.rpow_nonneg (by
    simp [SArithmeticData.exteriorNorm, idealNorm]) _)
  let SX := Real.exp (1 / 2 * Real.log (comparisonX Z))
  let SZ := Real.exp (7 * Real.log Z)
  let SY := Real.exp (4 * Real.log (comparisonY Z))
  have hX : 1 ≤ comparisonX Z := by
    unfold comparisonX; exact Real.one_le_rpow hZ (by norm_num [comparisonA])
  have hY : 1 ≤ comparisonY Z := by
    unfold comparisonY; exact Real.one_le_rpow hZ (by norm_num [comparisonB])
  have hlX := Real.log_nonneg hX
  have hlY := Real.log_nonneg hY
  have hlZ := Real.log_nonneg hZ
  refine ⟨SX * SZ * SY * BW * (BL * BL * BL) * (CH + 1), by
    dsimp [SX, SZ, SY]; positivity, ?_⟩
  intro ξ w z hx
  have hx' := hx
  dsimp [box] at hx'
  have hsX : ‖comparisonRealPower (comparisonX Z) (1/2-z)‖ ≤ SX := by
    rw [MellinZeroFree.norm_comparisonRealPower]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re]
    norm_num
    nlinarith [hx'.2.2.2.2.1]
  have hsZ : ‖comparisonRealPower Z (ξ+z-1)‖ ≤ SZ := by
    rw [MellinZeroFree.norm_comparisonRealPower]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re]
    nlinarith [hx'.2.1, hx'.2.2.2.2.2]
  have hsY : ‖comparisonRealPower (comparisonY Z) (w-1)‖ ≤ SY := by
    rw [MellinZeroFree.norm_comparisonRealPower]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re, Complex.one_re]
    nlinarith [hx'.2.2.2.1]
  have hHz : ‖correction R C U ξ w z‖ ≤ CH + 1 := by
    have h := hbH U (ξ,w,z) (box_omega a ha hx)
    change ‖correction R C U ξ w z‖ ≤ CH at h
    linarith
  have hrow : ‖R.L (6*z) * R.L w / R.L ξ‖ ≤ BL * BL * BL := by
    have hz : a ≤ (6*z).re := by
      simp only [Complex.mul_re]; norm_num; linarith [hx'.2.2.2.2.1]
    rw [div_eq_mul_inv, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hL _ hz).1 (hL _ hx'.2.2.1.le).1
      (norm_nonneg _) hBL.le) (hL _ hx'.1.le).2 (norm_nonneg _) (by positivity)
  have heq : ‖PrincipalWShift.kernel Z R.W.M R.W.W1Hat R.L R.L (correction R C U) ξ w z‖ =
      ‖comparisonRealPower (comparisonX Z) (1/2-z)‖ *
      ‖comparisonRealPower Z (ξ+z-1)‖ * ‖comparisonRealPower (comparisonY Z) (w-1)‖ *
      ‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat ξ w z‖ *
      ‖R.L (6*z) * R.L w / R.L ξ‖ * ‖correction R C U ξ w z‖ := by
    unfold PrincipalWShift.kernel comparisonGaussianMellinWeight
    simp only [norm_mul]; ring
  rw [heq]
  calc
    _ ≤ SX * SZ * SY *
        (BW * (1 + |ξ.im|) ^ (-2 : ℝ) * (1 + |w.im|) ^ (-2 : ℝ) * (1 + |z.im|) ^ (-2 : ℝ)) *
        (BL * BL * BL) * (CH + 1) := by
      gcongr
      exact hweight ξ w z hx
    _ = _ := by ring

theorem initial_contour
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (hC : R.probe.correction = C.correction)
    (U : CorrectionFactors.Frequency C) (hU : U.u = 1)
    (Z : ℝ) (hZ : 1 ≤ Z) :
    Nonempty (PrincipalZShift.InitialContourConditions Z R.W.M R.W.W1Hat R.L R.L
      (correction R C U)) := by
  let a : ℝ := 1 + comparisonDelta / 2
  have ha : 1 < a := by norm_num [a, comparisonDelta]
  have ha5 : a < 5 := by norm_num [a, comparisonDelta]
  obtain ⟨B, hB, hb⟩ := kernel_decay R C U Z a ha ha5 hZ
  have hh := kernel_holo R C U Z a ha
  refine ⟨{ U := box a
            C := B
            C_nonneg := hB.le
            open_U := ?_
            corridor := ?_
            holomorphic_xi := hh.1
            holomorphic_w := hh.2.1
            holomorphic_z := hh.2.2
            decay := hb }⟩
  · unfold box
    have hi (f : ℂ × ℂ × ℂ → ℝ) (hf : Continuous f) (c : ℝ) :
        IsOpen {x | c < f x} := isOpen_lt continuous_const hf
    have hj (f : ℂ × ℂ × ℂ → ℝ) (hf : Continuous f) (c : ℝ) :
        IsOpen {x | f x < c} := isOpen_lt hf continuous_const
    exact (hi (fun x => x.1.re) (by fun_prop) a).inter
      ((hj (fun x => x.1.re) (by fun_prop) 5).inter
      ((hi (fun x => x.2.1.re) (by fun_prop) a).inter
      ((hj (fun x => x.2.1.re) (by fun_prop) 5).inter
      ((hi (fun x => x.2.2.re) (by fun_prop) (a/6)).inter
        (hj (fun x => x.2.2.re) (by fun_prop) 3)))))
  · intro ξ w z hξ hw hz
    dsimp [box]
    simp only [Set.mem_Icc] at hξ hw hz
    dsimp [a, comparisonSigma₁, comparisonZeta₁, comparisonDelta] at *
    constructor; · linarith [hξ.1]
    constructor; · linarith [hξ.2]
    constructor; · linarith [hw.1]
    constructor; · linarith [hw.2]
    constructor; · linarith [hz.1]
    linarith [hz.2]
end
end DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs

end

-- Begin source: DedekindZetaZeroFree.Moments.Comparison.GoodDyadContourEstimate
section






namespace DedekindZetaZeroFree
noncomputable section
open MeasureTheory Complex

def comparisonTruncatedFrequencyIntegral {ι : Type*}
    (q : ι → ℝ) (M W : ℂ → ℂ) (E : ι → ℂ → ℂ → ℂ → ℂ)
    (C : Finset ι) (Z σξ σw σz T : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ ^ 3 *
    ∫ t : ℝ × ℝ × ℝ in {t : ℝ × ℝ × ℝ | |t.1| ≤ T},
      ∑ u ∈ C, comparisonFrequencyKernel q M W E Z u
        ((σξ : ℂ) + (t.1 : ℂ) * Complex.I)
        ((σw : ℂ) + (t.2.1 : ℂ) * Complex.I)
        ((σz : ℂ) + (t.2.2 : ℂ) * Complex.I)

private lemma goodDyad_weighted_convolution (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      Integrable (fun p : ℝ × ℝ =>
        comparisonHeightEnvelope (A + D + 2) t p.1 p.2 * (2 + |t|)^D) ∧
      (∫ p : ℝ × ℝ, comparisonHeightEnvelope (A + D + 2) t p.1 p.2 *
        (2 + |t|)^D) ≤ C * (1 + |t|)^(-(A+2)) := by
  obtain ⟨C, hC, hb⟩ := comparisonHeightEnvelope_convolution (A+D) (by linarith)
  refine ⟨C * 2^D, by positivity, ?_⟩
  intro t
  have hp : (2+|t|)^D ≤ 2^D*(1+|t|)^D := by
    calc
      _ ≤ (2*(1+|t|))^D := Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) hD
      _ = _ := Real.mul_rpow (by positivity) (by positivity)
  refine ⟨(hb t).1.mul_const _, ?_⟩
  rw [integral_mul_const]
  calc
    _ ≤ (C*(1+|t|)^(-(A+D+2))) * (2^D*(1+|t|)^D) :=
      mul_le_mul (hb t).2 hp (by positivity) (by positivity)
    _ = (C*2^D) * (1+|t|)^(-(A+2)) := by
      rw [show -(A+2) = -(A+D+2)+D by ring, Real.rpow_add (by positivity)]
      ring

private lemma goodDyad_weighted_integrable (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    Integrable (fun p : ℝ × ℝ × ℝ =>
      comparisonHeightEnvelope (A + D + 2) p.1 p.2.1 p.2.2 * (2 + |p.1|)^D) := by
  obtain ⟨C, hC, hb⟩ := goodDyad_weighted_convolution A D hA hD
  have hi : Integrable (fun t : ℝ => (1+|t|)^(-(A+2))) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := A+2) (by simp; linarith))
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ =>
      comparisonHeightEnvelope (A + D + 2) p.1 p.2.1 p.2.2 * (2 + |p.1|)^D) volume := by
    unfold comparisonHeightEnvelope
    apply Measurable.aestronglyMeasurable
    fun_prop
  apply (integrable_prod_iff hm).mpr
  refine ⟨Filter.Eventually.of_forall (fun t => (hb t).1), ?_⟩
  apply (hi.const_mul C).mono' hm.norm.integral_prod_right'
  filter_upwards [] with t
  have heq : (fun p : ℝ × ℝ => ‖comparisonHeightEnvelope (A+D+2) t p.1 p.2 * (2+|t|)^D‖) =
      (fun p : ℝ × ℝ => comparisonHeightEnvelope (A+D+2) t p.1 p.2 * (2+|t|)^D) := by
    funext p
    exact Real.norm_of_nonneg (by unfold comparisonHeightEnvelope; positivity)
  rw [heq]
  rw [Real.norm_of_nonneg (integral_nonneg (fun p => by unfold comparisonHeightEnvelope; positivity))]
  exact (hb t).2

private lemma goodDyad_kernel_norm {ι : Type*} (q : ι → ℝ) (M W : ℂ → ℂ)
    (E : ι → ℂ → ℂ → ℂ → ℂ) (Z : ℝ) (u : ι) (ξ w z : ℂ)
    (hZ : 0 < Z) (hq : 0 < q u) :
    ‖comparisonFrequencyKernel q M W E Z u ξ w z‖ =
      Z ^ comparisonE ξ.re w.re z.re * ‖comparisonGaussianMellinWeight M W ξ w z‖ *
        (q u)^(-z.re) * ‖E u ξ w z‖ := by
  unfold comparisonFrequencyKernel comparisonGaussianMellinWeight
  simp only [norm_mul, comparisonRealPower_norm Z hZ, comparisonRealPower_norm (q u) hq,
    Complex.neg_re]
  have he : ((comparisonA : ℂ)/2 + ξ - 1 + (comparisonH₀ : ℂ)*z +
      (comparisonB : ℂ)*(w-1)).re = comparisonE ξ.re w.re z.re := by
    simp [comparisonE, Complex.mul_re, Complex.div_re]
  rw [he]
  ring

private lemma goodDyad_left_kernel_bound {ι : Type*} (principal : ι) (q : ι → ℝ)
    (M W : ℂ → ℂ) (E P : ι → ℂ → ℂ → ℂ → ℂ) (L : ι → ℂ → ℂ)
    (good : ℝ → ι → Prop) (D : ℝ) (hD : 0 ≤ D)
    (hM : comparisonRapidStripDecay M (2/5) 2)
    (hW : comparisonRapidStripDecay W (3/1000) 4)
    (hfactor : ∀ u ξ w z, u ≠ principal →
      ξ ∈ comparisonClosedStrip (499/500) comparisonSigma₁ →
      w.re = 3/1000 → z.re = 2/5 → L u ξ ≠ 0 → E u ξ w z = P u ξ w z / L u ξ)
    (hP : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
      ∀ u ξ w z, u ≠ principal → 1 ≤ q u →
      ξ ∈ comparisonClosedStrip (499/500) comparisonSigma₁ →
      w.re = 3/1000 → z.re = 2/5 →
      ‖P u ξ w z‖ ≤ B*(q u)^(1/2+δ)*(2+|ξ.im|)^D*(2+|w.im|)^D*(2+|z.im|)^D)
    (ρ : ℝ)
    (hdet : ∀ δ : ℝ, 0 < δ → ∃ B Udet : ℝ, 0 < B ∧ 1 ≤ Udet ∧
      ∀ U u, Udet ≤ U → good U u → U ≤ q u → q u < 2*U →
      ∀ ξ : ℂ, 499/500 ≤ ξ.re → |ξ.im| ≤ 2*U^ρ →
      L u ξ ≠ 0 ∧ ‖(L u ξ)⁻¹‖ ≤ B*U^δ)
    (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ B Udet : ℝ, 0 < B ∧ 1 ≤ Udet ∧ ∀ U Z u ξ w z,
      Udet ≤ U → 1 ≤ Z → u ≠ principal → good U u → U ≤ q u → q u < 2*U →
      ξ ∈ comparisonClosedStrip (499/500) comparisonSigma₁ →
      |ξ.im| ≤ 2*U^ρ → w.re = 3/1000 → z.re = 2/5 →
      ‖comparisonFrequencyKernel q M W E Z u ξ w z‖ ≤
        B * Z^(comparisonE ξ.re (3/1000) (2/5)) * (q u)^(1/10+δ) * U^δ *
          (comparisonHeightEnvelope (A+D+2) ξ.im w.im z.im * (2+|ξ.im|)^D) := by
  obtain ⟨BP, hBP, hPb⟩ := hP δ hδ
  obtain ⟨BL, Udet, hBL, hUdet, hLb⟩ := hdet δ hδ
  obtain ⟨BW, hBW, hWb⟩ := comparisonGaussianMellinWeight_polynomial_bound
    M W (499/500) comparisonSigma₁ (3/1000) 4 (2/5) 2 (A+D+2) D D
    (by norm_num [comparisonSigma₁, comparisonDelta]) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) hD hD hM hW
  refine ⟨BP*BL*BW, Udet, by positivity, hUdet, ?_⟩
  intro U Z u ξ w z hU hZ hu hg hqu hqu' hξ ht hw hz
  have hUpos : 0 < U := by linarith
  have hqpos : 0 < q u := by linarith
  have hZpos : 0 < Z := by linarith
  have hξlo : 499/500 ≤ ξ.re := hξ.1
  obtain ⟨hLnz, hLnorm⟩ := hLb U u hU hg hqu hqu' ξ hξlo ht
  have hwmem : w ∈ comparisonClosedStrip (3/1000) 4 := by
    rw [comparisonClosedStrip]; constructor <;> rw [hw] <;> norm_num
  have hzmem : z ∈ comparisonClosedStrip (2/5) 2 := by
    rw [comparisonClosedStrip]; constructor <;> rw [hz] <;> norm_num
  have hPnorm := hPb u ξ w z hu (by linarith : 1 ≤ q u) hξ hw hz
  have hWnorm := hWb ξ w z hξ hwmem hzmem
  have hEnorm : ‖E u ξ w z‖ ≤ BP * (q u)^(1/2+δ) *
      (2+|ξ.im|)^D*(2+|w.im|)^D*(2+|z.im|)^D * (BL*U^δ) := by
    rw [hfactor u ξ w z hu hξ hw hz hLnz, div_eq_mul_inv, norm_mul]
    exact mul_le_mul hPnorm hLnorm (norm_nonneg _) (by positivity)
  rw [goodDyad_kernel_norm q M W E Z u ξ w z hZpos hqpos, hw, hz]
  have hQ : (q u)^(-(2/5:ℝ)) * (q u)^(1/2+δ) = (q u)^(1/10+δ) := by
    rw [← Real.rpow_add hqpos]; congr 1; ring
  have hnonneg : 0 ≤ comparisonHeightEnvelope (A+D+2) ξ.im w.im z.im := by
    unfold comparisonHeightEnvelope; positivity
  calc
    _ ≤ Z^(comparisonE ξ.re (3/1000) (2/5)) *
      ‖comparisonGaussianMellinWeight M W ξ w z‖ * (q u)^(-(2/5:ℝ)) *
      (BP*(q u)^(1/2+δ)*(2+|ξ.im|)^D*(2+|w.im|)^D*(2+|z.im|)^D*(BL*U^δ)) :=
        mul_le_mul_of_nonneg_left hEnorm (by positivity)
    _ = (BP*BL) * Z^(comparisonE ξ.re (3/1000) (2/5)) *
        (q u)^(1/10+δ)*U^δ * (2+|ξ.im|)^D *
        (‖comparisonGaussianMellinWeight M W ξ w z‖*(2+|w.im|)^D*(2+|z.im|)^D) := by
      rw [← hQ]; ring
    _ ≤ (BP*BL) * Z^(comparisonE ξ.re (3/1000) (2/5)) *
        (q u)^(1/10+δ)*U^δ * (2+|ξ.im|)^D *
        (BW*comparisonHeightEnvelope (A+D+2) ξ.im w.im z.im) :=
      mul_le_mul_of_nonneg_left hWnorm (by positivity)
    _ = _ := by ring

private lemma goodDyad_truncated_bound {ι : Type*} (q : ι → ℝ) (principal : ι)
    (M W : ℂ → ℂ) (E : ι → ℂ → ℂ → ℂ → ℂ)
    (D : ℝ) (hD : 0 ≤ D) (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ ∀ Z U T B : ℝ, ∀ C : Finset ι,
      1 ≤ Z → 1 ≤ U → 0 ≤ B → comparisonFrequencyDyad q principal K U C →
      (∀ u ∈ C, ∀ t τ ν : ℝ, |t| ≤ T →
        ‖comparisonFrequencyKernel q M W E Z u
          (((499/500:ℝ):ℂ) + (t:ℂ)*Complex.I)
          (((3/1000:ℝ):ℂ) + (τ:ℂ)*Complex.I)
          (((2/5:ℝ):ℂ) + (ν:ℂ)*Complex.I)‖ ≤
          B * Z^(comparisonE (499/500) (3/1000) (2/5)) * (q u)^(1/10+δ)*U^δ *
            (comparisonHeightEnvelope (D+2) t τ ν * (2+|t|)^D)) →
      ‖comparisonTruncatedFrequencyIntegral q M W E C Z
        (499/500) (3/1000) (2/5) T‖ ≤
          H*B*Z^(comparisonE (499/500) (3/1000) (2/5))*U^(11/10+2*δ) := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p =>
    comparisonHeightEnvelope (D+2) p.1 p.2.1 p.2.2 * (2+|p.1|)^D
  have hi : Integrable F := by
    simpa [F] using goodDyad_weighted_integrable 0 D (by norm_num) hD
  have hF : ∀ p, 0 ≤ F p := by intro p; dsimp [F, comparisonHeightEnvelope]; positivity
  let c : ℝ := ‖(2*(Real.pi:ℂ))⁻¹^3‖
  let J : ℝ := ∫ p, F p
  have hc : 0 ≤ c := norm_nonneg _
  have hJ : 0 ≤ J := integral_nonneg hF
  refine ⟨c*K*2^(1/10+δ)*J + 1, by positivity, ?_⟩
  intro Z U T B C hZ hU hB hdy hb
  have hUpos : 0 < U := by linarith
  have hZpos : 0 < Z := by linarith
  let a := comparisonE (499/500) (3/1000) (2/5)
  let V := B*Z^a*K*2^(1/10+δ)*U^(11/10+2*δ)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hsum : ∀ p : ℝ × ℝ × ℝ, |p.1| ≤ T →
      ‖∑ u ∈ C, comparisonFrequencyKernel q M W E Z u
        (((499/500:ℝ):ℂ) + (p.1:ℂ)*Complex.I)
        (((3/1000:ℝ):ℂ) + (p.2.1:ℂ)*Complex.I)
        (((2/5:ℝ):ℂ) + (p.2.2:ℂ)*Complex.I)‖ ≤ V*F p := by
    intro p hp
    have hq : ∀ u ∈ C, (q u)^(1/10+δ) ≤ (2*U)^(1/10+δ) := by
      intro u hu
      exact Real.rpow_le_rpow (by linarith [(hdy.1 u hu).2.1])
        (hdy.1 u hu).2.2.le (by linarith)
    calc
      _ ≤ ∑ u ∈ C, ‖comparisonFrequencyKernel q M W E Z u
        (((499/500:ℝ):ℂ) + (p.1:ℂ)*Complex.I)
        (((3/1000:ℝ):ℂ) + (p.2.1:ℂ)*Complex.I)
        (((2/5:ℝ):ℂ) + (p.2.2:ℂ)*Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ C, B*Z^a*(2*U)^(1/10+δ)*U^δ*F p := by
        apply Finset.sum_le_sum
        intro u hu
        exact (hb u hu p.1 p.2.1 p.2.2 hp).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq u hu) (by positivity))
              (by positivity)) (hF p))
      _ = (C.card:ℝ) * (B*Z^a*(2*U)^(1/10+δ)*U^δ*F p) := by simp
      _ ≤ (K*U) * (B*Z^a*(2*U)^(1/10+δ)*U^δ*F p) :=
        mul_le_mul_of_nonneg_right hdy.2 (mul_nonneg (by positivity) (hF p))
      _ = V*F p := by
        dsimp [V]
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        have he : U*U^(1/10+δ)*U^δ = U^(11/10+2*δ) := by
          conv_lhs => lhs; lhs; rw [← Real.rpow_one U]
          rw [← Real.rpow_add hUpos, ← Real.rpow_add hUpos]
          congr 1; ring
        rw [← he]; ring
  have hnorm : ‖∫ p : ℝ × ℝ × ℝ in {p | |p.1| ≤ T},
      ∑ u ∈ C, comparisonFrequencyKernel q M W E Z u
        (((499/500:ℝ):ℂ) + (p.1:ℂ)*Complex.I)
        (((3/1000:ℝ):ℂ) + (p.2.1:ℂ)*Complex.I)
        (((2/5:ℝ):ℂ) + (p.2.2:ℂ)*Complex.I)‖ ≤ V*J := by
    calc
      _ ≤ ∫ p in {p : ℝ × ℝ × ℝ | |p.1| ≤ T}, V*F p :=
        norm_integral_le_of_norm_le (hi.const_mul V).integrableOn
          ((ae_restrict_mem (by measurability)).mono (fun p hp => hsum p hp))
      _ ≤ ∫ p, V*F p := setIntegral_le_integral (hi.const_mul V)
        (Filter.Eventually.of_forall (fun p => mul_nonneg hV (hF p)))
      _ = V*J := integral_const_mul _ _
  unfold comparisonTruncatedFrequencyIntegral
  rw [norm_mul]
  have hh := mul_le_mul_of_nonneg_left hnorm hc
  dsimp [V, a, c] at hh ⊢
  calc
    _ ≤ c*(V*J) := hh
    _ ≤ _ := by
      dsimp [V, a, c, J]
      nlinarith [mul_nonneg hB (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Z) a)
        (Real.rpow_nonneg (by linarith : 0 ≤ U) (11/10+2*δ)))]

private lemma goodDyad_central_estimate {ι : Type*} (principal : ι) (q : ι → ℝ)
    (M W : ℂ → ℂ) (E P : ι → ℂ → ℂ → ℂ → ℂ) (L : ι → ℂ → ℂ)
    (good : ℝ → ι → Prop) (D : ℝ) (hD : 0 ≤ D)
    (hM : comparisonRapidStripDecay M (2/5) 2)
    (hW : comparisonRapidStripDecay W (3/1000) 4)
    (hfactor : ∀ u ξ w z, u ≠ principal →
      ξ ∈ comparisonClosedStrip (499/500) comparisonSigma₁ →
      w.re = 3/1000 → z.re = 2/5 → L u ξ ≠ 0 → E u ξ w z = P u ξ w z / L u ξ)
    (hP : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
      ∀ u ξ w z, u ≠ principal → 1 ≤ q u →
      ξ ∈ comparisonClosedStrip (499/500) comparisonSigma₁ →
      w.re = 3/1000 → z.re = 2/5 →
      ‖P u ξ w z‖ ≤ B*(q u)^(1/2+δ)*(2+|ξ.im|)^D*(2+|w.im|)^D*(2+|z.im|)^D)
    (ρ : ℝ)
    (hdet : ∀ δ : ℝ, 0 < δ → ∃ B Udet : ℝ, 0 < B ∧ 1 ≤ Udet ∧
      ∀ U u, Udet ≤ U → good U u → U ≤ q u → q u < 2*U →
      ∀ ξ : ℂ, 499/500 ≤ ξ.re → |ξ.im| ≤ 2*U^ρ →
      L u ξ ≠ 0 ∧ ‖(L u ξ)⁻¹‖ ≤ B*U^δ)
    (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ Bcentral Udet : ℝ, 0 < Bcentral ∧ 1 ≤ Udet ∧
      ∀ Z U C, 1 ≤ Z → Udet ≤ U → comparisonFrequencyDyad q principal K U C →
      (∀ u ∈ C, good U u) →
      ‖comparisonTruncatedFrequencyIntegral q M W E C Z
        (499/500) (3/1000) (2/5) (U^ρ)‖ ≤
        Bcentral * Z^(comparisonE (499/500) (3/1000) (2/5)) * U^(11/10+ε) := by
  obtain ⟨B, Udet, hB, hUdet, hb⟩ := goodDyad_left_kernel_bound
    principal q M W E P L good D hD hM hW hfactor hP ρ hdet 0 (ε/2)
    (by norm_num) (by linarith)
  obtain ⟨H, hH, hHb⟩ := goodDyad_truncated_bound q principal M W E D hD K (ε/2) hK (by linarith)
  refine ⟨H*B, Udet, by positivity, hUdet, ?_⟩
  intro Z U C hZ hU hdy hg
  have hh := hHb Z U (U^ρ) B C hZ (hUdet.trans hU) hB.le hdy ?_
  · simpa only [show 2 * (ε / 2) = ε by ring] using hh
  intro u hu t τ ν ht
  have hmem : (((499/500:ℝ):ℂ)+(t:ℂ)*Complex.I) ∈
      comparisonClosedStrip (499/500) comparisonSigma₁ := by
    norm_num [comparisonClosedStrip, comparisonSigma₁, comparisonDelta]
  have hh := hb U Z u
    (((499/500:ℝ):ℂ)+(t:ℂ)*Complex.I)
    (((3/1000:ℝ):ℂ)+(τ:ℂ)*Complex.I)
    (((2/5:ℝ):ℂ)+(ν:ℂ)*Complex.I)
    hU hZ (hdy.1 u hu).1 (hg u hu) (hdy.1 u hu).2.1 (hdy.1 u hu).2.2
    hmem (by simpa using ht.trans (by have : 0 ≤ U^ρ := Real.rpow_nonneg (by linarith) _; linarith))
    (by simp) (by simp)
  simpa using hh

private lemma goodDyad_rectangle_norm (a b T : ℝ) (f : ℂ → (ℝ × ℝ) → ℂ)
    (hab : a < b) (hT : 0 < T)
    (hhol : ∀ p, DifferentiableOn ℂ (fun s => f s p)
      {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ -T ≤ s.im ∧ s.im ≤ T})
    (ha : Integrable (fun p : ℝ × ℝ => ∫ t : ℝ in -T..T, f ((a:ℂ)+(t:ℂ)*I) p))
    (hb : Integrable (fun p : ℝ × ℝ => ∫ t : ℝ in -T..T, f ((b:ℂ)+(t:ℂ)*I) p))
    (hedge : Integrable (fun p : ℝ × ℝ => ∫ x : ℝ in a..b,
      ‖f ((x:ℂ)+(-T:ℝ)*I) p‖ + ‖f ((x:ℂ)+(T:ℂ)*I) p‖))
    (hbottom : ∀ p, IntervalIntegrable (fun x : ℝ => f ((x:ℂ)+(-T:ℝ)*I) p) volume a b)
    (htop : ∀ p, IntervalIntegrable (fun x : ℝ => f ((x:ℂ)+(T:ℂ)*I) p) volume a b) :
    ‖(∫ p : ℝ × ℝ, ∫ t : ℝ in -T..T, f ((b:ℂ)+(t:ℂ)*I) p) -
      (∫ p : ℝ × ℝ, ∫ t : ℝ in -T..T, f ((a:ℂ)+(t:ℂ)*I) p)‖ ≤
      ∫ p : ℝ × ℝ, ∫ x : ℝ in a..b,
        ‖f ((x:ℂ)+(-T:ℝ)*I) p‖ + ‖f ((x:ℂ)+(T:ℂ)*I) p‖ := by
  rw [← integral_sub hb ha]
  apply norm_integral_le_of_norm_le hedge
  filter_upwards [] with p
  have hrect := verticalIntegral_rectangle_difference a b T (fun s => f s p) hab hT (hhol p)
  rw [norm_sub_rev]
  rw [hrect, norm_mul, norm_neg, norm_I, one_mul]
  calc
    _ ≤ ‖∫ x : ℝ in a..b, f ((x:ℂ)+(-T:ℝ)*I) p‖ +
      ‖∫ x : ℝ in a..b, f ((x:ℂ)+(T:ℂ)*I) p‖ := norm_sub_le _ _
    _ ≤ (∫ x : ℝ in a..b, ‖f ((x:ℂ)+(-T:ℝ)*I) p‖) +
      (∫ x : ℝ in a..b, ‖f ((x:ℂ)+(T:ℂ)*I) p‖) :=
        add_le_add (intervalIntegral.norm_integral_le_integral_norm hab.le)
          (intervalIntegral.norm_integral_le_integral_norm hab.le)
    _ = _ := (intervalIntegral.integral_add (hbottom p).norm (htop p).norm).symm

private lemma goodDyad_product_rectangle_norm (a b T : ℝ) (f : ℂ → (ℝ × ℝ) → ℂ)
    (hab : a < b) (hT : 0 < T)
    (hhol : ∀ p, DifferentiableOn ℂ (fun s => f s p)
      {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ -T ≤ s.im ∧ s.im ≤ T})
    (ha : Integrable (fun p : ℝ × ℝ × ℝ => f ((a:ℂ)+(p.1:ℂ)*I) p.2)
      ((volume.restrict (Set.Ioc (-T) T)).prod volume))
    (hb : Integrable (fun p : ℝ × ℝ × ℝ => f ((b:ℂ)+(p.1:ℂ)*I) p.2)
      ((volume.restrict (Set.Ioc (-T) T)).prod volume))
    (hbottom : Integrable (fun p : ℝ × ℝ × ℝ => f ((p.1:ℂ)+(-T:ℝ)*I) p.2)
      ((volume.restrict (Set.Ioc a b)).prod volume))
    (htop : Integrable (fun p : ℝ × ℝ × ℝ => f ((p.1:ℂ)+(T:ℂ)*I) p.2)
      ((volume.restrict (Set.Ioc a b)).prod volume)) :
    ‖(∫ p : ℝ × ℝ × ℝ in Set.Ioc (-T) T ×ˢ Set.univ, f ((b:ℂ)+(p.1:ℂ)*I) p.2) -
      (∫ p : ℝ × ℝ × ℝ in Set.Ioc (-T) T ×ˢ Set.univ, f ((a:ℂ)+(p.1:ℂ)*I) p.2)‖ ≤
      ∫ p : ℝ × ℝ × ℝ in Set.Ioc a b ×ˢ Set.univ,
        ‖f ((p.1:ℂ)+(-T:ℝ)*I) p.2‖ + ‖f ((p.1:ℂ)+(T:ℂ)*I) p.2‖ := by
  rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
    ← Measure.restrict_prod_eq_prod_univ]
  rw [integral_prod_symm _ hb, integral_prod_symm _ ha]
  have hn : Integrable (fun p : ℝ × ℝ × ℝ =>
      ‖f ((p.1:ℂ)+(-T:ℝ)*I) p.2‖ + ‖f ((p.1:ℂ)+(T:ℂ)*I) p.2‖)
      ((volume.restrict (Set.Ioc a b)).prod volume) := hbottom.norm.add htop.norm
  rw [integral_prod_symm _ hn]
  simp_rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← intervalIntegral.integral_of_le hab.le]
  apply goodDyad_rectangle_norm a b T f hab hT hhol
  · simpa only [intervalIntegral.integral_of_le (by linarith : -T ≤ T)] using ha.integral_prod_right
  · simpa only [intervalIntegral.integral_of_le (by linarith : -T ≤ T)] using hb.integral_prod_right
  · simpa only [intervalIntegral.integral_of_le hab.le] using hn.integral_prod_right
  · intro p
    apply ContinuousOn.intervalIntegrable
    apply (hhol p).continuousOn.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x:ℂ)+(-T:ℝ)*I) (Set.uIcc a b))
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    simpa using And.intro hx.1 (And.intro hx.2 (And.intro (le_refl (-T)) (by linarith : -T ≤ T)))
  · intro p
    apply ContinuousOn.intervalIntegrable
    apply (hhol p).continuousOn.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x:ℂ)+(T:ℂ)*I) (Set.uIcc a b))
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    simpa using And.intro hx.1 (And.intro hx.2 (And.intro (by linarith : -T ≤ T) (le_refl T)))

private lemma goodDyad_truncate_fubini (f : ℝ → (ℝ × ℝ) → ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hi : Integrable (fun p : ℝ × ℝ × ℝ => f p.1 p.2)
      (volume.restrict {p : ℝ × ℝ × ℝ | |p.1| ≤ T})) :
    (∫ p : ℝ × ℝ × ℝ in {p | |p.1| ≤ T}, f p.1 p.2) =
      ∫ p : ℝ × ℝ, ∫ t : ℝ in -T..T, f t p := by
  have hs : {p : ℝ × ℝ × ℝ | |p.1| ≤ T} = Set.Icc (-T) T ×ˢ Set.univ := by
    ext p; simp [abs_le]
  rw [hs, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hi ⊢
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  exact integral_Icc_eq_integral_Ioc

private lemma goodDyad_envelope_tail (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (∫ t : ℝ in {t | T < |t|},
        (∫ p : ℝ × ℝ, comparisonHeightEnvelope (A+D+4) t p.1 p.2) * (2+|t|)^D) ≤
      C*T^(-A) := by
  obtain ⟨C, hC, hb⟩ := comparisonHeightEnvelope_convolution_xiHeight (A+2) D (by linarith) hD
  let w₀ : ℝ → ℝ := fun t => (1+|t|)^(-(2:ℝ))
  have hw : Integrable w₀ := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp))
  have hJ : 0 ≤ ∫ t, w₀ t := integral_nonneg (fun t => by dsimp [w₀]; positivity)
  refine ⟨C*(∫ t, w₀ t)+1, by positivity, ?_⟩
  intro T hT
  have hTp : 0 < T := by linarith

  have hm : ∀ t : ℝ, T < |t| →
      (1+|t|)^(-(A+2)) ≤ T^(-A)*w₀ t := by
    intro t ht
    have hh := Real.rpow_le_rpow_of_nonpos hTp
      (by linarith : T ≤ 1+|t|) (by linarith : -A ≤ 0)
    rw [show -(A+2) = -A + -(2:ℝ) by ring, Real.rpow_add (by positivity)]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have henv : ∀ t : ℝ, (∫ p : ℝ × ℝ,
      comparisonHeightEnvelope (A+D+4) t p.1 p.2)*(2+|t|)^D ≤ C*(1+|t|)^(-(A+2)) := by
    intro t
    simpa only [show A+2+D+2 = A+D+4 by ring] using (hb t).2
  calc
    _ ≤ ∫ t : ℝ in {t | T < |t|}, (C*T^(-A))*w₀ t :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => by
        apply mul_nonneg
        · apply integral_nonneg; intro p; unfold comparisonHeightEnvelope; positivity
        · positivity)) ((hw.const_mul _).integrableOn)
        ((ae_restrict_mem (by measurability)).mono (fun t ht => by
          exact (henv t).trans (by
            simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hm t ht) hC.le)))
    _ ≤ ∫ t : ℝ, (C*T^(-A))*w₀ t := setIntegral_le_integral (hw.const_mul _)
      (Filter.Eventually.of_forall (fun t => by dsimp [w₀]; positivity))
    _ = C*(∫ t, w₀ t)*T^(-A) := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma goodDyad_exterior_tail_norm (f : ℝ → (ℝ × ℝ) → ℂ) (T : ℝ)
    (hi : Integrable (fun p : ℝ × ℝ × ℝ => f p.1 p.2)) :
    ‖(∫ p : ℝ × ℝ × ℝ, f p.1 p.2) -
      (∫ p : ℝ × ℝ × ℝ in {p | |p.1| ≤ T}, f p.1 p.2)‖ ≤
      ∫ t : ℝ in {t | T < |t|}, ∫ p : ℝ × ℝ, ‖f t p‖ := by
  rw [← setIntegral_compl (by measurability) hi]
  have hs : {p : ℝ × ℝ × ℝ | |p.1| ≤ T}ᶜ = {t : ℝ | T < |t|} ×ˢ Set.univ := by
    ext p; simp
  rw [hs]
  calc
    _ ≤ ∫ p : ℝ × ℝ × ℝ in {t : ℝ | T < |t|} ×ˢ Set.univ, ‖f p.1 p.2‖ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      have hn : Integrable (fun p : ℝ × ℝ × ℝ => ‖f p.1 p.2‖)
          ((volume.restrict {t : ℝ | T < |t|}).prod volume) := by
        rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
        exact hi.norm.integrableOn
      exact integral_prod _ hn

private lemma goodDyad_rectangle_with_exterior (a b T : ℝ) (f : ℂ → (ℝ × ℝ) → ℂ)
    (hab : a < b) (hT : 0 < T)
    (hhol : ∀ p, DifferentiableOn ℂ (fun s => f s p)
      {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ -T ≤ s.im ∧ s.im ≤ T})
    (ha : Integrable (fun p : ℝ × ℝ × ℝ => f ((a:ℂ)+(p.1:ℂ)*I) p.2)
      (volume.restrict {p : ℝ × ℝ × ℝ | |p.1| ≤ T}))
    (hb : Integrable (fun p : ℝ × ℝ × ℝ => f ((b:ℂ)+(p.1:ℂ)*I) p.2))
    (hbottom : Integrable (fun p : ℝ × ℝ × ℝ => f ((p.1:ℂ)+(-T:ℝ)*I) p.2)
      ((volume.restrict (Set.Ioc a b)).prod volume))
    (htop : Integrable (fun p : ℝ × ℝ × ℝ => f ((p.1:ℂ)+(T:ℂ)*I) p.2)
      ((volume.restrict (Set.Ioc a b)).prod volume)) :
    ‖(∫ p : ℝ × ℝ × ℝ, f ((b:ℂ)+(p.1:ℂ)*I) p.2) -
      (∫ p : ℝ × ℝ × ℝ in {p | |p.1| ≤ T}, f ((a:ℂ)+(p.1:ℂ)*I) p.2)‖ ≤
      (∫ p : ℝ × ℝ × ℝ in Set.Ioc a b ×ˢ Set.univ,
        ‖f ((p.1:ℂ)+(-T:ℝ)*I) p.2‖ + ‖f ((p.1:ℂ)+(T:ℂ)*I) p.2‖) +
      (∫ t : ℝ in {t | T < |t|}, ∫ p : ℝ × ℝ, ‖f ((b:ℂ)+(t:ℂ)*I) p‖) := by
  have ha' : Integrable (fun p : ℝ × ℝ × ℝ => f ((a:ℂ)+(p.1:ℂ)*I) p.2)
      ((volume.restrict (Set.Ioc (-T) T)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
    apply IntegrableOn.mono_set ha
    intro p hp
    exact abs_le.mpr ⟨hp.1.1.le, hp.1.2⟩
  have hb' : Integrable (fun p : ℝ × ℝ × ℝ => f ((b:ℂ)+(p.1:ℂ)*I) p.2)
      ((volume.restrict (Set.Ioc (-T) T)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
    exact hb.integrableOn
  have heqa : (∫ p : ℝ × ℝ × ℝ in {p | |p.1| ≤ T}, f ((a:ℂ)+(p.1:ℂ)*I) p.2) =
      ∫ p : ℝ × ℝ × ℝ in Set.Ioc (-T) T ×ˢ Set.univ, f ((a:ℂ)+(p.1:ℂ)*I) p.2 := by
    rw [goodDyad_truncate_fubini (fun t p => f ((a:ℂ)+(t:ℂ)*I) p) T hT.le ha]
    conv_rhs => rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ, integral_prod_symm _ ha']
    simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have heqb : (∫ p : ℝ × ℝ × ℝ in {p | |p.1| ≤ T}, f ((b:ℂ)+(p.1:ℂ)*I) p.2) =
      ∫ p : ℝ × ℝ × ℝ in Set.Ioc (-T) T ×ˢ Set.univ, f ((b:ℂ)+(p.1:ℂ)*I) p.2 := by
    rw [goodDyad_truncate_fubini (fun t p => f ((b:ℂ)+(t:ℂ)*I) p) T hT.le hb.integrableOn]
    conv_rhs => rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ, integral_prod_symm _ hb']
    simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hr := goodDyad_product_rectangle_norm a b T f hab hT hhol ha' hb' hbottom htop
  rw [← heqa, ← heqb] at hr
  have ht := goodDyad_exterior_tail_norm (fun t p => f ((b:ℂ)+(t:ℂ)*I) p) T hb
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (∫ p : ℝ × ℝ × ℝ in {p | |p.1| ≤ T}, f ((b:ℂ)+(p.1:ℂ)*I) p.2) _).trans
    ((add_le_add ht hr).trans_eq (add_comm _ _))

lemma comparisonGoodDyad_original_envelope_bound {ι : Type*}
    (q : ι → ℝ) (principal : ι) (M W : ℂ → ℂ) (E : ι → ℂ → ℂ → ℂ → ℂ)
    (hM : comparisonRapidStripDecay M (2/5) 2)
    (hW : comparisonRapidStripDecay W (3/1000) 4)
    (d : ℝ) (hd : 0 ≤ d)
    (hE : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ u, u ≠ principal → 1 ≤ q u →
      ∀ ξ w z, ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
      w ∈ comparisonClosedStrip (3/1000) 4 → z ∈ comparisonClosedStrip (2/5) 2 →
      ‖E u ξ w z‖ ≤ B*(q u)^(1/2+δ)*(2+|w.im|)^d)
    (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ Z u ξ w z,
      1 ≤ Z → u ≠ principal → 1 ≤ q u → ξ.re = comparisonSigma₁ →
      w.re = 3/1000 → z.re = 2/5 →
      ‖comparisonFrequencyKernel q M W E Z u ξ w z‖ ≤
        B*Z^comparisonE comparisonSigma₁ (3/1000) (2/5)*(q u)^(1/10+δ)*
          comparisonHeightEnvelope (A+4) ξ.im w.im z.im := by
  obtain ⟨BE, hBE, hEb⟩ := hE δ hδ
  obtain ⟨BW, hBW, hWb⟩ := comparisonGaussianMellinWeight_polynomial_bound
    M W comparisonSigma₁ 4 (3/1000) 4 (2/5) 2 (A+4) d 0
    (by norm_num [comparisonSigma₁, comparisonDelta]) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) hd (by norm_num) hM hW
  refine ⟨BE*BW, by positivity, ?_⟩
  intro Z u ξ w z hZ hu hq hξ hw hz
  have hξm : ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 := by
    norm_num [comparisonClosedStrip, hξ, comparisonSigma₁, comparisonDelta]
  have hwm : w ∈ comparisonClosedStrip (3/1000) 4 := by norm_num [comparisonClosedStrip, hw]
  have hzm : z ∈ comparisonClosedStrip (2/5) 2 := by norm_num [comparisonClosedStrip, hz]
  have he := hEb u hu hq ξ w z hξm hwm hzm
  have hweight : ‖comparisonGaussianMellinWeight M W ξ w z‖*(2+|w.im|)^d ≤
      BW*comparisonHeightEnvelope (A+4) ξ.im w.im z.im := by
    simpa using hWb ξ w z hξm hwm hzm
  have hqp : 0 < q u := by linarith
  have hQ : (q u)^(-(2/5:ℝ)) * (q u)^(1/2+δ) = (q u)^(1/10+δ) := by
    rw [← Real.rpow_add hqp]; congr 1; ring
  rw [goodDyad_kernel_norm q M W E Z u ξ w z (by linarith) hqp, hξ, hw, hz]
  calc
    _ ≤ Z^comparisonE comparisonSigma₁ (3/1000) (2/5)*
        ‖comparisonGaussianMellinWeight M W ξ w z‖*(q u)^(-(2/5:ℝ))*
        (BE*(q u)^(1/2+δ)*(2+|w.im|)^d) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = BE*Z^comparisonE comparisonSigma₁ (3/1000) (2/5)*(q u)^(1/10+δ)*
        (‖comparisonGaussianMellinWeight M W ξ w z‖*(2+|w.im|)^d) := by rw [← hQ]; ring
    _ ≤ BE*Z^comparisonE comparisonSigma₁ (3/1000) (2/5)*(q u)^(1/10+δ)*
        (BW*comparisonHeightEnvelope (A+4) ξ.im w.im z.im) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = _ := by ring

lemma comparisonGoodDyad_envelope_tail_domination (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T B : ℝ) (f : ℝ → (ℝ × ℝ) → ℂ),
      1 ≤ T → 0 ≤ B →
      (∀ t p, ‖f t p‖ ≤ B * comparisonHeightEnvelope (A+D+4) t p.1 p.2 * (2+|t|)^D) →
      (∫ t : ℝ in {t | T < |t|}, ∫ p : ℝ × ℝ, ‖f t p‖) ≤ B*C*T^(-A) := by
  obtain ⟨C, hC, hb⟩ := goodDyad_envelope_tail A D hA hD
  refine ⟨C, hC, ?_⟩
  intro T B f hT hB hf
  have hi := goodDyad_weighted_integrable (A+2) D (by linarith) hD
  rw [Measure.volume_eq_prod] at hi
  have hi' : Integrable (fun t : ℝ => (∫ p : ℝ × ℝ,
      comparisonHeightEnvelope (A+D+4) t p.1 p.2)*(2+|t|)^D) := by
    simpa only [show A+2+D+2 = A+D+4 by ring, integral_mul_const] using hi.integral_prod_left
  have hp (t : ℝ) : Integrable (fun p : ℝ × ℝ =>
      comparisonHeightEnvelope (A+D+4) t p.1 p.2) := by
    obtain ⟨c, hc, hb⟩ := comparisonHeightEnvelope_convolution (A+D+2) (by linarith)
    simpa only [show A+D+2+2 = A+D+4 by ring] using (hb t).1
  calc
    _ ≤ ∫ t : ℝ in {t | T < |t|}, B*((∫ p : ℝ × ℝ,
        comparisonHeightEnvelope (A+D+4) t p.1 p.2)*(2+|t|)^D) := by
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun t => integral_nonneg (fun p => norm_nonneg _)))
        (hi'.const_mul B).integrableOn
      filter_upwards [] with t
      calc
        _ ≤ ∫ p : ℝ × ℝ, B*comparisonHeightEnvelope (A+D+4) t p.1 p.2*(2+|t|)^D :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall (fun p => norm_nonneg _))
            (((hp t).const_mul B).mul_const _) (Filter.Eventually.of_forall (hf t))
        _ = _ := by rw [integral_mul_const, integral_const_mul]; ring
    _ = B*(∫ t : ℝ in {t | T < |t|},
        (∫ p : ℝ × ℝ, comparisonHeightEnvelope (A+D+4) t p.1 p.2)*(2+|t|)^D) := integral_const_mul _ _
    _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hb T hT) hB

lemma comparisonGoodDyad_horizontal_envelope_domination (A D : ℝ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b T B : ℝ) (f : ℂ → (ℝ × ℝ) → ℂ),
      a ≤ b → 1 ≤ T → 0 ≤ B →
      (∀ x ∈ Set.Ioc a b, ∀ p, ∀ t ∈ ({-T, T} : Set ℝ),
        ‖f ((x:ℂ)+(t:ℂ)*I) p‖ ≤
          B*comparisonHeightEnvelope (A+D+4) t p.1 p.2*(2+|t|)^D) →
      (∫ p : ℝ × ℝ × ℝ in Set.Ioc a b ×ˢ Set.univ,
        ‖f ((p.1:ℂ)+(-T:ℝ)*I) p.2‖ + ‖f ((p.1:ℂ)+(T:ℂ)*I) p.2‖) ≤
          2*(b-a)*B*C*T^(-A) := by
  obtain ⟨C, hC, hb⟩ := goodDyad_weighted_convolution (A+2) D (by linarith) hD
  refine ⟨C, hC, ?_⟩
  intro a b T B f hab hT hB hf
  let g : ℝ × ℝ → ℝ := fun p =>
    comparisonHeightEnvelope (A+D+4) (-T) p.1 p.2*(2+|-T|)^D +
    comparisonHeightEnvelope (A+D+4) T p.1 p.2*(2+|T|)^D
  have hgm : Integrable g := by
    have h₁ : Integrable (fun p : ℝ × ℝ => comparisonHeightEnvelope (A+D+4) (-T) p.1 p.2*(2+|-T|)^D) :=
      by simpa only [show A+2+D+2 = A+D+4 by ring] using (hb (-T)).1
    have h₂ : Integrable (fun p : ℝ × ℝ => comparisonHeightEnvelope (A+D+4) T p.1 p.2*(2+|T|)^D) :=
      by simpa only [show A+2+D+2 = A+D+4 by ring] using (hb T).1
    exact h₁.add h₂
  have hgc : (∫ p : ℝ × ℝ, g p) ≤ 2*C*T^(-A) := by
    rw [show (fun p => g p) = g from rfl]
    dsimp [g]
    rw [integral_add
      (by simpa only [show A+2+D+2 = A+D+4 by ring] using (hb (-T)).1)
      (by simpa only [show A+2+D+2 = A+D+4 by ring] using (hb T).1)]
    have hh := add_le_add (hb (-T)).2 (hb T).2
    simp only [abs_neg] at hh
    have ht : (1+|T|)^(-(A+2+2)) ≤ T^(-A) := by
      calc
        _ ≤ (1+|T|)^(-A) := Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg T]) (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [le_abs_self T]) (by linarith)
    calc
      _ ≤ C*(1+|T|)^(-(A+2+2)) + C*(1+|T|)^(-(A+2+2)) := by
        simpa only [show A+2+D+2 = A+D+4 by ring, abs_neg] using hh
      _ ≤ C*T^(-A)+C*T^(-A) := add_le_add
        (mul_le_mul_of_nonneg_left ht hC.le) (mul_le_mul_of_nonneg_left ht hC.le)
      _ = _ := by ring
  have hi : Integrable (fun p : ℝ × ℝ × ℝ => B*g p.2)
      ((volume.restrict (Set.Ioc a b)).prod volume) := by
    simpa using (integrableOn_const (C := B) (μ := volume) (s := Set.Ioc a b) (by simp [Real.volume_Ioc])).mul_prod hgm
  have hi' : Integrable (fun p : ℝ × ℝ × ℝ => B*g p.2)
      (volume.restrict (Set.Ioc a b ×ˢ Set.univ)) := by
    rwa [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod] at hi
  calc
    _ ≤ ∫ p : ℝ × ℝ × ℝ in Set.Ioc a b ×ˢ Set.univ, B*g p.2 := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun p => by positivity)) hi'
      filter_upwards [ae_restrict_mem (by measurability : MeasurableSet (Set.Ioc a b ×ˢ Set.univ))] with p hp
      have hh := add_le_add (hf p.1 hp.1 p.2 (-T) (by simp)) (hf p.1 hp.1 p.2 T (by simp))
      simpa only [g, mul_add, mul_assoc] using hh
    _ = (b-a)*B*(∫ p : ℝ × ℝ, g p) := by
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      change (∫ p : ℝ × ℝ × ℝ, (fun _ : ℝ => B) p.1 * g p.2
        ∂(volume.restrict (Set.Ioc a b)).prod volume) = _
      rw [integral_prod _ hi]
      simp_rw [integral_const_mul]
      rw [integral_const]
      simp [Measure.real, Real.volume_Ioc, hab, smul_eq_mul, mul_assoc]
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hgc (mul_nonneg (sub_nonneg.mpr hab) hB)
      convert hh using 1 <;> ring

private lemma goodDyad_left_continuous {ι : Type*} (q : ι → ℝ)
    (M W : ℂ → ℂ) (E P : ι → ℂ → ℂ → ℂ → ℂ) (L : ι → ℂ → ℂ)
    (u : ι) (Z : ℝ) (Ωleft : Set (ℂ × ℂ × ℂ))
    (hP : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => P u p.1 p.2.1 p.2.2) Ωleft)
    (hL : DifferentiableOn ℂ (L u) {ξ : ℂ | 0 < ξ.re})
    (hM : DifferentiableOn ℂ M {z : ℂ | 2/5-1/100000 < z.re})
    (hW : DifferentiableOn ℂ W {w : ℂ | 3/1000-1/100000 < w.re})
    (hfactor : ∀ ξ w z, (ξ,w,z) ∈ Ωleft → L u ξ ≠ 0 → E u ξ w z = P u ξ w z / L u ξ)
    (S : Set (ℝ × ℝ × ℝ)) (ξ : (ℝ × ℝ × ℝ) → ℂ) (hξ : Continuous ξ)
    (hmem : ∀ p ∈ S, (ξ p, (((3/1000:ℝ):ℂ)+p.2.1*I), (((2/5:ℝ):ℂ)+p.2.2*I)) ∈ Ωleft)
    (hpos : ∀ p ∈ S, 0 < (ξ p).re) (hnz : ∀ p ∈ S, L u (ξ p) ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => comparisonFrequencyKernel q M W E Z u
      (ξ p) (((3/1000:ℝ):ℂ)+p.2.1*I) (((2/5:ℝ):ℂ)+p.2.2*I)) S := by
  have hPc := hP.continuousOn.comp
    (show ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      (ξ p, (((3/1000:ℝ):ℂ)+p.2.1*I), (((2/5:ℝ):ℂ)+p.2.2*I))) S from
      (by fun_prop : Continuous _).continuousOn) hmem
  have hLc := hL.continuousOn.comp hξ.continuousOn hpos
  have hEc : ContinuousOn (fun p : ℝ × ℝ × ℝ => E u (ξ p)
      (((3/1000:ℝ):ℂ)+p.2.1*I) (((2/5:ℝ):ℂ)+p.2.2*I)) S := by
    apply (hPc.div hLc hnz).congr
    intro p hp
    exact hfactor _ _ _ (hmem p hp) (hnz p hp)
  have hMc := hM.continuousOn.comp
    (by fun_prop : ContinuousOn (fun p : ℝ × ℝ × ℝ => (((2/5:ℝ):ℂ)+p.2.2*I)) S)
    (by intro p hp; norm_num)
  have hWc := hW.continuousOn.comp
    (by fun_prop : ContinuousOn (fun p : ℝ × ℝ × ℝ => (((3/1000:ℝ):ℂ)+p.2.1*I)) S)
    (by intro p hp; norm_num)
  unfold comparisonFrequencyKernel comparisonRealPower
  apply ContinuousOn.mul _ hEc
  apply ContinuousOn.mul _ (by fun_prop)
  apply ContinuousOn.mul _ hWc
  apply ContinuousOn.mul _ hMc
  apply ContinuousOn.mul <;> fun_prop

private lemma goodDyad_finite_bound {ι : Type*} (q : ι → ℝ) (principal : ι)
    (K U δ B : ℝ) (C : Finset ι) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hdy : comparisonFrequencyDyad q principal K U C) (f : ι → ℂ)
    (hf : ∀ u ∈ C, ‖f u‖ ≤ B * (q u)^(1/10+δ) * U^δ) :
    ‖∑ u ∈ C, f u‖ ≤ B*K*2^(1/10+δ)*U^(11/10+2*δ) := by
  have hUp : 0 < U := by linarith
  calc
    _ ≤ ∑ u ∈ C, ‖f u‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ C, B*(2*U)^(1/10+δ)*U^δ := by
      apply Finset.sum_le_sum
      intro u hu
      apply (hf u hu).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hB
      exact Real.rpow_le_rpow (by linarith [(hdy.1 u hu).2.1])
        (hdy.1 u hu).2.2.le (by linarith)
    _ = (C.card:ℝ) * (B*(2*U)^(1/10+δ)*U^δ) := by simp
    _ ≤ (K*U) * (B*(2*U)^(1/10+δ)*U^δ) :=
      mul_le_mul_of_nonneg_right hdy.2 (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) hUp.le]
      have he : U*U^(1/10+δ)*U^δ = U^(11/10+2*δ) := by
        nth_rw 1 [← Real.rpow_one U]
        rw [← Real.rpow_add hUp, ← Real.rpow_add hUp]
        congr 1; ring
      linear_combination B*K*2^(1/10+δ)*he

private lemma goodDyad_edge_integrable (a b t A D B : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (f : (ℝ × ℝ × ℝ) → ℂ)
    (hc : ContinuousOn f (Set.Ioc a b ×ˢ Set.univ))
    (hb : ∀ p ∈ Set.Ioc a b ×ˢ Set.univ, ‖f p‖ ≤
      B*comparisonHeightEnvelope (A+D+2) t p.2.1 p.2.2*(2+|t|)^D) :
    Integrable f ((volume.restrict (Set.Ioc a b)).prod volume) := by
  obtain ⟨H, hH, hh⟩ := goodDyad_weighted_convolution A D hA hD
  have hi : Integrable (fun p : ℝ × ℝ × ℝ =>
      B*(comparisonHeightEnvelope (A+D+2) t p.2.1 p.2.2*(2+|t|)^D))
      ((volume.restrict (Set.Ioc a b)).prod volume) := by
    simpa using (integrableOn_const (C := B) (μ := volume) (s := Set.Ioc a b)
      (by simp [Real.volume_Ioc])).mul_prod (hh t).1
  rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod] at hi ⊢
  apply hi.mono' (hc.aestronglyMeasurable (by measurability))
  filter_upwards [ae_restrict_mem (by measurability : MeasurableSet (Set.Ioc a b ×ˢ Set.univ))] with p hp
  simpa only [mul_assoc] using hb p hp

private lemma goodDyad_row_hol {ι : Type*} (q : ι → ℝ) (M W : ℂ → ℂ)
    (E P : ι → ℂ → ℂ → ℂ → ℂ) (L : ι → ℂ → ℂ)
    (u : ι) (Z T : ℝ) (Ωleft : Set (ℂ × ℂ × ℂ))
    (hP : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => P u p.1 p.2.1 p.2.2) Ωleft)
    (hL : DifferentiableOn ℂ (L u) {ξ : ℂ | 0 < ξ.re})
    (hleft : ∀ ξ w z, ξ ∈ comparisonClosedStrip (499/500) comparisonSigma₁ →
      w.re = 3/1000 → z.re = 2/5 → (ξ,w,z) ∈ Ωleft)
    (hfactor : ∀ ξ w z, (ξ,w,z) ∈ Ωleft → L u ξ ≠ 0 → E u ξ w z = P u ξ w z / L u ξ)
    (hnz : ∀ ξ, 499/500 ≤ ξ.re → |ξ.im| ≤ T → L u ξ ≠ 0)
    (w z : ℂ) (hw : w.re = 3/1000) (hz : z.re = 2/5) :
    DifferentiableOn ℂ (fun ξ => comparisonFrequencyKernel q M W E Z u ξ w z)
      {ξ : ℂ | 499/500 ≤ ξ.re ∧ ξ.re ≤ comparisonSigma₁ ∧ -T ≤ ξ.im ∧ ξ.im ≤ T} := by
  let S : Set ℂ := {ξ : ℂ | 499/500 ≤ ξ.re ∧ ξ.re ≤ comparisonSigma₁ ∧ -T ≤ ξ.im ∧ ξ.im ≤ T}
  have hSmem : ∀ ξ ∈ S, ξ ∈ comparisonClosedStrip (499/500) comparisonSigma₁ :=
    fun ξ hξ => ⟨hξ.1,hξ.2.1⟩
  have hSnz : ∀ ξ ∈ S, L u ξ ≠ 0 := by
    intro ξ hξ
    exact hnz ξ hξ.1 (abs_le.mpr ⟨hξ.2.2.1,hξ.2.2.2⟩)
  have hPd : DifferentiableOn ℂ (fun ξ => P u ξ w z) S :=
    hP.comp (by fun_prop : DifferentiableOn ℂ (fun ξ : ℂ => (ξ,w,z)) S)
      (fun ξ hξ => hleft ξ w z (hSmem ξ hξ) hw hz)
  have hLd : DifferentiableOn ℂ (L u) S :=
    hL.mono (fun ξ hξ => by dsimp [S] at hξ; dsimp; linarith [hξ.1])
  have hEd : DifferentiableOn ℂ (fun ξ => E u ξ w z) S := by
    apply (hPd.div hLd hSnz).congr
    intro ξ hξ
    exact hfactor ξ w z (hleft ξ w z (hSmem ξ hξ) hw hz) (hSnz ξ hξ)
  unfold comparisonFrequencyKernel
  have hp : Differentiable ℂ (fun ξ : ℂ => comparisonRealPower Z
      ((comparisonA:ℂ)/2 + ξ - 1 + (comparisonH₀:ℂ)*z + (comparisonB:ℂ)*(w-1))) := by
    unfold comparisonRealPower
    fun_prop
  have hg : Differentiable ℂ (fun ξ : ℂ => Complex.exp ((ξ+z-1)^2)) := by fun_prop
  exact (((((hp.differentiableOn.mul hg.differentiableOn).mul_const (M z)).mul_const (W w)).mul_const
    (comparisonRealPower (q u) (-z))).mul hEd)

set_option maxHeartbeats 1000000 in

theorem comparison_good_dyad_analytic
    {ι : Type*} (principal : ι) (q : ι → ℝ) (M W : ℂ → ℂ)
    (E P : ι → ℂ → ℂ → ℂ → ℂ) (L : ι → ℂ → ℂ)
    (good : ℝ → ι → Prop)
    (Ω : Set (ℂ × ℂ × ℂ)) (hΩ : IsOpen Ω)
    (hbox : ∀ ξ w z : ℂ,
      ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
      w ∈ comparisonClosedStrip (3 / 1000) 4 →
      z ∈ comparisonClosedStrip (2 / 5) 2 → (ξ, w, z) ∈ Ω)
    (hE : ∀ u : ι, u ≠ principal →
      DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => E u p.1 p.2.1 p.2.2) Ω)
    (hM : DifferentiableOn ℂ M {z : ℂ | 2 / 5 - 1 / 100000 < z.re})
    (hW : DifferentiableOn ℂ W {w : ℂ | 3 / 1000 - 1 / 100000 < w.re})
    (hMdecay : comparisonRapidStripDecay M (2 / 5) 2)
    (hWdecay : comparisonRapidStripDecay W (3 / 1000) 4)
    (hEBound : ∃ d : ℝ, 0 ≤ d ∧ ∀ δ : ℝ, 0 < δ →
      ∃ B : ℝ, 0 < B ∧ ∀ u : ι, u ≠ principal → 1 ≤ q u →
        ∀ ξ w z : ℂ,
          ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
          w ∈ comparisonClosedStrip (3 / 1000) 4 →
          z ∈ comparisonClosedStrip (2 / 5) 2 →
          ‖E u ξ w z‖ ≤ B * (q u) ^ (1 / 2 + δ) * (2 + |w.im|) ^ d)
    (Ωleft : Set (ℂ × ℂ × ℂ)) (hΩleft : IsOpen Ωleft)
    (hleft : ∀ ξ w z : ℂ,
      ξ ∈ comparisonClosedStrip (499 / 500) comparisonSigma₁ →
      w.re = 3 / 1000 → z.re = 2 / 5 → (ξ, w, z) ∈ Ωleft)
    (hP : ∀ u : ι, u ≠ principal →
      DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => P u p.1 p.2.1 p.2.2) Ωleft)
    (hL : ∀ (U : ℝ) (u : ι), 1 ≤ U → good U u →
      DifferentiableOn ℂ (L u) {ξ : ℂ | 0 < ξ.re})
    (hfactor : ∀ (u : ι) (ξ w z : ℂ), u ≠ principal →
      (ξ, w, z) ∈ Ωleft → L u ξ ≠ 0 → E u ξ w z = P u ξ w z / L u ξ)
    (A_F : ℝ) (hAF : 0 ≤ A_F)
    (hPBound : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
      ∀ (u : ι) (ξ w z : ℂ), u ≠ principal → 1 ≤ q u →
        ξ ∈ comparisonClosedStrip (499 / 500) comparisonSigma₁ →
        w.re = 3 / 1000 → z.re = 2 / 5 →
        ‖P u ξ w z‖ ≤ B * (q u) ^ (1 / 2 + δ) *
          (2 + |ξ.im|) ^ A_F * (2 + |w.im|) ^ A_F * (2 + |z.im|) ^ A_F)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hρsmall : ρ < min (1 / 10) (1 / (A_F + 1)))
    (hdetector : ∀ δ : ℝ, 0 < δ → ∃ B Udet : ℝ, 0 < B ∧ 1 ≤ Udet ∧
      ∀ (U : ℝ) (u : ι), Udet ≤ U → good U u → U ≤ q u → q u < 2 * U →
        ∀ ξ : ℂ, 499 / 500 ≤ ξ.re → |ξ.im| ≤ 2 * U ^ ρ →
          L u ξ ≠ 0 ∧ ‖(L u ξ)⁻¹‖ ≤ B * U ^ δ)
    (K : ℝ) (hK : 0 < K) :
    ∀ ε : ℝ, 0 < ε → ∃ Bcentral : ℝ, 0 < Bcentral ∧
      ∀ A₁ : ℝ, 0 < A₁ → ∃ Btail U₀ : ℝ, 0 < Btail ∧ 1 ≤ U₀ ∧
        ∀ (Z U : ℝ) (C : Finset ι), 1 ≤ Z → U₀ ≤ U →
          Z ^ (9 / 100 : ℝ) < U → U ≤ Z ^ (10001 / 100000 : ℝ) →
          comparisonFrequencyDyad q principal K U C → (∀ u ∈ C, good U u) →
          ∃ E_tail : ℂ,
            comparisonFrequencyIntegral q M W E C Z 4 4 2 =
              comparisonTruncatedFrequencyIntegral q M W E C Z
                (499 / 500) (3 / 1000) (2 / 5) (U ^ ρ) + E_tail ∧
            ‖comparisonTruncatedFrequencyIntegral q M W E C Z
                (499 / 500) (3 / 1000) (2 / 5) (U ^ ρ)‖ ≤
              Bcentral * Z ^ (comparisonE (499 / 500) (3 / 1000) (2 / 5)) *
                U ^ (11 / 10 + ε) ∧
            ‖E_tail‖ ≤
              Btail * Z ^ (comparisonE comparisonSigma₁ (3 / 1000) (2 / 5)) *
                U ^ (11 / 10 + ε - ρ * A₁) := by
  intro ε hε
  obtain ⟨Bcentral, Udet, hBc, hUdet, hcentral⟩ := goodDyad_central_estimate
    principal q M W E P L good A_F hAF hMdecay hWdecay
    (fun u ξ w z hu hξ hw hz hnz =>
      hfactor u ξ w z hu (hleft ξ w z hξ hw hz) hnz)
    hPBound ρ hdetector K hK ε hε
  refine ⟨Bcentral, hBc, ?_⟩
  intro A₁ hA₁

  suffices htail : ∃ Btail U₀ : ℝ, 0 < Btail ∧ 1 ≤ U₀ ∧ Udet ≤ U₀ ∧
      ∀ (Z U : ℝ) (C : Finset ι), 1 ≤ Z → U₀ ≤ U →
        Z ^ (9/100:ℝ) < U → U ≤ Z ^ (10001/100000:ℝ) →
        comparisonFrequencyDyad q principal K U C → (∀ u ∈ C, good U u) →
        ‖comparisonFrequencyIntegral q M W E C Z 4 4 2 -
          comparisonTruncatedFrequencyIntegral q M W E C Z
            (499/500) (3/1000) (2/5) (U^ρ)‖ ≤
          Btail * Z^(comparisonE comparisonSigma₁ (3/1000) (2/5)) *
            U^(11/10+ε-ρ*A₁) by
    obtain ⟨Btail, U₀, hBt, hU₀, hdet₀, ht⟩ := htail
    refine ⟨Btail, U₀, hBt, hU₀, ?_⟩
    intro Z U C hZ hU hZU hUZ hdy hg
    refine ⟨comparisonFrequencyIntegral q M W E C Z 4 4 2 -
      comparisonTruncatedFrequencyIntegral q M W E C Z
        (499/500) (3/1000) (2/5) (U^ρ), ?_, ?_, ?_⟩
    · abel
    · exact hcentral Z U C hZ (hdet₀.trans hU) hdy hg
    · exact ht Z U C hZ hU hZU hUZ hdy hg
  classical
  obtain ⟨d, hd, hEb⟩ := hEBound
  let ord : OrdinaryDyadProof.Input principal q M W E :=
    ⟨Ω, hΩ, hbox, hE, hM, hW, hMdecay, hWdecay, d, hd, hEb⟩
  obtain ⟨BL, UL, hBL, hUL, hLb⟩ := goodDyad_left_kernel_bound
    principal q M W E P L good A_F hAF hMdecay hWdecay
    (fun u ξ w z hu hξ hw hz hnz => hfactor u ξ w z hu (hleft ξ w z hξ hw hz) hnz)
    hPBound ρ hdetector (A₁+2) (ε/2) (by linarith) (by linarith)
  obtain ⟨BO, hBO, hOb⟩ := comparisonGoodDyad_original_envelope_bound
    q principal M W E hMdecay hWdecay d hd hEb A₁ (ε/2) hA₁.le (by linarith)
  obtain ⟨BD, UD, hBD, hUD, hDb⟩ := hdetector (ε/2) (by linarith)
  obtain ⟨CH, hCH, hHb⟩ := comparisonGoodDyad_horizontal_envelope_domination A₁ A_F hA₁.le hAF
  obtain ⟨CT, hCT, hTb⟩ := comparisonGoodDyad_envelope_tail_domination A₁ 0 hA₁.le (by norm_num)
  let a := comparisonE comparisonSigma₁ (3/1000) (2/5)
  let c := ‖(2*(Real.pi:ℂ))⁻¹^3‖+1
  let B := (BL+BO)*K*2^(1/10+ε/2)
  let H := 2*(comparisonSigma₁-499/500)*CH+CT
  refine ⟨c*B*H, max Udet (max UL UD), ?_, ?_, le_max_left _ _, ?_⟩
  · dsimp [c, B, H]; norm_num [comparisonSigma₁, comparisonDelta]; positivity
  · exact hUdet.trans (le_max_left _ _)
  intro Z U C hZ hU _ _ hdy hg
  have hUdet' : Udet ≤ U := (le_max_left _ _).trans hU
  have hUL' : UL ≤ U := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hU
  have hUD' : UD ≤ U := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hU
  have hU1 : 1 ≤ U := hUdet.trans hUdet'
  have hUp : 0 < U := by linarith
  have hT1 : 1 ≤ U^ρ := Real.one_le_rpow hU1 hρ.le
  have hTp : 0 < U^ρ := by positivity
  have hUDpow : 1 ≤ U^(ε/2) := Real.one_le_rpow hU1 (by linarith)
  let T := U^ρ
  let F : ℂ → (ℝ × ℝ) → ℂ := fun ξ p => ∑ u ∈ C,
    comparisonFrequencyKernel q M W E Z u ξ
      (((3/1000:ℝ):ℂ)+(p.1:ℂ)*I) (((2/5:ℝ):ℂ)+(p.2:ℂ)*I)
  let V := B*Z^a*U^(11/10+ε)
  have hV : 0 ≤ V := by dsimp [V, B]; positivity
  have envpos (t : ℝ) (p : ℝ × ℝ) :
      0 ≤ comparisonHeightEnvelope (A₁+A_F+4) t p.1 p.2*(2+|t|)^A_F := by
    unfold comparisonHeightEnvelope; positivity
  have aggregate (ξ : ℂ) (p : ℝ × ℝ) (g : ℝ) (hg0 : 0 ≤ g)
      (hf : ∀ u ∈ C, ‖comparisonFrequencyKernel q M W E Z u ξ
        (((3/1000:ℝ):ℂ)+(p.1:ℂ)*I) (((2/5:ℝ):ℂ)+(p.2:ℂ)*I)‖ ≤
        ((BL+BO)*Z^a*g)*(q u)^(1/10+ε/2)*U^(ε/2)) :
      ‖F ξ p‖ ≤ V*g := by
    have hh := goodDyad_finite_bound q principal K U (ε/2) ((BL+BO)*Z^a*g)
      C hU1 (by linarith) (by positivity) hdy
      (fun u => comparisonFrequencyKernel q M W E Z u ξ
        (((3/1000:ℝ):ℂ)+(p.1:ℂ)*I) (((2/5:ℝ):ℂ)+(p.2:ℂ)*I)) hf
    rw [show 11/10+2*(ε/2) = 11/10+ε by ring] at hh
    convert hh using 1 <;> dsimp [F, V, B] <;> ring
  have leftbound (ξ : ℂ) (p : ℝ × ℝ)
      (hξ : ξ ∈ comparisonClosedStrip (499/500) comparisonSigma₁) (ht : |ξ.im| ≤ T) :
      ‖F ξ p‖ ≤ V*comparisonHeightEnvelope (A₁+A_F+4) ξ.im p.1 p.2*(2+|ξ.im|)^A_F := by
    rw [mul_assoc]
    apply aggregate ξ p _ (envpos ξ.im p)
    intro u hu
    have hb := hLb U Z u ξ
      (((3/1000:ℝ):ℂ)+(p.1:ℂ)*I) (((2/5:ℝ):ℂ)+(p.2:ℂ)*I)
      hUL' hZ (hdy.1 u hu).1 (hg u hu) (hdy.1 u hu).2.1 (hdy.1 u hu).2.2 hξ
      (ht.trans (by dsimp [T]; linarith [Real.rpow_nonneg hUp.le ρ])) (by simp) (by simp)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at hb
    rw [show A₁+2+A_F+2 = A₁+A_F+4 by ring] at hb
    have hzmono : Z^comparisonE ξ.re (3/1000) (2/5) ≤ Z^a := by
      apply Real.rpow_le_rpow_of_exponent_le hZ
      dsimp [comparisonE, a]
      linarith [hξ.2]
    have hbb : BL*Z^comparisonE ξ.re (3/1000) (2/5) ≤ (BL+BO)*Z^a :=
      mul_le_mul (by linarith) hzmono (by positivity) (by positivity)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbb
        (Real.rpow_nonneg (show 0 ≤ q u by linarith [(hdy.1 u hu).2.1]) (1/10+ε/2))) (by positivity : 0 ≤ U^(ε/2))) (envpos ξ.im p)
    apply hb.trans
    convert hh using 1 <;> ring
  have originalbound (t : ℝ) (p : ℝ × ℝ) :
      ‖F ((comparisonSigma₁:ℂ)+(t:ℂ)*I) p‖ ≤
        V*comparisonHeightEnvelope (A₁+4) t p.1 p.2 := by
    apply aggregate _ _ _ (by unfold comparisonHeightEnvelope; positivity)
    intro u hu
    have hqp : 0 ≤ q u := by linarith [(hdy.1 u hu).2.1]
    have hb := hOb Z u ((comparisonSigma₁:ℂ)+(t:ℂ)*I)
      (((3/1000:ℝ):ℂ)+(p.1:ℂ)*I) (((2/5:ℝ):ℂ)+(p.2:ℂ)*I)
      hZ (hdy.1 u hu).1 (by linarith [(hdy.1 u hu).2.1]) (by simp) (by simp) (by simp)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at hb
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show BO ≤ BL+BO by linarith) (by positivity : 0 ≤ Z^a))
        (Real.rpow_nonneg (show 0 ≤ q u by linarith [(hdy.1 u hu).2.1]) (1/10+ε/2)))
      (by unfold comparisonHeightEnvelope; positivity : 0 ≤ comparisonHeightEnvelope (A₁+4) t p.1 p.2)
    have h₂ := mul_le_mul_of_nonneg_left hUDpow
      (by unfold comparisonHeightEnvelope; positivity : 0 ≤ (BL+BO)*Z^a*(q u)^(1/10+ε/2)*comparisonHeightEnvelope (A₁+4) t p.1 p.2)
    apply (hb.trans h₁).trans
    convert h₂ using 1 <;> dsimp [a] <;> ring
  have hnz (u : ι) (hu : u ∈ C) (ξ : ℂ) (hx : 499/500 ≤ ξ.re) (ht : |ξ.im| ≤ T) : L u ξ ≠ 0 :=
    (hDb U u hUD' (hg u hu) (hdy.1 u hu).2.1 (hdy.1 u hu).2.2 ξ hx
      (ht.trans (by dsimp [T]; linarith [Real.rpow_nonneg hUp.le ρ]))).1
  have hcont (S : Set (ℝ × ℝ × ℝ)) (ξ : (ℝ × ℝ × ℝ) → ℂ) (hc : Continuous ξ)
      (hm : ∀ p ∈ S, ξ p ∈ comparisonClosedStrip (499/500) comparisonSigma₁)
      (ht : ∀ p ∈ S, |(ξ p).im| ≤ T) : ContinuousOn (fun p : ℝ × ℝ × ℝ => F (ξ p) p.2) S := by
    apply continuousOn_finsetSum C
    intro u hu
    exact goodDyad_left_continuous q M W E P L u Z Ωleft (hP u (hdy.1 u hu).1)
      (hL U u hU1 (hg u hu)) hM hW
      (hfactor u · · · (hdy.1 u hu).1) S ξ hc
      (fun p hp => hleft _ _ _ (hm p hp) (by simp) (by simp))
      (fun p hp => by have := (hm p hp).1; linarith)
      (fun p hp => hnz u hu (ξ p) (hm p hp).1 (ht p hp))
  have ha : Integrable (fun p : ℝ × ℝ × ℝ => F (((499/500:ℝ):ℂ)+(p.1:ℂ)*I) p.2)
      (volume.restrict {p : ℝ × ℝ × ℝ | |p.1| ≤ T}) := by
    have hc := hcont {p : ℝ × ℝ × ℝ | |p.1| ≤ T}
      (fun p => (((499/500:ℝ):ℂ)+(p.1:ℂ)*I)) (by fun_prop)
      (by intro p hp; norm_num [comparisonClosedStrip, comparisonSigma₁, comparisonDelta])
      (by intro p hp; simpa using hp)
    have hi := goodDyad_weighted_integrable (A₁+2) A_F (by linarith) hAF
    rw [show A₁+2+A_F+2 = A₁+A_F+4 by ring] at hi
    apply (hi.const_mul V).integrableOn.mono' (hc.aestronglyMeasurable (by measurability))
    filter_upwards [ae_restrict_mem (by measurability : MeasurableSet {p : ℝ × ℝ × ℝ | |p.1| ≤ T})] with p hp
    have hb := leftbound (((499/500:ℝ):ℂ)+(p.1:ℂ)*I) p.2
      (by norm_num [comparisonClosedStrip, comparisonSigma₁, comparisonDelta]) (by simpa using hp)
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, mul_assoc] using hb
  have hb : Integrable (fun p : ℝ × ℝ × ℝ => F ((comparisonSigma₁:ℂ)+(p.1:ℂ)*I) p.2) := by
    apply integrable_finsetSum C
    intro u hu
    exact ord.line_integrable Z hZ u (hdy.1 u hu).1
      (by linarith [(hdy.1 u hu).2.1]) comparisonSigma₁ (3/1000) (2/5)
      (by norm_num [comparisonSigma₁, comparisonDelta]) (by norm_num) (by norm_num)
  have edge_height (t : ℝ) (ht : t ∈ ({-T,T} : Set ℝ)) : |t| ≤ T := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> simp [abs_of_nonneg (show 0 ≤ T from hTp.le)]
  have hedge (t : ℝ) (ht : t ∈ ({-T,T} : Set ℝ)) :
      Integrable (fun p : ℝ × ℝ × ℝ => F ((p.1:ℂ)+(t:ℂ)*I) p.2)
        ((volume.restrict (Set.Ioc (499/500) comparisonSigma₁)).prod volume) := by
    have ht' := edge_height t ht
    apply goodDyad_edge_integrable (499/500) comparisonSigma₁ t (A₁+2) A_F V (by linarith) hAF hV
    · apply hcont _ _ (by fun_prop)
      · intro p hp; simpa [comparisonClosedStrip] using And.intro hp.1.1.le hp.1.2
      · intro p hp; simpa using ht'
    · intro p hp
      have hh := leftbound ((p.1:ℂ)+(t:ℂ)*I) p.2
        (by simpa [comparisonClosedStrip] using And.intro hp.1.1.le hp.1.2) (by simpa using ht')
      simpa [show A₁+2+A_F+2 = A₁+A_F+4 by ring] using hh
  have hhol (p : ℝ × ℝ) : DifferentiableOn ℂ (fun ξ => F ξ p)
      {ξ : ℂ | 499/500 ≤ ξ.re ∧ ξ.re ≤ comparisonSigma₁ ∧ -T ≤ ξ.im ∧ ξ.im ≤ T} := by
    apply DifferentiableOn.fun_sum
    intro u hu
    exact goodDyad_row_hol q M W E P L u Z T Ωleft (hP u (hdy.1 u hu).1)
      (hL U u hU1 (hg u hu)) hleft (hfactor u · · · (hdy.1 u hu).1)
      (hnz u hu) _ _ (by simp) (by simp)
  have hr := goodDyad_rectangle_with_exterior (499/500) comparisonSigma₁ T F
    (by norm_num [comparisonSigma₁, comparisonDelta]) hTp hhol ha hb
    (hedge (-T) (by simp)) (hedge T (by simp))
  have hh := hHb (499/500) comparisonSigma₁ T V F
    (by norm_num [comparisonSigma₁, comparisonDelta]) hT1 hV (by
      intro x hx p t ht
      have hh := leftbound ((x:ℂ)+(t:ℂ)*I) p
        (by simpa [comparisonClosedStrip] using And.intro hx.1.le hx.2) (by simpa using edge_height t ht)
      simpa using hh)
  have ht := hTb T V (fun t p => F ((comparisonSigma₁:ℂ)+(t:ℂ)*I) p) hT1 hV (by
    intro t p
    simpa using originalbound t p)
  have hraw := hr.trans (add_le_add hh ht)
  have hs := ord.finite_shift Z hZ C (fun u hu => ⟨(hdy.1 u hu).1, by linarith [(hdy.1 u hu).2.1]⟩)
  rw [hs]
  unfold comparisonFrequencyIntegral comparisonTripleVerticalIntegral comparisonTruncatedFrequencyIntegral
  change ‖(2*(Real.pi:ℂ))⁻¹^3 * (∫ p : ℝ × ℝ × ℝ, F ((comparisonSigma₁:ℂ)+(p.1:ℂ)*I) p.2) -
    (2*(Real.pi:ℂ))⁻¹^3 * (∫ p : ℝ × ℝ × ℝ in {p | |p.1| ≤ T}, F (((499/500:ℝ):ℂ)+(p.1:ℂ)*I) p.2)‖ ≤ _
  rw [← mul_sub, norm_mul]
  have he : U^(11/10+ε)*T^(-A₁) = U^(11/10+ε-ρ*A₁) := by
    dsimp [T]
    rw [← Real.rpow_mul hUp.le, ← Real.rpow_add hUp]
    congr 1; ring
  calc
    _ ≤ ‖(2*(Real.pi:ℂ))⁻¹^3‖ *
      (2*(comparisonSigma₁-499/500)*V*CH*T^(-A₁)+V*CT*T^(-A₁)) :=
      mul_le_mul_of_nonneg_left hraw (norm_nonneg _)
    _ ≤ c * (2*(comparisonSigma₁-499/500)*V*CH*T^(-A₁)+V*CT*T^(-A₁)) := by
      apply mul_le_mul_of_nonneg_right (by dsimp [c]; linarith [norm_nonneg ((2*(Real.pi:ℂ))⁻¹^3)])
      norm_num [comparisonSigma₁, comparisonDelta]; positivity
    _ = _ := by
      dsimp [V, H]
      linear_combination c*B*Z^a*(2*(comparisonSigma₁-499/500)*CH+CT)*he

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Comparison.NonprincipalFrequencySum
section







namespace DedekindZetaZeroFree
noncomputable section
open MeasureTheory
open scoped Classical

private lemma dyad_index_unique {ι : Type*} (q : ι → ℝ) (principal : ι)
    (K : ℝ) (D : ℕ → Finset ι)
    (hD : ∀ j, comparisonFrequencyDyad q principal K ((2 : ℝ) ^ j) (D j))
    {u : ι} {j k : ℕ} (hj : u ∈ D j) (hk : u ∈ D k) : j = k := by
  have hlt : ∀ a b : ℕ, a < b → u ∈ D a → u ∈ D b → False := by
    intro a b hab ha hb
    have hp : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b :=
      pow_le_pow_right₀ (by norm_num) hab
    have hqa := (hD a).1 u ha
    have hqb := (hD b).1 u hb
    rw [pow_succ] at hp
    nlinarith
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim (hlt j k h hj hk)
  · exact h
  · exact False.elim (hlt k j h hk hj)

private lemma initial_sum_dyads {ι : Type*} (q : ι → ℝ) (principal : ι)
    (K : ℝ) (D : ℕ → Finset ι)
    (hD : ∀ j, comparisonFrequencyDyad q principal K ((2 : ℝ) ^ j) (D j))
    (hCover : ∀ u, u ≠ principal → ∃ j, u ∈ D j)
    (f : ι → ℂ) (hf : Summable (fun u : {u : ι // u ≠ principal} => f u)) :
    Summable (fun j => ∑ u ∈ D j, f u) ∧
      (∑' u : {u : ι // u ≠ principal}, f u) = ∑' j, ∑ u ∈ D j, f u := by
  let g : (Σ j, ↥(D j)) → {u : ι // u ≠ principal} :=
    fun p => ⟨p.2, (hD p.1).1 p.2 p.2.property |>.1⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have hv : a.2.val = b.2.val := congrArg Subtype.val hab
      have hi : a.1 = b.1 := dyad_index_unique q principal K D hD a.2.property
        (hv.symm ▸ b.2.property)
      cases a with | mk a x =>
        cases b with | mk b y =>
          dsimp at hi hv
          subst b
          congr 1
          exact Subtype.ext hv
    · intro u
      obtain ⟨j, hj⟩ := hCover u u.property
      exact ⟨⟨j, ⟨u, hj⟩⟩, Subtype.ext rfl⟩
  let e := Equiv.ofBijective g hg
  have hs : Summable (fun p : Σ j, ↥(D j) => f p.2) :=
    e.summable_iff.mpr hf
  have heq : (∑' u : {u : ι // u ≠ principal}, f u) =
      ∑' j, ∑' u : ↥(D j), f u := by
    rw [← hs.tsum_sigma]
    exact (e.tsum_eq (fun u => f u.val)).symm
  simpa only [Finset.tsum_subtype] using And.intro hs.sigma heq

private lemma frequencyIntegral_sum {ι : Type*}
    (q : ι → ℝ) (M W : ℂ → ℂ) (E : ι → ℂ → ℂ → ℂ → ℂ)
    (Z : ℝ) (C : Finset ι)
    (hi : ∀ u ∈ C, Integrable (fun t : ℝ × ℝ × ℝ =>
      comparisonFrequencyKernel q M W E Z u
        ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
        ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
        ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I))) :
    comparisonFrequencyIntegral q M W E C Z 4 4 2 =
      ∑ u ∈ C, comparisonFrequencyIntegral q M W E {u} Z 4 4 2 := by
  simp only [comparisonFrequencyIntegral, comparisonTripleVerticalIntegral, Finset.sum_singleton,
    Complex.ofReal_ofNat]
  rw [integral_finsetSum C hi, Finset.mul_sum]

private lemma near_power_bound (Z U a b c t δ : ℝ)
    (hZ : 1 ≤ Z) (hU : 1 ≤ U) (hb : 0 ≤ b) (hUmax : U ≤ Z ^ b)
    (hδ : 0 < δ) (ha : 0 ≤ a + δ)
    (hexp : c + b * (a + δ) ≤ t) :
    Z ^ c * U ^ a ≤ Z ^ t * U ^ (-δ) := by
  have hZpos : 0 < Z := by linarith
  have hUpos : 0 < U := by linarith
  have hp : U ^ (a + δ) ≤ Z ^ (b * (a + δ)) := by
    calc
      U ^ (a + δ) ≤ (Z ^ b) ^ (a + δ) :=
        Real.rpow_le_rpow (by positivity) hUmax ha
      _ = Z ^ (b * (a + δ)) := by rw [← Real.rpow_mul (le_trans (by norm_num) hZ)]
  have hpow : Z ^ (c + b * (a + δ)) ≤ Z ^ t :=
    Real.rpow_le_rpow_of_exponent_le hZ hexp
  calc
    Z ^ c * U ^ a = Z ^ c * U ^ (a + δ) * U ^ (-δ) := by
      rw [mul_assoc, ← Real.rpow_add hUpos (a + δ) (-δ)]
      congr 2 <;> ring
    _ ≤ Z ^ c * Z ^ (b * (a + δ)) * U ^ (-δ) := by
      gcongr
    _ = Z ^ (c + b * (a + δ)) * U ^ (-δ) := by rw [Real.rpow_add hZpos]
    _ ≤ Z ^ t * U ^ (-δ) := by gcongr

private lemma near_power_bound_negative (Z U a c t δ : ℝ)
    (hZ : 1 ≤ Z) (hU : 1 ≤ U) (hδ : 0 < δ)
    (ha : a + δ ≤ 0) (hc : c ≤ t) :
    Z ^ c * U ^ a ≤ Z ^ t * U ^ (-δ) := by
  have hUpos : 0 < U := by linarith
  have ht : U ^ (a + δ) ≤ 1 := by
    simpa using Real.rpow_le_one_of_one_le_of_nonpos hU ha
  have hp : Z ^ c ≤ Z ^ t := Real.rpow_le_rpow_of_exponent_le hZ hc
  calc
    Z ^ c * U ^ a = Z ^ c * U ^ (a + δ) * U ^ (-δ) := by
      rw [mul_assoc, ← Real.rpow_add hUpos (a + δ) (-δ)]
      congr 2 <;> ring
    _ ≤ Z ^ t * U ^ (-δ) := by
      gcongr
      exact (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (by positivity) _)).trans
        (by simpa using hp)

private lemma dyad_filter {ι : Type*} (q : ι → ℝ) (principal : ι)
    (K U : ℝ) (D : Finset ι) (hD : comparisonFrequencyDyad q principal K U D)
    (p : ι → Prop) : comparisonFrequencyDyad q principal K U (D.filter p) := by
  constructor
  · intro u hu
    exact hD.1 u (Finset.mem_of_mem_filter u hu)
  · exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hD.2

private lemma near_finite (Z : ℝ) (f : ℕ → ℝ) :
    (Function.support (fun j : ℕ =>
      if (2 : ℝ) ^ j ≤ Z ^ (10001 / 100000 : ℝ) then f j else 0)).Finite := by
  obtain ⟨n, _, hn⟩ := Filter.exists_lt_of_tendsto_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    0 (Z ^ (10001 / 100000 : ℝ))
  refine (Set.finite_le_nat n).subset ?_
  intro j hj
  have hp : (2 : ℝ) ^ j ≤ Z ^ (10001 / 100000 : ℝ) := by
    by_contra h
    simpa [Function.mem_support, h] using hj
  by_contra h
  have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ j :=
    pow_le_pow_right₀ (by norm_num) (le_of_not_ge h)
  linarith

section AnalyticSummation

variable
    {ι : Type*} (principal : ι) (q : ι → ℝ) (M W : ℂ → ℂ)
    (E P : ι → ℂ → ℂ → ℂ → ℂ) (L : ι → ℂ → ℂ)
    (good : ℝ → ι → Prop)
    (Ω : Set (ℂ × ℂ × ℂ)) (hΩ : IsOpen Ω)
    (hbox : ∀ ξ w z : ℂ,
      ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
      w ∈ comparisonClosedStrip (3 / 1000) 4 →
      z ∈ comparisonClosedStrip (2 / 5) 2 → (ξ, w, z) ∈ Ω)
    (hE : ∀ u : ι, u ≠ principal →
      DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => E u p.1 p.2.1 p.2.2) Ω)
    (hM : DifferentiableOn ℂ M {z : ℂ | 2 / 5 - 1 / 100000 < z.re})
    (hW : DifferentiableOn ℂ W {w : ℂ | 3 / 1000 - 1 / 100000 < w.re})
    (hMdecay : comparisonRapidStripDecay M (2 / 5) 2)
    (hWdecay : comparisonRapidStripDecay W (3 / 1000) 4)
    (hEBound : ∃ d : ℝ, 0 ≤ d ∧ ∀ δ : ℝ, 0 < δ →
      ∃ B : ℝ, 0 < B ∧ ∀ u : ι, u ≠ principal → 1 ≤ q u →
        ∀ ξ w z : ℂ,
          ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
          w ∈ comparisonClosedStrip (3 / 1000) 4 →
          z ∈ comparisonClosedStrip (2 / 5) 2 →
          ‖E u ξ w z‖ ≤ B * (q u) ^ (1 / 2 + δ) * (2 + |w.im|) ^ d)
    (Ωleft : Set (ℂ × ℂ × ℂ)) (hΩleft : IsOpen Ωleft)
    (hleft : ∀ ξ w z : ℂ,
      ξ ∈ comparisonClosedStrip (499 / 500) comparisonSigma₁ →
      w.re = 3 / 1000 → z.re = 2 / 5 → (ξ, w, z) ∈ Ωleft)
    (hP : ∀ u : ι, u ≠ principal →
      DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => P u p.1 p.2.1 p.2.2) Ωleft)
    (hL : ∀ (U : ℝ) (u : ι), 1 ≤ U → good U u →
      DifferentiableOn ℂ (L u) {ξ : ℂ | 0 < ξ.re})
    (hfactor : ∀ (u : ι) (ξ w z : ℂ), u ≠ principal →
      (ξ, w, z) ∈ Ωleft → L u ξ ≠ 0 → E u ξ w z = P u ξ w z / L u ξ)
    (A_F : ℝ) (hAF : 0 ≤ A_F)
    (hPBound : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
      ∀ (u : ι) (ξ w z : ℂ), u ≠ principal → 1 ≤ q u →
        ξ ∈ comparisonClosedStrip (499 / 500) comparisonSigma₁ →
        w.re = 3 / 1000 → z.re = 2 / 5 →
        ‖P u ξ w z‖ ≤ B * (q u) ^ (1 / 2 + δ) *
          (2 + |ξ.im|) ^ A_F * (2 + |w.im|) ^ A_F * (2 + |z.im|) ^ A_F)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hρsmall : ρ < min (1 / 10) (1 / (A_F + 1)))
    (hdetector : ∀ δ : ℝ, 0 < δ → ∃ B Udet : ℝ, 0 < B ∧ 1 ≤ Udet ∧
      ∀ (U : ℝ) (u : ι), Udet ≤ U → good U u → U ≤ q u → q u < 2 * U →
        ∀ ξ : ℂ, 499 / 500 ≤ ξ.re → |ξ.im| ≤ 2 * U ^ ρ →
          L u ξ ≠ 0 ∧ ‖(L u ξ)⁻¹‖ ≤ B * U ^ δ)
    (K : ℝ) (hK : 0 < K)
    (hFar : comparisonFarContourInput q principal M W E)
    (D : ℕ → Finset ι)
    (hDyads : ∀ j : ℕ,
      comparisonFrequencyDyad q principal K ((2 : ℝ) ^ j) (D j))
    (hCover : ∀ u : ι, u ≠ principal → ∃ j : ℕ, u ∈ D j)
    (hExceptional : ∃ B Uexc : ℝ, 0 < B ∧ 1 ≤ Uexc ∧
      ∀ j : ℕ, Uexc ≤ (2 : ℝ) ^ j →
        (((D j).filter (fun u => ¬ good ((2 : ℝ) ^ j) u)).card : ℝ) ≤
          B * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ))
    (hInitialAbsolute : ∀ Z : ℝ, 1 ≤ Z →
      (∀ u : ι, u ≠ principal →
        Integrable (fun t : ℝ × ℝ × ℝ =>
          comparisonFrequencyKernel q M W E Z u
            ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
            ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
            ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I))) ∧
      Summable (fun u : {u : ι // u ≠ principal} =>
        ∫ t : ℝ × ℝ × ℝ,
          ‖comparisonFrequencyKernel q M W E Z u.val
            ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
            ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
            ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I)‖))

include hΩ hbox hE hM hW hMdecay hWdecay hEBound
  hΩleft hleft hP hL hfactor hAF hPBound hρ hρsmall hdetector hK
  hFar hDyads hCover hExceptional hInitialAbsolute

set_option maxHeartbeats 1500000 in

theorem comparison_nonprincipal_sum_margins_analytic :
    ∃ ε A₁ C Z₀ : ℝ,
      0 < ε ∧ (1 + 10001 / 100000) * ε < 1 / 10000 ∧
      1 / ρ < A₁ ∧ 0 < C ∧ 1 ≤ Z₀ ∧
      ∀ Z : ℝ, Z₀ ≤ Z →
        let near := fun j : ℕ =>
          if (2 : ℝ) ^ j ≤ Z ^ (10001 / 100000 : ℝ) then
            ‖comparisonFrequencyIntegral q M W E (D j) Z 4 4 2‖ else 0
        let far := fun j : ℕ =>
          if Z ^ (10001 / 100000 : ℝ) < (2 : ℝ) ^ j then
            ‖comparisonFrequencyIntegral q M W E (D j) Z 4 4 2‖ else 0
        (Function.support near).Finite ∧
        (∑' j : ℕ, near j) ≤ C * Z ^ (7 / 15 - 1 / 2500 : ℝ) ∧
        Summable far ∧
        (∑' j : ℕ, far j) ≤
          C * Z ^ (44901 / 100000 + (10001 / 100000) * ε) ∧
        (∑' j : ℕ, far j) ≤ C * Z ^ (7 / 15 - 1 / 2500 : ℝ) ∧
        (∀ j : ℕ,
          Z ^ (9 / 100 : ℝ) < (2 : ℝ) ^ j →
          (2 : ℝ) ^ j ≤ Z ^ (10001 / 100000 : ℝ) →
          let G := (D j).filter (fun u => good ((2 : ℝ) ^ j) u)
          ∃ E_tail : ℂ,
            comparisonFrequencyIntegral q M W E G Z 4 4 2 =
              comparisonTruncatedFrequencyIntegral q M W E G Z
                (499 / 500) (3 / 1000) (2 / 5) (((2 : ℝ) ^ j) ^ ρ) + E_tail ∧
            ‖comparisonTruncatedFrequencyIntegral q M W E G Z
                (499 / 500) (3 / 1000) (2 / 5) (((2 : ℝ) ^ j) ^ ρ)‖ ≤
              C * Z ^ (comparisonE (499 / 500) (3 / 1000) (2 / 5)) *
                ((2 : ℝ) ^ j) ^ (11 / 10 + ε) ∧
            ‖E_tail‖ ≤
              C * Z ^ (comparisonE comparisonSigma₁ (3 / 1000) (2 / 5)) *
                ((2 : ℝ) ^ j) ^ (11 / 10 + ε - ρ * A₁)) := by
  let ε : ℝ := 1 / 100000
  let A₁ : ℝ := 4 / ρ
  have hε : 0 < ε := by norm_num [ε]
  have hA₁ : 0 < A₁ := div_pos (by norm_num) hρ
  have hA₁big : 1 / ρ < A₁ := by dsimp [A₁]; exact div_lt_div_of_pos_right (by norm_num) hρ
  have hρA₁ : ρ * A₁ = 4 := by dsimp [A₁]; field_simp
  obtain ⟨Bexc, Uexc, hBexc, hUexc, hExc⟩ := hExceptional
  obtain ⟨Ao, hAo, ho⟩ := comparison_ordinary_dyad_analytic principal q M W E Ω hΩ hbox hE
    hM hW hMdecay hWdecay hEBound 1 K ε (by norm_num) hK hε
  obtain ⟨Ae, hAe, he⟩ := comparison_ordinary_dyad_analytic principal q M W E Ω hΩ hbox hE
    hM hW hMdecay hWdecay hEBound (1 / 2) Bexc ε (by norm_num) hBexc hε
  obtain ⟨Bc, hBc, hg⟩ := comparison_good_dyad_analytic principal q M W E P L good Ω hΩ hbox hE
    hM hW hMdecay hWdecay hEBound Ωleft hΩleft hleft hP hL hfactor A_F hAF hPBound
    ρ hρ hρsmall hdetector K hK ε hε
  obtain ⟨Bt, Ug, hBt, hUg, hg⟩ := hg A₁ hA₁
  obtain ⟨Af, hAf, hf⟩ := comparison_far_dyad_sum q principal M W E hFar K hK ε hε
  obtain ⟨Zg, hZg⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 100)).eventually
      (Filter.eventually_ge_atTop (max Uexc Ug)))
  let B := Ao + Ae + Bc + Bt + Af + 1
  let w := fun j : ℕ => ((2 : ℝ) ^ j) ^ (-ε)
  have hw : Summable w := by
    have hs := summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-ε))
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -ε < 0))
    exact hs.congr (fun j => Real.rpow_pow_comm (by norm_num) (-ε) j)
  have hw0 : ∀ j, 0 ≤ w j := fun j => Real.rpow_nonneg (by positivity) _
  let C := B * (1 + ∑' j, w j)
  have htsum0 : 0 ≤ ∑' j, w j := tsum_nonneg hw0
  have hB : 0 < B := by dsimp [B]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : B ≤ C := by dsimp [C]; nlinarith
  have hAoB : Ao ≤ B := by dsimp [B]; linarith
  have hAeB : Ae ≤ B := by dsimp [B]; linarith
  have hBcB : Bc ≤ B := by dsimp [B]; linarith
  have hBtB : Bt ≤ B := by dsimp [B]; linarith
  have hAfB : Af ≤ B := by dsimp [B]; linarith
  refine ⟨ε, A₁, C, max 1 Zg, hε, by norm_num [ε], hA₁big, hC,
    le_max_left _ _, ?_⟩
  intro Z hZ
  have hZ1 : 1 ≤ Z := (le_max_left _ _).trans hZ
  have hZpos : 0 < Z := by linarith
  have hZlarge := hZg Z ((le_max_right _ _).trans hZ)
  let t : ℝ := 7 / 15 - 1 / 2500
  let c : ℝ := comparisonE comparisonSigma₁ (3 / 1000) (2 / 5)
  let c' : ℝ := comparisonE (499 / 500) (3 / 1000) (2 / 5)
  have hc : c ≤ t := by
    dsimp [c, t]
    have hm := comparisonE_first_dyadic_margin
    linarith
  have hNearBound : ∀ j : ℕ, (2 : ℝ) ^ j ≤ Z ^ (10001 / 100000 : ℝ) →
      ‖comparisonFrequencyIntegral q M W E (D j) Z 4 4 2‖ ≤ B * Z ^ t * w j := by
    intro j hCut
    let U : ℝ := (2 : ℝ) ^ j
    have hU : 1 ≤ U := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hUp : 0 < U := by linarith
    have hD := hDyads j
    by_cases hSmall : U ≤ Z ^ (9 / 100 : ℝ)
    · have hb := (ho Z U hZ1 hU (D j) hD.1 (by simpa using hD.2)).2
      have hp := near_power_bound Z U (1 + 1 / 2 - 2 / 5 + ε) (9 / 100) c t ε
        hZ1 hU (by norm_num) hSmall hε (by norm_num [ε]) (by
          have hm := comparisonE_first_dyadic_margin
          dsimp [c, t, ε]; linarith)
      calc
        _ ≤ Ao * (Z ^ c * U ^ (1 + 1 / 2 - 2 / 5 + ε)) := by simpa [mul_assoc] using hb
        _ ≤ Ao * (Z ^ t * U ^ (-ε)) := mul_le_mul_of_nonneg_left hp (le_of_lt hAo)
        _ ≤ B * Z ^ t * w j := by
          simpa only [w, U, mul_assoc] using
            mul_le_mul_of_nonneg_right hAoB (by positivity : 0 ≤ Z ^ t * U ^ (-ε))
    · have hMedium : Z ^ (9 / 100 : ℝ) < U := lt_of_not_ge hSmall
      have hUexc' : Uexc ≤ U := (le_max_left _ _).trans (hZlarge.trans (le_of_lt hMedium))
      have hUg' : Ug ≤ U := (le_max_right _ _).trans (hZlarge.trans (le_of_lt hMedium))
      let G := (D j).filter (fun u => good U u)
      let X := (D j).filter (fun u => ¬ good U u)
      have hGD : comparisonFrequencyDyad q principal K U G :=
        dyad_filter q principal K U (D j) hD (fun u => good U u)
      have hXD : comparisonFrequencyDyad q principal K U X := by
        constructor
        · intro u hu
          exact hD.1 u (Finset.mem_filter.mp hu).1
        · exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hD.2
      obtain ⟨tail, hdecomp, hcentral, htail⟩ := hg Z U G hZ1 hUg' hMedium hCut hGD
        (fun u hu => (Finset.mem_filter.mp hu).2)
      have hexception := (he Z U hZ1 hU X hXD.1 (by simpa only [X, U] using hExc j hUexc')).2
      have hsplit : comparisonFrequencyIntegral q M W E (D j) Z 4 4 2 =
          comparisonFrequencyIntegral q M W E G Z 4 4 2 +
          comparisonFrequencyIntegral q M W E X Z 4 4 2 := by
        have hi := (hInitialAbsolute Z hZ1).1
        rw [frequencyIntegral_sum q M W E Z (D j) (fun u hu => hi u (hD.1 u hu).1),
          frequencyIntegral_sum q M W E Z G (fun u hu => hi u (hGD.1 u hu).1),
          frequencyIntegral_sum q M W E Z X (fun u hu => hi u (hXD.1 u hu).1)]
        exact (Finset.sum_filter_add_sum_filter_not (D j) (fun u => good U u) _).symm
      have pc := near_power_bound Z U (11 / 10 + ε) (10001 / 100000) c' t ε
        hZ1 hU (by norm_num) hCut hε (by norm_num [ε]) (by
          have hm := comparisonE_left_contour_margin
          dsimp [c', t, ε]; linarith)
      have pe := near_power_bound Z U (1 / 2 + 1 / 2 - 2 / 5 + ε) (10001 / 100000) c t ε
        hZ1 hU (by norm_num) hCut hε (by norm_num [ε]) (by
          have hm := comparisonE_second_dyadic_margin
          dsimp [c, t, ε]; linarith)
      have pt := near_power_bound_negative Z U (11 / 10 + ε - ρ * A₁) c t ε
        hZ1 hU hε (by rw [hρA₁]; norm_num [ε]) hc
      have hcb : ‖comparisonTruncatedFrequencyIntegral q M W E G Z
          (499 / 500) (3 / 1000) (2 / 5) (U ^ ρ)‖ ≤ Bc * (Z ^ t * U ^ (-ε)) := by
        calc
          _ ≤ Bc * (Z ^ c' * U ^ (11 / 10 + ε)) := by simpa only [c', mul_assoc] using hcentral
          _ ≤ _ := mul_le_mul_of_nonneg_left pc hBc.le
      have htb : ‖tail‖ ≤ Bt * (Z ^ t * U ^ (-ε)) := by
        calc
          _ ≤ Bt * (Z ^ c * U ^ (11 / 10 + ε - ρ * A₁)) := by simpa only [c, mul_assoc] using htail
          _ ≤ _ := mul_le_mul_of_nonneg_left pt hBt.le
      have heb : ‖comparisonFrequencyIntegral q M W E X Z 4 4 2‖ ≤ Ae * (Z ^ t * U ^ (-ε)) := by
        calc
          _ ≤ Ae * (Z ^ c * U ^ (1 / 2 + 1 / 2 - 2 / 5 + ε)) := by simpa only [c, mul_assoc] using hexception
          _ ≤ _ := mul_le_mul_of_nonneg_left pe hAe.le
      rw [hsplit, hdecomp]
      calc
        _ ≤ (‖comparisonTruncatedFrequencyIntegral q M W E G Z
            (499 / 500) (3 / 1000) (2 / 5) (U ^ ρ)‖ + ‖tail‖) +
            ‖comparisonFrequencyIntegral q M W E X Z 4 4 2‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ Bc * (Z ^ t * U ^ (-ε)) + Bt * (Z ^ t * U ^ (-ε)) + Ae * (Z ^ t * U ^ (-ε)) :=
          add_le_add (add_le_add hcb htb) heb
        _ ≤ B * Z ^ t * w j := by
          have hcoef : Bc + Bt + Ae ≤ B := by dsimp [B]; linarith
          have hm := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ Z ^ t * U ^ (-ε))
          dsimp [w]; nlinarith
  let near := fun j : ℕ => if (2 : ℝ) ^ j ≤ Z ^ (10001 / 100000 : ℝ) then
    ‖comparisonFrequencyIntegral q M W E (D j) Z 4 4 2‖ else 0
  let far := fun j : ℕ => if Z ^ (10001 / 100000 : ℝ) < (2 : ℝ) ^ j then
    ‖comparisonFrequencyIntegral q M W E (D j) Z 4 4 2‖ else 0
  have hnfinite : (Function.support near).Finite := near_finite Z _
  have hn : Summable near := summable_of_hasFiniteSupport hnfinite
  have hnmajor : ∀ j, near j ≤ B * Z ^ t * w j := by
    intro j
    dsimp [near]
    split_ifs with h
    · exact hNearBound j h
    · positivity
  have hnBound : (∑' j, near j) ≤ C * Z ^ t := by
    calc
      _ ≤ ∑' j, B * Z ^ t * w j := hn.tsum_le_tsum hnmajor (hw.mul_left _)
      _ = B * Z ^ t * ∑' j, w j := tsum_mul_left
      _ ≤ C * Z ^ t := by dsimp [C]; nlinarith [Real.rpow_nonneg hZpos.le t]
  obtain ⟨hfs, hfbound⟩ := hf Z D hZ1 hDyads
  have hfBound : (∑' j, far j) ≤ C * Z ^ (44901 / 100000 + (10001 / 100000) * ε) := by
    exact hfbound.trans (mul_le_mul_of_nonneg_right (hAfB.trans hBC) (by positivity))
  have hfarExp : 44901 / 100000 + (10001 / 100000) * ε ≤ t := by norm_num [ε, t]
  have hfTarget : (∑' j, far j) ≤ C * Z ^ t :=
    hfBound.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ1 hfarExp) hC.le)
  refine ⟨hnfinite, hnBound, hfs, hfBound, hfTarget, ?_⟩
  intro j hMedium hCut
  let U : ℝ := (2 : ℝ) ^ j
  have hUg' : Ug ≤ U := (le_max_right _ _).trans (hZlarge.trans hMedium.le)
  have hGD := dyad_filter q principal K U (D j) (hDyads j) (fun u => good U u)
  obtain ⟨tail, ht, hcentral, htail⟩ := hg Z U _ hZ1 hUg' hMedium hCut hGD
    (fun u hu => (Finset.mem_filter.mp hu).2)
  refine ⟨tail, ht, hcentral.trans ?_, htail.trans ?_⟩
  · gcongr
    exact hBcB.trans hBC
  · gcongr
    exact hBtB.trans hBC

theorem comparison_nonprincipal_sum_analytic :
    ∃ C Z₀ : ℝ, 0 < C ∧ 1 ≤ Z₀ ∧
      ∀ Z : ℝ, Z₀ ≤ Z →
        let singleton := fun u : {u : ι // u ≠ principal} =>
          comparisonFrequencyIntegral q M W E {u.val} Z 4 4 2
        let dyadic := fun j : ℕ =>
          comparisonFrequencyIntegral q M W E (D j) Z 4 4 2
        Summable (fun u => ‖singleton u‖) ∧
        Summable singleton ∧
        Summable (fun j => ‖dyadic j‖) ∧
        Summable dyadic ∧
        (∑' u : {u : ι // u ≠ principal}, singleton u) =
          (∑' j : ℕ, dyadic j) ∧
        ‖∑' u : {u : ι // u ≠ principal}, singleton u‖ ≤
          C * Z ^ (7 / 15 - 1 / 2500 : ℝ) := by
  obtain ⟨ε, A₁, C, Z₀, hε, hεsmall, hA₁, hC, hZ₀, hmargin⟩ :=
    comparison_nonprincipal_sum_margins_analytic principal q M W E P L good Ω hΩ hbox hE
      hM hW hMdecay hWdecay hEBound Ωleft hΩleft hleft hP hL hfactor A_F hAF hPBound
      ρ hρ hρsmall hdetector K hK hFar D hDyads hCover hExceptional hInitialAbsolute
  refine ⟨2 * C, Z₀, by positivity, hZ₀, ?_⟩
  intro Z hZ
  have hZ1 : 1 ≤ Z := hZ₀.trans hZ
  obtain ⟨hInt, hAbs⟩ := hInitialAbsolute Z hZ1
  let singleton := fun u : {u : ι // u ≠ principal} =>
    comparisonFrequencyIntegral q M W E {u.val} Z 4 4 2
  let dyadic := fun j => comparisonFrequencyIntegral q M W E (D j) Z 4 4 2
  let near := fun j : ℕ =>
    if (2 : ℝ) ^ j ≤ Z ^ (10001 / 100000 : ℝ) then ‖dyadic j‖ else 0
  let far := fun j : ℕ =>
    if Z ^ (10001 / 100000 : ℝ) < (2 : ℝ) ^ j then ‖dyadic j‖ else 0
  have hSingletonNorm : Summable (fun u => ‖singleton u‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (hAbs.mul_left ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖)
    intro u
    dsimp [singleton]
    simp only [comparisonFrequencyIntegral, comparisonTripleVerticalIntegral,
      Finset.sum_singleton, Complex.ofReal_ofNat, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  have hSingleton : Summable singleton := hSingletonNorm.of_norm
  have hSum : ∀ j, dyadic j = ∑ u ∈ D j,
      comparisonFrequencyIntegral q M W E {u} Z 4 4 2 := by
    intro j
    exact frequencyIntegral_sum q M W E Z (D j)
      (fun u hu => hInt u ((hDyads j).1 u hu).1)
  obtain ⟨hDyadic, hEq⟩ := initial_sum_dyads q principal K D hDyads hCover
    (fun u => comparisonFrequencyIntegral q M W E {u} Z 4 4 2) hSingleton
  have hDyadic' : Summable dyadic := hDyadic.congr (fun j => (hSum j).symm)
  have hEq' : (∑' u, singleton u) = ∑' j, dyadic j :=
    hEq.trans (tsum_congr (fun j => (hSum j).symm))
  obtain ⟨hFinite, hNearBound, hFar, hFarStrong, hFarBound, hGood⟩ := hmargin Z hZ
  have hNear : Summable near := summable_of_hasFiniteSupport hFinite
  have hSplit : ∀ j, ‖dyadic j‖ = near j + far j := by
    intro j
    dsimp [near, far]
    by_cases h : (2 : ℝ) ^ j ≤ Z ^ (10001 / 100000 : ℝ)
    · simp [h, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h]
  have hDyadicNorm : Summable (fun j => ‖dyadic j‖) :=
    (hNear.add hFar).congr (fun j => (hSplit j).symm)
  refine ⟨hSingletonNorm, hSingleton, hDyadicNorm, hDyadic', hEq', ?_⟩
  rw [hEq']
  calc
    ‖∑' j, dyadic j‖ ≤ ∑' j, ‖dyadic j‖ := norm_tsum_le_tsum_norm hDyadicNorm
    _ = (∑' j, near j) + ∑' j, far j :=
      (tsum_congr hSplit).trans (hNear.tsum_add hFar)
    _ ≤ C * Z ^ (7 / 15 - 1 / 2500 : ℝ) + C * Z ^ (7 / 15 - 1 / 2500 : ℝ) :=
      add_le_add hNearBound hFarBound
    _ = (2 * C) * Z ^ (7 / 15 - 1 / 2500 : ℝ) := by ring

end AnalyticSummation
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.MellinGrowth
section







namespace DedekindZetaZeroFree

theorem mellin_probe_growth
    (I f : ℝ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hI : ∀ ε : ℝ, 0 < ε →
      I =O[Filter.atTop] (fun x : ℝ => x ^ (933 / 2000 + ε : ℝ)))
    (hcomparison : (fun x : ℝ => I x - c * f x) =O[Filter.atTop]
      (fun x : ℝ => x ^ ((7 / 15 : ℝ) - 1 / 2500))) :
    (∀ ε : ℝ, 0 < ε →
      f =O[Filter.atTop] (fun x : ℝ => x ^ (933 / 2000 + ε : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => ((x ^ (8 / 15 : ℝ) : ℝ) : ℂ) * f x) =O[Filter.atTop]
        (fun x : ℝ => x ^ (5999 / 6000 + ε : ℝ))) := by
  have hf : ∀ ε : ℝ, 0 < ε →
      f =O[Filter.atTop] (fun x : ℝ => x ^ (933 / 2000 + ε : ℝ)) := by
    intro ε hε
    have hpower : (fun x : ℝ => x ^ ((7 / 15 : ℝ) - 1 / 2500))
        =O[Filter.atTop] (fun x : ℝ => x ^ (933 / 2000 + ε : ℝ)) := by
      apply Filter.Eventually.isBigO
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      apply Real.rpow_le_rpow_of_exponent_le hx
      linarith
    exact (Asymptotics.isBigO_const_mul_left_iff hc).mp
      ((hI ε hε).sub_iff_right.mp (hcomparison.trans hpower))
  refine ⟨hf, ?_⟩
  intro ε hε
  have hweight : (fun x : ℝ => ((x ^ (8 / 15 : ℝ) : ℝ) : ℂ))
      =O[Filter.atTop] (fun x : ℝ => x ^ (8 / 15 : ℝ)) := by
    exact Complex.isBigO_ofReal_left.mpr (Asymptotics.isBigO_refl _ _)
  exact Asymptotics.IsBigO.mul_atTop_rpow_of_isBigO_rpow
    (8 / 15) (933 / 2000 + ε) (5999 / 6000 + ε)
    hweight (hf ε hε) (by linarith)

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Numerator.StripRegularization
section









namespace DedekindZetaZeroFree.PrincipalNumerator
noncomputable section
open MeasureTheory Filter
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def finiteDeletionRegularization (R : PrincipalMellin.ActualRecipe S η) (s : ℂ) : ℂ :=
  R.continuation.R s * ∏ v ∈ R.A.Sf,
    (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))

theorem finiteDeletionRegularization_eq (R : PrincipalMellin.ActualRecipe S η)
    (s : ℂ) (hs : 0 < s.re) (hne : s ≠ 1) :
    finiteDeletionRegularization R s = (s - 1) * R.L s := by
  unfold finiteDeletionRegularization PrincipalMellin.ActualRecipe.L comparisonPrincipalIncompleteL
  rw [R.continuation.regularized s hs hne]
  ring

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
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 0 < s.re → s.re ≤ 4 →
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

private lemma finiteDeletion_mask_bound (R : PrincipalMellin.ActualRecipe S η)
    (a : ℝ) (ha : 0 < a) :
    ∃ P : ℝ, 0 < P ∧ ∀ s : ℂ, a ≤ s.re →
      ‖∏ v ∈ R.A.Sf,
        (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))‖ ≤ P := by
  refine ⟨2 ^ R.A.Sf.card, by positivity, ?_⟩
  intro s hs
  have hlocal : ∀ v ∈ R.A.Sf,
      ‖1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)‖ ≤ 2 := by
    intro v hv
    have hQ : 1 < idealNorm v.asIdeal := by
      dsimp [idealNorm]
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hpow : ‖R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)‖ ≤ 1 := by
      rw [norm_mul]
      have hn := RayUnitary.ray_character_norm_le_one F R.A.modulus R.A.modulus_ne_zero
        R.target v.asIdeal
      have hp : ‖comparisonRealPower (idealNorm v.asIdeal) (-s)‖ ≤ 1 := by
        rw [MellinZeroFree.norm_comparisonRealPower, Complex.neg_re, Real.exp_le_one_iff]
        have hl := Real.log_pos hQ
        have hr : 0 < s.re := lt_of_lt_of_le ha hs
        nlinarith
      exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (by simpa using hp)
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [norm_prod]
  calc ∏ v ∈ R.A.Sf,
        ‖1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)‖
      ≤ ∏ _v ∈ R.A.Sf, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun v hv => norm_nonneg _) hlocal
    _ = 2 ^ R.A.Sf.card := by simp

theorem stripRegularization_bound
    (R : PrincipalMellin.ActualRecipe S η) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 4) :
    ∃ B d : ℝ, 0 < B ∧ 0 ≤ d ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖finiteDeletionRegularization R s‖ ≤ B * (2 + |s.im|) ^ d := by
  obtain ⟨C, hC, hCb⟩ := regularization_bound R
  obtain ⟨P, hP, hPb⟩ := finiteDeletion_mask_bound R a ha
  let k : ℕ := 2 * NumberField.InfinitePlace.nrComplexPlaces F + 1
  refine ⟨C * P, (k : ℝ), by positivity, by positivity, ?_⟩
  intro s ha' hb'
  have hspos : 0 < s.re := lt_of_lt_of_le ha ha'
  have hsle : s.re ≤ 4 := le_trans hb' hb
  have hF := primitive12_totallyComplex F R.A.zeta12 R.A.primitive_zeta12
  have hbridge := principalHeckeEntireRegularization_eq_bridge F hF R.A.modulus
    R.A.modulus_ne_zero R.target R.continuation s hspos
  have hreg := hCb s hspos hsle
  have hmask := hPb s ha'
  rw [finiteDeletionRegularization, ← hbridge, norm_mul]
  calc ‖principalHeckeEntireRegularization F R.A.modulus R.target R.continuation s‖ *
        ‖∏ v ∈ R.A.Sf,
          (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))‖
      ≤ (C * (2 + |s.im|) ^ k) * P :=
        mul_le_mul hreg hmask (norm_nonneg _) (by positivity)
    _ = C * P * (2 + |s.im|) ^ (k : ℝ) := by
        rw [Real.rpow_natCast]; ring

theorem stripNumerator_bound_away_pole
    (R : PrincipalMellin.ActualRecipe S η) (a b ρ : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 4) (hρ : 0 < ρ) :
    ∃ B d : ℝ, 0 < B ∧ 0 ≤ d ∧ ∀ s : ℂ,
      a ≤ s.re → s.re ≤ b → ρ ≤ ‖s - 1‖ →
      ‖R.L s‖ ≤ B * (2 + |s.im|) ^ d := by
  obtain ⟨B, d, hB, hd, hbd⟩ := stripRegularization_bound R a b ha hab hb
  refine ⟨B / ρ, d, by positivity, hd, ?_⟩
  intro s ha' hb' hsep
  have hspos : 0 < s.re := lt_of_lt_of_le ha ha'
  have hsne : s ≠ 1 := by
    intro h
    rw [h] at hsep
    simp at hsep
    linarith
  have heq := finiteDeletionRegularization_eq R s hspos hsne
  have h1 := hbd s ha' hb'
  rw [heq, norm_mul] at h1
  have hkey : ‖R.L s‖ * ρ ≤ B * (2 + |s.im|) ^ d := by
    calc ‖R.L s‖ * ρ ≤ ‖R.L s‖ * ‖s - 1‖ :=
          mul_le_mul_of_nonneg_left hsep (norm_nonneg _)
      _ = ‖s - 1‖ * ‖R.L s‖ := by ring
      _ ≤ B * (2 + |s.im|) ^ d := h1
  have hsplit : (B / ρ) * (2 + |s.im|) ^ d = (B * (2 + |s.im|) ^ d) / ρ := by ring
  rw [hsplit, le_div_iff₀ hρ]
  exact hkey

end
end DedekindZetaZeroFree.PrincipalNumerator

end
