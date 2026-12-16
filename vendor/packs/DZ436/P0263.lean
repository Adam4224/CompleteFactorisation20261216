-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0254
public import DZ436.P0262
public import DZ436.P0261

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.FiniteSpectrumLaurentNumerators
section






section
noncomputable section

namespace DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps.Augmentation

open ValuativeRel KPLocalPrincipalSeries KPRankOneShellContinuation KPRankOneRootParameter

private theorem chamber_evaluation_infinite
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ε : Sign) :
    {u : ℂˣ | ∃ s : ℂ, convergenceHalfPlane ε s ∧ evaluationUnit K ε s = u}.Infinite := by
  let a : ℕ → ℝ := fun n => if ε = .plus then (n : ℝ) else -(n : ℝ) - 1
  have ha : Function.Injective a := by
    intro m n h
    dsimp [a] at h
    cases ε <;> simp only [if_true, if_false, reduceCtorEq] at h
    · exact_mod_cast h
    · have : (m : ℝ) = (n : ℝ) := by linarith
      exact_mod_cast this
  have hl : Real.log (residueCardinality K : ℝ) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    exact_mod_cast Finite.one_lt_card (α := 𝓀[K])
  have hn (x : ℝ) : ‖(evaluationUnit K ε (x : ℂ) : ℂ)‖ =
      Real.exp ((if ε = .plus then -x else x) * Real.log (residueCardinality K : ℝ)) := by
    cases ε with
    | plus =>
      change ‖r K (x : ℂ)‖ = _
      simp only [r, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero, if_true]
    | minus =>
      change ‖(r K (x : ℂ))⁻¹‖ = _
      simp only [r, norm_inv, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero,
        ← Real.exp_neg, neg_mul, neg_neg, reduceCtorEq, if_false]
  have hinj : Function.Injective (fun n => evaluationUnit K ε (a n : ℂ)) := by
    intro m n h
    apply ha
    have he := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) h
    rw [hn, hn] at he
    have he' := (mul_left_inj' hl).mp (Real.exp_injective he)
    cases ε <;> simpa using he'
  apply (Set.infinite_range_of_injective hinj).mono
  rintro u ⟨n, rfl⟩
  refine ⟨(a n : ℂ), ?_, rfl⟩
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  cases ε <;> simp only [a, convergenceHalfPlane, if_true, if_false,
    reduceCtorEq, Complex.ofReal_re] <;> linarith

 def scalarLaurent (Q : ℤ →₀ ℂ) : LaurentPolynomial ℂ :=
  Q.sum (fun n c => LaurentPolynomial.C c * LaurentPolynomial.T n)

private theorem scalarLaurent_coeff (Q : ℤ →₀ ℂ) (n : ℤ) :
    (scalarLaurent Q).coeff n = Q n := by
  classical
  simp only [scalarLaurent, ← LaurentPolynomial.single_eq_C_mul_T,
    Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b hb hbn
    simp [hbn]
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]

private theorem scalarLaurent_eval (Q : ℤ →₀ ℂ) (u : ℂˣ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) u (scalarLaurent Q) =
      Q.sum (fun n c => (u : ℂ) ^ n * c) := by
  classical
  simp only [scalarLaurent, Finsupp.sum, map_sum,
    LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply, Units.val_zpow_eq_zpow_val]
  apply Finset.sum_congr rfl
  intro n hn
  exact mul_comm _ _

theorem scalar_laurent_chamber_unique
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ε : Sign) (Q R : ℤ →₀ ℂ)
    (hQR : ∀ s : ℂ, convergenceHalfPlane ε s →
      Q.sum (fun n c => (evaluationUnit K ε s : ℂ) ^ n * c) =
        R.sum (fun n c => (evaluationUnit K ε s : ℂ) ^ n * c)) :
    Q = R := by
  let p : LaurentPolynomial ℂ := scalarLaurent Q - scalarLaurent R
  have hp : ∀ u ∈ {u : ℂˣ | ∃ s : ℂ,
      convergenceHalfPlane ε s ∧ evaluationUnit K ε s = u},
      LaurentPolynomial.eval₂ (RingHom.id ℂ) u p = 0 := by
    rintro u ⟨s, hs, rfl⟩
    simp only [p, map_sub, sub_eq_zero]
    simpa only [scalarLaurent_eval] using hQR s hs
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow p
  have hroots : {x : ℂ | f.eval x = (0 : Polynomial ℂ).eval x}.Infinite := by
    apply ((chamber_evaluation_infinite K ε).image
      (f := fun u : ℂˣ => (u : ℂ)) Units.val_injective.injOn).mono
    rintro x ⟨u, hu, rfl⟩
    have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) u) hf
    simp only [map_mul, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id,
      hp u hu, zero_mul, Polynomial.eval_zero] at he ⊢
    exact he
  have hz := Polynomial.eq_of_infinite_eval_eq f 0 hroots
  rw [hz, map_zero] at hf
  have hpzero : p = 0 :=
    (IsUnit.mul_left_inj (LaurentPolynomial.isUnit_T (R := ℂ) (n : ℤ))).mp
      (by simpa using hf.symm)
  have hpoly : scalarLaurent Q = scalarLaurent R := sub_eq_zero.mp hpzero
  apply Finsupp.ext
  intro n
  have he := congrArg (fun L : LaurentPolynomial ℂ => L.coeff n) hpoly
  simpa only [scalarLaurent_coeff] using he

end DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps.Augmentation

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ScalarNumeratorLinearity
section








noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair

set_option maxHeartbeats 1000000

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)
  (P : Polarization S.heisenberg)
  (J : CompactOpenLevel (ActualCover F ζ hζ q))
  (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤
    S.iwasawa.compact.toOpenSubgroup)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (π : (LocalField F q)ˣ)
  (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
  (ε : Sign)

def actualScalarNumerator
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) : ℤ →₀ ℂ :=
  Classical.choose
    (actual_scalar_numerator_coordinate F ζ hζ q S P J hJ μ hμ π hπ ε φ k h)

private lemma standardIntegralCoordinate_eq_integral
    (s : ℂ) (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ
        (k : ActualCover F ζ hζ q) h =
      ∫ x, actualStandardIntegrand F ζ hζ q S P ε s φ k h x ∂μ :=
  rfl

private lemma actualStandardIntegrand_add_smul
    (s : ℂ) (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q)
    (a b : ℂ)
    (φ ψ : compactLevel S.borel P S.iwasawa (sourceSign ε) J) :
    actualStandardIntegrand F ζ hζ q S P ε s
        ((a • φ + b • ψ : compactLevel S.borel P S.iwasawa (sourceSign ε) J) :
          compactPicture S.borel P S.iwasawa (sourceSign ε)) k h =
      a • actualStandardIntegrand F ζ hζ q S P ε s
          (φ : compactPicture S.borel P S.iwasawa (sourceSign ε)) k h +
      b • actualStandardIntegrand F ζ hζ q S P ε s
          (ψ : compactPicture S.borel P S.iwasawa (sourceSign ε)) k h := by
  funext x
  have hcoe : ((a • φ + b • ψ : compactLevel S.borel P S.iwasawa (sourceSign ε) J) :
      compactPicture S.borel P S.iwasawa (sourceSign ε)) =
      a • (φ : compactPicture S.borel P S.iwasawa (sourceSign ε)) +
        b • (ψ : compactPicture S.borel P S.iwasawa (sourceSign ε)) := rfl
  simp only [actualStandardIntegrand, hcoe, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
  try simp

private lemma standardIntegralCoordinate_add_smul
    (hJ' : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤
      S.iwasawa.compact.toOpenSubgroup)
    (hμ' : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π' : (LocalField F q)ˣ)
    (hπ' : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π' : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q)
    (a b : ℂ)
    (φ ψ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (s : ℂ) (hs : convergenceHalfPlane ε s) :
    standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s
        ((a • φ + b • ψ : compactLevel S.borel P S.iwasawa (sourceSign ε) J) :
          compactPicture S.borel P S.iwasawa (sourceSign ε))
        (k : ActualCover F ζ hζ q) h =
      a * standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s
          (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
          (k : ActualCover F ζ hζ q) h +
      b * standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s
          (ψ : compactPicture S.borel P S.iwasawa (sourceSign ε))
          (k : ActualCover F ζ hζ q) h := by
  have h1 := actual_standard_integral_coordinate_integrable F ζ hζ q S P J hJ' μ hμ' π' hπ'
    ε s hs φ k h
  have h2 := actual_standard_integral_coordinate_integrable F ζ hζ q S P J hJ' μ hμ' π' hπ'
    ε s hs ψ k h
  have hlin := actualStandardIntegrand_add_smul F ζ hζ q S P J ε s k h a b φ ψ
  have hcongr : (fun x => actualStandardIntegrand F ζ hζ q S P ε s
        ((a • φ + b • ψ : compactLevel S.borel P S.iwasawa (sourceSign ε) J) :
          compactPicture S.borel P S.iwasawa (sourceSign ε)) k h x) =
      fun x => a * actualStandardIntegrand F ζ hζ q S P ε s
          (φ : compactPicture S.borel P S.iwasawa (sourceSign ε)) k h x +
        b * actualStandardIntegrand F ζ hζ q S P ε s
          (ψ : compactPicture S.borel P S.iwasawa (sourceSign ε)) k h x := by
    funext x
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hlin x
  rw [standardIntegralCoordinate_eq_integral, standardIntegralCoordinate_eq_integral,
    standardIntegralCoordinate_eq_integral, hcongr,
    integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul, integral_const_mul]

private lemma finsupp_eval_add_smul (u : ℂ) (a b : ℂ) (p1 p2 : ℤ →₀ ℂ) :
    (a • p1 + b • p2).sum (fun n c => u ^ n * c) =
      a * p1.sum (fun n c => u ^ n * c) + b * p2.sum (fun n c => u ^ n * c) := by
  let ev : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ :=
    Finsupp.lsum ℂ fun n : ℤ => LinearMap.mulLeft ℂ (u ^ n)
  have hev : ∀ p : ℤ →₀ ℂ, ev p = p.sum (fun n c => u ^ n * c) := by
    intro p
    rw [Finsupp.lsum_apply]
    rfl
  rw [← hev (a • p1 + b • p2), ← hev p1, ← hev p2, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]

private theorem actualScalarNumerator_add_smul
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q)
    (a b : ℂ)
    (φ ψ : compactLevel S.borel P S.iwasawa (sourceSign ε) J) :
    actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε (a • φ + b • ψ) k h =
      a • actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k h +
      b • actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε ψ k h := by
  have hp := Classical.choose_spec (actual_scalar_numerator_coordinate F ζ hζ q S P J hJ μ hμ
    π hπ ε φ k h)
  have hp' := Classical.choose_spec (actual_scalar_numerator_coordinate F ζ hζ q S P J hJ μ hμ
    π hπ ε ψ k h)
  have hpq := Classical.choose_spec (actual_scalar_numerator_coordinate F ζ hζ q S P J hJ μ hμ
    π hπ ε (a • φ + b • ψ) k h)
  refine DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps.Augmentation.scalar_laurent_chamber_unique
    (LocalField F q) ε _ _ ?_
  intro s hs
  simp only [actualScalarNumerator]
  rw [← hpq s hs, finsupp_eval_add_smul, ← hp s hs, ← hp' s hs,
    standardIntegralCoordinate_add_smul (hJ' := hJ) (hμ' := hμ) (π' := π) (hπ' := hπ)
      (k := k) (h := h) (a := a) (b := b) (φ := φ) (ψ := ψ) (s := s) (hs := hs)]
  ring

theorem actual_scalar_numerator_linear
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    IsLinearMap ℂ
      (fun φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J =>
        actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k h) := by
  refine ⟨?_, ?_⟩
  · intro φ ψ
    simpa using actualScalarNumerator_add_smul F ζ hζ q S P J hJ μ hμ π hπ ε k h 1 1 φ ψ
  · intro c φ
    simpa using actualScalarNumerator_add_smul F ζ hζ q S P J hJ μ hμ π hπ ε k h c 0 φ φ

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.RightLevelInvariance
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)
  (P : Polarization S.heisenberg)
  (J : CompactOpenLevel (ActualCover F ζ hζ q))
  (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
  (ε : Sign)

include hJ in

theorem actual_standard_integrand_right_level (s : ℂ)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (j : J.toOpenSubgroup) (k k' : S.iwasawa.compact.toOpenSubgroup)
    (hk : (k' : ActualCover F ζ hζ q) = k * j)
    (h : actualTorus F ζ hζ q) (x : LocalField F q) :
    actualStandardIntegrand F ζ hζ q S P ε s φ.val k' h x =
      actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x := by
  let f := compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ.val
  have hf := (compact_level_identification S.borel P S.iwasawa (sourceSign ε) J hJ
    (sourceParameter ε s) φ.val).mp φ.property
  have he := congrArg Subtype.val (hf j)
  have hx := congrFun he (kernelW (LocalField F q) S.borel ε *
    (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * k)
  change _ = f.val _ at hx
  simpa [actualStandardIntegrand, f, hk, principalSeries, vectorRightTranslation, mul_assoc] using
    congrArg (fun V : InducedModule P => V.val h) hx

include hJ in

theorem actual_standard_integral_right_level
    (μ : Measure (LocalField F q)) (s : ℂ)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (j : J.toOpenSubgroup) (k k' : S.iwasawa.compact.toOpenSubgroup)
    (hk : (k' : ActualCover F ζ hζ q) = k * j) (h : actualTorus F ζ hζ q) :
    standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ.val k' h =
      standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ.val k h := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (actual_standard_integrand_right_level F ζ hζ q S P J hJ ε s φ j k k' hk h)

theorem actual_scalar_numerator_right_level
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (j : J.toOpenSubgroup) (k k' : S.iwasawa.compact.toOpenSubgroup)
    (hk : (k' : ActualCover F ζ hζ q) = k * j) (h : actualTorus F ζ hζ q) :
    actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k' h =
      actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k h := by
  apply KPTameTransposeUnitNumeratorSteps.Augmentation.scalar_laurent_chamber_unique (LocalField F q) ε
  intro s hs
  have h1 := Classical.choose_spec (actual_scalar_numerator_coordinate F ζ hζ q S P J hJ μ hμ π hπ ε φ k' h) s hs
  have h2 := Classical.choose_spec (actual_scalar_numerator_coordinate F ζ hζ q S P J hJ μ hμ π hπ ε φ k h) s hs
  rw [actual_standard_integral_right_level F ζ hζ q S P J hJ ε μ s φ j k k' hk h] at h1
  exact h1.symm.trans h2

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.LaurentCoefficientBorelCovariance
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

theorem actual_compact_action_eval (δ : Sign) (b : S.borel.B)
    (hb : (b : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup)
    (v : InducedModule P) (h : actualTorus F ζ hζ q) :
    (inducingAction S.borel P δ 0 b v).val h =
      v.val (h * (if δ = .plus then S.borel.retract b else S.borel.weyl (S.borel.retract b))) := by
  have hn := S.iwasawa.intersection_norm b hb
  cases δ <;> simp [inducingAction, inducingScalar, deltaHalf, normPower, hn,
    borelAction, weylConjugate]
  all_goals rfl

variable (J : CompactOpenLevel (ActualCover F ζ hζ q))
  (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (π : (LocalField F q)ˣ)
  (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
  (ε : Sign)

theorem actual_scalar_coefficient_fiber
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (k : S.iwasawa.compact.toOpenSubgroup) (n : ℤ) :
    (fun h => actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k h n) ∈
      InducedModule P := by
  intro a h
  let c : ℂ := P.ωL a
  have he : actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k ((a : actualTorus F ζ hζ q) * h) =
      c • actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k h := by
    apply KPTameTransposeUnitNumeratorSteps.Augmentation.scalar_laurent_chamber_unique (LocalField F q) ε
    intro s hs
    have h1 := Classical.choose_spec (actual_scalar_numerator_coordinate F ζ hζ q S P J hJ μ hμ π hπ ε φ k ((a : actualTorus F ζ hζ q) * h)) s hs
    have h2 := Classical.choose_spec (actual_scalar_numerator_coordinate F ζ hζ q S P J hJ μ hμ π hπ ε φ k h) s hs
    have hi : standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ.val k
        ((a : actualTorus F ζ hζ q) * h) =
        c * standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ.val k h := by
      change (∫ x, _ ∂μ) = c * ∫ x, _ ∂μ
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      exact (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ.val).val
        (kernelW (LocalField F q) S.borel ε * (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * k) |>.property a h
    change _ = (actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k ((a : actualTorus F ζ hζ q) * h)).sum _ at h1
    change _ = (actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k h).sum _ at h2
    rw [Finsupp.sum_smul_index (by intro i; simp)]
    simp_rw [mul_left_comm _ c]
    simp only [Finsupp.sum]
    rw [← Finset.mul_sum]
    change (actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k ((a : actualTorus F ζ hζ q) * h)).sum _ =
      c * (actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k h).sum _
    rw [← h1, ← h2, hi]
    ring
  have H := congrArg (fun p : ℤ →₀ ℂ => p n) he
  exact H

theorem actual_scalar_coefficient_borel
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (b : S.borel.B) (k k' : S.iwasawa.compact.toOpenSubgroup)
    (hk : (k' : ActualCover F ζ hζ q) = (b : ActualCover F ζ hζ q) * k)
    (h : actualTorus F ζ hζ q) :
    actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k' h =
      actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k
        (h * (if targetSign ε = .plus then S.borel.retract b else S.borel.weyl (S.borel.retract b))) := by
  have hb : (b : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup := by
    have he : (b : ActualCover F ζ hζ q) = (k' : ActualCover F ζ hζ q) * (k : ActualCover F ζ hζ q)⁻¹ := by
      rw [hk, mul_inv_cancel_right]
    rw [he]
    exact S.iwasawa.compact.toOpenSubgroup.mul_mem k'.property
      (S.iwasawa.compact.toOpenSubgroup.inv_mem k.property)
  apply KPTameTransposeUnitNumeratorSteps.Augmentation.scalar_laurent_chamber_unique (LocalField F q) ε
  intro s hs
  have h1 := Classical.choose_spec (actual_scalar_numerator_coordinate F ζ hζ q S P J hJ μ hμ π hπ ε φ k' h) s hs
  have h2 := Classical.choose_spec (actual_scalar_numerator_coordinate F ζ hζ q S P J hJ μ hμ π hπ ε φ k
    (h * (if targetSign ε = .plus then S.borel.retract b else S.borel.weyl (S.borel.retract b)))) s hs
  change _ = (actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k' h).sum _ at h1
  change _ = (actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k
    (h * (if targetSign ε = .plus then S.borel.retract b else S.borel.weyl (S.borel.retract b)))).sum _ at h2
  rw [← h1, ← h2, hk,
    actual_standard_integral_compact_borel_covariance F ζ hζ q S P J hJ μ hμ ε s hs φ b hb k h]
  simp_rw [actual_compact_action_eval F ζ hζ q S P (targetSign ε) b hb]
  rfl

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.LaurentCoefficientSections
section






set_option maxHeartbeats 8000000

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

theorem actual_scalar_coefficients_target_level
    (P : Polarization S.heisenberg)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ε : Sign) :
    ∀ (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J) (n : ℤ),
      ∃ ψ : compactLevel S.borel P S.iwasawa (targetSign ε) J,
        ∀ (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q),
          (ψ.val.val k).val h =
            actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k h n := by
  classical
  intro φ n
  let v : S.iwasawa.compact.toOpenSubgroup → InducedModule P := fun k =>
    ⟨fun h => actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k h n,
      actual_scalar_coefficient_fiber F ζ hζ q S P J hJ μ hμ π hπ ε φ k n⟩
  have hvJ (j : J.toOpenSubgroup) (k k' : S.iwasawa.compact.toOpenSubgroup)
      (hk : (k' : ActualCover F ζ hζ q) = (k : ActualCover F ζ hζ q) * j) :
      v k' = v k := by
    apply Subtype.ext
    funext h
    exact congrArg (fun p : ℤ →₀ ℂ => p n)
      (actual_scalar_numerator_right_level F ζ hζ q S P J hJ ε μ hμ π hπ φ j k k' hk h)
  have hsmooth : SmoothVector (vectorRightTranslation (G := S.iwasawa.compact.toOpenSubgroup)) v := by
    refine ⟨J.toOpenSubgroup.comap S.iwasawa.compact.toOpenSubgroup.toSubgroup.subtype continuous_subtype_val, ?_⟩
    intro j hj
    funext k
    exact hvJ ⟨j, hj⟩ k (k * j) rfl
  have hborel : ∀ (b : S.borel.B) (k k' : S.iwasawa.compact.toOpenSubgroup),
      (k' : ActualCover F ζ hζ q) = (b : ActualCover F ζ hζ q) * k →
      v k' = inducingAction S.borel P (targetSign ε) 0 b (v k) := by
    intro b k k' hk
    have hb : (b : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup := by
      have he : (b : ActualCover F ζ hζ q) = (k' : ActualCover F ζ hζ q) * (k : ActualCover F ζ hζ q)⁻¹ := by
        rw [hk, mul_inv_cancel_right]
      rw [he]
      exact S.iwasawa.compact.toOpenSubgroup.mul_mem k'.property
        (S.iwasawa.compact.toOpenSubgroup.inv_mem k.property)
    apply Subtype.ext
    funext h
    rw [actual_compact_action_eval F ζ hζ q S P (targetSign ε) b hb]
    exact congrArg (fun p : ℤ →₀ ℂ => p n)
      (actual_scalar_coefficient_borel F ζ hζ q S P J hJ μ hμ π hπ ε φ b k k' hk h)
  let ψ : compactPicture S.borel P S.iwasawa (targetSign ε) := ⟨v, hborel, hsmooth⟩
  refine ⟨⟨ψ, ?_⟩, ?_⟩
  · exact hvJ
  · intro k h
    rfl

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.LaurentCoefficientOperator
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)
  (P : Polarization S.heisenberg)
  (J : CompactOpenLevel (ActualCover F ζ hζ q))
  (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (π : (LocalField F q)ˣ)
  (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
  (ε : Sign)

 def coefficientSection
    (n : ℤ) (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J) :
    compactLevel S.borel P S.iwasawa (targetSign ε) J :=
  (actual_scalar_coefficients_target_level F ζ hζ q S P J hJ μ hμ π hπ ε φ n).choose

 theorem coefficientSection_coordinate
    (n : ℤ) (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    ((coefficientSection F ζ hζ q S P J hJ μ hμ π hπ ε n φ).val.val k).val h =
      actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k h n :=
  (actual_scalar_coefficients_target_level F ζ hζ q S P J hJ μ hμ π hπ ε φ n).choose_spec k h

def actualCoefficientOperator (n : ℤ) :
    compactLevel S.borel P S.iwasawa (sourceSign ε) J →ₗ[ℂ]
      compactLevel S.borel P S.iwasawa (targetSign ε) J where
  toFun := coefficientSection F ζ hζ q S P J hJ μ hμ π hπ ε n
  map_add' φ ψ := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    apply Subtype.ext
    funext h
    change ((coefficientSection F ζ hζ q S P J hJ μ hμ π hπ ε n (φ + ψ)).val.val k).val h =
      ((coefficientSection F ζ hζ q S P J hJ μ hμ π hπ ε n φ).val.val k).val h +
      ((coefficientSection F ζ hζ q S P J hJ μ hμ π hπ ε n ψ).val.val k).val h
    simp only [coefficientSection_coordinate]
    exact congrArg (fun r : ℤ →₀ ℂ => r n)
      ((actual_scalar_numerator_linear F ζ hζ q S P J hJ μ hμ π hπ ε k h).map_add φ ψ)
  map_smul' c φ := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    apply Subtype.ext
    funext h
    change ((coefficientSection F ζ hζ q S P J hJ μ hμ π hπ ε n (c • φ)).val.val k).val h =
      c * ((coefficientSection F ζ hζ q S P J hJ μ hμ π hπ ε n φ).val.val k).val h
    simp only [coefficientSection_coordinate]
    exact congrArg (fun r : ℤ →₀ ℂ => r n)
      ((actual_scalar_numerator_linear F ζ hζ q S P J hJ μ hμ π hπ ε k h).map_smul c φ)

theorem actualCoefficientOperator_coordinate
    (n : ℤ) (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    ((actualCoefficientOperator F ζ hζ q S P J hJ μ hμ π hπ ε n φ).val.val k).val h =
      actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k h n :=
  coefficientSection_coordinate F ζ hζ q S P J hJ μ hμ π hπ ε n φ k h

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.LaurentCoefficientFiniteSupport
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation

private theorem finite_detection {V I : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (l : I → V →ₗ[ℂ] ℂ)
    (hl : ∀ v, (∀ i, l i v = 0) → v = 0) :
    ∃ d : Finset I, ∀ v, (∀ i ∈ d, l i v = 0) → v = 0 := by
  classical
  let p : Finset I → Submodule ℂ V := fun d => ⨅ i ∈ d, (l i).ker
  obtain ⟨a, ha, hmin⟩ := WellFoundedLT.exists_minimal (α := Submodule ℂ V) inferInstance
    (Set.range p) ⟨p ∅, ∅, rfl⟩
  obtain ⟨d, rfl⟩ := ha
  refine ⟨d, ?_⟩
  intro v hv
  apply hl v
  intro i
  have hle : p (insert i d) ≤ p d := iInf_le_iInf_of_subset (Finset.subset_insert i d)
  have he : p d ≤ p (insert i d) := hmin ⟨insert i d, rfl⟩ hle
  have hd : v ∈ p d := by simpa only [p, Submodule.mem_iInf, LinearMap.mem_ker] using hv
  have hi' : p (insert i d) ≤ (l i).ker :=
    iInf_le_of_le i (iInf_le_of_le (Finset.mem_insert_self i d) le_rfl)
  exact hi' (he hd)

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)
  (P : Polarization S.heisenberg)
  (J : CompactOpenLevel (ActualCover F ζ hζ q))
  (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (π : (LocalField F q)ˣ)
  (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
  (ε : Sign)

theorem actualCoefficientOperator_finite_support :
    {n : ℤ | actualCoefficientOperator F ζ hζ q S P J hJ μ hμ π hπ ε n ≠ 0}.Finite := by
  classical
  let V : Type := compactLevel S.borel P S.iwasawa (sourceSign ε) J
  let W : Type := compactLevel S.borel P S.iwasawa (targetSign ε) J
  letI : Module.Finite ℂ V := compact_level_finite S.borel P S.iwasawa _ J hJ
  letI : Module.Finite ℂ W := compact_level_finite S.borel P S.iwasawa _ J hJ
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  letI : Module ℂ V := inferInstanceAs (Module ℂ (compactLevel S.borel P S.iwasawa (sourceSign ε) J))
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  letI : Module ℂ W := inferInstanceAs (Module ℂ (compactLevel S.borel P S.iwasawa (targetSign ε) J))
  let b := Module.finBasis ℂ V
  let l : (S.iwasawa.compact.toOpenSubgroup × actualTorus F ζ hζ q) → W →ₗ[ℂ] ℂ :=
    fun z => { toFun := fun w => (w.val.val z.1).val z.2
               map_add' := by intros; rfl
               map_smul' := by intros; rfl }
  obtain ⟨d, hd⟩ := finite_detection l (by
    intro w hw
    apply Subtype.ext
    apply Subtype.ext
    funext k
    apply Subtype.ext
    funext h
    exact hw (k, h))
  let N : Finset ℤ := Finset.univ.biUnion (fun i => d.biUnion (fun z =>
    (actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε (b i) z.1 z.2).support))
  apply N.finite_toSet.subset
  intro n hn
  by_contra hnot
  apply hn
  apply b.ext
  intro i
  apply hd
  intro z hz
  have hns : n ∉ (actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε (b i) z.1 z.2).support := by
    intro hmem
    apply hnot
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨z, hz, hmem⟩⟩
  change ((actualCoefficientOperator F ζ hζ q S P J hJ μ hμ π hπ ε n (b i)).val.val z.1).val z.2 = 0
  rw [actualCoefficientOperator_coordinate]
  exact Finsupp.notMem_support_iff.mp hns

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.FiniteLevelLaurentNumerator
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)
  (P : Polarization S.heisenberg)
  (J : CompactOpenLevel (ActualCover F ζ hζ q))
  (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (π : (LocalField F q)ˣ)
  (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
  (ε : Sign)

def actualLevelNumerator : LevelLaurentOperator (LocalField F q) S.borel P S.iwasawa J ε :=
  Finsupp.ofSupportFinite (actualCoefficientOperator F ζ hζ q S P J hJ μ hμ π hπ ε)
    (actualCoefficientOperator_finite_support F ζ hζ q S P J hJ μ hμ π hπ ε)

theorem actualLevelNumerator_coordinate
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    Finsupp.mapRange
      (fun M : compactLevel S.borel P S.iwasawa (sourceSign ε) J →ₗ[ℂ]
          compactLevel S.borel P S.iwasawa (targetSign ε) J => (M φ).val.val k |>.val h)
      (by rfl) (actualLevelNumerator F ζ hζ q S P J hJ μ hμ π hπ ε) =
      actualScalarNumerator F ζ hζ q S P J hJ μ hμ π hπ ε φ k h := by
  apply Finsupp.ext
  intro n
  exact actualCoefficientOperator_coordinate F ζ hζ q S P J hJ μ hμ π hπ ε n φ k h

theorem actualLevelNumerator_spec :
    IsLevelNumerator (LocalField F q) S.borel P S.iwasawa J μ ε
      (actualLevelNumerator F ζ hζ q S P J hJ μ hμ π hπ ε) := by
  intro s hs φ k h
  let l : (compactLevel S.borel P S.iwasawa (sourceSign ε) J →ₗ[ℂ]
      compactLevel S.borel P S.iwasawa (targetSign ε) J) →ₗ[ℂ] ℂ :=
    { toFun := fun M => (M φ).val.val k |>.val h
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hc := actualLevelNumerator_coordinate F ζ hζ q S P J hJ μ hμ π hπ ε φ k h
  have he := congrArg (fun p : ℤ →₀ ℂ => p.sum
    (fun n c => (evaluationUnit (LocalField F q) ε s : ℂ) ^ n * c)) hc
  rw [Finsupp.sum_mapRange_index (by intros; simp)] at he
  have hm : l (evaluate (LocalField F q) S.borel P S.iwasawa J ε
      (actualLevelNumerator F ζ hζ q S P J hJ μ hμ π hπ ε)
      (evaluationUnit (LocalField F q) ε s)) =
      (actualLevelNumerator F ζ hζ q S P J hJ μ hμ π hπ ε).sum
        (fun n M => (evaluationUnit (LocalField F q) ε s : ℂ) ^ n * l M) := by
    simp [evaluate, Finsupp.sum, map_sum, map_smul, smul_eq_mul]
  change l (evaluate (LocalField F q) S.borel P S.iwasawa J ε
    (actualLevelNumerator F ζ hζ q S P J hJ μ hμ π hπ ε)
    (evaluationUnit (LocalField F q) ε s)) = _
  rw [hm]
  exact he.trans (Classical.choose_spec
    (actual_scalar_numerator_coordinate F ζ hζ q S P J hJ μ hμ π hπ ε φ k h) s hs).symm

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.FiniteLevelMeromorphicContinuation
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)
  (P : Polarization S.heisenberg)
  (J : CompactOpenLevel (ActualCover F ζ hζ q))
  (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (π : (LocalField F q)ˣ)
  (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
  (ε : Sign)

def actualContinuedLevel (s : ℂ) :
    compactLevel S.borel P S.iwasawa (sourceSign ε) J →ₗ[ℂ]
      compactLevel S.borel P S.iwasawa (targetSign ε) J :=
  continuedLevel (LocalField F q) S.borel P S.iwasawa J ε
    (actualLevelNumerator F ζ hζ q S P J hJ μ hμ π hπ ε) s

theorem actualContinuedLevel_eq_integral (s : ℂ) (hs : convergenceHalfPlane ε s)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    ((actualContinuedLevel F ζ hζ q S P J hJ μ hμ π hπ ε s φ).val.val k).val h =
      standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ.val k h :=
  continuedLevel_eq_integral_of_convergence (LocalField F q) S.borel P S.iwasawa J μ ε
    (actualLevelNumerator F ζ hζ q S P J hJ μ hμ π hπ ε)
    (actualLevelNumerator_spec F ζ hζ q S P J hJ μ hμ π hπ ε) s hs φ k h

theorem actualLevelNumerator_unique
    (p : LevelLaurentOperator (LocalField F q) S.borel P S.iwasawa J ε)
    (hp : IsLevelNumerator (LocalField F q) S.borel P S.iwasawa J μ ε p) :
    p = actualLevelNumerator F ζ hζ q S P J hJ μ hμ π hπ ε :=
  level_numerator_unique (LocalField F q) S.borel P S.iwasawa J μ ε p _ hp
    (actualLevelNumerator_spec F ζ hζ q S P J hJ μ hμ π hπ ε)

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CanonicalNumeratorCoefficientsAndMeromorphicLevels
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellContinuation
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)
  (P : Polarization S.heisenberg)
  (J : CompactOpenLevel (ActualCover F ζ hζ q))
  (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (ε : Sign)

 theorem exists_uniformizer : ∃ π : (LocalField F q)ˣ,
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
  obtain ⟨x, hx⟩ := valuation_surjective (K := LocalField F q) (e.symm (WithZero.exp (-1 : ℤ)))
  have hv : valuation (LocalField F q) x ≠ 0 := by
    rw [hx]
    exact (map_ne_zero e.symm).mpr (by simp)
  have hxn : x ≠ 0 := by
    intro h
    exact hv (by simp [h])
  refine ⟨Units.mk0 x hxn, ?_⟩
  change e (valuation (LocalField F q) x) = _
  rw [hx, e.apply_symm_apply]

def actualCanonicalLevelNumerator :
    LevelLaurentOperator (LocalField F q) S.borel P S.iwasawa J ε :=
  actualLevelNumerator F ζ hζ q S P J hJ μ hμ
    (exists_uniformizer F q).choose (exists_uniformizer F q).choose_spec ε

theorem actualCanonicalLevelNumerator_spec :
    IsLevelNumerator (LocalField F q) S.borel P S.iwasawa J μ ε
      (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ ε) :=
  actualLevelNumerator_spec F ζ hζ q S P J hJ μ hμ
    (exists_uniformizer F q).choose (exists_uniformizer F q).choose_spec ε

theorem actualCanonicalLevelNumerator_eq_actual
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ ε =
      actualLevelNumerator F ζ hζ q S P J hJ μ hμ π hπ ε :=
  level_numerator_unique (LocalField F q) S.borel P S.iwasawa J μ ε _ _
    (actualCanonicalLevelNumerator_spec F ζ hζ q S P J hJ μ hμ ε)
    (actualLevelNumerator_spec F ζ hζ q S P J hJ μ hμ π hπ ε)

theorem actualCanonicalLevelNumerator_unique
    (p : LevelLaurentOperator (LocalField F q) S.borel P S.iwasawa J ε)
    (hp : IsLevelNumerator (LocalField F q) S.borel P S.iwasawa J μ ε p) :
    p = actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ ε :=
  level_numerator_unique (LocalField F q) S.borel P S.iwasawa J μ ε p _ hp
    (actualCanonicalLevelNumerator_spec F ζ hζ q S P J hJ μ hμ ε)

end DedekindZetaZeroFree.KPRankOneShellContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.NormalizedLevelNumerator
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellContinuation
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
private theorem exists_local_uniformizer (K : Type*) [Field K] [ValuativeRel K]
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

theorem actual_existsUnique_level_numerator
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (ε : Sign) :
    ∃! p : LevelLaurentOperator (LocalField F q) S.borel P S.iwasawa J ε,
      IsLevelNumerator (LocalField F q) S.borel P S.iwasawa J μ ε p := by
  obtain ⟨π, hπ⟩ := exists_local_uniformizer (LocalField F q)
  refine ⟨KPRankOneShellRepair.actualLevelNumerator F ζ hζ q S P J hJ μ hμ π hπ ε,
    KPRankOneShellRepair.actualLevelNumerator_spec F ζ hζ q S P J hJ μ hμ π hπ ε, ?_⟩
  intro p hp
  exact level_numerator_unique (LocalField F q) S.borel P S.iwasawa J μ ε p _ hp
    (KPRankOneShellRepair.actualLevelNumerator_spec F ζ hζ q S P J hJ μ hμ π hπ ε)
end DedekindZetaZeroFree.KPRankOneShellContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CompatibleLevelContinuation
section






set_option maxHeartbeats 4000000
noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

theorem actual_common_level (δ : Sign) (φ : compactPicture S.borel P S.iwasawa δ) :
    ∃ J : CompactOpenLevel (ActualCover F ζ hζ q),
      (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup ∧
      φ ∈ compactLevel S.borel P S.iwasawa δ J := by
  let f := compactTrivialization S.borel P S.iwasawa δ 0 φ
  obtain ⟨U, hU⟩ := f.property.2
  let J : CompactOpenLevel (ActualCover F ζ hζ q) :=
    ⟨U ⊓ S.iwasawa.compact.toOpenSubgroup,
      S.iwasawa.compact.isCompact.of_isClosed_subset
        (U ⊓ S.iwasawa.compact.toOpenSubgroup).isClosed (by intro g hg; exact hg.2)⟩
  have hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup :=
    fun _ hg => hg.2
  refine ⟨J, hJ, ?_⟩
  apply (compact_level_identification S.borel P S.iwasawa δ J hJ 0 φ).mpr
  intro j
  apply Subtype.ext
  exact hU j j.property.1

theorem actual_level_mono (δ : Sign) (J J' : CompactOpenLevel (ActualCover F ζ hζ q))
    (h : (J'.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ J.toOpenSubgroup) :
    compactLevel S.borel P S.iwasawa δ J ≤ compactLevel S.borel P S.iwasawa δ J' := by
  intro φ hφ j k k' hk
  exact hφ ⟨j, h j.property⟩ k k' hk

variable (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (π : (LocalField F q)ˣ)
  (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
  (ε : Sign)

theorem actualContinuedLevel_compatible
    (J J' : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (hJ' : (J'.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (φ' : compactLevel S.borel P S.iwasawa (sourceSign ε) J')
    (hφ : φ.val = φ'.val) (s : ℂ) :
    (actualContinuedLevel F ζ hζ q S P J hJ μ hμ π hπ ε s φ).val =
      (actualContinuedLevel F ζ hζ q S P J' hJ' μ hμ π hπ ε s φ').val := by
  have hinj : Function.Injective (algebraMap F (LocalField F q)) := (algebraMap F (LocalField F q)).injective
  let η : LocalField F q := (algebraMap F (LocalField F q) ζ) ^ 4
  have hη : IsPrimitiveRoot η 3 := by
    simpa [η] using (hζ.map_of_injective hinj).pow_of_dvd (p := 4) (by norm_num) (by norm_num)
  have hv : valuation (LocalField F q) η = 1 := by
    have hp : (valuation (LocalField F q) η) ^ 3 = 1 := by
      rw [← map_pow, hη.pow_eq_one, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide)).mp hp
  have hη' : IsPrimitiveRoot (⟨η, hv.le⟩ : (valuation (LocalField F q)).integer) 3 :=
    hη.of_map_of_injective (f := (valuation (LocalField F q)).integer.subtype) Subtype.val_injective
  exact continuedLevel_compatible (LocalField F q) S.borel P S.iwasawa J J' hJ hJ' μ hμ
    ⟨η, hv.le⟩ hη' ε _ _
    (actualLevelNumerator_spec F ζ hζ q S P J hJ μ hμ π hπ ε)
    (actualLevelNumerator_spec F ζ hζ q S P J' hJ' μ hμ π hπ ε) φ φ' hφ s

 def gluedValue (s : ℂ) (φ : compactPicture S.borel P S.iwasawa (sourceSign ε)) :
    compactPicture S.borel P S.iwasawa (targetSign ε) :=
  let J := (actual_common_level F ζ hζ q S P (sourceSign ε) φ).choose
  let H := (actual_common_level F ζ hζ q S P (sourceSign ε) φ).choose_spec
  (actualContinuedLevel F ζ hζ q S P J H.1 μ hμ π hπ ε s ⟨φ, H.2⟩).val

 theorem gluedValue_eq_level (s : ℂ)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J) :
    gluedValue F ζ hζ q S P μ hμ π hπ ε s φ.val =
      (actualContinuedLevel F ζ hζ q S P J hJ μ hμ π hπ ε s φ).val := by
  let L := (actual_common_level F ζ hζ q S P (sourceSign ε) φ.val).choose
  let H := (actual_common_level F ζ hζ q S P (sourceSign ε) φ.val).choose_spec
  change (actualContinuedLevel F ζ hζ q S P L H.1 μ hμ π hπ ε s ⟨φ.val, H.2⟩).val = _
  exact actualContinuedLevel_compatible F ζ hζ q S P μ hμ π hπ ε L J H.1 hJ ⟨φ.val, H.2⟩ φ rfl s

def actualContinued (s : ℂ) :
    compactPicture S.borel P S.iwasawa (sourceSign ε) →ₗ[ℂ]
      compactPicture S.borel P S.iwasawa (targetSign ε) where
  toFun := gluedValue F ζ hζ q S P μ hμ π hπ ε s
  map_add' φ ψ := by
    obtain ⟨J, hJ, hφ⟩ := actual_common_level F ζ hζ q S P (sourceSign ε) φ
    obtain ⟨J', hJ', hψ⟩ := actual_common_level F ζ hζ q S P (sourceSign ε) ψ
    let L : CompactOpenLevel (ActualCover F ζ hζ q) :=
      ⟨J.toOpenSubgroup ⊓ J'.toOpenSubgroup,
        J.isCompact.of_isClosed_subset (J.toOpenSubgroup ⊓ J'.toOpenSubgroup).isClosed (by intro g hg; exact hg.1)⟩
    have hL : (L.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup := fun _ hg => hJ hg.1
    have hf : φ ∈ compactLevel S.borel P S.iwasawa (sourceSign ε) L :=
      actual_level_mono F ζ hζ q S P _ J L (fun _ hg => hg.1) hφ
    have hg : ψ ∈ compactLevel S.borel P S.iwasawa (sourceSign ε) L :=
      actual_level_mono F ζ hζ q S P _ J' L (fun _ hg => hg.2) hψ
    rw [gluedValue_eq_level F ζ hζ q S P μ hμ π hπ ε s L hL ⟨φ + ψ, add_mem hf hg⟩,
      gluedValue_eq_level F ζ hζ q S P μ hμ π hπ ε s L hL ⟨φ, hf⟩,
      gluedValue_eq_level F ζ hζ q S P μ hμ π hπ ε s L hL ⟨ψ, hg⟩]
    exact congrArg Subtype.val (map_add (actualContinuedLevel F ζ hζ q S P L hL μ hμ π hπ ε s) ⟨φ, hf⟩ ⟨ψ, hg⟩)
  map_smul' c φ := by
    obtain ⟨J, hJ, hf⟩ := actual_common_level F ζ hζ q S P (sourceSign ε) φ
    rw [gluedValue_eq_level F ζ hζ q S P μ hμ π hπ ε s J hJ ⟨c • φ, (compactLevel S.borel P S.iwasawa (sourceSign ε) J).smul_mem c hf⟩,
      gluedValue_eq_level F ζ hζ q S P μ hμ π hπ ε s J hJ ⟨φ, hf⟩]
    exact congrArg Subtype.val (map_smul (actualContinuedLevel F ζ hζ q S P J hJ μ hμ π hπ ε s) c ⟨φ, hf⟩)

theorem actualContinued_eq_level (s : ℂ)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J) :
    actualContinued F ζ hζ q S P μ hμ π hπ ε s φ.val =
      (actualContinuedLevel F ζ hζ q S P J hJ μ hμ π hπ ε s φ).val :=
  gluedValue_eq_level F ζ hζ q S P μ hμ π hπ ε s J hJ φ

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.SectionIntegralConvergenceAndEquivariance
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (π : (LocalField F q)ˣ)
  (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
  (ε : Sign)

theorem actualContinued_compact_eq_integral (s : ℂ) (hs : convergenceHalfPlane ε s)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    ((actualContinued F ζ hζ q S P μ hμ π hπ ε s φ).val k).val h =
      standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ k h := by
  obtain ⟨J, hJ, hφ⟩ := actual_common_level F ζ hζ q S P (sourceSign ε) φ
  rw [actualContinued_eq_level F ζ hζ q S P μ hμ π hπ ε s J hJ ⟨φ, hφ⟩]
  exact actualContinuedLevel_eq_integral F ζ hζ q S P J hJ μ hμ π hπ ε s hs ⟨φ, hφ⟩ k h

theorem actualContinued_section_eq_integral (s : ℂ) (hs : convergenceHalfPlane ε s)
    (f : sectionSpace S.borel P (sourceSign ε) (sourceParameter ε s))
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    ((transportToSections (LocalField F q) S.borel P S.iwasawa ε s
        (actualContinued F ζ hζ q S P μ hμ π hπ ε s) f).val g).val h =
      ∫ x : LocalField F q,
        (f.val (kernelW (LocalField F q) S.borel ε *
          S.borel.upperRoot (Multiplicative.ofAdd x) * g)).val h ∂μ := by
  let φ := (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s)).symm f
  have hB := KPRankOneShellActualBorel.standardIntegral_borel_coordinate F ζ hζ q S P μ ε s φ
    (S.iwasawa.borelPart g) (S.iwasawa.compactPart g) h
  rw [← S.iwasawa.decomposition g] at hB
  have he : (∫ x : LocalField F q, (f.val (kernelW (LocalField F q) S.borel ε *
      S.borel.upperRoot (Multiplicative.ofAdd x) * g)).val h ∂μ) =
      standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ g h := by
    unfold standardIntegralCoordinate
    simp only [φ, LinearEquiv.apply_symm_apply]
  rw [he, hB]
  change (inducingAction S.borel P (targetSign ε) (targetParameter ε s) (S.iwasawa.borelPart g)
    ((actualContinued F ζ hζ q S P μ hμ π hπ ε s φ).val (S.iwasawa.compactPart g))).val h = _
  have ha : ∀ v : InducedModule P,
      (inducingAction S.borel P (targetSign ε) (targetParameter ε s) (S.iwasawa.borelPart g) v).val h =
      inducingScalar S.borel (targetParameter ε s) (S.iwasawa.borelPart g) *
        v.val (h * (if targetSign ε = .plus then S.borel.retract (S.iwasawa.borelPart g)
          else S.borel.weyl (S.borel.retract (S.iwasawa.borelPart g)))) := by
    intro v
    cases ε <;> rfl
  rw [ha, actualContinued_compact_eq_integral F ζ hζ q S P μ hμ π hπ ε s hs]

theorem actualContinued_section_intertwines_chamber (s : ℂ) (hs : convergenceHalfPlane ε s)
    (g : ActualCover F ζ hζ q)
    (f : sectionSpace S.borel P (sourceSign ε) (sourceParameter ε s)) :
    transportToSections (LocalField F q) S.borel P S.iwasawa ε s
        (actualContinued F ζ hζ q S P μ hμ π hπ ε s)
      (principalSeries S.borel P (sourceSign ε) (sourceParameter ε s) g f) =
    principalSeries S.borel P (targetSign ε) (targetParameter ε s) g
      (transportToSections (LocalField F q) S.borel P S.iwasawa ε s
        (actualContinued F ζ hζ q S P μ hμ π hπ ε s) f) := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  funext h
  change ((transportToSections (LocalField F q) S.borel P S.iwasawa ε s
      (actualContinued F ζ hζ q S P μ hμ π hπ ε s)
      (principalSeries S.borel P (sourceSign ε) (sourceParameter ε s) g f)).val x).val h =
    ((transportToSections (LocalField F q) S.borel P S.iwasawa ε s
      (actualContinued F ζ hζ q S P μ hμ π hπ ε s) f).val (x * g)).val h
  rw [actualContinued_section_eq_integral F ζ hζ q S P μ hμ π hπ ε s hs,
    actualContinued_section_eq_integral F ζ hζ q S P μ hμ π hπ ε s hs]
  apply integral_congr_ae
  filter_upwards [] with t
  change (f.val ((kernelW (LocalField F q) S.borel ε *
    S.borel.upperRoot (Multiplicative.ofAdd t) * x) * g)).val h = _
  rw [mul_assoc]

include hμ π hπ in

theorem actual_section_integrable (s : ℂ) (hs : convergenceHalfPlane ε s)
    (f : sectionSpace S.borel P (sourceSign ε) (sourceParameter ε s))
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    Integrable (fun x : LocalField F q =>
      (f.val (kernelW (LocalField F q) S.borel ε *
        S.borel.upperRoot (Multiplicative.ofAdd x) * g)).val h) μ := by
  let fg := principalSeries S.borel P (sourceSign ε) (sourceParameter ε s) g f
  let φ := (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s)).symm fg
  obtain ⟨J, hJ, hφ⟩ := actual_common_level F ζ hζ q S P (sourceSign ε) φ
  have hi := actual_standard_integral_coordinate_integrable F ζ hζ q S P J hJ μ hμ π hπ
    ε s hs ⟨φ, hφ⟩ 1 h
  have he : actualStandardIntegrand F ζ hζ q S P ε s φ 1 h =
      fun x : LocalField F q => (f.val (kernelW (LocalField F q) S.borel ε *
        S.borel.upperRoot (Multiplicative.ofAdd x) * g)).val h := by
    funext x
    unfold actualStandardIntegrand
    simp only [φ, LinearEquiv.apply_symm_apply]
    change (f.val ((kernelW (LocalField F q) S.borel ε *
      S.borel.upperRoot (Multiplicative.ofAdd x) * 1) * g)).val h = _
    rw [mul_one]
  rw [he] at hi
  exact hi

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.TranslatedLaurentSections
section






section

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneTranslatedLevel
open scoped NumberField Valued
open NumberField IsDedekindDomain ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

def translatedCompact (δ : Sign) (s : ℂ) (g : ActualCover F ζ hζ q)
    (φ : compactPicture S.borel P S.iwasawa δ) :
    compactPicture S.borel P S.iwasawa δ :=
  (compactTrivialization S.borel P S.iwasawa δ s).symm
    (principalSeries S.borel P δ s g
      (compactTrivialization S.borel P S.iwasawa δ s φ))

def translatedLevel (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (g : ActualCover F ζ hζ q) : CompactOpenLevel (ActualCover F ζ hζ q) :=
  let U := J.toOpenSubgroup.comap (MulAut.conj g⁻¹).toMonoidHom
    (by change Continuous (fun x : ActualCover F ζ hζ q => g⁻¹ * x * (g⁻¹)⁻¹); fun_prop)
  ⟨U ⊓ S.iwasawa.compact.toOpenSubgroup,
    S.iwasawa.compact.isCompact.of_isClosed_subset
      (U ⊓ S.iwasawa.compact.toOpenSubgroup).isClosed (fun _ hx => hx.2)⟩

theorem actual_translate_uniform_level (δ : Sign)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (g : ActualCover F ζ hζ q) :
    ((translatedLevel F ζ hζ q S J g).toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤
      S.iwasawa.compact.toOpenSubgroup ∧
    ∀ (s : ℂ) (φ : compactLevel S.borel P S.iwasawa δ J),
      translatedCompact F ζ hζ q S P δ s g φ.val ∈
        compactLevel S.borel P S.iwasawa δ (translatedLevel F ζ hζ q S J g) := by
  refine ⟨fun _ hj => hj.2, ?_⟩
  intro s φ j k k' hk
  let f := compactTrivialization S.borel P S.iwasawa δ s φ.val
  have hf := (compact_level_identification S.borel P S.iwasawa δ J hJ s φ.val).mp φ.property
  let jg : J.toOpenSubgroup := ⟨g⁻¹ * (j : ActualCover F ζ hζ q) * g, by
    have hj := j.property.1
    change g⁻¹ * (j : ActualCover F ζ hζ q) * (g⁻¹)⁻¹ ∈ J.toOpenSubgroup at hj
    simpa only [inv_inv] using hj⟩
  have he := congrArg (fun v : sectionSpace S.borel P δ s => v.val ((k : ActualCover F ζ hζ q) * g)) (hf jg)
  change f.val ((k' : ActualCover F ζ hζ q) * g) = f.val ((k : ActualCover F ζ hζ q) * g)
  change f.val (((k : ActualCover F ζ hζ q) * g) * (jg : ActualCover F ζ hζ q)) = _ at he
  rw [hk]
  simpa [jg, mul_assoc] using he

private theorem exponent_invariant
    (b : S.borel.B) (hb : localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract b)) = 1)
    (x y : ActualCover F ζ hζ q) (k₀ : S.iwasawa.compact.toOpenSubgroup)
    (he : y = (b : ActualCover F ζ hζ q) * x * k₀) :
    initialExponent F ζ hζ q S y = initialExponent F ζ hζ q S x := by
  let d : S.borel.B := (b * S.iwasawa.borelPart x)⁻¹ * S.iwasawa.borelPart y
  have hd : (d : ActualCover F ζ hζ q) =
      (S.iwasawa.compactPart x : ActualCover F ζ hζ q) * k₀ *
        (S.iwasawa.compactPart y : ActualCover F ζ hζ q)⁻¹ := by
    calc
      (d : ActualCover F ζ hζ q) =
          ((b * S.iwasawa.borelPart x : S.borel.B) : ActualCover F ζ hζ q)⁻¹ * y *
            (S.iwasawa.compactPart y : ActualCover F ζ hζ q)⁻¹ := by
        nth_rw 1 [S.iwasawa.decomposition y]
        simp [d, mul_assoc]
      _ = _ := by
        calc
          _ = ((b * S.iwasawa.borelPart x : S.borel.B) : ActualCover F ζ hζ q)⁻¹ *
            ((b : ActualCover F ζ hζ q) *
              ((S.iwasawa.borelPart x : ActualCover F ζ hζ q) * S.iwasawa.compactPart x) * k₀) *
            (S.iwasawa.compactPart y : ActualCover F ζ hζ q)⁻¹ := by
              congr 2
              rw [← S.iwasawa.decomposition x, ← he]
          _ = _ := by simp [mul_assoc]
  have hdK : (d : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup := by
    rw [hd]
    exact S.iwasawa.compact.toOpenSubgroup.mul_mem
      (S.iwasawa.compact.toOpenSubgroup.mul_mem (S.iwasawa.compactPart x).property k₀.property)
      (S.iwasawa.compact.toOpenSubgroup.inv_mem (S.iwasawa.compactPart y).property)
  have hn := S.iwasawa.intersection_norm d hdK
  have hby : S.iwasawa.borelPart y = (b * S.iwasawa.borelPart x) * d := by simp [d, mul_assoc]
  have ha : localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart y))) =
      localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart x))) := by
    rw [hby, map_mul, map_mul, localAbs_mul, hn, mul_one,
      map_mul, map_mul, localAbs_mul, hb, one_mul]
  have hq : (1 : ℝ) < residueCardinality (LocalField F q) := by
    exact_mod_cast (Finite.one_lt_card (α := IsLocalRing.ResidueField (valuation (LocalField F q)).integer))
  unfold localAbs at ha
  have hh := (Real.rpow_right_inj (by linarith :
      (0 : ℝ) < residueCardinality (LocalField F q)) (ne_of_gt hq)).mp ha
  unfold initialExponent
  congr 1
  exact_mod_cast hh

 def spectralValue (δ : Sign) (g : ActualCover F ζ hζ q)
    (φ : compactPicture S.borel P S.iwasawa δ) (n : ℤ)
    (k : S.iwasawa.compact.toOpenSubgroup) : InducedModule P :=
  if initialExponent F ζ hζ q S ((k : ActualCover F ζ hζ q) * g) = n
  then (translatedCompact F ζ hζ q S P δ 0 g φ).val k else 0

 theorem spectralValue_level (δ : Sign)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (g : ActualCover F ζ hζ q)
    (φ : compactLevel S.borel P S.iwasawa δ J) (n : ℤ)
    (j : (translatedLevel F ζ hζ q S J g).toOpenSubgroup)
    (k k' : S.iwasawa.compact.toOpenSubgroup)
    (hk : (k' : ActualCover F ζ hζ q) = (k : ActualCover F ζ hζ q) * j) :
    spectralValue F ζ hζ q S P δ g φ.val n k' = spectralValue F ζ hζ q S P δ g φ.val n k := by
  have hj := j.property.1
  change g⁻¹ * (j : ActualCover F ζ hζ q) * (g⁻¹)⁻¹ ∈ J.toOpenSubgroup at hj
  have hjg : g⁻¹ * (j : ActualCover F ζ hζ q) * g ∈ S.iwasawa.compact.toOpenSubgroup :=
    hJ (by
      change g⁻¹ * (j : ActualCover F ζ hζ q) * g ∈ J.toOpenSubgroup
      simpa only [inv_inv] using hj)
  have he := exponent_invariant F ζ hζ q S 1 (by simp [localAbs_one])
    ((k : ActualCover F ζ hζ q) * g) ((k' : ActualCover F ζ hζ q) * g)
    ⟨g⁻¹ * (j : ActualCover F ζ hζ q) * g, hjg⟩ (by simp [hk, mul_assoc])
  unfold spectralValue
  rw [he]
  split_ifs
  · exact (actual_translate_uniform_level F ζ hζ q S P δ J hJ g).2 0 φ j k k' hk
  · rfl

 theorem spectralValue_borel (δ : Sign) (g : ActualCover F ζ hζ q)
    (φ : compactPicture S.borel P S.iwasawa δ) (n : ℤ)
    (b : S.borel.B) (k k' : S.iwasawa.compact.toOpenSubgroup)
    (hk : (k' : ActualCover F ζ hζ q) = (b : ActualCover F ζ hζ q) * k) :
    spectralValue F ζ hζ q S P δ g φ n k' =
      inducingAction S.borel P δ 0 b (spectralValue F ζ hζ q S P δ g φ n k) := by
  have hb : (b : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup := by
    rw [show (b : ActualCover F ζ hζ q) =
      (k' : ActualCover F ζ hζ q) * (k : ActualCover F ζ hζ q)⁻¹ by rw [hk, mul_inv_cancel_right]]
    exact S.iwasawa.compact.toOpenSubgroup.mul_mem k'.property
      (S.iwasawa.compact.toOpenSubgroup.inv_mem k.property)
  have he := exponent_invariant F ζ hζ q S b (S.iwasawa.intersection_norm b hb)
    ((k : ActualCover F ζ hζ q) * g) ((k' : ActualCover F ζ hζ q) * g) 1 (by simp [hk, mul_assoc])
  unfold spectralValue
  rw [he]
  split_ifs
  · exact (translatedCompact F ζ hζ q S P δ 0 g φ).property.1 b k k' hk
  · exact (map_zero _).symm

 def spectralVector (δ : Sign)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (g : ActualCover F ζ hζ q) (φ : compactLevel S.borel P S.iwasawa δ J) (n : ℤ) :
    compactLevel S.borel P S.iwasawa δ (translatedLevel F ζ hζ q S J g) := by
  let v := spectralValue F ζ hζ q S P δ g φ.val n
  have hlev := spectralValue_level F ζ hζ q S P δ J hJ g φ n
  have hsm : SmoothVector (vectorRightTranslation (G := S.iwasawa.compact.toOpenSubgroup)) v := by
    refine ⟨(translatedLevel F ζ hζ q S J g).toOpenSubgroup.comap
      S.iwasawa.compact.toOpenSubgroup.toSubgroup.subtype continuous_subtype_val, ?_⟩
    intro j hj
    funext k
    exact hlev ⟨j, hj⟩ k (k * j) rfl
  exact ⟨⟨v, spectralValue_borel F ζ hζ q S P δ g φ.val n, hsm⟩, hlev⟩

private theorem translated_monomial (ε : Sign) (g : ActualCover F ζ hζ q)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (s : ℂ) (k : S.iwasawa.compact.toOpenSubgroup) :
    (translatedCompact F ζ hζ q S P (sourceSign ε) (sourceParameter ε s) g φ).val k =
      (evaluationUnit (LocalField F q) ε s : ℂ) ^
        initialExponent F ζ hζ q S ((k : ActualCover F ζ hζ q) * g) •
      (translatedCompact F ζ hζ q S P (sourceSign ε) 0 g φ).val k := by
  apply Subtype.ext
  funext h
  change ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ).val
    ((k : ActualCover F ζ hζ q) * g)).val h = _
  rw [initialCoordinate_monomial F ζ hζ q S P ε φ]
  have hz := initialCoordinate_monomial F ζ hζ q S P ε φ
    ((k : ActualCover F ζ hζ q) * g) h 0
  have hu : (evaluationUnit (LocalField F q) ε 0 : ℂ) = 1 := by
    cases ε <;> simp [evaluationUnit, KPRankOneRootParameter.rUnit, KPRankOneRootParameter.r]
  rw [hu, one_zpow, mul_one] at hz
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  change _ = (evaluationUnit (LocalField F q) ε s : ℂ) ^ _ *
    (((compactTrivialization S.borel P S.iwasawa (sourceSign ε) 0 φ).val
      ((k : ActualCover F ζ hζ q) * g)).val h)
  have hs0 : sourceParameter ε (0 : ℂ) = 0 := by cases ε <;> simp [sourceParameter]
  rw [hs0] at hz
  rw [hz]
  exact mul_comm _ _

theorem actual_translate_finite_laurent
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (ε : Sign) (g : ActualCover F ζ hζ q)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J) :
    ∃ (N : Finset ℤ)
      (v : ℤ → compactLevel S.borel P S.iwasawa (sourceSign ε) (translatedLevel F ζ hζ q S J g)),
      ∀ s : ℂ,
        translatedCompact F ζ hζ q S P (sourceSign ε) (sourceParameter ε s) g φ.val =
          ∑ n ∈ N, (evaluationUnit (LocalField F q) ε s : ℂ) ^ n • (v n).val := by
  classical
  let C : Set (ActualCover F ζ hζ q) :=
    (fun k : ActualCover F ζ hζ q => k * g) '' (S.iwasawa.compact.toOpenSubgroup : Set (ActualCover F ζ hζ q))
  have hC : IsCompact C := S.iwasawa.compact.isCompact.image (continuous_id.mul continuous_const)
  let hN := initialExponent_finite_on_compact F ζ hζ q S C hC
  let N := hN.toFinset
  refine ⟨N, spectralVector F ζ hζ q S P (sourceSign ε) J hJ g φ, ?_⟩
  intro s
  apply Subtype.ext
  funext k
  rw [translated_monomial F ζ hζ q S P ε g φ.val s k]
  have hn : initialExponent F ζ hζ q S ((k : ActualCover F ζ hζ q) * g) ∈ N := by
    apply hN.mem_toFinset.mpr
    exact ⟨(k : ActualCover F ζ hζ q) * g, ⟨k, k.property, rfl⟩, rfl⟩
  change _ = (∑ n ∈ N, (evaluationUnit (LocalField F q) ε s : ℂ) ^ n •
    (spectralVector F ζ hζ q S P (sourceSign ε) J hJ g φ n).val).val k
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply]
  rw [Finset.sum_eq_single (initialExponent F ζ hζ q S ((k : ActualCover F ζ hζ q) * g))]
  · simp [spectralVector, spectralValue]
  · intro n hn hne
    simp [spectralVector, spectralValue, Ne.symm hne]
  · exact fun h => (h hn).elim

end DedekindZetaZeroFree.KPRankOneTranslatedLevel

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneTranslatedMeromorphy
open scoped NumberField Valued
open NumberField IsDedekindDomain ValuativeRel MeasureTheory
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter KPRankOneShellRepair
open KPRankOneTranslatedLevel

private theorem unit_diff (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ε : Sign) :
    Differentiable ℂ (fun s => (evaluationUnit K ε s : ℂ)) := by
  have hr : Differentiable ℂ (r K) := by unfold r; fun_prop
  cases ε with
  | plus => exact hr
  | minus => exact hr.inv (fun s => Complex.exp_ne_zero _)

private theorem denominator_diff (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ε : Sign) :
    Differentiable ℂ (denominator K ε) := by
  cases ε with
  | plus => unfold denominator t r; simp only [if_pos rfl, if_true]; fun_prop
  | minus =>
    unfold denominator
    simp only [reduceCtorEq, if_false]
    apply Differentiable.sub (differentiable_const _)
    apply Differentiable.mul (differentiable_const _)
    apply Differentiable.pow
    exact (show Differentiable ℂ (r K) by unfold r; fun_prop).inv
      (fun s => Complex.exp_ne_zero _)

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (π : (LocalField F q)ˣ)
  (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))

private theorem level_coordinate_formula (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (ε : Sign) (p : LevelLaurentOperator (LocalField F q) S.borel P S.iwasawa J ε)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) (s : ℂ) :
    ((continuedLevel (LocalField F q) S.borel P S.iwasawa J ε p s φ).val.val k).val h =
      (denominator (LocalField F q) ε s)⁻¹ * ∑ n ∈ p.support,
        (evaluationUnit (LocalField F q) ε s : ℂ) ^ n * (((p n) φ).val.val k).val h := by
  classical
  simp only [continuedLevel, evaluate, Finsupp.sum, LinearMap.smul_apply,
    Submodule.coe_smul, Submodule.coe_sum, LinearMap.sum_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem level_numerator_diff (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (ε : Sign) (p : LevelLaurentOperator (LocalField F q) S.borel P S.iwasawa J ε)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    Differentiable ℂ (fun s => ∑ n ∈ p.support,
      (evaluationUnit (LocalField F q) ε s : ℂ) ^ n * (((p n) φ).val.val k).val h) := by
  classical
  apply Differentiable.fun_sum
  intro n hn
  exact ((unit_diff (LocalField F q) ε).zpow (Or.inl (fun s => Units.ne_zero _))).mul
    (differentiable_const _)

theorem actual_coordinate_regular (ε : Sign)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    (Meromorphic (fun s : ℂ => ((actualContinued F ζ hζ q S P μ hμ π hπ ε s φ).val k).val h)) ∧
    (∀ s₀, denominator (LocalField F q) ε s₀ ≠ 0 →
      DifferentiableAt ℂ (fun s : ℂ => ((actualContinued F ζ hζ q S P μ hμ π hπ ε s φ).val k).val h) s₀) := by
  obtain ⟨J, hJ, hφ⟩ := actual_common_level F ζ hζ q S P (sourceSign ε) φ
  let p := actualLevelNumerator F ζ hζ q S P J hJ μ hμ π hπ ε
  have he (s : ℂ) : ((actualContinued F ζ hζ q S P μ hμ π hπ ε s φ).val k).val h =
      (denominator (LocalField F q) ε s)⁻¹ * ∑ n ∈ p.support,
        (evaluationUnit (LocalField F q) ε s : ℂ) ^ n * (((p n) ⟨φ, hφ⟩).val.val k).val h := by
    rw [actualContinued_eq_level F ζ hζ q S P μ hμ π hπ ε s J hJ ⟨φ, hφ⟩]
    exact level_coordinate_formula F ζ hζ q S P J ε p ⟨φ, hφ⟩ k h s
  simp_rw [he]
  have hd := denominator_diff (LocalField F q) ε
  have hn := level_numerator_diff F ζ hζ q S P J ε p ⟨φ, hφ⟩ k h
  constructor
  · intro s₀
    exact (hd.analyticAt s₀).meromorphicAt.inv.mul (hn.analyticAt s₀).meromorphicAt
  · intro s₀ hs₀
    exact ((hd.differentiableAt).inv hs₀).mul hn.differentiableAt

private theorem translated_continued_compact_regular (ε : Sign) (g : ActualCover F ζ hζ q)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    (Meromorphic (fun s : ℂ => ((actualContinued F ζ hζ q S P μ hμ π hπ ε s
      (translatedCompact F ζ hζ q S P (sourceSign ε) (sourceParameter ε s) g φ)).val k).val h)) ∧
    (∀ s₀, denominator (LocalField F q) ε s₀ ≠ 0 →
      DifferentiableAt ℂ (fun s : ℂ => ((actualContinued F ζ hζ q S P μ hμ π hπ ε s
        (translatedCompact F ζ hζ q S P (sourceSign ε) (sourceParameter ε s) g φ)).val k).val h) s₀) := by
  classical
  obtain ⟨J, hJ, hφ⟩ := actual_common_level F ζ hζ q S P (sourceSign ε) φ
  obtain ⟨N, v, hp⟩ := actual_translate_finite_laurent F ζ hζ q S P J hJ ε g ⟨φ, hφ⟩
  have he (s : ℂ) : ((actualContinued F ζ hζ q S P μ hμ π hπ ε s
      (translatedCompact F ζ hζ q S P (sourceSign ε) (sourceParameter ε s) g φ)).val k).val h =
      ∑ n ∈ N, (evaluationUnit (LocalField F q) ε s : ℂ) ^ n *
        ((actualContinued F ζ hζ q S P μ hμ π hπ ε s (v n).val).val k).val h := by
    rw [hp]
    let l : compactPicture S.borel P S.iwasawa (targetSign ε) →ₗ[ℂ] ℂ :=
      { toFun := fun v => (v.val k).val h
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    change l (actualContinued F ζ hζ q S P μ hμ π hπ ε s
      (∑ n ∈ N, (evaluationUnit (LocalField F q) ε s : ℂ) ^ n • (v n).val)) = _
    simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
    rfl
  simp_rw [he]
  constructor
  · intro s₀
    rw [show (fun s : ℂ => ∑ n ∈ N, (evaluationUnit (LocalField F q) ε s : ℂ) ^ n *
        ((actualContinued F ζ hζ q S P μ hμ π hπ ε s (v n).val).val k).val h) =
      ∑ n ∈ N, (fun s : ℂ => (evaluationUnit (LocalField F q) ε s : ℂ) ^ n *
        ((actualContinued F ζ hζ q S P μ hμ π hπ ε s (v n).val).val k).val h) by
      funext s; simp only [Finset.sum_apply]]
    apply MeromorphicAt.sum
    intro n hn
    have hu := ((unit_diff (LocalField F q) ε).zpow (m := n)
      (Or.inl (fun s => Units.ne_zero _))).analyticAt s₀
    exact hu.meromorphicAt.mul ((actual_coordinate_regular F ζ hζ q S P μ hμ π hπ ε
      (v n).val k h).1 s₀)
  · intro s₀ hs₀
    apply DifferentiableAt.fun_sum
    intro n hn
    exact (((unit_diff (LocalField F q) ε).zpow (Or.inl (fun s => Units.ne_zero _))).differentiableAt).mul
      ((actual_coordinate_regular F ζ hζ q S P μ hμ π hπ ε (v n).val k h).2 s₀ hs₀)

 theorem section_coordinate_formula (ε : Sign) (s : ℂ)
    (v : compactPicture S.borel P S.iwasawa (targetSign ε))
    (x : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    ((compactTrivialization S.borel P S.iwasawa (targetSign ε) (targetParameter ε s) v).val x).val h =
      inducingScalar S.borel (targetParameter ε s) (S.iwasawa.borelPart x) *
        (v.val (S.iwasawa.compactPart x)).val
          (h * (if targetSign ε = .plus then S.borel.retract (S.iwasawa.borelPart x)
            else S.borel.weyl (S.borel.retract (S.iwasawa.borelPart x)))) := by
  cases ε <;> rfl

 theorem target_scalar_diff (ε : Sign) (b : S.borel.B) :
    Differentiable ℂ (fun s => inducingScalar S.borel (targetParameter ε s) b) := by
  cases ε <;> unfold targetParameter sourceParameter inducingScalar normPower <;>
    simp only [if_true, reduceCtorEq, if_false, neg_neg] <;> fun_prop

theorem continued_section_regular (ε : Sign)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (x : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    (Meromorphic (fun s : ℂ =>
      ((transportToSections (LocalField F q) S.borel P S.iwasawa ε s
        (actualContinued F ζ hζ q S P μ hμ π hπ ε s)
        (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ)).val x).val h)) ∧
    (∀ s₀, denominator (LocalField F q) ε s₀ ≠ 0 →
      ContinuousAt (fun s : ℂ =>
        ((transportToSections (LocalField F q) S.borel P S.iwasawa ε s
          (actualContinued F ζ hζ q S P μ hμ π hπ ε s)
          (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ)).val x).val h) s₀) := by
  have he (s : ℂ) : ((transportToSections (LocalField F q) S.borel P S.iwasawa ε s
      (actualContinued F ζ hζ q S P μ hμ π hπ ε s)
      (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ)).val x).val h =
      inducingScalar S.borel (targetParameter ε s) (S.iwasawa.borelPart x) *
        ((actualContinued F ζ hζ q S P μ hμ π hπ ε s φ).val (S.iwasawa.compactPart x)).val
          (h * (if targetSign ε = .plus then S.borel.retract (S.iwasawa.borelPart x)
            else S.borel.weyl (S.borel.retract (S.iwasawa.borelPart x)))) := by
    unfold transportToSections
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact section_coordinate_formula F ζ hζ q S P ε s _ x h
  simp_rw [he]
  have hc := actual_coordinate_regular F ζ hζ q S P μ hμ π hπ ε φ
    (S.iwasawa.compactPart x) (h * (if targetSign ε = .plus then S.borel.retract (S.iwasawa.borelPart x)
      else S.borel.weyl (S.borel.retract (S.iwasawa.borelPart x))))
  have hd := target_scalar_diff F ζ hζ q S ε (S.iwasawa.borelPart x)
  exact ⟨fun s₀ => (hd.analyticAt s₀).meromorphicAt.mul (hc.1 s₀),
    fun s₀ hs₀ => (hd.differentiableAt.mul (hc.2 s₀ hs₀)).continuousAt⟩

theorem translated_continued_section_regular (ε : Sign)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (g x : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    (Meromorphic (fun s : ℂ =>
      ((transportToSections (LocalField F q) S.borel P S.iwasawa ε s
        (actualContinued F ζ hζ q S P μ hμ π hπ ε s)
        (principalSeries S.borel P (sourceSign ε) (sourceParameter ε s) g
          (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ))).val x).val h)) ∧
    (∀ s₀, denominator (LocalField F q) ε s₀ ≠ 0 →
      ContinuousAt (fun s : ℂ =>
        ((transportToSections (LocalField F q) S.borel P S.iwasawa ε s
          (actualContinued F ζ hζ q S P μ hμ π hπ ε s)
          (principalSeries S.borel P (sourceSign ε) (sourceParameter ε s) g
            (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ))).val x).val h) s₀) := by
  have he (s : ℂ) : ((transportToSections (LocalField F q) S.borel P S.iwasawa ε s
      (actualContinued F ζ hζ q S P μ hμ π hπ ε s)
      (principalSeries S.borel P (sourceSign ε) (sourceParameter ε s) g
        (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ))).val x).val h =
      inducingScalar S.borel (targetParameter ε s) (S.iwasawa.borelPart x) *
        ((actualContinued F ζ hζ q S P μ hμ π hπ ε s
          (translatedCompact F ζ hζ q S P (sourceSign ε) (sourceParameter ε s) g φ)).val (S.iwasawa.compactPart x)).val
          (h * (if targetSign ε = .plus then S.borel.retract (S.iwasawa.borelPart x)
            else S.borel.weyl (S.borel.retract (S.iwasawa.borelPart x)))) := by
    unfold transportToSections
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact section_coordinate_formula F ζ hζ q S P ε s _ x h
  simp_rw [he]
  have hc := translated_continued_compact_regular F ζ hζ q S P μ hμ π hπ ε g φ
    (S.iwasawa.compactPart x) (h * (if targetSign ε = .plus then S.borel.retract (S.iwasawa.borelPart x)
      else S.borel.weyl (S.borel.retract (S.iwasawa.borelPart x))))
  have hd := target_scalar_diff F ζ hζ q S ε (S.iwasawa.borelPart x)
  exact ⟨fun s₀ => (hd.analyticAt s₀).meromorphicAt.mul (hc.1 s₀),
    fun s₀ hs₀ => (hd.differentiableAt.mul (hc.2 s₀ hs₀)).continuousAt⟩

end DedekindZetaZeroFree.KPRankOneTranslatedMeromorphy

end

end

end
