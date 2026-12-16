-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0666
public import DZ436.P0649
public import DZ436.P0655
public import DZ436.P0658
public import DZ436.P0653
public import DZ436.P0664
public import DZ436.P0460
public import DZ436.P0600
public import DZ436.P0642

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.NonprincipalFarContourBounds
section







section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.FarEulerBounds
noncomputable section
set_option maxHeartbeats 800000
open scoped Classical NumberField

variable {F : Type} [Field F] [NumberField F]

theorem raw_plus_rightHalfPlane_bound
    (A : SArithmeticData F) (σ : F →+* ℂ) (a : ℝ) (ha : 1 < a) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (U : AllRowEuler.InitialSeparation.RawFrequency A) (w : ℂ), a ≤ w.re →
        ‖AllRowEuler.InitialSeparation.plusL σ U w‖ ≤ B := by
  have hinj : Function.Injective
      (fun I : A.Exterior => (⟨I.val, I.property.1⟩ : NonzeroIdeal F)) := by
    intro I J h
    exact Subtype.ext (congrArg (fun J : NonzeroIdeal F => J.val) h)
  have hbase : Summable (fun I : A.Exterior => (idealNorm I.val) ^ (-a)) := by
    have h := (ideal_norm_rpow_summable F a ha).comp_injective hinj
    exact h
  refine ⟨(∑' I : A.Exterior, (idealNorm I.val) ^ (-a)) + 1, ?_, ?_⟩
  · have hnn : 0 ≤ ∑' I : A.Exterior, (idealNorm I.val) ^ (-a) :=
      tsum_nonneg (fun I =>
        Real.rpow_nonneg (le_trans zero_le_one (idealNorm_ge_one I.val I.property.1)) _)
    linarith
  · intro U w hw
    have hcoeff : ExteriorIdealEuler.IsCoefficient
        (AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U) :=
      AllRowEuler.InitialSeparation.raw_plus_isCoefficient U
    have hsum : Summable (fun I : A.Exterior =>
        ‖ExteriorIdealEuler.summand
          (AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U) w I‖) :=
      ExteriorIdealEuler.summable_norm_summand _ hcoeff w (by linarith)
    have hle1 : ‖AllRowEuler.InitialSeparation.plusL σ U w‖ ≤
        ∑' I : A.Exterior, ‖ExteriorIdealEuler.summand
          (AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U) w I‖ := by
      rw [AllRowEuler.InitialSeparation.plusL, InitialSeparatedEuler.dirichletSeries]
      exact norm_tsum_le_tsum_norm hsum
    have hle2 : (∑' I : A.Exterior, ‖ExteriorIdealEuler.summand
          (AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U) w I‖) ≤
        ∑' I : A.Exterior, (idealNorm I.val) ^ (-a) := by
      refine Summable.tsum_le_tsum (fun I => ?_) hsum hbase
      refine (ExteriorIdealEuler.norm_summand_le _ hcoeff w I).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le (idealNorm_ge_one I.val I.property.1)
        (by rw [neg_le_neg_iff]; exact hw)
    calc
      ‖AllRowEuler.InitialSeparation.plusL σ U w‖ ≤
          ∑' I : A.Exterior, ‖ExteriorIdealEuler.summand
            (AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U) w I‖ := hle1
      _ ≤ ∑' I : A.Exterior, (idealNorm I.val) ^ (-a) := hle2
      _ ≤ (∑' I : A.Exterior, (idealNorm I.val) ^ (-a)) + 1 := by linarith

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.FarEulerBounds

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.FarEulerBounds
noncomputable section
open scoped Classical NumberField

set_option maxHeartbeats 1000000

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem actual_far_quotient_regularity
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (plus minus : Frequency R → ℂ → ℂ)
    (hplus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (plus u) {s : ℂ | 0 < s.re})
    (hminus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (minus u) {s : ℂ | 0 < s.re})
    (hminusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s)
    (hLcont : ContinuousOn (fun z : ℂ => R.L (6 * z)) {z : ℂ | 2 / 5 < z.re})
    (hLdiff : DifferentiableOn ℂ (fun z : ℂ => R.L (6 * z)) {z : ℂ | 2 / 5 < z.re})
    (hCorrectionCont : ∀ u : Frequency R,
      ContinuousOn (fun x : CorrectionFactors.Coordinates =>
        AllRowEuler.InitialSeparation.correctionProduct C (U u) x.1 x.2.1 x.2.2)
        CorrectionFactors.Omega)
    (hCorrectionDiff : ∀ (u : Frequency R) (ξ w : ℂ),
      DifferentiableOn ℂ
        (fun z : ℂ => AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z)
        {z : ℂ | (ξ, w, z) ∈ CorrectionFactors.Omega}) :
    (∀ u : Frequency R, u ≠ principalFrequency R →
      ContinuousOn
        (fun p : ℝ × ℝ × ℂ => euler R C U plus minus u
          ((4 : ℂ) + (p.1 : ℂ) * Complex.I)
          ((4 : ℂ) + (p.2.1 : ℂ) * Complex.I) p.2.2)
        {p : ℝ × ℝ × ℂ | 2 / 5 < p.2.2.re}) ∧
    (∀ (u : Frequency R) (tξ tw : ℝ), u ≠ principalFrequency R →
      DifferentiableOn ℂ
        (fun z : ℂ => euler R C U plus minus u ((4 : ℂ) + (tξ : ℂ) * Complex.I)
          ((4 : ℂ) + (tw : ℂ) * Complex.I) z)
        {z : ℂ | 2 / 5 < z.re}) := by
  constructor
  · intro u hu
    set s : Set (ℝ × ℝ × ℂ) := {p | (2 / 5 : ℝ) < p.2.2.re} with hs
    set g : ℝ × ℝ × ℂ → CorrectionFactors.Coordinates :=
      fun p => (((4 : ℂ) + (p.1 : ℂ) * Complex.I), ((4 : ℂ) + (p.2.1 : ℂ) * Complex.I), p.2.2)
      with hgdef
    have hg : ContinuousOn g s := by fun_prop
    have hgmap : Set.MapsTo g s CorrectionFactors.Omega := by
      intro p hp
      have hp' : (2 / 5 : ℝ) < p.2.2.re := by simpa only [hs, Set.mem_setOf_eq] using hp
      refine Or.inl ⟨?_, ?_, ?_⟩
      · simp only [hgdef, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        norm_num
      · simp only [hgdef, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        norm_num
      · simp only [hgdef]
        linarith
    have hξre : ∀ p : ℝ × ℝ × ℂ, (((4 : ℂ) + (p.1 : ℂ) * Complex.I)).re = 4 := by
      intro p; simp [Complex.add_re, Complex.mul_re]
    have hwre : ∀ p : ℝ × ℝ × ℂ, (((4 : ℂ) + (p.2.1 : ℂ) * Complex.I)).re = 4 := by
      intro p; simp [Complex.add_re, Complex.mul_re]
    have hLc : ContinuousOn (fun p : ℝ × ℝ × ℂ => R.L (6 * p.2.2)) s :=
      hLcont.comp' (by fun_prop) (fun p hp => hp)
    have hpc : ContinuousOn (fun p : ℝ × ℝ × ℂ => plus u ((4 : ℂ) + (p.2.1 : ℂ) * Complex.I)) s :=
      (hplus u hu).continuousOn.comp' (by fun_prop)
        (fun p _ => by rw [Set.mem_setOf_eq, hwre p]; norm_num)
    have hcc : ContinuousOn
        (fun p : ℝ × ℝ × ℂ =>
          AllRowEuler.InitialSeparation.correctionProduct C (U u)
            (g p).1 (g p).2.1 (g p).2.2) s :=
      (hCorrectionCont u).comp' hg hgmap
    have hnumc := (hLc.mul hpc).mul hcc
    have hdenc : ContinuousOn (fun p : ℝ × ℝ × ℂ => minus u ((4 : ℂ) + (p.1 : ℂ) * Complex.I)) s :=
      (hminus u hu).continuousOn.comp' (by fun_prop)
        (fun p _ => by rw [Set.mem_setOf_eq, hξre p]; norm_num)
    have hdenne : ∀ p ∈ s, minus u ((4 : ℂ) + (p.1 : ℂ) * Complex.I) ≠ 0 := by
      intro p hp
      rw [hminusSeries u ((4 : ℂ) + (p.1 : ℂ) * Complex.I) (by rw [hξre p]; norm_num)]
      exact AllRowEuler.InitialSeparation.raw_minusL_ne_zero (U u) _ (by rw [hξre p]; norm_num)
    simpa only [euler, numerator, hgdef, Pi.mul_def, Pi.div_def] using
      hnumc.div hdenc hdenne
  · intro u tξ tw hu
    set s : Set ℂ := {z | (2 / 5 : ℝ) < z.re} with hs
    set ξ : ℂ := (4 : ℂ) + (tξ : ℂ) * Complex.I with hξdef
    set w : ℂ := (4 : ℂ) + (tw : ℂ) * Complex.I with hwdef
    have hξre : ξ.re = 4 := by rw [hξdef]; simp [Complex.add_re, Complex.mul_re]
    have hwre : w.re = 4 := by rw [hwdef]; simp [Complex.add_re, Complex.mul_re]
    have hcorr : DifferentiableOn ℂ
        (fun z : ℂ => AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z) s :=
      (hCorrectionDiff u ξ w).mono
        (fun z hz => by
          have hz' : (2 / 5 : ℝ) < z.re := by simpa only [hs, Set.mem_setOf_eq] using hz
          refine Or.inl ⟨?_, ?_, ?_⟩
          · rw [hξre]; norm_num
          · rw [hwre]; norm_num
          · linarith)
    have hprod : DifferentiableOn ℂ
        (fun z : ℂ => R.L (6 * z) * plus u w *
          AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z) s :=
      (hLdiff.mul (differentiableOn_const _)).mul hcorr
    simpa [euler, numerator, hξdef, hwdef] using hprod.div_const (minus u ξ)

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.FarEulerBounds

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.FarEulerBounds
noncomputable section
open scoped Classical NumberField

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem actual_far_quotient_subpower_bound
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (plus minus : Frequency R → ℂ → ℂ)
    (hNorm : ∀ u : Frequency R, R.A.exteriorNorm (U u).ideal = frequencyNorm R u)
    (hplusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      plus u s = AllRowEuler.InitialSeparation.plusL R.σ (U u) s)
    (hminusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s)
    (hLBound : ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 12 ≤ s.re → ‖R.L s‖ ≤ B)
    (hplusBound : ∃ B : ℝ, 0 < B ∧
      ∀ (V : AllRowEuler.InitialSeparation.RawFrequency R.A) (w : ℂ), w.re = 4 →
        ‖AllRowEuler.InitialSeparation.plusL R.σ V w‖ ≤ B)
    (hminusInvBound : ∃ B : ℝ, 0 < B ∧
      ∀ (V : AllRowEuler.InitialSeparation.RawFrequency R.A) (ξ : ℂ), ξ.re = 4 →
        ‖(AllRowEuler.InitialSeparation.minusL R.σ R.target V ξ)⁻¹‖ ≤ B)
    (hCorrectionBound : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∀ (V : AllRowEuler.InitialSeparation.RawFrequency R.A)
        (x : CorrectionFactors.Coordinates), x ∈ CorrectionFactors.Omega →
        ‖AllRowEuler.InitialSeparation.correctionProduct C V x.1 x.2.1 x.2.2‖ ≤
          B * (R.A.exteriorNorm V.ideal) ^ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∀ (u : Frequency R) (tξ tw : ℝ) (z : ℂ), 2 ≤ z.re →
        ‖euler R C U plus minus u ((4 : ℂ) + (tξ : ℂ) * Complex.I)
          ((4 : ℂ) + (tw : ℂ) * Complex.I) z‖ ≤ B * (frequencyNorm R u) ^ ε := by
  intro ε hε
  obtain ⟨BL, hBLpos, hBL⟩ := hLBound
  obtain ⟨Bp, hBppos, hBp⟩ := hplusBound
  obtain ⟨Bm, hBmpos, hBm⟩ := hminusInvBound
  obtain ⟨Bc, hBcpos, hBc⟩ := hCorrectionBound ε hε
  refine ⟨BL * Bp * Bc * Bm, by positivity, ?_⟩
  intro u tξ tw z hz
  set ξ : ℂ := (4 : ℂ) + (tξ : ℂ) * Complex.I with hξdef
  set w : ℂ := (4 : ℂ) + (tw : ℂ) * Complex.I with hwdef
  have hξre : ξ.re = 4 := by simp [hξdef]
  have hwre : w.re = 4 := by simp [hwdef]
  have hzre : 12 ≤ (6 * z).re := by
    have h6 : (6 * z).re = 6 * z.re := by
      rw [Complex.mul_re]; simp
    rw [h6]; linarith
  have hξ1 : 1 < ξ.re := by rw [hξre]; norm_num
  have hw1 : 1 < w.re := by rw [hwre]; norm_num
  have hL : ‖R.L (6 * z)‖ ≤ BL := hBL (6 * z) hzre
  have hp : ‖plus u w‖ ≤ Bp := by
    rw [hplusSeries u w hw1]; exact hBp (U u) w hwre
  have hm : ‖(minus u ξ)⁻¹‖ ≤ Bm := by
    rw [hminusSeries u ξ hξ1]; exact hBm (U u) ξ hξre
  have hx : (ξ, w, z) ∈ CorrectionFactors.Omega := by
    refine Or.inl ⟨?_, ?_, ?_⟩
    · rw [hξre]; norm_num
    · rw [hwre]; norm_num
    · linarith
  have hc : ‖AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z‖ ≤
      Bc * (frequencyNorm R u) ^ ε := by
    have h := hBc (U u) (ξ, w, z) hx
    simpa [hNorm u] using h
  have hprod : ‖R.L (6 * z)‖ * ‖plus u w‖ * ‖AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z‖
      ≤ BL * Bp * (Bc * (frequencyNorm R u) ^ ε) := by
    have h1 : ‖R.L (6 * z)‖ * ‖plus u w‖ ≤ BL * Bp :=
      mul_le_mul hL hp (norm_nonneg _) hBLpos.le
    have h2 : BL * Bp * ‖AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z‖
        ≤ BL * Bp * (Bc * (frequencyNorm R u) ^ ε) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    calc ‖R.L (6 * z)‖ * ‖plus u w‖ *
          ‖AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z‖
        ≤ BL * Bp * ‖AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ BL * Bp * (Bc * (frequencyNorm R u) ^ ε) := h2
  have hnum : ‖numerator R C U plus u ξ w z‖ ≤ BL * Bp * (Bc * (frequencyNorm R u) ^ ε) := by
    rw [numerator]
    calc ‖R.L (6 * z) * plus u w *
          AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z‖
        = ‖R.L (6 * z)‖ * ‖plus u w‖ *
          ‖AllRowEuler.InitialSeparation.correctionProduct C (U u) ξ w z‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ BL * Bp * (Bc * (frequencyNorm R u) ^ ε) := hprod
  rw [euler]
  calc ‖numerator R C U plus u ξ w z / minus u ξ‖
      = ‖numerator R C U plus u ξ w z‖ * ‖(minus u ξ)⁻¹‖ := by
        rw [norm_div, norm_inv, div_eq_mul_inv]
    _ ≤ (BL * Bp * (Bc * (frequencyNorm R u) ^ ε)) * Bm :=
        mul_le_mul hnum hm (norm_nonneg _)
          (mul_nonneg (mul_nonneg hBLpos.le hBppos.le)
            (mul_nonneg hBcpos.le (Real.rpow_nonneg (Nat.cast_nonneg _) ε)))
    _ = (BL * Bp * Bc * Bm) * (frequencyNorm R u) ^ ε := by ring

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.FarEulerBounds

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
noncomputable section
open scoped Classical NumberField
open LocalFiniteSums

variable {F : Type} [Field F] [NumberField F]

section Raw

variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem raw_good_cofinite (U : AllRowEuler.InitialSeparation.RawFrequency A) :
    ∀ᶠ p : ExteriorPrime A in Filter.cofinite, (U.j p).val = 0 := by
  apply Filter.eventually_cofinite.mpr
  have hinj : Function.Injective (fun p : ExteriorPrime A => p.val.asIdeal) :=
    IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective
  simpa [AllRowEuler.InitialSeparation.RawFrequency.j, idealPrimeExponent,
    Multiset.count_eq_zero] using
    (UniqueFactorizationMonoid.normalizedFactors U.ideal.val).finite_toSet.preimage
      hinj.injOn

private theorem raw_good_unit (C : A.GeneralArithmeticContext σ η hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (p : ExteriorPrime A)
    (hp : (U.j p).val = 0) :
    IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) := by
  have hs := AllRowEuler.InitialSeparation.RawFrequency.unitPart_spec C U p
  rw [hs.1, hp, pow_zero, one_mul]
  exact hs.2

private theorem raw_correction_majorant_summable (M : ℝ) :
    Summable (fun p : ExteriorPrime A =>
      M * (Q p) ^ (-(1 + 1 / 4000 : ℝ))) := by
  let i : ExteriorPrime A → {p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // p ∉ A.Sf} :=
    fun p => ⟨p.val, by
      intro hp
      have he := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hp
      simp only [sup_idem] at he
      exact p.val.isPrime.ne_top he⟩
  have hi : Function.Injective i := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun r : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // p ∉ A.Sf} => r.val) h
  have hs := (summable_exterior_prime_norm_rpow F A.Sf (1 + 1 / 4000) (by norm_num)).comp_injective hi
  simpa [Function.comp_def, i, Q, SArithmeticData.exteriorNorm, idealNorm, primeIdeal]
    using hs.mul_left M

private theorem raw_localCorrection_differentiableOn
    (C : A.GeneralArithmeticContext σ η hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (p : ExteriorPrime A) :
    DifferentiableOn ℂ
      (fun x : CorrectionFactors.Coordinates =>
        AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2)
      CorrectionFactors.Omega := by
  by_cases hj : (U.j p).val = 0
  · have hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) :=
      raw_good_unit C U p hj
    simpa only [AllRowEuler.InitialSeparation.localCorrection, if_pos hj] using
      CorrectionFactors.good_correction_holomorphic C p U.u hu
  · simpa only [AllRowEuler.InitialSeparation.localCorrection, if_neg hj] using
      CorrectionFactors.bad_factor_holomorphic C p (U.j p) hj
        (AllRowEuler.InitialSeparation.RawFrequency.theta C U p)

private theorem raw_correctionProduct_uniformlyOn
    (C : A.GeneralArithmeticContext σ η hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (K : Set CorrectionFactors.Coordinates) (hK : IsCompact K)
    (hKO : K ⊆ CorrectionFactors.Omega) :
    HasProdUniformlyOn
      (fun (p : ExteriorPrime A) (x : CorrectionFactors.Coordinates) =>
        AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2)
      (fun x : CorrectionFactors.Coordinates =>
        ∏' p : ExteriorPrime A,
          AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2) K := by
  obtain ⟨M, hM, hbound⟩ := CorrectionFactors.good_correction_uniform_bound
  have hb : ∀ᶠ p : ExteriorPrime A in Filter.cofinite, ∀ x ∈ K,
      ‖AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2 - 1‖ ≤
        M * (Q p) ^ (-(1 + 1 / 4000 : ℝ)) := by
    filter_upwards [raw_good_cofinite U] with p hp
    intro x hx
    simpa [AllRowEuler.InitialSeparation.localCorrection, hp] using
      hbound F A σ η hS C p U.u (raw_good_unit C U p hp) x (hKO hx)
  have hcts : ∀ p : ExteriorPrime A,
      ContinuousOn (fun x : CorrectionFactors.Coordinates =>
        AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2 - 1) K := by
    intro p
    exact ((raw_localCorrection_differentiableOn C U p).continuousOn.mono hKO).sub
      continuousOn_const
  simpa only [add_sub_cancel] using
    (raw_correction_majorant_summable (A := A) M).hasProdUniformlyOn_one_add hK hb hcts

private theorem raw_correctionProduct_locallyUniformlyOn
    (C : A.GeneralArithmeticContext σ η hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) :
    HasProdLocallyUniformlyOn
      (fun (p : ExteriorPrime A) (x : CorrectionFactors.Coordinates) =>
        AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2)
      (fun x : CorrectionFactors.Coordinates =>
        ∏' p : ExteriorPrime A,
          AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2)
      CorrectionFactors.Omega :=
  hasProdLocallyUniformlyOn_of_forall_compact CorrectionFactors.isOpen_Omega
    (fun K hKO hK => raw_correctionProduct_uniformlyOn C U K hK hKO)

private theorem raw_correctionProduct_continuousOn
    (C : A.GeneralArithmeticContext σ η hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) :
    ContinuousOn
      (fun x : CorrectionFactors.Coordinates =>
        ∏' p : ExteriorPrime A,
          AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2)
      CorrectionFactors.Omega := by
  apply (raw_correctionProduct_locallyUniformlyOn C U).continuousOn
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro s
  exact continuousOn_finsetProd s fun p _ =>
    (raw_localCorrection_differentiableOn C U p).continuousOn

private theorem raw_correctionProduct_slice_differentiableOn
    (C : A.GeneralArithmeticContext σ η hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (e : ℂ → CorrectionFactors.Coordinates) (he : Differentiable ℂ e) :
    DifferentiableOn ℂ
      (fun t : ℂ => ∏' p : ExteriorPrime A,
        AllRowEuler.InitialSeparation.localCorrection C U p (e t).1 (e t).2.1 (e t).2.2)
      (e ⁻¹' CorrectionFactors.Omega) := by
  have hlim := (raw_correctionProduct_locallyUniformlyOn C U).comp e
    (fun t (ht : t ∈ e ⁻¹' CorrectionFactors.Omega) => ht) he.continuous.continuousOn
  apply hlim.differentiableOn
  · apply Filter.Eventually.of_forall
    intro s
    simpa only [Finset.prod_fn, Function.comp_apply] using
      (DifferentiableOn.finsetProd (u := s) fun p _ =>
        (raw_localCorrection_differentiableOn C U p).comp he.differentiableOn (fun _ ht => ht))
  · exact CorrectionFactors.isOpen_Omega.preimage he.continuous

private theorem raw_correctionProduct_differentiableOn_z
    (C : A.GeneralArithmeticContext σ η hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (ξ w : ℂ) :
    DifferentiableOn ℂ
      (fun z : ℂ => ∏' p : ExteriorPrime A,
        AllRowEuler.InitialSeparation.localCorrection C U p ξ w z)
      {z : ℂ | (ξ, w, z) ∈ CorrectionFactors.Omega} :=
  raw_correctionProduct_slice_differentiableOn C U (fun z => (ξ, w, z))
    ((differentiable_const ξ).prodMk ((differentiable_const w).prodMk differentiable_id))

private theorem raw_correctionProduct_uniform_subpower_bound
    (C : A.GeneralArithmeticContext σ η hS) (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧
      ∀ (U : AllRowEuler.InitialSeparation.RawFrequency A)
        (x : CorrectionFactors.Coordinates) (hx : x ∈ CorrectionFactors.Omega),
        ‖AllRowEuler.InitialSeparation.correctionProduct C U x.1 x.2.1 x.2.2‖ ≤
          Cε * (A.exteriorNorm U.ideal) ^ ε := by
  classical
  obtain ⟨M, hM, hg⟩ := CorrectionFactors.good_correction_uniform_bound
  obtain ⟨B, hB, hb⟩ := CorrectionFactors.bad_factor_uniform_estimate C
  obtain ⟨K, hK, hsmall⟩ := fixed_small_prime_subpower F A.cS B (1 / 4000) ε
    hB.le (by norm_num) hε
  let g : ExteriorPrime A → ℝ := fun p => M * (Q p) ^ (-(1 + 1 / 4000 : ℝ))
  have hg0 : ∀ p, 0 ≤ g p := by
    intro p
    exact mul_nonneg hM.le (Real.rpow_nonneg (by
      simp [Q, SArithmeticData.exteriorNorm, idealNorm]) _)
  have hgs : Summable g := by
    let e : ExteriorPrime A → NonzeroIdeal F :=
      fun p => ⟨p.val.asIdeal, p.val.ne_bot⟩
    have he : Function.Injective e := by
      intro p q hpq
      apply Subtype.ext
      apply IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
      exact congrArg Subtype.val hpq
    have hh := ((ideal_norm_rpow_summable F (1 + 1 / 4000) (by norm_num)).comp_injective he).mul_left M
    convert hh using 1
    rfl
  refine ⟨Real.exp (∑' p, g p) * K, mul_pos (Real.exp_pos _) hK, ?_⟩
  intro U x hx
  have hloc : ∀ p : ExteriorPrime A,
      ‖AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2‖ ≤
        Real.exp (g p) * (if (U.j p).val = 0 then 1 else
          1 + B * (Q p) ^ (-(1 / 4000 : ℝ))) := by
    intro p
    have hn (a : ℂ) : ‖a‖ ≤ ‖a - 1‖ + 1 := by
      simpa [norm_sub_rev, add_comm] using norm_le_insert 1 a
    by_cases hj : (U.j p).val = 0
    · have hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) :=
        raw_good_unit C U p hj
      simp only [AllRowEuler.InitialSeparation.localCorrection, hj, if_true, mul_one]
      exact (hn _).trans ((add_le_add_left
        (hg F A σ η hS C p U.u hu x hx) 1).trans (by
          simpa [g, add_comm] using Real.add_one_le_exp (g p)))
    · simp only [AllRowEuler.InitialSeparation.localCorrection, hj, if_false]
      have hm := (hn _).trans (add_le_add_left
        (hb p (U.j p) hj (AllRowEuler.InitialSeparation.RawFrequency.theta C U p) x hx) 1)
      apply (hm.trans_eq (add_comm _ _)).trans
      exact le_mul_of_one_le_left (by
        have hq : 0 ≤ Q p := by
          simp [Q, SArithmeticData.exteriorNorm, idealNorm]
        exact add_nonneg zero_le_one (mul_nonneg hB.le (Real.rpow_nonneg hq _)))
        (Real.one_le_exp_iff.mpr (hg0 p))
  have hfinite : ∀ s : Finset (ExteriorPrime A),
      ‖∏ p ∈ s, AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2‖ ≤
        (Real.exp (∑' p, g p) * K) * A.exteriorNorm U.ideal ^ ε := by
    intro s
    let t := s.filter (fun p => (U.j p).val ≠ 0)
    let b : Ideal (𝓞 F) → ℝ := fun p => 1 + B * idealNorm p ^ (-(1 / 4000 : ℝ))
    have hb1 : ∀ p, 1 ≤ b p := by
      intro p
      have hp : 0 ≤ idealNorm p := by unfold idealNorm; positivity
      dsimp [b]
      nlinarith [Real.rpow_nonneg hp (-(1 / 4000 : ℝ))]
    have hinj : Function.Injective (fun p : ExteriorPrime A => p.val.asIdeal) := by
      intro p q hpq
      exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective hpq)
    have ht : t.image (fun p => p.val.asIdeal) ⊆ idealPrimeSupport U.ideal.val := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hj := (Finset.mem_filter.mp hq).2
      simp only [AllRowEuler.InitialSeparation.RawFrequency.j, idealPrimeExponent] at hj
      simpa only [idealPrimeSupport, Multiset.mem_toFinset] using
        Multiset.count_ne_zero.mp hj
    have hbad : (∏ p ∈ s, if (U.j p).val = 0 then 1 else
        1 + B * (Q p) ^ (-(1 / 4000 : ℝ))) ≤
        K * A.exteriorNorm U.ideal ^ ε := by
      calc
        _ = ∏ p ∈ t, b p.val.asIdeal := by
          rw [Finset.prod_ite]
          simp [t, b, Q, primeIdeal, SArithmeticData.exteriorNorm]
        _ = ∏ p ∈ t.image (fun p => p.val.asIdeal), b p :=
          (Finset.prod_image (fun p _ q _ h => hinj h)).symm
        _ ≤ ∏ p ∈ idealPrimeSupport U.ideal.val, b p := by
          apply Finset.prod_le_prod_of_subset_of_one_le₀ ht
          · intro p _; exact zero_le_one.trans (hb1 p)
          · intro p _ _; exact hb1 p
        _ ≤ K * A.exteriorNorm U.ideal ^ ε := hsmall U.ideal
    calc
      _ ≤ ∏ p ∈ s, ‖AllRowEuler.InitialSeparation.localCorrection C U p x.1 x.2.1 x.2.2‖ :=
        Finset.norm_prod_le _ _
      _ ≤ ∏ p ∈ s, Real.exp (g p) * (if (U.j p).val = 0 then 1 else
          1 + B * (Q p) ^ (-(1 / 4000 : ℝ))) :=
        Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hloc p)
      _ = Real.exp (∑ p ∈ s, g p) * (∏ p ∈ s, if (U.j p).val = 0 then 1 else
          1 + B * (Q p) ^ (-(1 / 4000 : ℝ))) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      _ ≤ Real.exp (∑' p, g p) * (K * A.exteriorNorm U.ideal ^ ε) := by
        apply mul_le_mul
        · exact Real.exp_le_exp.mpr (hgs.sum_le_tsum s (fun p _ => hg0 p))
        · exact hbad
        · exact Finset.prod_nonneg (fun p _ => by
            split_ifs
            · norm_num
            · have hq : 0 ≤ Q p := by
                simp [Q, SArithmeticData.exteriorNorm, idealNorm]
              positivity)
        · exact (Real.exp_pos _).le
      _ = _ := by ring
  rw [AllRowEuler.InitialSeparation.correctionProduct]
  apply le_of_tendsto' (AllRowEuler.InitialSeparation.raw_correction_multipliable C U x hx).hasProd.norm
  intro s
  simpa only [norm_prod] using hfinite s

end Raw

section Actual

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem raw_generator_quotient_norm (R : PrincipalMellin.ActualRecipe S η)
    (U : AllRowEuler.InitialSeparation.RawFrequency R.A) :
    (FiniteTransform.exteriorNorm R.A.R.toSubring U.u : ℝ) = R.A.exteriorNorm U.ideal := by
  change (Nat.card (R.A.R ⧸ Ideal.span {U.u}) : ℝ) = _
  rw [U.generates.2, R.A.exteriorResidue_card]
  rfl

private theorem raw_minusL_inv_bound (R : PrincipalMellin.ActualRecipe S η)
    (U : AllRowEuler.InitialSeparation.RawFrequency R.A) (ξ : ℂ) (hξ : ξ.re = 4) :
    ‖(AllRowEuler.InitialSeparation.minusL R.σ R.target U ξ)⁻¹‖ ≤
      Real.exp ((3 / 2 : ℝ) * ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-(4 : ℝ))) := by
  have hlog : Complex.exp (HeckeLogProof.eulerLog
        (AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target U) ξ) =
      AllRowEuler.InitialSeparation.minusL R.σ R.target U ξ := by
    rw [HeckeLogProof.exp_eulerLog
      (AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target U)
      (AllRowEuler.InitialSeparation.raw_minus_isCoefficient (σ := R.σ) U) ξ
      (by rw [hξ]; norm_num)]
    rfl
  rw [← hlog, ← Complex.exp_neg, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h := HeckeLogProof.eulerLog_norm_le
    (AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target U)
    (AllRowEuler.InitialSeparation.raw_minus_isCoefficient (σ := R.σ) U) 4 (by norm_num) ξ
    (by rw [hξ])
  rw [Complex.neg_re]
  exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans h

private theorem actual_L_differentiableOn (R : PrincipalMellin.ActualRecipe S η) :
    DifferentiableOn ℂ R.L {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  apply R.continuation.L_holo.mul
  apply DifferentiableOn.fun_finsetProd
  intro v hv
  exact ((((differentiable_id.neg).mul_const
    (Real.log (idealNorm v.asIdeal) : ℂ)).cexp).const_mul
      (R.target v.asIdeal)).differentiableOn.const_sub 1

private theorem six_mul_mem (z : ℂ) (hz : 2 / 5 < z.re) :
    6 * z ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_re]; norm_num; linarith
  · intro h
    have h2 : (6 * z).re = 1 := by rw [h]; simp
    rw [Complex.mul_re] at h2; norm_num at h2
    linarith

private theorem actual_L_comp_continuousOn (R : PrincipalMellin.ActualRecipe S η) :
    ContinuousOn (fun z : ℂ => R.L (6 * z)) {z : ℂ | 2 / 5 < z.re} :=
  (actual_L_differentiableOn R).continuousOn.comp (by fun_prop) six_mul_mem

private theorem actual_L_comp_differentiableOn (R : PrincipalMellin.ActualRecipe S η) :
    DifferentiableOn ℂ (fun z : ℂ => R.L (6 * z)) {z : ℂ | 2 / 5 < z.re} :=
  (actual_L_differentiableOn R).comp (by fun_prop) six_mul_mem

variable (R : PrincipalMellin.ActualRecipe S η)
  (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
  (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
  (plus minus : Frequency R → ℂ → ℂ)

theorem actual_far_euler_inputs
    (hC : R.probe.correction = C.correction)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (hplus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (plus u) {s : ℂ | 0 < s.re})
    (hminus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (minus u) {s : ℂ | 0 < s.re})
    (hplusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      plus u s = AllRowEuler.InitialSeparation.plusL R.σ (U u) s)
    (hminusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s) :
    (∀ u : Frequency R, u ≠ principalFrequency R →
      ContinuousOn
        (fun p : ℝ × ℝ × ℂ => euler R C U plus minus u
          ((4 : ℂ) + (p.1 : ℂ) * Complex.I)
          ((4 : ℂ) + (p.2.1 : ℂ) * Complex.I) p.2.2)
        {p : ℝ × ℝ × ℂ | 2 / 5 < p.2.2.re}) ∧
    (∀ (u : Frequency R) (tξ tw : ℝ), u ≠ principalFrequency R →
      DifferentiableOn ℂ
        (fun z : ℂ => euler R C U plus minus u ((4 : ℂ) + (tξ : ℂ) * Complex.I)
          ((4 : ℂ) + (tw : ℂ) * Complex.I) z)
        {z : ℂ | 2 / 5 < z.re}) ∧
    (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ (u : Frequency R) (tξ tw : ℝ) (z : ℂ), u ≠ principalFrequency R →
        1 ≤ frequencyNorm R u → z.re ∈ Set.Icc 2 comparisonR₀ →
        ‖euler R C U plus minus u ((4 : ℂ) + (tξ : ℂ) * Complex.I)
          ((4 : ℂ) + (tw : ℂ) * Complex.I) z‖ ≤ A * (frequencyNorm R u) ^ ε) := by
  obtain ⟨hcont, hdiff⟩ := FarEulerBounds.actual_far_quotient_regularity
    R C U plus minus hplus hminus hminusSeries
    (actual_L_comp_continuousOn R) (actual_L_comp_differentiableOn R)
    (fun u => raw_correctionProduct_continuousOn C (U u))
    (fun u ξ w => raw_correctionProduct_differentiableOn_z C (U u) ξ w)
  refine ⟨hcont, hdiff, ?_⟩
  have hNorm : ∀ u : Frequency R,
      R.A.exteriorNorm (U u).ideal = frequencyNorm R u := by
    intro u
    rw [← raw_generator_quotient_norm R (U u), hU u]
    rfl
  obtain ⟨Bplus, hBplus, hplusBound⟩ :=
    FarEulerBounds.raw_plus_rightHalfPlane_bound R.A R.σ 4 (by norm_num)
  have hbound := FarEulerBounds.actual_far_quotient_subpower_bound
    R C U plus minus hNorm hplusSeries hminusSeries
    (PrincipalNumerator.rightHalfPlane_bound R 12 (by norm_num))
    ⟨Bplus, hBplus, fun V w hw => hplusBound V w (by rw [hw])⟩
    ⟨Real.exp ((3 / 2 : ℝ) * ∑' I : NonzeroIdeal F,
        (idealNorm I.val) ^ (-(4 : ℝ))), Real.exp_pos _, raw_minusL_inv_bound R⟩
    (raw_correctionProduct_uniform_subpower_bound C)
  intro ε hε
  obtain ⟨B, hB, hBbound⟩ := hbound ε hε
  refine ⟨B, hB, ?_⟩
  intro u tξ tw z hu hq hz
  exact hBbound u tξ tw z hz.1

end Actual

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation

end

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.ExceptionalZeros.PrimitiveDenominatorRectanglesAndDyadicCounts
section









section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem freqOrbit_injective (R : PrincipalMellin.ActualRecipe S η) :
    Function.Injective (fun u : Frequency R =>
      ProbeOrbitNormSum.orbitMk R.A u.val) := by
  intro u v huv
  have h := Quotient.exact huv
  obtain ⟨γ, heq⟩ := MulAction.orbitRel_apply.mp h
  obtain ⟨δ, hδ⟩ := γ.property
  let I : R.A.Exterior := ⟨⊤, top_ne_bot, by simp⟩
  let r := R.probe.coefficients.generator I
  have hr := (R.probe.coefficients.generates I).1
  let m : ThetaReflectionData.Row R.A :=
    ⟨u.val.val * r ^ 6, mul_ne_zero u.val.property (pow_ne_zero _ hr)⟩
  obtain ⟨x, hx, hxuniq⟩ := R.probe.frequencies.factorization m
  have hg : R.probe.allowed.generator I = ThetaReflectionData.rowUnit R.A ⟨r, hr⟩ := by
    apply Units.ext
    exact R.probe.sameGenerator I
  have hu : ∃ γ : R.A.U, ThetaReflectionData.rowUnit R.A m =
      ThetaReflectionData.rowUnit R.A u.val * R.probe.allowed.generator I ^ 6 *
        γ.val ^ 6 := by
    refine ⟨1, ?_⟩
    rw [hg]
    apply Units.ext
    simp [m, r, ThetaReflectionData.rowUnit]
  have hv : ∃ γ : R.A.U, ThetaReflectionData.rowUnit R.A m =
      ThetaReflectionData.rowUnit R.A v.val * R.probe.allowed.generator I ^ 6 *
        γ.val ^ 6 := by
    refine ⟨δ, ?_⟩
    rw [hg]
    have huu := congrArg (fun x : ThetaReflectionData.Row R.A => (x.val : F)) heq
    have hδF := congrArg (fun x : R.A.U => (x.val : F)) hδ
    apply Units.ext
    simp only [m, ThetaReflectionData.rowUnit, Units.val_mk0, map_mul, map_pow]
    change (u.val.val : F) * (r : F) ^ 6 = (v.val.val : F) * (r : F) ^ 6 * (δ.val : F) ^ 6
    change ((R.A.unitEquiv γ.val : R.A.R) : F) * (v.val.val : F) = (u.val.val : F) at huu
    have hcoe : ((R.A.unitEquiv γ.val : R.A.R) : F) = (γ.val.val : F) := by
      simp [SArithmeticData.unitEquiv, Set.unitEquivUnitsInteger]
    rw [hcoe, ← hδF] at huu
    change (δ.val : F) ^ 6 * (v.val.val : F) = (u.val.val : F) at huu
    rw [← huu]
    ring
  have he : (u, I) = (v, I) := (hxuniq _ hu).trans (hxuniq _ hv).symm
  exact congrArg Prod.fst he

private lemma freqOrbit_norm (R : PrincipalMellin.ActualRecipe S η) (u : Frequency R) :
    frequencyNorm R u =
      ProbeOrbitNormSum.orbitNorm R.A (ProbeOrbitNormSum.orbitMk R.A u.val) := by
  unfold frequencyNorm FiniteTransform.exteriorNorm ProbeOrbitNormSum.orbitNorm
  rw [ProbeOrbitNormSum.orbitIdeal_mk]
  change (Nat.card (R.A.R ⧸ Ideal.span {u.val.val}) : ℝ) =
    R.A.exteriorNorm (ProbeOrbitNormSum.principalExterior R.A u.val)
  rw [(ProbeOrbitNormSum.principalExterior_generates R.A u.val).2, R.A.exteriorResidue_card]
  rfl

private lemma one_le_frequencyNorm (R : PrincipalMellin.ActualRecipe S η)
    (u : Frequency R) : 1 ≤ frequencyNorm R u := by
  rw [freqOrbit_norm R u]
  exact idealNorm_ge_one _
    (ProbeOrbitNormSum.orbitIdeal R.A (ProbeOrbitNormSum.orbitMk R.A u.val)).property.1

private lemma freq_count_linear (R : PrincipalMellin.ActualRecipe S η) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
      {u : Frequency R | frequencyNorm R u ≤ X}.Finite ∧
      (Set.ncard {u : Frequency R | frequencyNorm R u ≤ X} : ℝ) ≤ K * X := by
  obtain ⟨C, hC0, hCcount⟩ := ProbeExteriorIdealCount.ideal_count_linear (F := F) R.A.cS
  refine ⟨(Nat.card R.A.UnitQuotient : ℝ) * C + 1, by positivity, ?_⟩
  intro X hX
  obtain ⟨hBfin, hBcard⟩ := hCcount X hX
  have hBfin' : {I : R.A.Exterior | R.A.exteriorNorm I ≤ X}.Finite := hBfin
  have hfiber : ∀ I : R.A.Exterior,
      {o : ProbeOrbitNormSum.Orbit R.A | ProbeOrbitNormSum.orbitIdeal R.A o = I}.Finite ∧
      Nat.card {o : ProbeOrbitNormSum.Orbit R.A //
        ProbeOrbitNormSum.orbitIdeal R.A o = I} ≤ Nat.card R.A.UnitQuotient := by
    intro I
    refine ⟨ProbeOrbitNormSum.idealFiber_finite R.A I, ?_⟩
    rw [ProbeOrbitNormSum.idealFiber_card R.A R.classKilled I]
  obtain ⟨hprefin, hprecard⟩ := ProbeExteriorPrincipalIdealFibers.finite_preimage_card_bound
    (ProbeOrbitNormSum.orbitIdeal R.A) (Nat.card R.A.UnitQuotient) hfiber
    {I : R.A.Exterior | R.A.exteriorNorm I ≤ X} hBfin'
  have ht : {o : ProbeOrbitNormSum.Orbit R.A |
      ProbeOrbitNormSum.orbitNorm R.A o ≤ X}.Finite := hprefin
  have hprecard' : Nat.card {o : ProbeOrbitNormSum.Orbit R.A //
      ProbeOrbitNormSum.orbitNorm R.A o ≤ X} ≤
      Nat.card R.A.UnitQuotient * Set.ncard {I : R.A.Exterior |
        R.A.exteriorNorm I ≤ X} := hprecard
  have hpfin : ((fun u : Frequency R => ProbeOrbitNormSum.orbitMk R.A u.val) ⁻¹'
      {o : ProbeOrbitNormSum.Orbit R.A | ProbeOrbitNormSum.orbitNorm R.A o ≤ X}).Finite :=
    ht.preimage (fun a _ b _ hab => freqOrbit_injective R hab)
  have hfin : {u : Frequency R | frequencyNorm R u ≤ X}.Finite := by
    refine hpfin.subset ?_
    intro u hu
    rw [Set.mem_setOf_eq] at hu
    show ProbeOrbitNormSum.orbitNorm R.A (ProbeOrbitNormSum.orbitMk R.A u.val) ≤ X
    rw [← freqOrbit_norm R u]
    exact hu
  refine ⟨hfin, ?_⟩
  have hinj := Set.ncard_le_ncard_of_injOn
    (fun u : Frequency R => ProbeOrbitNormSum.orbitMk R.A u.val)
    (fun u (hu : u ∈ {u : Frequency R | frequencyNorm R u ≤ X}) => by
      show ProbeOrbitNormSum.orbitNorm R.A (ProbeOrbitNormSum.orbitMk R.A u.val) ≤ X
      rw [← freqOrbit_norm R u]
      exact hu)
    (fun a _ b _ h => freqOrbit_injective R h) ht
  have hnat : Nat.card {o : ProbeOrbitNormSum.Orbit R.A //
      ProbeOrbitNormSum.orbitNorm R.A o ≤ X} =
      Set.ncard {o : ProbeOrbitNormSum.Orbit R.A |
        ProbeOrbitNormSum.orbitNorm R.A o ≤ X} := Nat.card_coe_set_eq {o : ProbeOrbitNormSum.Orbit R.A | ProbeOrbitNormSum.orbitNorm R.A o ≤ X}
  have hBcard' : (Set.ncard {I : R.A.Exterior | R.A.exteriorNorm I ≤ X} : ℝ) ≤ C * X := by
    rw [← Nat.card_coe_set_eq]
    exact hBcard
  rw [hnat] at hprecard'
  calc
    (Set.ncard {u : Frequency R | frequencyNorm R u ≤ X} : ℝ)
        ≤ (Set.ncard {o : ProbeOrbitNormSum.Orbit R.A |
            ProbeOrbitNormSum.orbitNorm R.A o ≤ X} : ℝ) := by
          exact_mod_cast hinj
    _ ≤ (Nat.card R.A.UnitQuotient : ℝ) *
          (Set.ncard {I : R.A.Exterior | R.A.exteriorNorm I ≤ X} : ℝ) := by
          exact_mod_cast hprecard'
    _ ≤ (Nat.card R.A.UnitQuotient : ℝ) * (C * X) :=
          mul_le_mul_of_nonneg_left hBcard' (Nat.cast_nonneg _)
    _ ≤ ((Nat.card R.A.UnitQuotient : ℝ) * C + 1) * X := by
          nlinarith [hC0, Nat.cast_nonneg (α := ℝ) (Nat.card R.A.UnitQuotient), hX]

theorem actual_complete_frequency_dyads
    (R : PrincipalMellin.ActualRecipe S η) :
    ∃ (K : ℝ) (D : ℕ → Finset (Frequency R)),
      0 < K ∧
      (∀ j : ℕ, comparisonFrequencyDyad (frequencyNorm R) (principalFrequency R) K
        ((2 : ℝ) ^ j) (D j)) ∧
      (∀ u : Frequency R, u ≠ principalFrequency R → ∃ j : ℕ, u ∈ D j) := by
  obtain ⟨K₀, hK₀, hcount⟩ := freq_count_linear R
  have hpow : ∀ j : ℕ, 1 ≤ (2 : ℝ) ^ (j + 1) := fun j => one_le_pow₀ (by norm_num)
  have hfin : ∀ j : ℕ, {u : Frequency R | frequencyNorm R u < (2 : ℝ) ^ (j + 1)}.Finite :=
    fun j => ((hcount _ (hpow j)).1).subset (fun _ hu => le_of_lt (Set.mem_setOf_eq.mp hu))
  let D : ℕ → Finset (Frequency R) := fun j =>
    (hfin j).toFinset.filter
      (fun u => u ≠ principalFrequency R ∧ (2 : ℝ) ^ j ≤ frequencyNorm R u)
  have hmem : ∀ (j : ℕ) (u : Frequency R), u ∈ D j ↔
      frequencyNorm R u < (2 : ℝ) ^ (j + 1) ∧ u ≠ principalFrequency R ∧
        (2 : ℝ) ^ j ≤ frequencyNorm R u := by
    intro j u
    simp only [D, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have hDcard : ∀ j : ℕ, ((D j).card : ℝ) ≤ (2 * K₀) * (2 : ℝ) ^ j := by
    intro j
    have hpow_eq : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
    have hcard_le : (D j).card ≤ (hfin j).toFinset.card := Finset.card_filter_le _ _
    have hto : ((hfin j).toFinset.card : ℝ) =
        (Set.ncard {u : Frequency R | frequencyNorm R u < (2 : ℝ) ^ (j + 1)} : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ (hfin j)]
    have hsub : {u : Frequency R | frequencyNorm R u < (2 : ℝ) ^ (j + 1)} ⊆
        {u : Frequency R | frequencyNorm R u ≤ (2 : ℝ) ^ (j + 1)} :=
      fun _ hu => le_of_lt (Set.mem_setOf_eq.mp hu)
    have hle : (Set.ncard {u : Frequency R |
        frequencyNorm R u < (2 : ℝ) ^ (j + 1)} : ℝ) ≤ K₀ * (2 : ℝ) ^ (j + 1) :=
      (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (hcount _ (hpow j)).1)).trans
        (hcount _ (hpow j)).2
    calc ((D j).card : ℝ) ≤ ((hfin j).toFinset.card : ℝ) := by exact_mod_cast hcard_le
      _ = (Set.ncard {u : Frequency R |
            frequencyNorm R u < (2 : ℝ) ^ (j + 1)} : ℝ) := hto
      _ ≤ K₀ * (2 : ℝ) ^ (j + 1) := hle
      _ = (2 * K₀) * (2 : ℝ) ^ j := by rw [hpow_eq]; ring
  refine ⟨2 * K₀, D, by positivity, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_⟩
    · intro u hu
      have hu' := (hmem j u).mp hu
      refine ⟨hu'.2.1, hu'.2.2, ?_⟩
      have hpow_eq : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
      rw [← hpow_eq]
      exact hu'.1
    · exact hDcard j
  · intro u hu
    have hq1 : 1 ≤ frequencyNorm R u := one_le_frequencyNorm R u
    have hex : ∃ n : ℕ, frequencyNorm R u < (2 : ℝ) ^ n :=
      ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually
        (Filter.eventually_gt_atTop (frequencyNorm R u))).exists
    let n := Nat.find hex
    have hn : frequencyNorm R u < (2 : ℝ) ^ n := Nat.find_spec hex
    have hnmin : ∀ m < n, ¬ frequencyNorm R u < (2 : ℝ) ^ m :=
      fun m hm => Nat.find_min hex hm
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h] at hn
        simp only [pow_zero] at hn
        linarith
      · exact h
    have hle : (2 : ℝ) ^ (n - 1) ≤ frequencyNorm R u := by
      exact not_lt.mp (hnmin (n - 1) (Nat.sub_lt hnpos (by norm_num)))
    refine ⟨n - 1, (hmem (n - 1) u).mpr ⟨?_, hu, hle⟩⟩
    rw [Nat.sub_add_cancel hnpos]
    exact hn

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.DenominatorRectangle
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]

theorem deleted_exterior_zero_iff_primitive
    (A : SArithmeticData F) (ν : Detector.PrimitiveFrequencyCharacter F)
    (D : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hD : D.Finite)
    (hSD : (A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ⊆ D)
    (a : A.Exterior → ℂ)
    (ha : ∀ I : A.Exterior,
      a I = Detector.deletedPrimitiveIdealCoefficient F ν D I.val)
    (H : NonprincipalRayHeckeData F ν.conductor ν.character)
    (l : ℂ → ℂ) (hl : DifferentiableOn ℂ l {s : ℂ | 0 < s.re})
    (hseries : ∀ s : ℂ, 1 < s.re →
      l s = InitialSeparatedEuler.dirichletSeries a s)
    (s : ℂ) (hs : 0 < s.re) :
    l s = 0 ↔ H.L s = 0 := by
  classical
  have hmaskne : Detector.finiteEulerDeletionMask F D
      (fun v => ν.character v.asIdeal) s ≠ 0 := by
    letI := hD.fintype
    rw [Detector.finiteEulerDeletionMask, finprod_eq_prod_of_fintype]
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact (Detector.finite_euler_local_factor_nonzero F s.re hs v.val
      (ν.character v.val.asIdeal) s
      (RayUnitary.ray_character_norm_le_one F ν.conductor ν.conductor_ne_zero
        ν.character v.val.asIdeal) le_rfl).2.2
  have heq : l s = H.L s * Detector.finiteEulerDeletionMask F D
      (fun v => ν.character v.asIdeal) s := by
    let T : Set ℂ := {s : ℂ | 0 < s.re}
    have hT : IsOpen T := isOpen_lt continuous_const Complex.continuous_re
    have hLmero : MeromorphicOn H.L T := (H.L_holo.analyticOnNhd hT).meromorphicOn
    obtain ⟨hmaskdiff, -, hBs⟩ :=
      Detector.deleted_primitive_L_continuation F ν D hD T H.L hLmero H.series
    let g : ℂ → ℂ := fun z => H.L z *
      Detector.finiteEulerDeletionMask F D (fun v => ν.character v.asIdeal) z
    have hg : AnalyticOnNhd ℂ g T :=
      (H.L_holo.mul (hmaskdiff.differentiableOn.mono (Set.subset_univ T))).analyticOnNhd hT
    have hl' : AnalyticOnNhd ℂ l T := hl.analyticOnNhd hT
    have hpoint : ∀ z : ℂ, 1 < z.re → l z = g z := by
      intro z hz
      have hdir : InitialSeparatedEuler.dirichletSeries a z =
          ∑' I : Ideal (𝓞 F), Detector.deletedPrimitiveIdealCoefficient F ν D I *
            (Ideal.absNorm I : ℂ) ^ (-z) := by
        have hzero : ∀ I : Ideal (𝓞 F), ¬ (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) →
            Detector.deletedPrimitiveIdealCoefficient F ν D I *
              (Ideal.absNorm I : ℂ) ^ (-z) = 0 := by
          intro I hn
          have hc0 : Detector.deletedPrimitiveIdealCoefficient F ν D I = 0 := by
            by_cases hbot : I = ⊥
            · subst hbot
              simp only [Detector.deletedPrimitiveIdealCoefficient]
              by_cases hex : ∃ v ∈ D, (⊥ : Ideal (𝓞 F)) ≤ v.asIdeal
              · simp [hex]
              · simp only [hex, if_false]
                exact (ν.character.eq_zero_iff' ⊥).mpr (Or.inl rfl)
            · have hsup : I ⊔ A.cS ≠ ⊤ := fun h => hn ⟨hbot, h⟩
              have hex : ∃ v ∈ D, I ≤ v.asIdeal := by
                have hA : ¬ ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
                    v ∈ A.Sf → I ⊔ v.asIdeal = ⊤ := by
                  intro hall
                  exact hsup ((SArithmeticData.exterior_iff A ⟨I, hbot⟩).mpr hall)
                push Not at hA
                obtain ⟨v, hvS, hvv⟩ := hA
                have heqv : v.asIdeal = I ⊔ v.asIdeal :=
                  v.isMaximal.eq_of_le hvv le_sup_right
                exact ⟨v, hSD (by simpa using hvS), le_sup_left.trans heqv.symm.le⟩
              simp only [Detector.deletedPrimitiveIdealCoefficient]
              simp [hex]
          rw [hc0, zero_mul]
        have hsupp : Function.support (fun I : Ideal (𝓞 F) =>
            Detector.deletedPrimitiveIdealCoefficient F ν D I *
              (Ideal.absNorm I : ℂ) ^ (-z)) ⊆
            {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ A.cS = ⊤} := by
          intro I hI
          by_contra hn
          exact hI (hzero I hn)
        rw [InitialSeparatedEuler.dirichletSeries]
        rw [← tsum_subtype_eq_of_support_subset hsupp]
        apply tsum_congr
        intro I
        simp only [ExteriorIdealEuler.summand]
        rw [ha I]
      rw [hseries z hz, hdir, (hBs z hz).tsum_eq]
    have hEqOn : Set.EqOn l g T :=
      hl'.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 0).isPreconnected
        (z₀ := (2 : ℂ)) (by norm_num [T])
        (by
          filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
            (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with z hz
          exact hpoint z hz)
    have h := hEqOn (by simpa [T] using hs)
    simpa [g] using h
  rw [heq]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_right hmaskne
  · intro h
    rw [h, zero_mul]

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.DenominatorRectangle

end

section
namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.DenominatorRectangle.Dictionary
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private lemma coprime_conductor_cofinite (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v.asIdeal ⊔ m = ⊤ := by
  apply Filter.eventually_cofinite.mpr
  apply (Ideal.finite_factors hm).subset
  intro v hv
  simp only [Set.mem_setOf_eq] at hv ⊢
  apply Ideal.dvd_iff_le.mpr
  have hvmax : v.asIdeal.IsMaximal := v.isMaximal
  exact (hvmax.eq_of_le hv (show v.asIdeal ≤ v.asIdeal ⊔ m from le_sup_left)).symm ▸
    (show m ≤ v.asIdeal ⊔ m from le_sup_right)

theorem exact_coefficients_cofinite_denominator
    (R : PrincipalMellin.ActualRecipe S η)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (ν : Frequency R → Detector.PrimitiveFrequencyCharacter F)
    (hfinite : ∀ u : Frequency R, (RawHeckeRows.rawDeletionSet (U u)).Finite)
    (hcoeff : ∀ (u : Frequency R) (I : R.A.Exterior),
      AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u) I =
        Detector.deletedPrimitiveIdealCoefficient F (ν u)
          (RawHeckeRows.rawDeletionSet (U u)) I.val)
    (W : Detector.FrequencyRepresentatives F
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))))
    (e : Frequency R ≃ W.carrier)
    (he : ∀ u : Frequency R, (e u).val = ThetaReflectionData.rowUnit R.A u.val)
    (τ : Detector.PrimitiveFrequencyCharacter F)
    (hτ : ∀ I : R.A.Exterior, R.target I.val = τ.character I.val)
    (K : Detector.KummerFrequencyFamily F R.A.zeta12 R.σ
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) W)
    (T : Detector.TwistedFrequencyFamily F R.A.zeta12 R.σ
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) W K τ)
    (u : Frequency R) :
    ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      (ν u).character v.asIdeal = (T.denominator (e u)).character v.asIdeal := by
  classical
  have hunit : (e u).val =
      Units.mk0 ((U u).u : F) (by exact_mod_cast (U u).generates.1) := by
    rw [he u]
    apply Units.ext
    change (u.val.val : F) = ((U u).u : F)
    rw [hU]
  have hK : Detector.IsKummerFrequencyCharacter F R.A.zeta12 R.σ
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
      (Units.mk0 ((U u).u : F) (by exact_mod_cast (U u).generates.1))
      (K.numerator (e u)) := by
    rw [← hunit]
    exact K.kummer (e u)
  obtain ⟨hχsupp, hχprime⟩ :=
    MinusArithmetic.source_kummer_raw_prime_values R.A R.σ (U u) (K.numerator (e u)) hK
  have hfin : ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v ∉ RawHeckeRows.rawDeletionSet (U u) := by
    rw [Filter.eventually_cofinite]
    simpa using hfinite u
  have hcop : ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.asIdeal ⊔ (τ.conductor * (K.numerator (e u)).conductor *
        (T.denominator (e u)).conductor) = ⊤ :=
    coprime_conductor_cofinite _
      (mul_ne_zero (mul_ne_zero τ.conductor_ne_zero (K.numerator (e u)).conductor_ne_zero)
        (T.denominator (e u)).conductor_ne_zero)
  filter_upwards [hfin, hcop] with v hvD hvc
  have hvSf : v ∉ (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :=
    fun h => hvD (Or.inl h)
  have hnotle : ¬ (U u).ideal.val ≤ v.asIdeal := fun h => hvD (Or.inr h)
  have hExterior : v.asIdeal ⊔ R.A.cS = ⊤ := by
    rw [R.A.exterior_iff ⟨v.asIdeal, v.ne_bot⟩]
    intro w hw
    exact v.isMaximal.coprime_of_ne w.isMaximal
      (fun h => hvSf ((HeightOneSpectrum.asIdeal_injective h).symm ▸ hw))
  let I : R.A.Exterior := LocalFiniteSums.primeIdeal ⟨v, hExterior⟩
  have hdel : Detector.deletedPrimitiveIdealCoefficient F (ν u)
      (RawHeckeRows.rawDeletionSet (U u)) I.val = (ν u).character I.val := by
    unfold Detector.deletedPrimitiveIdealCoefficient
    rw [if_neg]
    rintro ⟨w, hw, hvw⟩
    have he : v = w :=
      HeightOneSpectrum.asIdeal_injective (v.isMaximal.eq_of_le w.isPrime.ne_top hvw)
    exact hvD (he.symm ▸ hw)
  have hplus : AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ (U u) I =
      (K.numerator (e u)).character I.val := by
    have h := hχprime ⟨v, hExterior⟩
    rw [if_neg hnotle] at h
    exact h
  have htwist := (T.induces (e u)) I.val v.ne_bot hvc
  calc (ν u).character v.asIdeal
      = (ν u).character I.val := rfl
    _ = Detector.deletedPrimitiveIdealCoefficient F (ν u)
          (RawHeckeRows.rawDeletionSet (U u)) I.val := hdel.symm
    _ = AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u) I :=
        (hcoeff u I).symm
    _ = R.target I.val * star (AllRowEuler.InitialSeparation.plusExteriorCoefficient
          R.σ (U u) I) := rfl
    _ = R.target I.val * star ((K.numerator (e u)).character I.val) := by rw [hplus]
    _ = τ.character I.val * star ((K.numerator (e u)).character I.val) := by rw [hτ I]
    _ = (T.denominator (e u)).character I.val := htwist.symm
    _ = (T.denominator (e u)).character v.asIdeal := rfl

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.DenominatorRectangle.Dictionary

end

section
namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.DenominatorRectangle.Dictionary
open scoped Classical

theorem filtered_card_le_finite_cover {α β : Type*} (e : α ↪ β)
    (C : Finset α) (P : α → Prop) (E : Set β) (hE : E.Finite)
    (hcover : ∀ u ∈ C, P u → e u ∈ E) :
    (C.filter P).card ≤ E.ncard := by
  have hs : ↑((C.filter P).map e) ⊆ E := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    exact hcover u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
  have hh := Set.ncard_le_ncard hs hE
  simpa only [Set.ncard_coe_finset, Finset.card_map] using hh

end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.DenominatorRectangle.Dictionary

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]

theorem deleted_exterior_continuation_eq_hecke_mask
    (A : SArithmeticData F) (ν : Detector.PrimitiveFrequencyCharacter F)
    (D : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hD : D.Finite)
    (hSD : (A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ⊆ D)
    (a : A.Exterior → ℂ)
    (ha : ∀ I : A.Exterior, a I = Detector.deletedPrimitiveIdealCoefficient F ν D I.val)
    (H : NonprincipalRayHeckeData F ν.conductor ν.character)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f {s : ℂ | 0 < s.re})
    (hseries : ∀ s : ℂ, 1 < s.re → f s = InitialSeparatedEuler.dirichletSeries a s) :
    ∀ s : ℂ, 0 < s.re →
      f s = H.L s * Detector.finiteEulerDeletionMask F D
        (fun v => ν.character v.asIdeal) s := by
  classical
  let T : Set ℂ := {s : ℂ | 0 < s.re}
  have hT : IsOpen T := isOpen_lt continuous_const Complex.continuous_re
  have hLmero : MeromorphicOn H.L T := (H.L_holo.analyticOnNhd hT).meromorphicOn
  obtain ⟨hmaskdiff, -, hBs⟩ :=
    Detector.deleted_primitive_L_continuation F ν D hD T H.L hLmero H.series
  let g : ℂ → ℂ := fun s => H.L s *
    Detector.finiteEulerDeletionMask F D (fun v => ν.character v.asIdeal) s
  have hg : AnalyticOnNhd ℂ g T :=
    (H.L_holo.mul (hmaskdiff.differentiableOn.mono (Set.subset_univ T))).analyticOnNhd hT
  have hf' : AnalyticOnNhd ℂ f T := hf.analyticOnNhd hT
  have heq : ∀ s : ℂ, 1 < s.re → f s = g s := by
    intro s hs
    have hdir : InitialSeparatedEuler.dirichletSeries a s =
        ∑' I : Ideal (𝓞 F), Detector.deletedPrimitiveIdealCoefficient F ν D I *
          (Ideal.absNorm I : ℂ) ^ (-s) := by
      have hzero : ∀ I : Ideal (𝓞 F), ¬ (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) →
          Detector.deletedPrimitiveIdealCoefficient F ν D I *
            (Ideal.absNorm I : ℂ) ^ (-s) = 0 := by
        intro I hn
        have hc : Detector.deletedPrimitiveIdealCoefficient F ν D I = 0 := by
          by_cases hbot : I = ⊥
          · subst hbot
            simp only [Detector.deletedPrimitiveIdealCoefficient]
            by_cases hex : ∃ v ∈ D, (⊥ : Ideal (𝓞 F)) ≤ v.asIdeal
            · simp [hex]
            · simp only [hex, if_false]
              exact (ν.character.eq_zero_iff' ⊥).mpr (Or.inl rfl)
          · have hsup : I ⊔ A.cS ≠ ⊤ := fun h => hn ⟨hbot, h⟩
            have hex : ∃ v ∈ D, I ≤ v.asIdeal := by
              have hA : ¬ ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
                  v ∈ A.Sf → I ⊔ v.asIdeal = ⊤ := by
                intro hall
                exact hsup ((SArithmeticData.exterior_iff A ⟨I, hbot⟩).mpr hall)
              push Not at hA
              obtain ⟨v, hvS, hvv⟩ := hA
              have heq : v.asIdeal = I ⊔ v.asIdeal :=
                v.isMaximal.eq_of_le hvv le_sup_right
              exact ⟨v, hSD (by simpa using hvS), le_sup_left.trans heq.symm.le⟩
            simp only [Detector.deletedPrimitiveIdealCoefficient]
            simp [hex]
        rw [hc, zero_mul]
      have hsupp : Function.support (fun I : Ideal (𝓞 F) =>
          Detector.deletedPrimitiveIdealCoefficient F ν D I *
            (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
          {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ A.cS = ⊤} := by
        intro I hI
        by_contra hn
        exact hI (hzero I hn)
      rw [InitialSeparatedEuler.dirichletSeries]
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      apply tsum_congr
      intro I
      simp only [ExteriorIdealEuler.summand]
      rw [ha I]
    rw [hseries s hs, hdir, (hBs s hs).tsum_eq]
  have hEqOn : Set.EqOn f g T :=
    hf'.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 0).isPreconnected
      (z₀ := (2 : ℂ)) (by norm_num [T])
      (by
        filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
          (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs
        exact heq s hs)
  intro s hs
  have h := hEqOn (by simpa [T] using hs)
  simpa [g] using h

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

 def rawValuationIdeal (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ A.Sf) : Ideal A.R where
  carrier := {r | v.valuation F (r : F) < 1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change v.valuation F ((x : F) + (y : F)) < 1
    exact (ValuationClass.map_add_le_max _ _ _).trans_lt (max_lt hx hy)
  smul_mem' := by
    intro x y hy
    change v.valuation F ((x : F) * (y : F)) < 1
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (x.property v hv) zero_le).trans_lt (by simpa using hy)

private lemma raw_support_valuation {A : SArithmeticData F}
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) (h : U.ideal.val ≤ v.asIdeal) :
    v.valuation F (U.u : F) < 1 := by
  have hm : A.extendIdeal U.ideal ≤ rawValuationIdeal A v hv := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change v.valuation F (algebraMap (𝓞 F) F a) < 1
    exact (v.valuation_lt_one_iff_mem (K := F) a).mpr (h ha)
  apply hm
  rw [← U.generates.2]
  exact Ideal.mem_span_singleton_self _

theorem actual_raw_deletion_mask_linear_bound
    (R : PrincipalMellin.ActualRecipe S η) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Frequency R) (U : AllRowEuler.InitialSeparation.RawFrequency R.A),
        U.u = u.val.val →
        ∀ (b : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℂ),
          (∀ v ∈ RawHeckeRows.rawDeletionSet U, ‖b v‖ ≤ 1) →
          ∀ s : ℂ, a ≤ s.re →
            ‖Detector.finiteEulerDeletionMask F (RawHeckeRows.rawDeletionSet U) b s‖ ≤
              C * frequencyNorm R u := by
  obtain ⟨C, hC, hbound⟩ := Detector.frequency_finite_euler_masks_subpower F
    (R.A.Sf : Set (HeightOneSpectrum (𝓞 F))) R.A.Sf.finite_toSet a 1 ha one_pos
  refine ⟨C, hC, ?_⟩
  intro u U hU b hb s hs
  have hsub : RawHeckeRows.rawDeletionSet U ⊆
      (R.A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∪
        Detector.exteriorFrequencyPrimeSupport F
          (R.A.Sf : Set (HeightOneSpectrum (𝓞 F))) U.u := by
    intro v hv
    simp only [RawHeckeRows.rawDeletionSet, Set.mem_union, Set.mem_setOf_eq] at hv
    rcases hv with hvS | hvI
    · exact Or.inl hvS
    · by_cases hvS : v ∈ R.A.Sf
      · exact Or.inl hvS
      · exact Or.inr ⟨hvS, raw_support_valuation U v hvS hvI⟩
  have hb' := (hbound U.u U.generates.1).2.2 (RawHeckeRows.rawDeletionSet U) hsub
    b s hb hs
  rw [Real.rpow_one] at hb'
  calc ‖Detector.finiteEulerDeletionMask F (RawHeckeRows.rawDeletionSet U) b s‖
      ≤ C * (Detector.frequencyNorm F
          (R.A.Sf : Set (HeightOneSpectrum (𝓞 F))) U.u : ℝ) := hb'.2.1
    _ = C * frequencyNorm R u := by rw [hU]; rfl

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.DenominatorRectangle
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem primitive_denominator_rectangle_zero_count
    (R : PrincipalMellin.ActualRecipe S η)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (ν : Frequency R → Detector.PrimitiveFrequencyCharacter F)
    (hfinite : ∀ u : Frequency R, (RawHeckeRows.rawDeletionSet (U u)).Finite)
    (hcoeff : ∀ (u : Frequency R) (I : R.A.Exterior),
      AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u) I =
        Detector.deletedPrimitiveIdealCoefficient F (ν u)
          (RawHeckeRows.rawDeletionSet (U u)) I.val)
    (hnp : ∀ u : Frequency R, u ≠ principalFrequency R →
      ¬ (ν u).character.IsPrincipal) :
    ∃ ρ B Uexc : ℝ, 0 < ρ ∧ ρ < 1 / 10 ∧ 0 < B ∧ 1 ≤ Uexc ∧
      ∀ (V : ℝ) (C : Finset (Frequency R)), Uexc ≤ V →
        (∀ u ∈ C, u ≠ principalFrequency R ∧
          V ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * V) →
        ((C.filter (fun u =>
          ∃ H : NonprincipalRayHeckeData F (ν u).conductor (ν u).character,
            ∃ s : ℂ, 249 / 250 ≤ s.re ∧ |s.im| ≤ 4 * V ^ ρ ∧ H.L s = 0)).card : ℝ) ≤
          B * V ^ (1 / 2 : ℝ) := by
  letI : IsPrincipalIdealRing R.A.R :=
    R.A.principalIdealRing_of_classGroup_subsingleton R.classKilled
  letI : NumberField.IsTotallyComplex F := primitive12_totallyComplex F R.A.zeta12 R.A.primitive_zeta12
  have hSix : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 →
        v ∈ (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) := by
    intro v hv
    by_contra h
    exact hv (ArithmeticContext.actual_outside_norm_coprime_six R.A v h)
  obtain ⟨W, e, he, hSnorm⟩ := MinusArithmetic.actual_detector_frequency_representatives R
  have hnorm (u : Frequency R) : frequencyNorm R u =
      (Detector.frequencyNorm F _ (Detector.frequencySInteger F _ W (e u)) : ℝ) :=
    (hSnorm u).symm
  obtain ⟨τ, hτS, hτExterior, _⟩ := MinusArithmetic.target_primitive_inducer R
  have hτ (I : R.A.Exterior) : R.target I.val = τ.character I.val := (hτExterior I).symm
  obtain ⟨K⟩ := Detector.kummer_frequency_family_exists F R.A.zeta12 R.A.primitive_zeta12
    R.σ _ R.A.Sf.finite_toSet hSix W
  obtain ⟨T⟩ := Detector.twisted_frequency_family_exists F R.A.zeta12 R.A.primitive_zeta12
    R.σ _ R.A.Sf.finite_toSet hSix W K τ
  have hν : ∀ u : Frequency R, ν u = T.denominator (e u) := by
    intro u
    apply MinusArithmetic.primitive_inducers_eq_of_cofinite_prime_values
    exact Dictionary.exact_coefficients_cofinite_denominator R U hU ν hfinite hcoeff
      W e he τ hτ K T u
  obtain ⟨ρ, X₀, B, hρ, hρsmall, hX₀, hB, hcount⟩ :=
    Detector.frequency_dyad_exceptional_count F R.A.zeta12 R.A.primitive_zeta12
      R.σ _ R.A.Sf.finite_toSet hSix τ hτS
  refine ⟨ρ, B, X₀, hρ, hρsmall, hB, by linarith, ?_⟩
  intro V C hV hC
  obtain ⟨E, hEsub, hEfin, hEcount, _, hzero⟩ := hcount W K T V hV
  have hdyad : ∀ u ∈ C, e u ∈ Detector.frequencyDyad F _ W V := by
    intro u hu
    change V ≤ (Detector.frequencyNorm F _ (Detector.frequencySInteger F _ W (e u)) : ℝ) ∧
      (Detector.frequencyNorm F _ (Detector.frequencySInteger F _ W (e u)) : ℝ) < 2 * V
    rw [← hnorm]
    exact ⟨(hC u hu).2.1, (hC u hu).2.2⟩
  have hcard := Dictionary.filtered_card_le_finite_cover e.toEmbedding C
    (fun u => ∃ H : NonprincipalRayHeckeData F (ν u).conductor (ν u).character,
      ∃ s : ℂ, 249 / 250 ≤ s.re ∧ |s.im| ≤ 4 * V ^ ρ ∧ H.L s = 0)
    E hEfin (by
      intro u hu hz
      apply hzero (e u) (hdyad u hu)
      · rw [← hν u]
        exact hnp u (hC u hu).1
      · rw [← hν u]
        exact hz)
  exact (show ((C.filter (fun u =>
    ∃ H : NonprincipalRayHeckeData F (ν u).conductor (ν u).character,
      ∃ s : ℂ, 249 / 250 ≤ s.re ∧ |s.im| ≤ 4 * V ^ ρ ∧ H.L s = 0)).card : ℝ) ≤
      (E.ncard : ℝ) from by exact_mod_cast hcard).trans hEcount

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.DenominatorRectangle

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def actualDenominatorGood
    (R : PrincipalMellin.ActualRecipe S η)
    (minus : Frequency R → ℂ → ℂ) (ρ V : ℝ) (u : Frequency R) : Prop :=
  u ≠ principalFrequency R ∧
    ∀ ξ : ℂ, 249 / 250 ≤ ξ.re → |ξ.im| ≤ 4 * V ^ ρ → minus u ξ ≠ 0

theorem actual_denominator_rectangle_exceptional_count
    (R : PrincipalMellin.ActualRecipe S η)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (minus : Frequency R → ℂ → ℂ)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (hminus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (minus u) {s : ℂ | 0 < s.re})
    (hminusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s) :
    ∃ ρ B Uexc : ℝ, 0 < ρ ∧ ρ < 1 / 10 ∧ 0 < B ∧ 1 ≤ Uexc ∧
      ∀ (V : ℝ) (C : Finset (Frequency R)), Uexc ≤ V →
        (∀ u ∈ C, u ≠ principalFrequency R ∧
          V ≤ frequencyNorm R u ∧ frequencyNorm R u < 2 * V) →
        ((C.filter (fun u => ¬ actualDenominatorGood R minus ρ V u)).card : ℝ) ≤
          B * V ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, _, hC₀, _⟩ := RawHeckeRows.actual_context_and_raw_frequencies R
  obtain ⟨P, M, hfinite, hP, hM⟩ :=
    RawHeckeRows.actual_raw_masked_inducers R C₀ hC₀ U hU
  have hnp (u : Frequency R) (hu : u ≠ principalFrequency R) :
      ¬ (M u).character.IsPrincipal :=
    (RawHeckeRows.actual_raw_inducers_nonprincipal R u (U u) (hU u) hu
      (P u) (M u) (hP u) (hM u)).2
  obtain ⟨ρ, B, Uexc, hρ, hρsmall, hB, hUexc, hcount⟩ :=
    DenominatorRectangle.primitive_denominator_rectangle_zero_count
       R U hU M hfinite hM hnp
  refine ⟨ρ, B, Uexc, hρ, hρsmall, hB, hUexc, ?_⟩
  intro V C hV hC
  have hsub : C.filter (fun u => ¬ actualDenominatorGood R minus ρ V u) ⊆
      C.filter (fun u =>
        ∃ H : NonprincipalRayHeckeData F (M u).conductor (M u).character,
          ∃ s : ℂ, 249 / 250 ≤ s.re ∧ |s.im| ≤ 4 * V ^ ρ ∧ H.L s = 0) := by
    intro u hu
    obtain ⟨huC, hubad⟩ := Finset.mem_filter.mp hu
    have hunp := (hC u huC).1
    have hzero : ∃ s : ℂ, 249 / 250 ≤ s.re ∧
        |s.im| ≤ 4 * V ^ ρ ∧ minus u s = 0 := by
      by_contra h
      apply hubad
      refine ⟨hunp, ?_⟩
      intro s hsre hsim hs0
      exact h ⟨s, hsre, hsim, hs0⟩
    obtain ⟨s, hsre, hsim, hs0⟩ := hzero
    let H := nonprincipalRayHeckeData F
      (primitive12_totallyComplex F R.A.zeta12 R.A.primitive_zeta12)
      (M u).conductor (M u).conductor_ne_zero (M u).character
      (M u).primitive (hnp u hunp)
    have hH : H.L s = 0 :=
      (DenominatorRectangle.deleted_exterior_zero_iff_primitive R.A (M u)
        (RawHeckeRows.rawDeletionSet (U u)) (hfinite u)
        Set.subset_union_left
        (AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u))
        (hM u) H (minus u) (hminus u hunp)
        (hminusSeries u) s (by linarith)).mp hs0
    exact Finset.mem_filter.mpr ⟨huC, H, s, hsre, hsim, hH⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcount V C hV hC)

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem actual_denominator_reciprocal_of_nonprincipal_strip_growth
    (R : PrincipalMellin.ActualRecipe S η)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (minus : Frequency R → ℂ → ℂ)
    (hminus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (minus u) {s : ℂ | 0 < s.re})
    (hminusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s)
    (ρrect ρ : ℝ) (hρrect : 0 < ρrect) (hρ : 0 < ρ) (hρle : ρ ≤ ρrect)
    (C B A : ℝ)
    (hgrowth : ∀ (V : ℝ) (u : Frequency R), 2 ≤ V → u ≠ principalFrequency R →
      V ≤ frequencyNorm R u → frequencyNorm R u < 2 * V →
      ∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 →
        ‖minus u s‖ ≤ C * V ^ B * (2 + |s.im|) ^ A) :
    ∀ δ : ℝ, 0 < δ → ∃ B Udet : ℝ, 0 < B ∧ 1 ≤ Udet ∧
      ∀ (V : ℝ) (u : Frequency R), Udet ≤ V →
        actualDenominatorGood R minus ρrect V u →
        V ≤ frequencyNorm R u → frequencyNorm R u < 2 * V →
        ∀ ξ : ℂ, 499 / 500 ≤ ξ.re → |ξ.im| ≤ 2 * V ^ ρ →
          minus u ξ ≠ 0 ∧ ‖(minus u ξ)⁻¹‖ ≤ B * V ^ δ := by
  intro δ hδ
  let C₁ : ℝ := (3 / 2 : ℝ) * ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-(1001 / 1000 : ℝ))
  obtain ⟨Cε, Uε, hCε, hUε, hmain⟩ :=
    detector_reciprocal_disk A B C C₁ ρrect 2 hρrect (by norm_num) δ hδ
  refine ⟨Cε, Uε, hCε, by linarith, ?_⟩
  intro V u hV hgood hVu hVu2 ξ hξre hξim
  have hV2 : 2 ≤ V := hUε.trans hV
  have hV1 : 1 ≤ V := by linarith
  have hu : u ≠ principalFrequency R := hgood.1
  have hpowle : V ^ ρ ≤ V ^ ρrect := Real.rpow_le_rpow_of_exponent_le hV1 hρle
  have hpowrect : 1 ≤ V ^ ρrect := Real.one_le_rpow hV1 hρrect.le
  have hξimrect : |ξ.im| ≤ 4 * V ^ ρrect := by
    have h2 : 2 * V ^ ρ ≤ 4 * V ^ ρrect := by linarith
    linarith [hξim, h2]
  have hξnon : minus u ξ ≠ 0 := hgood.2 ξ (by linarith) hξimrect
  refine ⟨hξnon, ?_⟩
  have ha := AllRowEuler.InitialSeparation.raw_minus_isCoefficient (σ := R.σ) (η := R.target) (U u)
  have hbound := hmain V (minus u)
    (HeckeLogProof.eulerLog (AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u)))
    hV
    ((hminus u hu).mono (fun s hs => lt_trans (by norm_num : (0:ℝ) < 249 / 250) hs.1))
    (fun s hs hs' => hgood.2 s (le_of_lt hs) hs')
    (fun s hs1 hs2 => hgrowth V u hV2 hu hVu hVu2 s hs1 hs2)
    (HeckeLogProof.eulerLog_differentiableOn _ ha)
    (fun s hs => by
      rw [HeckeLogProof.exp_eulerLog _ ha s hs]
      exact (hminusSeries u s hs).symm)
    (fun s hs => by
      show ‖HeckeLogProof.eulerLog
        (AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u)) s‖ ≤ C₁
      rw [show C₁ = (3 / 2 : ℝ) *
        ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-(1001 / 1000 : ℝ)) from rfl]
      exact HeckeLogProof.eulerLog_norm_le _ ha (1001 / 1000) (by norm_num) s hs)
    ξ hξre (by
      have h2 : 2 * V ^ ρ ≤ 2 * V ^ ρrect := by linarith
      linarith [hξim, h2])
  exact hbound

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem actual_denominator_reciprocal_of_rectangle
    (R : PrincipalMellin.ActualRecipe S η)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (minus : Frequency R → ℂ → ℂ)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (hminus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (minus u) {s : ℂ | 0 < s.re})
    (hminusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s)
    (ρrect ρ : ℝ) (hρrect : 0 < ρrect) (hρrectSmall : ρrect < 1 / 10)
    (hρ : 0 < ρ) (hρle : ρ ≤ ρrect) :
    ∀ δ : ℝ, 0 < δ → ∃ B Udet : ℝ, 0 < B ∧ 1 ≤ Udet ∧
      ∀ (V : ℝ) (u : Frequency R), Udet ≤ V →
        actualDenominatorGood R minus ρrect V u →
        V ≤ frequencyNorm R u → frequencyNorm R u < 2 * V →
        ∀ ξ : ℂ, 499 / 500 ≤ ξ.re → |ξ.im| ≤ 2 * V ^ ρ →
          minus u ξ ≠ 0 ∧ ‖(minus u ξ)⁻¹‖ ≤ B * V ^ δ := by
  obtain ⟨c, hc, hconductor⟩ := actual_raw_minus_inducer_conductor_bound R
  obtain ⟨Cctx, Uctx, hCctx, hUctx⟩ :=
    RawHeckeRows.actual_context_and_raw_frequencies R
  obtain ⟨P, M, hfinite, hP, hM⟩ :=
    RawHeckeRows.actual_raw_masked_inducers R Cctx hCctx U hU
  have htc : NumberField.IsTotallyComplex F :=
    primitive12_totallyComplex F R.A.zeta12 R.A.primitive_zeta12
  obtain ⟨A, hA, hconvexity⟩ := detector_convexity_bridge F htc
    (2 * c) (by positivity)
  obtain ⟨Cp, hCp, hprimitive⟩ := hconvexity (1 / 2) (by norm_num)
  obtain ⟨Cm, hCm, hmask⟩ := actual_raw_deletion_mask_linear_bound R
    (3 / 1000) (by norm_num)
  apply actual_denominator_reciprocal_of_nonprincipal_strip_growth R U minus
    hminus hminusSeries ρrect ρ hρrect hρ hρle (2 * Cp * Cm) 2 A
  intro V u hV hu hVu hVu2 s hslo hshi
  have hnp : ¬ (M u).character.IsPrincipal :=
    (RawHeckeRows.actual_raw_inducers_nonprincipal R u (U u)
      (hU u) hu (P u) (M u) (hP u) (hM u)).2
  let H := nonprincipalRayHeckeData F htc (M u).conductor
    (M u).conductor_ne_zero (M u).character (M u).primitive hnp
  have hcond : (Ideal.absNorm (M u).conductor : ℝ) ≤ (2 * c) * V := by
    have hb := hconductor u (U u) (hU u) (M u) (hM u)
    have hscale := mul_le_mul_of_nonneg_left hVu2.le hc.le
    nlinarith
  have hp := (hprimitive V hV (M u).conductor (M u).conductor_ne_zero
    (M u).character (M u).primitive hcond s hslo hshi).1 hnp H
  have hm := hmask u (U u) (hU u) (fun v => (M u).character v.asIdeal)
    (fun v _ => RayUnitary.ray_character_norm_le_one F (M u).conductor
      (M u).conductor_ne_zero (M u).character v.asIdeal) s hslo
  have heq := deleted_exterior_continuation_eq_hecke_mask R.A (M u)
    (RawHeckeRows.rawDeletionSet (U u)) (hfinite u) Set.subset_union_left
    (AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u))
    (hM u) H (minus u) (hminus u hu) (hminusSeries u) s
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 1000) hslo)
  calc
    ‖minus u s‖ = ‖H.L s‖ * ‖Detector.finiteEulerDeletionMask F
        (RawHeckeRows.rawDeletionSet (U u))
        (fun v => (M u).character v.asIdeal) s‖ := by rw [heq, norm_mul]
    _ ≤ (Cp * V ^ (1 / 2 + 1 / 2 : ℝ) * (2 + |s.im|) ^ A) *
        (Cm * frequencyNorm R u) :=
      mul_le_mul hp hm (norm_nonneg _) (by positivity)
    _ ≤ (Cp * V ^ (1 / 2 + 1 / 2 : ℝ) * (2 + |s.im|) ^ A) *
        (Cm * (2 * V)) := by
      gcongr
    _ = (2 * Cp * Cm) * V ^ (2 : ℝ) * (2 + |s.im|) ^ A := by
      norm_num [Real.rpow_two]
      ring

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem actual_denominator_detector_dyads
    (R : PrincipalMellin.ActualRecipe S η)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (minus : Frequency R → ℂ → ℂ)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val)
    (hminus : ∀ u : Frequency R, u ≠ principalFrequency R →
      DifferentiableOn ℂ (minus u) {s : ℂ | 0 < s.re})
    (hminusSeries : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
      minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s)
    (A_F : ℝ) (hA_F : 0 ≤ A_F) :
    ∃ (good : ℝ → Frequency R → Prop) (ρ K : ℝ) (D : ℕ → Finset (Frequency R)),
      (∀ (V : ℝ) (u : Frequency R), 1 ≤ V → good V u →
        DifferentiableOn ℂ (minus u) {ξ : ℂ | 0 < ξ.re}) ∧
      0 < ρ ∧ ρ < min (1 / 10) (1 / (A_F + 1)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ B Udet : ℝ, 0 < B ∧ 1 ≤ Udet ∧
        ∀ (V : ℝ) (u : Frequency R), Udet ≤ V → good V u →
          V ≤ frequencyNorm R u → frequencyNorm R u < 2 * V →
          ∀ ξ : ℂ, 499 / 500 ≤ ξ.re → |ξ.im| ≤ 2 * V ^ ρ →
            minus u ξ ≠ 0 ∧ ‖(minus u ξ)⁻¹‖ ≤ B * V ^ δ) ∧
      0 < K ∧
      (∀ j : ℕ, comparisonFrequencyDyad (frequencyNorm R) (principalFrequency R) K
        ((2 : ℝ) ^ j) (D j)) ∧
      (∀ u : Frequency R, u ≠ principalFrequency R → ∃ j : ℕ, u ∈ D j) ∧
      (∃ B Uexc : ℝ, 0 < B ∧ 1 ≤ Uexc ∧ ∀ j : ℕ, Uexc ≤ (2 : ℝ) ^ j →
        (((D j).filter (fun u => ¬ good ((2 : ℝ) ^ j) u)).card : ℝ) ≤
          B * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) := by
  obtain ⟨K, D, hK, hD, hcover⟩ :=
    DetectorDyads.actual_complete_frequency_dyads R
  obtain ⟨ρrect, Bexc, Uexc, hρrect, hρrectSmall, hBexc, hUexc, hcount⟩ :=
    DetectorDyads.actual_denominator_rectangle_exceptional_count
       R U minus hU hminus hminusSeries
  let cap : ℝ := min (1 / 10) (1 / (A_F + 1))
  have hcap : 0 < cap := by
    apply lt_min
    · norm_num
    · exact div_pos zero_lt_one (by linarith)
  let ρ : ℝ := min ρrect cap / 2
  have hmin : 0 < min ρrect cap := lt_min hρrect hcap
  have hρ : 0 < ρ := div_pos hmin (by norm_num)
  have hρle : ρ ≤ ρrect := by
    dsimp [ρ]
    have := min_le_left ρrect cap
    linarith
  have hρsmall : ρ < cap := by
    dsimp [ρ]
    have := min_le_right ρrect cap
    linarith
  let good : ℝ → Frequency R → Prop :=
    DetectorDyads.actualDenominatorGood R minus ρrect
  have hrecip := DetectorDyads.actual_denominator_reciprocal_of_rectangle
     R U minus hU hminus hminusSeries ρrect ρ
      hρrect hρrectSmall hρ hρle
  refine ⟨good, ρ, K, D, ?_, hρ, hρsmall, hrecip, hK, hD, hcover, ?_⟩
  · intro V u hV hu
    exact hminus u hu.1
  · refine ⟨Bexc, Uexc, hBexc, hUexc, ?_⟩
    intro j hj
    exact hcount ((2 : ℝ) ^ j) (D j) hj (hD j).1

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.NonprincipalContinuationContourBounds
section










namespace DedekindZetaZeroFree.PrincipalMellinComparison.ContinuationSteps

open Filter Asymptotics MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem rapid_of_vertical (f : ℂ → ℂ) (a b : ℝ)
    (h : ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      ‖f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-B)) :
    comparisonRapidStripDecay f a b := by
  intro B hB
  obtain ⟨C, hC, hbound⟩ := h B hB
  refine ⟨C + 1, by linarith, ?_⟩
  intro s hs
  have hp := hbound s.re hs s.im
  rw [Complex.re_add_im] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _))

theorem actual_mellin_weight_contour_inputs (R : PrincipalMellin.ActualRecipe S η) :
    DifferentiableOn ℂ R.W.M {z : ℂ | 2 / 5 - 1 / 100000 < z.re} ∧
    DifferentiableOn ℂ R.W.W1Hat {w : ℂ | 3 / 1000 - 1 / 100000 < w.re} ∧
    comparisonRapidStripDecay R.W.M (2 / 5) 2 ∧
    comparisonRapidStripDecay R.W.W1Hat (3 / 1000) 4 := by
  have hne : ∀ v, R.probe.finiteTrace v ≠ 1 := by
    intro v he
    obtain ⟨x, hx⟩ := R.probe.finiteTrace_ne_one R.A R.σ R.target R.traceBad v
    exact hx (by rw [he]; rfl)
  let w : NumberField.InfinitePlace F := Classical.choice inferInstance
  obtain ⟨dt, hdt, hdis, hsheet⟩ := probe_sheet_mellin_estimates F R.A
    R.probe.finiteTrace R.probe.continuousTrace R.probe.traceCompatible hne
    R.probe.additiveMeasure R.probe.multiplicativeMeasure
    R.probe.additiveHaar R.probe.multiplicativeHaar w
    R.probe.W0 R.probe.W1 R.probe.annular R.probe.compactSupport R.probe.supportUnits
  rcases hsheet with ⟨_, _, _, hM, hMd, hW, hWd, _⟩
  change DifferentiableOn ℂ R.W.M {z : ℂ | 0 < z.re} at hM
  change Differentiable ℂ R.W.W1Hat at hW
  refine ⟨hM.mono (fun z hz => by dsimp at hz ⊢; linarith), hW.differentiableOn, ?_, ?_⟩
  · apply rapid_of_vertical
    intro B hB
    exact hMd (2 / 5) 2 B (by norm_num) (by norm_num) hB
  · apply rapid_of_vertical
    intro B hB
    exact hWd (3 / 1000) 4 B (by norm_num) hB

theorem actual_mellin_weight_far_inputs (R : PrincipalMellin.ActualRecipe S η) :
    DifferentiableOn ℂ R.W.M {z : ℂ | 0 < z.re} ∧
    Continuous (fun t : ℝ => R.W.W1Hat ((4 : ℂ) + (t : ℂ) * Complex.I)) ∧
    (∀ N : ℕ, ∃ A : ℝ, 0 < A ∧
      (∀ z : ℂ, z.re ∈ Set.Icc 2 comparisonR₀ →
        ‖R.W.M z‖ ≤ A * (1 + |z.im|) ^ (-(N : ℝ))) ∧
      (∀ t : ℝ, ‖R.W.W1Hat ((4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        A * (1 + |t|) ^ (-(N : ℝ)))) := by
  have hne : ∀ v, R.probe.finiteTrace v ≠ 1 := by
    intro v he
    obtain ⟨x, hx⟩ := R.probe.finiteTrace_ne_one R.A R.σ R.target R.traceBad v
    exact hx (by rw [he]; rfl)
  let w : NumberField.InfinitePlace F := Classical.choice inferInstance
  obtain ⟨dt, hdt, hdis, hsheet⟩ := probe_sheet_mellin_estimates F R.A
    R.probe.finiteTrace R.probe.continuousTrace R.probe.traceCompatible hne
    R.probe.additiveMeasure R.probe.multiplicativeMeasure
    R.probe.additiveHaar R.probe.multiplicativeHaar w
    R.probe.W0 R.probe.W1 R.probe.annular R.probe.compactSupport R.probe.supportUnits
  rcases hsheet with ⟨_, _, _, hM, hMd, hW, hWd, _⟩
  change DifferentiableOn ℂ R.W.M {z : ℂ | 0 < z.re} at hM
  change Differentiable ℂ R.W.W1Hat at hW
  refine ⟨hM, hW.continuous.comp (by fun_prop), ?_⟩
  intro N
  obtain ⟨CM, hCM, hMb⟩ := hMd 2 comparisonR₀ N (by norm_num)
    (by norm_num [comparisonR₀]) (by positivity)
  obtain ⟨CW, hCW, hWb⟩ := hWd 4 4 N (by norm_num) (by positivity)
  refine ⟨CM + CW + 1, by positivity, ?_, ?_⟩
  · intro z hz
    have hb := hMb z.re hz z.im
    rw [Complex.re_add_im] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (by positivity) _))
  · intro t
    have hb := hWb 4 (by simp) t
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (by positivity) _))

theorem nonprincipal_continued_contour_inputs
    (R : PrincipalMellin.ActualRecipe S η) :
    ∃ (E P : Frequency R → ℂ → ℂ → ℂ → ℂ) (L : Frequency R → ℂ → ℂ)
      (good : ℝ → Frequency R → Prop)
      (Ω Ωleft : Set (ℂ × ℂ × ℂ)) (A_F ρ K : ℝ)
      (D : ℕ → Finset (Frequency R)),
      (∀ (u : Frequency R) (ξ w z : ℂ), u ≠ principalFrequency R →
        ξ.re = 4 → w.re = 4 → z.re = 2 →
        separatedSeries R u ξ w z = E u ξ w z) ∧
      IsOpen Ω ∧
      (∀ ξ w z : ℂ, ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
        w ∈ comparisonClosedStrip (3 / 1000) 4 →
        z ∈ comparisonClosedStrip (2 / 5) 2 → (ξ, w, z) ∈ Ω) ∧
      (∀ u : Frequency R, u ≠ principalFrequency R →
        DifferentiableOn ℂ
          (fun p : ℂ × ℂ × ℂ => E u p.1 p.2.1 p.2.2) Ω) ∧
      DifferentiableOn ℂ R.W.M {z : ℂ | 2 / 5 - 1 / 100000 < z.re} ∧
      DifferentiableOn ℂ R.W.W1Hat {w : ℂ | 3 / 1000 - 1 / 100000 < w.re} ∧
      comparisonRapidStripDecay R.W.M (2 / 5) 2 ∧
      comparisonRapidStripDecay R.W.W1Hat (3 / 1000) 4 ∧
      (∃ d : ℝ, 0 ≤ d ∧ ∀ δ : ℝ, 0 < δ →
        ∃ B : ℝ, 0 < B ∧ ∀ u : Frequency R, u ≠ principalFrequency R →
          1 ≤ frequencyNorm R u → ∀ ξ w z : ℂ,
          ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
          w ∈ comparisonClosedStrip (3 / 1000) 4 →
          z ∈ comparisonClosedStrip (2 / 5) 2 →
          ‖E u ξ w z‖ ≤
            B * (frequencyNorm R u) ^ (1 / 2 + δ) * (2 + |w.im|) ^ d) ∧
      IsOpen Ωleft ∧
      (∀ ξ w z : ℂ, ξ ∈ comparisonClosedStrip (499 / 500) comparisonSigma₁ →
        w.re = 3 / 1000 → z.re = 2 / 5 → (ξ, w, z) ∈ Ωleft) ∧
      (∀ u : Frequency R, u ≠ principalFrequency R →
        DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => P u p.1 p.2.1 p.2.2) Ωleft) ∧
      (∀ (U : ℝ) (u : Frequency R), 1 ≤ U → good U u →
        DifferentiableOn ℂ (L u) {ξ : ℂ | 0 < ξ.re}) ∧
      (∀ (u : Frequency R) (ξ w z : ℂ), u ≠ principalFrequency R →
        (ξ, w, z) ∈ Ωleft → L u ξ ≠ 0 →
        E u ξ w z = P u ξ w z / L u ξ) ∧
      0 ≤ A_F ∧
      (∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
        ∀ (u : Frequency R) (ξ w z : ℂ), u ≠ principalFrequency R →
          1 ≤ frequencyNorm R u →
          ξ ∈ comparisonClosedStrip (499 / 500) comparisonSigma₁ →
          w.re = 3 / 1000 → z.re = 2 / 5 →
          ‖P u ξ w z‖ ≤ B * (frequencyNorm R u) ^ (1 / 2 + δ) *
            (2 + |ξ.im|) ^ A_F * (2 + |w.im|) ^ A_F * (2 + |z.im|) ^ A_F) ∧
      0 < ρ ∧ ρ < min (1 / 10) (1 / (A_F + 1)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ B Udet : ℝ, 0 < B ∧ 1 ≤ Udet ∧
        ∀ (U : ℝ) (u : Frequency R), Udet ≤ U → good U u →
          U ≤ frequencyNorm R u → frequencyNorm R u < 2 * U →
          ∀ ξ : ℂ, 499 / 500 ≤ ξ.re → |ξ.im| ≤ 2 * U ^ ρ →
            L u ξ ≠ 0 ∧ ‖(L u ξ)⁻¹‖ ≤ B * U ^ δ) ∧
      0 < K ∧
      comparisonFarContourInput (frequencyNorm R) (principalFrequency R) R.W.M
        R.W.W1Hat (E) ∧
      (∀ j : ℕ, comparisonFrequencyDyad (frequencyNorm R) (principalFrequency R) K
        ((2 : ℝ) ^ j) (D j)) ∧
      (∀ u : Frequency R, u ≠ principalFrequency R → ∃ j : ℕ, u ∈ D j) ∧
      (∃ B Uexc : ℝ, 0 < B ∧ 1 ≤ Uexc ∧ ∀ j : ℕ, Uexc ≤ (2 : ℝ) ^ j →
        (((D j).filter (fun u => ¬ good ((2 : ℝ) ^ j) u)).card : ℝ) ≤
          B * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, U, plus, minus, hC, hU, hplus, hminus, hplusSeries, hminusSeries⟩ :=
    NonprincipalContinuation.actual_raw_hecke_rows R
  obtain ⟨Ω, Ωleft, hinitial, hΩ, hstrip, hE, hΩleft, hleftStrip, hP⟩ :=
    NonprincipalContinuation.actual_quotient_corridors R C U plus minus
      hC hU hplus hminus hplusSeries hminusSeries
  obtain ⟨A_F, hA_F, hPbound⟩ :=
    NonprincipalContinuation.actual_left_numerator_bound R C U plus minus
         hC hU hplus hminus hplusSeries hminusSeries
  obtain ⟨good, ρ, K, D, hL, hρ, hρmax, hdet, hK, hD, hcover, hexc⟩ :=
    NonprincipalContinuation.actual_denominator_detector_dyads R U minus
      hU hminus hminusSeries A_F hA_F
  have hEbound := NonprincipalContinuation.actual_right_corridor_bound
    R C U plus minus hC hU hplus hminus hplusSeries hminusSeries
  obtain ⟨hM, hW, hMrapid, hWrapid⟩ := actual_mellin_weight_contour_inputs R
  obtain ⟨hMfar, hWfar, hdecayFar⟩ := actual_mellin_weight_far_inputs R
  obtain ⟨hEcontFar, hEholoFar, hEboundFar⟩ :=
    NonprincipalContinuation.actual_far_euler_inputs R C U plus minus
         hC hU hplus hminus hplusSeries hminusSeries
  refine ⟨NonprincipalContinuation.euler R C U plus minus,
    NonprincipalContinuation.numerator R C U plus, minus, good,
    Ω, Ωleft, A_F, ρ, K, D, hinitial, hΩ, hstrip, hE,
    hM, hW, hMrapid, hWrapid, hEbound, hΩleft, hleftStrip, hP, hL, ?_,
    hA_F, hPbound, hρ, hρmax, hdet, hK, ?_, hD, hcover, hexc⟩
  · intro u ξ w z _ _ _
    rfl
  · exact ⟨hMfar, hWfar, hdecayFar, hEcontFar, hEholoFar, hEboundFar⟩

end DedekindZetaZeroFree.PrincipalMellinComparison.ContinuationSteps

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.PrincipalFirstPoleContour
section







namespace DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs
noncomputable section
open MeasureTheory Complex
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

 def wDomain : Set ℂ := {w | 19/20-1/200000 < w.re}

private lemma wDomain_open : IsOpen wDomain :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma wDomain_strip : comparisonClosedStrip (19/20) comparisonSigma₁ ⊆ wDomain := by
  intro w hw
  dsimp [comparisonClosedStrip, wDomain] at *
  linarith [hw.1]

private lemma wDomain_omega (ξ z w : ℂ) (hξ : ξ.re = comparisonSigma₁)
    (hz : z.re = comparisonZeta₁) (hw : w ∈ wDomain) :
    (ξ,w,z) ∈ CorrectionFactors.Omega := by
  apply Or.inr
  dsimp [CorrectionFactors.omegaSecond, wDomain] at *
  refine ⟨?_, ?_, ?_⟩
  · norm_num [hξ, comparisonSigma₁, comparisonDelta]
  · linarith
  · norm_num [hz, comparisonZeta₁, comparisonDelta]

private lemma w_regularization (R : PrincipalMellin.ActualRecipe S η)
    (w : ℂ) (hw : w ∈ wDomain) (hne : w ≠ 1) :
    regularization R w = (w-1) * R.L w := by
  exact PrincipalNumerator.finiteDeletionRegularization_eq R w (by dsimp [wDomain] at hw; linarith) hne

private lemma reg_holo (R : PrincipalMellin.ActualRecipe S η) :
    DifferentiableOn ℂ (regularization R) {s : ℂ | 0 < s.re} := by
  apply R.continuation.R_holo.mul
  apply DifferentiableOn.fun_finsetProd
  intro v hv
  exact ((((differentiable_id.neg).mul_const
    (Real.log (idealNorm v.asIdeal) : ℂ)).cexp).const_mul
      (R.target v.asIdeal)).differentiableOn.const_sub 1

private lemma w_cleared_holo (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : CorrectionFactors.Frequency C) (Z : ℝ) (ξ z : ℂ)
    (hξ : ξ.re = comparisonSigma₁) (hz : z.re = comparisonZeta₁) :
    DifferentiableOn ℂ (fun w => PrincipalWShift.clearedKernel Z R.W.M R.W.W1Hat
      R.L R.L (regularization R) (correction R C U) ξ w z) wDomain := by
  have hH := (((ThreeVariableProduct.three_variable_product C).1 U).2.2.2.2.1 ξ z).mono
    (fun w hw => wDomain_omega ξ z w hξ hz hw)
  change DifferentiableOn ℂ (fun w => correction R C U ξ w z) wDomain at hH
  have hR := (reg_holo R).mono (show wDomain ⊆ {s : ℂ | 0 < s.re} from
    fun w hw => by dsimp [wDomain] at hw; dsimp; linarith)
  have hW := (ContinuationSteps.actual_mellin_weight_contour_inputs R).2.1.mono
    (show wDomain ⊆ {w : ℂ | 3/1000-1/100000 < w.re} from
      fun w hw => by dsimp [wDomain] at hw; dsimp; linarith)
  unfold PrincipalWShift.clearedKernel comparisonRealPower
  apply DifferentiableOn.mul _ hH
  apply DifferentiableOn.mul
  · apply DifferentiableOn.mul _ hW
    apply Differentiable.differentiableOn
    fun_prop
  · exact (hR.const_mul _).div_const _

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

private lemma weight_rapid (R : PrincipalMellin.ActualRecipe S η) :
    comparisonRapidStripDecay R.W.M comparisonZeta₁ comparisonZeta₁ ∧
    comparisonRapidStripDecay R.W.W1Hat (19/20) comparisonSigma₁ := by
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
  have rapid (f : ℂ → ℂ) (a b : ℝ)
      (h : ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
        ‖f ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * (1 + |τ|) ^ (-B)) :
      comparisonRapidStripDecay f a b := by
    intro B hB
    obtain ⟨C, hC, hb⟩ := h B hB
    refine ⟨C+1, by linarith, ?_⟩
    intro s hs
    have hp := hb s.re hs s.im
    rw [Complex.re_add_im] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  constructor
  · apply rapid
    intro B hB
    exact hMd comparisonZeta₁ comparisonZeta₁ B
      (by norm_num [comparisonZeta₁, comparisonDelta]) le_rfl hB
  · apply rapid
    intro B hB
    exact hWd (19/20) comparisonSigma₁ B (by norm_num [comparisonSigma₁,comparisonDelta]) hB

private lemma weighted_decay (R : PrincipalMellin.ActualRecipe S η)
    (d : ℝ) (hd : 0 ≤ d) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ w z : ℂ, ξ.re = comparisonSigma₁ →
      z.re = comparisonZeta₁ → w ∈ comparisonClosedStrip (19/20) comparisonSigma₁ →
      ‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat ξ w z‖ * (2+|w.im|)^d ≤
        B * (1+|ξ.im|)^(-2 : ℝ) * (1+|z.im|)^(-2 : ℝ) * (1+|w.im|)^(-2 : ℝ) := by
  obtain ⟨B, hB, hb⟩ := comparisonGaussianMellinWeight_polynomial_bound R.W.M R.W.W1Hat
    comparisonSigma₁ comparisonSigma₁ (19/20) comparisonSigma₁ comparisonZeta₁ comparisonZeta₁
    4 d 0 le_rfl (by norm_num [comparisonSigma₁, comparisonDelta]) le_rfl
    (by norm_num [comparisonZeta₁, comparisonDelta]) (by norm_num) hd (by norm_num)
    (weight_rapid R).1 (weight_rapid R).2
  refine ⟨B*Real.exp 2, mul_pos hB (Real.exp_pos _), ?_⟩
  intro ξ w z hξ hz hw
  have h := hb ξ w z (by exact ⟨hξ.ge,hξ.le⟩) hw (by exact ⟨hz.ge,hz.le⟩)
  simp only [Real.rpow_zero, mul_one] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (envelope_bound ξ.im w.im z.im) hB.le).trans_eq (by ring))

private lemma scale_bound (Z : ℝ) (hZ : 1 ≤ Z) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ w z : ℂ, ξ.re = comparisonSigma₁ →
      z.re = comparisonZeta₁ → w ∈ comparisonClosedStrip (19/20) comparisonSigma₁ →
      ‖comparisonRealPower (comparisonX Z) (1/2-z)‖ *
        ‖comparisonRealPower Z (ξ+z-1)‖ *
        ‖comparisonRealPower (comparisonY Z) (w-1)‖ ≤ B := by
  let SX := Real.exp (Real.log (comparisonX Z))
  let SZ := Real.exp (7 * Real.log Z)
  let SY := Real.exp (4 * Real.log (comparisonY Z))
  have hX : 1 ≤ comparisonX Z := by
    unfold comparisonX; exact Real.one_le_rpow hZ (by norm_num [comparisonA])
  have hY : 1 ≤ comparisonY Z := by
    unfold comparisonY; exact Real.one_le_rpow hZ (by norm_num [comparisonB])
  have hlX := Real.log_nonneg hX
  have hlY := Real.log_nonneg hY
  have hlZ := Real.log_nonneg hZ
  refine ⟨SX*SZ*SY, by dsimp [SX,SZ,SY]; positivity, ?_⟩
  intro ξ w z hξ hz hw
  have hx : ‖comparisonRealPower (comparisonX Z) (1/2-z)‖ ≤ SX := by
    rw [MellinZeroFree.norm_comparisonRealPower]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re]; norm_num
    norm_num [hz, comparisonZeta₁, comparisonDelta] at *
    nlinarith
  have hzz : ‖comparisonRealPower Z (ξ+z-1)‖ ≤ SZ := by
    rw [MellinZeroFree.norm_comparisonRealPower]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re]
    norm_num [hξ,hz,comparisonSigma₁,comparisonZeta₁,comparisonDelta] at *
    nlinarith
  have hy : ‖comparisonRealPower (comparisonY Z) (w-1)‖ ≤ SY := by
    rw [MellinZeroFree.norm_comparisonRealPower]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re,Complex.one_re]
    have hh : w.re ≤ comparisonSigma₁ := hw.2
    norm_num [comparisonSigma₁,comparisonDelta] at hh
    nlinarith
  exact mul_le_mul (mul_le_mul hx hzz (norm_nonneg _) (by dsimp [SX]; positivity))
    hy (norm_nonneg _) (by dsimp [SX,SZ]; positivity)

private lemma row_decay (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : CorrectionFactors.Frequency C) (Z : ℝ) (hZ : 1 ≤ Z)
    (N : ℂ → ℂ) (BN d : ℝ) (hBN : 0 < BN) (hd : 0 ≤ d)
    (hN : ∀ w ∈ comparisonClosedStrip (19/20) comparisonSigma₁,
      ‖N w‖ ≤ BN * (2+|w.im|)^d) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ w z : ℂ, ξ.re = comparisonSigma₁ →
      z.re = comparisonZeta₁ → w ∈ comparisonClosedStrip (19/20) comparisonSigma₁ →
      ‖PrincipalWShift.clearedKernel Z R.W.M R.W.W1Hat R.L R.L N (correction R C U) ξ w z‖ ≤
        B * (1+|ξ.im|)^(-2 : ℝ) * (1+|z.im|)^(-2 : ℝ) * (1+|w.im|)^(-2 : ℝ) := by
  obtain ⟨BW,hBW,hweight⟩ := weighted_decay R d hd
  obtain ⟨BS,hBS,hscale⟩ := scale_bound Z hZ
  obtain ⟨BL,hBL,hL⟩ := PrincipalNumerator.rightHalfPlane_bound R (6*comparisonZeta₁)
    (by norm_num [comparisonZeta₁,comparisonDelta])
  obtain ⟨BI,hBI,hLI⟩ := PrincipalNumerator.rightHalfPlane_reciprocal_bound R comparisonSigma₁
    (by norm_num [comparisonSigma₁,comparisonDelta])
  obtain ⟨BH,hBH,hH⟩ := (ThreeVariableProduct.three_variable_product C).2.1 1 (by norm_num)
  let CH := BH * (R.A.exteriorNorm U.ideal)^(1 : ℝ)
  have hCH : 0 ≤ CH := mul_nonneg hBH.le (Real.rpow_nonneg (by
    simp [SArithmeticData.exteriorNorm,idealNorm]) _)
  refine ⟨BS*BW*BL*BN*BI*(CH+1), by positivity, ?_⟩
  intro ξ w z hξ hz hw
  have hh : ‖correction R C U ξ w z‖ ≤ CH+1 := by
    have hh := hH U (ξ,w,z) (wDomain_omega ξ z w hξ hz (wDomain_strip hw))
    change ‖correction R C U ξ w z‖ ≤ CH at hh
    linarith
  have hl : ‖R.L (6*z)‖ ≤ BL := hL _ (by simp [hz])
  have hi : ‖(R.L ξ)⁻¹‖ ≤ BI := hLI _ hξ.ge
  have heq : ‖PrincipalWShift.clearedKernel Z R.W.M R.W.W1Hat R.L R.L N (correction R C U) ξ w z‖ =
      (‖comparisonRealPower (comparisonX Z) (1/2-z)‖ *
        ‖comparisonRealPower Z (ξ+z-1)‖ * ‖comparisonRealPower (comparisonY Z) (w-1)‖) *
      ‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat ξ w z‖ *
      ‖R.L (6*z)‖ * ‖N w‖ * ‖(R.L ξ)⁻¹‖ * ‖correction R C U ξ w z‖ := by
    unfold PrincipalWShift.clearedKernel comparisonGaussianMellinWeight
    simp only [div_eq_mul_inv,norm_mul]; ring
  rw [heq]
  calc
    _ ≤ BS * ‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat ξ w z‖ * BL *
        (BN*(2+|w.im|)^d) * BI * (CH+1) := by
      gcongr
      · exact hscale ξ w z hξ hz hw
      · exact hN w hw
    _ = BS*BL*BN*BI*(CH+1) *
        (‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat ξ w z‖ * (2+|w.im|)^d) := by ring
    _ ≤ BS*BL*BN*BI*(CH+1) * (BW*(1+|ξ.im|)^(-2 : ℝ)*
        (1+|z.im|)^(-2 : ℝ)*(1+|w.im|)^(-2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (hweight ξ w z hξ hz hw) (by positivity)
    _ = _ := by ring

private lemma tail_decay
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : CorrectionFactors.Frequency C) (Z : ℝ) (hZ : 1 ≤ Z) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ w z : ℂ, ξ.re = comparisonSigma₁ →
      z.re = comparisonZeta₁ → w ∈ comparisonClosedStrip (19/20) comparisonSigma₁ →
      1 ≤ |w.im| →
      ‖PrincipalWShift.kernel Z R.W.M R.W.W1Hat R.L R.L (correction R C U) ξ w z‖ ≤
        B * (1+|ξ.im|)^(-2 : ℝ) * (1+|z.im|)^(-2 : ℝ) * (1+|w.im|)^(-2 : ℝ) := by
  obtain ⟨BN,d,hBN,hd,hN⟩ := PrincipalNumerator.stripRegularization_bound R
    (19/20) comparisonSigma₁ (by norm_num) (by norm_num [comparisonSigma₁,comparisonDelta])
    (by norm_num [comparisonSigma₁,comparisonDelta])
  obtain ⟨B,hB,hb⟩ := row_decay R C U Z hZ (regularization R) BN d hBN hd
    (fun w hw => hN w hw.1 hw.2)
  refine ⟨B,hB,?_⟩
  intro ξ w z hξ hz hw htail
  have hnorm : 1 ≤ ‖w-1‖ := by
    have h := Complex.abs_im_le_norm (w-1)
    simp only [Complex.sub_im,Complex.one_im,sub_zero] at h
    exact htail.trans h
  have hne : w ≠ 1 := by intro he; norm_num [he] at htail
  have hmul : PrincipalWShift.clearedKernel Z R.W.M R.W.W1Hat R.L R.L
      (regularization R) (correction R C U) ξ w z =
      (w-1) * PrincipalWShift.kernel Z R.W.M R.W.W1Hat R.L R.L (correction R C U) ξ w z := by
    unfold PrincipalWShift.clearedKernel PrincipalWShift.kernel
    rw [w_regularization R w (wDomain_strip hw) hne]
    ring
  have hh := hb ξ w z hξ hz hw
  rw [hmul,norm_mul] at hh
  exact (le_mul_of_one_le_left (norm_nonneg _) hnorm).trans hh

private lemma L_holo_off (R : PrincipalMellin.ActualRecipe S η) :
    DifferentiableOn ℂ R.L {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  apply R.continuation.L_holo.mul
  apply DifferentiableOn.fun_finsetProd
  intro v hv
  exact ((((differentiable_id.neg).mul_const
    (Real.log (idealNorm v.asIdeal) : ℂ)).cexp).const_mul
      (R.target v.asIdeal)).differentiableOn.const_sub 1

 def vline (σ : ℝ) (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ)*I

private lemma vline_re (σ t : ℝ) : (vline σ t).re = σ := by simp [vline]
private lemma vline_im (σ t : ℝ) : (vline σ t).im = t := by simp [vline]
private lemma vline_cont (σ : ℝ) : Continuous (vline σ) := by unfold vline; fun_prop

private lemma L_line (R : PrincipalMellin.ActualRecipe S η)
    (σ : ℝ) (hσ : 0 < σ) (hne : σ ≠ 1) : Continuous (fun t => R.L (vline σ t)) := by
  apply (L_holo_off R).continuousOn.comp_continuous (vline_cont σ)
  intro t
  refine ⟨by simpa [vline_re] using hσ, ?_⟩
  intro he
  apply hne
  have hh := congrArg Complex.re he
  simpa [vline_re] using hh

private lemma row_measurable (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : CorrectionFactors.Frequency C) (Z σw : ℝ)
    (hσw : σw ∈ Set.Icc (19/20) comparisonSigma₁)
    (N : ℂ → ℂ) (hN : Measurable (fun t => N (vline σw t))) :
    Measurable (fun t : ℝ × ℝ × ℝ => PrincipalWShift.clearedKernel Z R.W.M R.W.W1Hat
      R.L R.L N (correction R C U) (vline comparisonSigma₁ t.1)
        (vline σw t.2.1) (vline comparisonZeta₁ t.2.2)) := by
  have hM : Continuous (fun t => R.W.M (vline comparisonZeta₁ t)) := by
    apply (ContinuationSteps.actual_mellin_weight_far_inputs R).1.continuousOn.comp_continuous
      (vline_cont comparisonZeta₁)
    intro t
    norm_num [vline_re,comparisonZeta₁,comparisonDelta]
  have hW : Continuous (fun t => R.W.W1Hat (vline σw t)) := by
    apply (ContinuationSteps.actual_mellin_weight_contour_inputs R).2.1.continuousOn.comp_continuous
      (vline_cont σw)
    intro t
    simp only [Set.mem_setOf_eq,vline_re]
    linarith [hσw.1]
  have hLξ := L_line R comparisonSigma₁ (by norm_num [comparisonSigma₁,comparisonDelta])
    (by norm_num [comparisonSigma₁,comparisonDelta])
  have hLz : Continuous (fun t => R.L (6*vline comparisonZeta₁ t)) := by
    have he : ∀ t : ℝ, 6*vline comparisonZeta₁ t = vline (6*comparisonZeta₁) (6*t) := by
      intro t
      simp only [vline,Complex.ofReal_mul,Complex.ofReal_ofNat]; ring
    simp_rw [he]
    exact (L_line R (6*comparisonZeta₁) (by norm_num [comparisonZeta₁,comparisonDelta])
      (by norm_num [comparisonZeta₁,comparisonDelta])).comp (by fun_prop)
  have hH : Continuous (fun t : ℝ × ℝ × ℝ => correction R C U
      (vline comparisonSigma₁ t.1) (vline σw t.2.1) (vline comparisonZeta₁ t.2.2)) := by
    have hc : ContinuousOn (fun x : ℂ × ℂ × ℂ => correction R C U x.1 x.2.1 x.2.2)
        CorrectionFactors.Omega := continuousOn_iff_continuous_restrict.mpr (CorrectionFactors.continuous_H_u C U)
    apply hc.comp_continuous (show Continuous (fun t : ℝ × ℝ × ℝ =>
        (vline comparisonSigma₁ t.1,vline σw t.2.1,vline comparisonZeta₁ t.2.2)) by
      unfold vline; fun_prop)
    intro t
    apply wDomain_omega _ _ _ (vline_re _ _) (vline_re _ _)
    apply wDomain_strip
    simpa only [comparisonClosedStrip,Set.mem_setOf_eq,vline_re,Set.mem_Icc] using hσw
  have hm : Measurable (fun t : ℝ × ℝ × ℝ => R.W.M (vline comparisonZeta₁ t.2.2)) := hM.measurable.comp (measurable_snd.comp measurable_snd)
  have hw : Measurable (fun t : ℝ × ℝ × ℝ => R.W.W1Hat (vline σw t.2.1)) := hW.measurable.comp (measurable_fst.comp measurable_snd)
  have hn : Measurable (fun t : ℝ × ℝ × ℝ => N (vline σw t.2.1)) := hN.comp (measurable_fst.comp measurable_snd)
  have hlx : Measurable (fun t : ℝ × ℝ × ℝ => R.L (vline comparisonSigma₁ t.1)) := hLξ.measurable.comp measurable_fst
  have hlz : Measurable (fun t : ℝ × ℝ × ℝ => R.L (6*vline comparisonZeta₁ t.2.2)) := hLz.measurable.comp (measurable_snd.comp measurable_snd)
  unfold PrincipalWShift.clearedKernel comparisonRealPower
  exact ((((((by unfold vline; fun_prop : Measurable (fun t : ℝ × ℝ × ℝ =>
    cexp ((1/2-vline comparisonZeta₁ t.2.2)* ↑(Real.log (comparisonX Z))) *
    cexp ((vline comparisonSigma₁ t.1+vline comparisonZeta₁ t.2.2-1)* ↑(Real.log Z)) *
    cexp ((vline σw t.2.1-1)* ↑(Real.log (comparisonY Z))) *
    cexp ((vline comparisonSigma₁ t.1+vline comparisonZeta₁ t.2.2-1)^2)))).mul hm).mul hw).mul
      ((hlz.mul hn).div hlx)).mul hH.measurable)

 def decayHeight (t : ℝ) : ℝ := (1+|t|)^(-2 : ℝ)

private lemma decayHeight_integrable : Integrable decayHeight := by
  change Integrable (fun t : ℝ => (1+|t|)^(-(2:ℝ)))
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp))

private lemma row_integrable (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : CorrectionFactors.Frequency C) (Z σw : ℝ)
    (hσw : σw ∈ Set.Icc (19/20) comparisonSigma₁)
    (N : ℂ → ℂ) (hN : Measurable (fun t => N (vline σw t)))
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ ξ w z : ℂ, ξ.re = comparisonSigma₁ → z.re = comparisonZeta₁ →
      w.re = σw → ‖PrincipalWShift.clearedKernel Z R.W.M R.W.W1Hat R.L R.L N
        (correction R C U) ξ w z‖ ≤
        B * (1+|ξ.im|)^(-2 : ℝ) * (1+|z.im|)^(-2 : ℝ) * (1+|w.im|)^(-2 : ℝ)) :
    Integrable (fun t : ℝ × ℝ × ℝ => PrincipalWShift.clearedKernel Z R.W.M R.W.W1Hat
      R.L R.L N (correction R C U) (vline comparisonSigma₁ t.1)
        (vline σw t.2.1) (vline comparisonZeta₁ t.2.2)) := by
  have hg := (decayHeight_integrable.mul_prod
    (decayHeight_integrable.mul_prod decayHeight_integrable)).const_mul B
  apply hg.mono' (row_measurable R C U Z σw hσw N hN).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  have h := hb (vline comparisonSigma₁ t.1) (vline σw t.2.1)
    (vline comparisonZeta₁ t.2.2) (vline_re _ _) (vline_re _ _) (vline_re _ _)
  simp only [vline_im] at h
  exact h.trans_eq (by dsimp [decayHeight]; ring)

theorem w_contour
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (hC : R.probe.correction = C.correction)
    (U : CorrectionFactors.Frequency C) (hU : U.u = 1)
    (Z : ℝ) (hZ : 1 ≤ Z) :
    Nonempty (PrincipalZShift.WContourConditions Z R.W.M R.W.W1Hat R.L R.L
      (regularization R) (correction R C U)) := by
  obtain ⟨BN,d,hBN,hd,hN⟩ := PrincipalNumerator.stripRegularization_bound R
    (19/20) comparisonSigma₁ (by norm_num) (by norm_num [comparisonSigma₁,comparisonDelta])
    (by norm_num [comparisonSigma₁,comparisonDelta])
  obtain ⟨BR,hBR,hrow⟩ := row_decay R C U Z hZ (regularization R) BN d hBN hd
    (fun w hw => hN w hw.1 hw.2)
  obtain ⟨BT,hBT,htail⟩ := tail_decay R C U Z hZ
  refine ⟨{ U := wDomain
            C := BT
            C_nonneg := hBT.le
            open_U := wDomain_open
            strip := wDomain_strip
            regularization := w_regularization R
            holomorphic := w_cleared_holo R C U Z
            decay := htail
            endpoints := ?_
            residue := ?_ }⟩
  · intro σw hσw
    have hlines : σw = 19/20 ∨ σw = comparisonSigma₁ := by simpa using hσw
    have hσ : σw ∈ Set.Icc (19/20) comparisonSigma₁ := by
      rcases hlines with h | h <;> rw [h] <;>
        norm_num [comparisonSigma₁,comparisonDelta]
    have hpos : 0 < σw := by linarith [hσ.1]
    have hne : σw ≠ 1 := by
      rcases hlines with h | h <;> norm_num [h,comparisonSigma₁,comparisonDelta]
    have hdist : ∀ w : ℂ, w.re = σw → 1/20000000 ≤ ‖w-1‖ := by
      intro w hw
      have hh := Complex.abs_re_le_norm (w-1)
      simp only [Complex.sub_re,Complex.one_re,hw] at hh
      rcases hlines with h | h <;> norm_num [h,comparisonSigma₁,comparisonDelta] at hh ⊢ <;>
        linarith
    have hm : Measurable (fun t => R.L (vline σw t)) := (L_line R σw hpos hne).measurable
    have hi := row_integrable R C U Z σw hσ R.L hm (20000000*BR) (by positivity) ?_
    · simpa only [PrincipalWShift.clearedKernel,PrincipalWShift.kernel,vline] using hi
    · intro ξ w z hξ hz hw
      have hs : w ∈ comparisonClosedStrip (19/20) comparisonSigma₁ := by
        simpa only [comparisonClosedStrip,Set.mem_setOf_eq,hw,Set.mem_Icc] using hσ
      have hne' : w ≠ 1 := by intro he; apply hne; simpa [he] using hw.symm
      have heq : PrincipalWShift.clearedKernel Z R.W.M R.W.W1Hat R.L R.L
          (regularization R) (correction R C U) ξ w z =
          (w-1) * PrincipalWShift.clearedKernel Z R.W.M R.W.W1Hat R.L R.L
            R.L (correction R C U) ξ w z := by
        unfold PrincipalWShift.clearedKernel
        rw [w_regularization R w (wDomain_strip hs) hne']
        ring
      have hh := hrow ξ w z hξ hz hs
      rw [heq,norm_mul] at hh
      have hh' := hdist w hw
      have hn := norm_nonneg (PrincipalWShift.clearedKernel Z R.W.M R.W.W1Hat
        R.L R.L R.L (correction R C U) ξ w z)
      have hh'' : ‖PrincipalWShift.clearedKernel Z R.W.M R.W.W1Hat
          R.L R.L R.L (correction R C U) ξ w z‖ ≤
          20000000 * (BR * (1+|ξ.im|)^(-2 : ℝ) *
            (1+|z.im|)^(-2 : ℝ) * (1+|w.im|)^(-2 : ℝ)) := by nlinarith
      exact hh''.trans_eq (by ring)
  · have hs : (1 : ℝ) ∈ Set.Icc (19/20) comparisonSigma₁ := by
      norm_num [comparisonSigma₁,comparisonDelta]
    obtain ⟨B,hB,hb⟩ := row_decay R C U Z hZ (fun _ => 1) 1 0 (by norm_num) (by norm_num)
      (by intro w hw; simp)
    have heq : ∀ ξ z : ℂ,
        PrincipalWShift.clearedKernel Z R.W.M R.W.W1Hat R.L R.L (fun _ => 1)
          (correction R C U) ξ 1 z =
        PrincipalWShift.residueKernel Z R.W.M R.W.W1Hat R.L R.L (correction R C U) ξ z := by
      intro ξ z
      simp [PrincipalWShift.clearedKernel,PrincipalWShift.residueKernel,comparisonRealPower]
    have hm := (row_measurable R C U Z 1 hs (fun _ => 1) measurable_const).comp
      (show Measurable (fun t : ℝ × ℝ => (t.1,(0 : ℝ),t.2)) by fun_prop)
    have hm' : Measurable (fun t : ℝ × ℝ => PrincipalWShift.residueKernel Z R.W.M R.W.W1Hat
        R.L R.L (correction R C U) (vline comparisonSigma₁ t.1) (vline comparisonZeta₁ t.2)) := by
      simpa only [Function.comp_def,vline,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_one,heq] using hm
    have hg := (decayHeight_integrable.mul_prod decayHeight_integrable).const_mul B
    have hi : Integrable (fun t : ℝ × ℝ => PrincipalWShift.residueKernel Z R.W.M R.W.W1Hat
        R.L R.L (correction R C U) (vline comparisonSigma₁ t.1) (vline comparisonZeta₁ t.2)) := by
      apply hg.mono' hm'.aestronglyMeasurable
      apply Filter.Eventually.of_forall
      intro t
      have hh := hb (vline comparisonSigma₁ t.1) 1 (vline comparisonZeta₁ t.2)
        (vline_re _ _) (vline_re _ _) (by simpa only [comparisonClosedStrip,Set.mem_setOf_eq,
          Complex.one_re,Set.mem_Icc] using hs)
      rw [heq] at hh
      simpa [vline_im,decayHeight,mul_assoc] using hh
    simpa only [vline] using hi

end
end DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.PrincipalResidueKernelContourBounds
section









section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs
noncomputable section
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem tail_envelope_bound (t ν : ℝ) :
    comparisonHeightEnvelope 4 t 0 ν ≤ Real.exp 2 *
      (1 + |t|) ^ (-2 : ℝ) * (1 + |ν|) ^ (-2 : ℝ) := by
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
  have hz : (1+|ν|)^(-4 : ℝ) = (1+|ν|)^(-2 : ℝ) * (1+|ν|)^(-2 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  simp only [comparisonHeightEnvelope, abs_zero, add_zero, Real.one_rpow, mul_one]
  rw [hz, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hmain (by positivity)

theorem z_residue_kernel_uniform_tail_decay
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (hC : R.probe.correction = C.correction)
    (U : CorrectionFactors.Frequency C) (hU : U.u = 1)
    (Z : ℝ) (hZ : 1 ≤ Z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ z : ℂ, ξ.re = comparisonSigma₁ →
      z ∈ comparisonClosedStrip PrincipalZShift.zLine comparisonZeta₁ →
      1 ≤ |z.im| →
      ‖PrincipalWShift.residueKernel Z R.W.M R.W.W1Hat R.L R.L
        (correction R C U) ξ z‖ ≤
        B * (1 + |ξ.im|) ^ (-2 : ℝ) * (1 + |z.im|) ^ (-2 : ℝ) := by
  obtain ⟨AN, d, hAN, hd, hN⟩ := PrincipalNumerator.stripNumerator_bound_away_pole
     R (9/10) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨BL, hBL, hL⟩ := PrincipalNumerator.rightHalfPlane_reciprocal_bound R
    comparisonSigma₁ (by norm_num [comparisonSigma₁, comparisonDelta])
  obtain ⟨BH, hBH, hH⟩ := (ThreeVariableProduct.three_variable_product C).2.1 1 (by norm_num)
  let CH := BH * (R.A.exteriorNorm U.ideal) ^ (1 : ℝ)
  have hCH : 0 ≤ CH := mul_nonneg hBH.le (Real.rpow_nonneg (by
    simp [SArithmeticData.exteriorNorm, idealNorm]) _)
  have hW : comparisonRapidStripDecay R.W.W1Hat 1 1 := by
    intro N hN
    obtain ⟨CW, hCW, hb⟩ := ProbeSheet.MellinProof.realWeight_mellin_rapid_on_strip
      R.probe.W1 1 1 N hN
    refine ⟨CW+1, by positivity, ?_⟩
    intro s hs
    have h := hb s.re hs s.im
    rw [Complex.re_add_im] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨BW, hBW, hweight⟩ := comparisonGaussianMellinWeight_polynomial_bound
    R.W.M R.W.W1Hat comparisonSigma₁ comparisonSigma₁ 1 1
    PrincipalZShift.zLine comparisonZeta₁ 4 0 d (le_refl _) (le_refl _)
    (by norm_num [PrincipalZShift.zLine, comparisonZeta₁, comparisonDelta])
    (by norm_num [PrincipalZShift.zLine]) (by norm_num) (by norm_num) hd
    (error_mellin_decay R) hW
  let SX := Real.exp ((1/2:ℝ) * Real.log (comparisonX Z))
  let SZ := Real.exp (2 * Real.log Z)
  have hX : 1 ≤ comparisonX Z := by
    unfold comparisonX
    exact Real.one_le_rpow hZ (by norm_num [comparisonA])
  have hlX := Real.log_nonneg hX
  have hlZ := Real.log_nonneg hZ
  refine ⟨SX * SZ * BW * (AN * 6 ^ d) * BL * CH * Real.exp 2,
    by dsimp [SX, SZ]; positivity, ?_⟩
  intro ξ z hξ hz hheight
  have hzr := hz
  simp only [comparisonClosedStrip, Set.mem_setOf_eq] at hzr
  have hN' := hN (6*z)
    (by norm_num [Complex.mul_re]; norm_num [PrincipalZShift.zLine] at hzr; linarith [hzr.1])
    (by norm_num [Complex.mul_re]; norm_num [comparisonZeta₁, comparisonDelta] at hzr; linarith [hzr.2])
    (by
      have hi := Complex.abs_im_le_norm (6*z-1)
      norm_num [Complex.mul_im, Complex.sub_im, abs_mul] at hi
      linarith)
  have hn : ‖R.L (6*z)‖ ≤ (AN * 6 ^ d) * (2+|z.im|)^d := by
    have hp : (2+|(6*z).im|)^d ≤ 6^d * (2+|z.im|)^d := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 6) (by positivity)]
      apply Real.rpow_le_rpow (by positivity) _ hd
      norm_num [Complex.mul_im, abs_mul]
      linarith [abs_nonneg z.im]
    exact hN'.trans ((mul_le_mul_of_nonneg_left hp hAN.le).trans_eq (by ring))
  have hl := hL ξ hξ.ge
  have hxOmega : (ξ,(1:ℂ),z) ∈ CorrectionFactors.Omega := by
    apply Or.inr
    dsimp [CorrectionFactors.omegaSecond]
    norm_num [hξ, comparisonSigma₁, comparisonDelta]
    norm_num [PrincipalZShift.zLine] at hzr
    linarith [hzr.1]
  have hh : ‖correction R C U ξ 1 z‖ ≤ CH := hH U (ξ,1,z) hxOmega
  have hsX : ‖comparisonRealPower (comparisonX Z) (1/2-z)‖ ≤ SX := by
    rw [MellinZeroFree.norm_comparisonRealPower]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re]
    norm_num
    norm_num [PrincipalZShift.zLine] at hzr
    nlinarith [hzr.1]
  have hsZ : ‖comparisonRealPower Z (ξ+z-1)‖ ≤ SZ := by
    rw [MellinZeroFree.norm_comparisonRealPower]
    apply Real.exp_le_exp.mpr
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hξ]
    norm_num [comparisonSigma₁, comparisonZeta₁, comparisonDelta] at hzr ⊢
    nlinarith [hzr.2]
  have hw := hweight ξ 1 z (by simp [comparisonClosedStrip, hξ])
    (by simp [comparisonClosedStrip]) hz
  simp only [Complex.one_im, abs_zero, add_zero, Real.rpow_zero, mul_one] at hw
  have he := tail_envelope_bound ξ.im z.im
  have hb : ‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat ξ 1 z‖ *
      (2+|z.im|)^d ≤ BW * Real.exp 2 * (1+|ξ.im|)^(-2:ℝ) * (1+|z.im|)^(-2:ℝ) :=
    hw.trans ((mul_le_mul_of_nonneg_left he hBW.le).trans_eq (by ring))
  have heq : ‖PrincipalWShift.residueKernel Z R.W.M R.W.W1Hat R.L R.L
      (correction R C U) ξ z‖ =
      ‖comparisonRealPower (comparisonX Z) (1/2-z)‖ *
      ‖comparisonRealPower Z (ξ+z-1)‖ *
      ‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat ξ 1 z‖ *
      (‖R.L (6*z)‖ * ‖(R.L ξ)⁻¹‖) * ‖correction R C U ξ 1 z‖ := by
    unfold PrincipalWShift.residueKernel comparisonGaussianMellinWeight
    simp only [norm_mul, norm_div, div_eq_mul_inv, norm_inv]
    ring
  rw [heq]
  calc
    _ ≤ SX * SZ * ‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat ξ 1 z‖ *
        (((AN * 6^d) * (2+|z.im|)^d) * BL) * CH := by
      gcongr
    _ = SX * SZ * (AN * 6^d) * BL * CH *
        (‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat ξ 1 z‖ * (2+|z.im|)^d) := by ring
    _ ≤ SX * SZ * (AN * 6^d) * BL * CH *
        (BW * Real.exp 2 * (1+|ξ.im|)^(-2:ℝ) * (1+|z.im|)^(-2:ℝ)) := by
      gcongr
    _ = _ := by ring

end
end DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs
noncomputable section
open MeasureTheory Complex
open scoped Classical NumberField Topology
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private lemma residue_envelope_integrable : Integrable (fun p : ℝ × ℝ =>
    Real.exp (-(p.1 + p.2) ^ 2) * (1 + |p.2|) ^ (-2 : ℝ)) := by
  have hg : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq_iff (b := (1 : ℝ))).mpr (by norm_num)
  have hi : Integrable (fun x : ℝ => (1 + |x|) ^ (-2 : ℝ)) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (r := 2) (μ := volume) (by simp))
  have hp := hg.mul_prod hi
  rw [← Measure.volume_eq_prod] at hp
  have hs := (measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)).integrable_comp_of_integrable hp
  convert hs using 1
  ext p
  simp only [Function.comp_def]

theorem z_residue_kernel_nonpolar_line_integrable
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (hC : R.probe.correction = C.correction)
    (U : CorrectionFactors.Frequency C) (hU : U.u = 1)
    (Z : ℝ) (hZ : 1 ≤ Z)
    (σz : ℝ) (hσz : σz ∈ Set.Icc PrincipalZShift.zLine comparisonZeta₁)
    (hne : σz ≠ 1 / 6) :
    Integrable (fun t : ℝ × ℝ =>
      PrincipalWShift.residueKernel Z R.W.M R.W.W1Hat R.L R.L
        (correction R C U)
        ((comparisonSigma₁ : ℂ) + (t.1 : ℂ) * Complex.I)
        ((σz : ℂ) + (t.2 : ℂ) * Complex.I)) := by
  let xi (t : ℝ × ℝ) : ℂ := comparisonSigma₁ + (t.1 : ℂ) * I
  let zz (t : ℝ × ℝ) : ℂ := σz + (t.2 : ℂ) * I
  have hx (t) : (xi t).re = comparisonSigma₁ := by simp [xi]
  have hz (t) : (zz t).re = σz := by simp [zz]
  have hpos : 0 < σz := lt_of_lt_of_le (by norm_num [PrincipalZShift.zLine]) hσz.1
  have hsep : 0 < |6 * σz - 1| := abs_pos.mpr (by
    intro he
    apply hne
    linarith)
  have homega (t) : (xi t, (1 : ℂ), zz t) ∈ CorrectionFactors.Omega := by
    apply Or.inr
    refine ⟨?_, ?_, ?_⟩
    · rw [hx]; norm_num [comparisonSigma₁, comparisonDelta]
    · norm_num
    · rw [hz]
      have hb := hσz.1
      dsimp [PrincipalZShift.zLine] at hb
      linarith
  have hc : Continuous (fun t : ℝ × ℝ => correction R C U (xi t) 1 (zz t)) := by
    have hh := CorrectionFactors.continuous_H_u C U
    have he : Continuous (fun t => (⟨(xi t, (1 : ℂ), zz t), homega t⟩ : CorrectionFactors.Omega)) := by
      apply Continuous.subtype_mk
      dsimp [xi, zz]
      fun_prop
    simpa only [Function.comp_def, CorrectionFactors.H_u, correction] using hh.comp he
  have hL : DifferentiableOn ℂ R.L {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    change DifferentiableOn ℂ (fun s => R.continuation.L s * ∏ v ∈ R.A.Sf,
      (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))) _
    apply R.continuation.L_holo.mul
    apply DifferentiableOn.fun_finsetProd
    intro v hv
    exact ((((differentiable_id.neg).mul_const
      (Real.log (idealNorm v.asIdeal) : ℂ)).cexp).const_mul
        (R.target v.asIdeal)).differentiableOn.const_sub 1
  have hlx : Continuous (fun t => R.L (xi t)) :=
    hL.continuousOn.comp_continuous (by dsimp [xi]; fun_prop) (by
      intro t
      refine ⟨?_, ?_⟩
      · rw [hx]; norm_num [comparisonSigma₁, comparisonDelta]
      · intro he
        have := congrArg Complex.re he
        rw [hx] at this
        norm_num [comparisonSigma₁, comparisonDelta] at this)
  have hlz : Continuous (fun t => R.L (6 * zz t)) :=
    hL.continuousOn.comp_continuous (by dsimp [zz]; fun_prop) (by
      intro t
      refine ⟨?_, ?_⟩
      · simp [hz]
        positivity
      · intro he
        have := congrArg Complex.re he
        simp [hz] at this
        apply hne
        linarith)
  have hm := (error_mellin_measurable R).comp (show Measurable zz by dsimp [zz]; fun_prop)
  have hmeas : Measurable (fun t : ℝ × ℝ =>
      PrincipalWShift.residueKernel Z R.W.M R.W.W1Hat R.L R.L (correction R C U) (xi t) (zz t)) := by
    unfold PrincipalWShift.residueKernel comparisonRealPower
    apply Measurable.mul _ hc.measurable
    apply Measurable.mul _ (hlz.measurable.div hlx.measurable)
    apply Measurable.mul _ measurable_const
    apply Measurable.mul _ hm
    dsimp [xi, zz]
    fun_prop
  obtain ⟨BN, d, hBN, hd, hbN⟩ := PrincipalNumerator.stripNumerator_bound_away_pole R
    (6 * σz) (6 * σz) |6 * σz - 1| (by positivity) (le_refl _)
    (by nlinarith [hσz.2, show comparisonZeta₁ < (2 : ℝ) / 3 by norm_num [comparisonZeta₁, comparisonDelta]]) hsep
  have hn (z : ℂ) (hz : z.re = σz) :
      ‖R.L (6 * z)‖ ≤ (BN * 6 ^ d) * (2 + |z.im|) ^ d := by
    have hb := hbN (6*z) (by simp [hz]) (by simp [hz]) (by
      simpa [hz] using Complex.abs_re_le_norm (6*z-1))
    have him : (6*z).im = 6*z.im := by simp
    rw [him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at hb
    calc ‖R.L (6*z)‖ ≤ BN * (2 + 6 * |z.im|) ^ d := hb
      _ ≤ BN * (6 * (2 + |z.im|)) ^ d := by
        apply mul_le_mul_of_nonneg_left _ hBN.le
        apply Real.rpow_le_rpow (by positivity) _ hd
        linarith [abs_nonneg z.im]
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  obtain ⟨BL, hBL, hbL⟩ := PrincipalNumerator.rightHalfPlane_reciprocal_bound R comparisonSigma₁
    (by norm_num [comparisonSigma₁, comparisonDelta])
  obtain ⟨BH, hBH, hbH⟩ := CorrectionFactors.H_u_uniform_subpower_bound C 1 (by norm_num)
  let CH := BH * (R.A.exteriorNorm U.ideal) ^ (1 : ℝ)
  have hCH : 0 ≤ CH := mul_nonneg hBH.le (Real.rpow_nonneg (by
    simp [SArithmeticData.exteriorNorm, idealNorm]) _)
  have hh (t) : ‖correction R C U (xi t) 1 (zz t)‖ ≤ CH :=
    hbH U (xi t, 1, zz t) (homega t)
  have hneTrace : ∀ v, R.probe.finiteTrace v ≠ 1 := by
    intro v he
    obtain ⟨x, hx⟩ := R.probe.finiteTrace_ne_one R.A R.σ R.target R.traceBad v
    exact hx (by rw [he]; rfl)
  obtain ⟨dt, hdt, hdis, hsheet⟩ := probe_sheet_mellin_estimates F R.A
    R.probe.finiteTrace R.probe.continuousTrace R.probe.traceCompatible hneTrace
    R.probe.additiveMeasure R.probe.multiplicativeMeasure
    R.probe.additiveHaar R.probe.multiplicativeHaar (Classical.choice inferInstance)
    R.probe.W0 R.probe.W1 R.probe.annular R.probe.compactSupport R.probe.supportUnits
  rcases hsheet with ⟨_, _, _, _, _, _, hWd, _⟩
  have hwdecay : comparisonRapidStripDecay R.W.W1Hat 1 1 := by
    intro B hB
    obtain ⟨K, hK, hb⟩ := hWd 1 1 B (le_refl _) hB
    refine ⟨K+1, by linarith, ?_⟩
    intro w hw
    have hh := hb w.re hw w.im
    rw [Complex.re_add_im] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _))
  obtain ⟨BW, hBW, hbW⟩ := comparisonGaussianMellinWeight_polynomial_bound R.W.M R.W.W1Hat
    comparisonSigma₁ comparisonSigma₁ 1 1 PrincipalZShift.zLine comparisonZeta₁ 2 0 d
    (le_refl _) (le_refl _) (by norm_num [PrincipalZShift.zLine, comparisonZeta₁, comparisonDelta])
    (by norm_num [PrincipalZShift.zLine]) (by norm_num) (by norm_num) hd (error_mellin_decay R) hwdecay
  let scale := Real.exp ((1/2-σz) * Real.log (comparisonX Z)) *
    Real.exp ((comparisonSigma₁+σz-1) * Real.log Z)
  have hs (t) : ‖comparisonRealPower (comparisonX Z) (1/2-zz t) *
      comparisonRealPower Z (xi t+zz t-1)‖ = scale := by
    rw [norm_mul, MellinZeroFree.norm_comparisonRealPower, MellinZeroFree.norm_comparisonRealPower]
    simp [scale, hx, hz]
  let K := scale * BW * (BN * 6 ^ d) * BL * CH
  have hbound (t : ℝ × ℝ) :
      ‖PrincipalWShift.residueKernel Z R.W.M R.W.W1Hat R.L R.L (correction R C U) (xi t) (zz t)‖ ≤
        K * (Real.exp (-(t.1+t.2)^2) * (1+|t.2|)^(-2 : ℝ)) := by
    have hw := hbW (xi t) 1 (zz t) (by simp [comparisonClosedStrip, hx])
      (by norm_num [comparisonClosedStrip]) (by simpa [comparisonClosedStrip, hz] using hσz)
    simp only [Real.rpow_zero, mul_one] at hw
    have hl := hbL (xi t) (by rw [hx])
    have hnum := hn (zz t) (hz t)
    have hc := hh t
    have heq : PrincipalWShift.residueKernel Z R.W.M R.W.W1Hat R.L R.L (correction R C U) (xi t) (zz t) =
      (comparisonRealPower (comparisonX Z) (1/2-zz t) * comparisonRealPower Z (xi t+zz t-1)) *
      comparisonGaussianMellinWeight R.W.M R.W.W1Hat (xi t) 1 (zz t) *
      (R.L (6*zz t) * (R.L (xi t))⁻¹) * correction R C U (xi t) 1 (zz t) := by
      unfold PrincipalWShift.residueKernel comparisonGaussianMellinWeight
      simp only [div_eq_mul_inv]
      ring
    rw [heq, norm_mul, norm_mul, norm_mul, hs, norm_mul]
    calc scale * ‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat (xi t) 1 (zz t)‖ *
          (‖R.L (6*zz t)‖ * ‖(R.L (xi t))⁻¹‖) * ‖correction R C U (xi t) 1 (zz t)‖
        ≤ scale * ‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat (xi t) 1 (zz t)‖ *
          (((BN * 6 ^ d) * (2+|(zz t).im|)^d) * BL) * CH := by
          gcongr
      _ = (scale * (BN * 6 ^ d) * BL * CH) *
          (‖comparisonGaussianMellinWeight R.W.M R.W.W1Hat (xi t) 1 (zz t)‖ * (2+|(zz t).im|)^d) := by ring
      _ ≤ (scale * (BN * 6 ^ d) * BL * CH) *
          (BW * comparisonHeightEnvelope 2 (xi t).im 0 (zz t).im) := by
          apply mul_le_mul_of_nonneg_left hw
          dsimp [scale]; positivity
      _ = _ := by
          simp [K, comparisonHeightEnvelope, xi, zz]
          ring
  exact (residue_envelope_integrable.const_mul K).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

end
end DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs
noncomputable section
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem z_regularization_off_pole (R : PrincipalMellin.ActualRecipe S η) (z : ℂ)
    (hz : 0 < z.re) (hne : z ≠ 1 / 6) :
    regularization R (6*z) = (6*z-1) * R.L (6*z) := by
  have hs : 0 < (6*z).re := by simp only [Complex.mul_re]; norm_num; linarith
  have hsne : 6*z ≠ 1 := by intro h; apply hne; linear_combination h / 6
  unfold regularization PrincipalMellin.ActualRecipe.L comparisonPrincipalIncompleteL
  rw [R.continuation.regularized _ hs hsne]
  ring

theorem z_clearedKernel_differentiableOn (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (U : CorrectionFactors.Frequency C) (Z : ℝ) (ξ : ℂ)
    (hξ : ξ.re = comparisonSigma₁) :
    DifferentiableOn ℂ
      (fun z => PrincipalZShift.clearedKernel Z R.W.M R.W.W1Hat R.L
        (regularization R) (correction R C U) ξ z)
      {z : ℂ | PrincipalZShift.zLine - 1 / 100000 < z.re} := by
  let V : Set ℂ := {z : ℂ | PrincipalZShift.zLine - 1 / 100000 < z.re}
  have hpos : ∀ z ∈ V, 0 < z.re := by
    intro z hz
    dsimp [V, PrincipalZShift.zLine] at hz
    linarith
  have hcorr : DifferentiableOn ℂ (fun z => correction R C U ξ 1 z) V := by
    apply (CorrectionFactors.differentiableOn_H_u_z C U ξ 1).mono
    intro z hz
    apply Or.inr
    refine ⟨?_, ?_, ?_⟩
    · rw [hξ]; norm_num [comparisonSigma₁, comparisonDelta]
    · norm_num
    · exact hz
  have hM : DifferentiableOn ℂ R.W.M V :=
    (ContinuationSteps.actual_mellin_weight_far_inputs R).1.mono hpos
  have hreg : DifferentiableOn ℂ (regularization R) {s : ℂ | 0 < s.re} := by
    apply R.continuation.R_holo.mul
    apply DifferentiableOn.fun_finsetProd
    intro v hv
    exact ((((differentiable_id.neg).mul_const
      (Real.log (idealNorm v.asIdeal) : ℂ)).cexp).const_mul
        (R.target v.asIdeal)).differentiableOn.const_sub 1
  have hreg6 : DifferentiableOn ℂ (fun z => regularization R (6*z)) V := by
    apply hreg.comp (differentiable_id.const_mul 6).differentiableOn
    intro z hz
    dsimp
    have hp := hpos z hz
    simp only [Complex.mul_re]; norm_num; linarith
  have hpX : DifferentiableOn ℂ
      (fun z : ℂ => comparisonRealPower (comparisonX Z) (1/2-z)) V :=
    (((differentiable_id.const_sub (1/2)).mul_const
      (Real.log (comparisonX Z) : ℂ)).cexp).differentiableOn
  have hpZ : DifferentiableOn ℂ
      (fun z : ℂ => comparisonRealPower Z (ξ+z-1)) V :=
    ((((differentiable_id.const_add ξ).sub_const 1).mul_const
      (Real.log Z : ℂ)).cexp).differentiableOn
  have hE : DifferentiableOn ℂ (fun z : ℂ => Complex.exp ((ξ+z-1)^2)) V :=
    (((differentiable_id.const_add ξ).sub_const 1).pow 2).cexp.differentiableOn
  exact (((((hpX.mul hpZ).mul hE).mul hM).mul_const (R.W.W1Hat 1)).mul
    ((hreg6.div_const 6).div_const (R.L ξ))).mul hcorr

open MeasureTheory

theorem z_residue_integrable (R : PrincipalMellin.ActualRecipe S η) (Z : ℝ) (hZ : 1 ≤ Z) :
    Integrable (fun t : ℝ => PrincipalZShift.transformKernel Z R.L R.H
      ((comparisonSigma₁ : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨_, _, hG, hb, _⟩ := PrincipalMellin.actual_principal_spectral_properties S η R
  obtain ⟨C, hC, hbound⟩ := hb comparisonSigma₁ comparisonSigma₁
    (by norm_num [comparisonSigma₁, comparisonDelta]) le_rfl
  let B : ℝ := Real.exp ((comparisonSigma₁ - 8 / 15) * Real.log Z)
  have hB : 0 < B := Real.exp_pos _
  have heq (s : ℂ) : PrincipalZShift.transformKernel Z R.L R.H s =
      comparisonRealPower Z (comparisonC s) * R.G s := by
    unfold PrincipalZShift.transformKernel PrincipalMellin.ActualRecipe.G
      PrincipalMellin.ActualRecipe.N
    ring
  have hcont : Continuous (fun t : ℝ => PrincipalZShift.transformKernel Z R.L R.H
      ((comparisonSigma₁ : ℂ) + (t : ℂ) * Complex.I)) := by
    have hline : ∀ t : ℝ, 1 < (((comparisonSigma₁ : ℂ) + (t : ℂ) * Complex.I)).re := by
      intro t; simp; norm_num [comparisonSigma₁, comparisonDelta]
    have hGG : Continuous (fun t : ℝ => R.G ((comparisonSigma₁ : ℂ) + (t : ℂ) * Complex.I)) :=
      hG.continuousOn.comp_continuous (by fun_prop) hline
    simp_rw [heq]
    have hp : Continuous (fun t : ℝ => comparisonRealPower Z
        (comparisonC ((comparisonSigma₁ : ℂ) + (t : ℂ) * Complex.I))) := by
      unfold comparisonRealPower comparisonC
      fun_prop
    exact hp.mul hGG
  apply ((integrable_inv_one_add_sq).const_mul (B*C)).mono' hcont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [heq, norm_mul]
  have hp : ‖comparisonRealPower Z
      (comparisonC ((comparisonSigma₁ : ℂ) + (t : ℂ) * Complex.I))‖ = B := by
    rw [MellinZeroFree.norm_comparisonRealPower]
    simp [comparisonC, B]
  rw [hp]
  have hg : ‖R.G ((comparisonSigma₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1+t^2) :=
    hbound comparisonSigma₁ ⟨le_rfl, le_rfl⟩ t
  calc
    _ ≤ B * (C / (1+t^2)) := mul_le_mul_of_nonneg_left hg hB.le
    _ = _ := by ring

theorem z_contour
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (hC : R.probe.correction = C.correction)
    (U : CorrectionFactors.Frequency C) (hU : U.u = 1)
    (Z : ℝ) (hZ : 1 ≤ Z) :
    Nonempty (PrincipalZShift.ZContourConditions Z R.W.M R.W.W1Hat R.L R.L
      (regularization R) R.H (correction R C U)) := by
  obtain ⟨B, hB, hdecay⟩ :=
    z_residue_kernel_uniform_tail_decay R C hC U hU Z hZ
  refine ⟨{
    U := {z : ℂ | PrincipalZShift.zLine - 1 / 100000 < z.re}
    C := B
    C_nonneg := hB
    open_U := isOpen_lt continuous_const Complex.continuous_re
    strip := ?_
    regularization := ?_
    holomorphic := fun ξ hξ => z_clearedKernel_differentiableOn R C U Z ξ hξ
    decay := hdecay
    endpoints := ?_
    residue := z_residue_integrable R Z hZ
  }⟩
  · intro z hz
    change PrincipalZShift.zLine ≤ z.re ∧ z.re ≤ comparisonZeta₁ at hz
    change PrincipalZShift.zLine - 1 / 100000 < z.re
    linarith [hz.1]
  · intro z hz hne
    apply z_regularization_off_pole R z _ hne
    change PrincipalZShift.zLine - 1 / 100000 < z.re at hz
    norm_num [PrincipalZShift.zLine] at hz
    linarith
  · intro σz hσz
    apply z_residue_kernel_nonpolar_line_integrable R C hC U hU Z hZ σz
    · rcases hσz with hσz | hσz
      · subst σz
        norm_num [PrincipalZShift.zLine, comparisonZeta₁, comparisonDelta]
      · have heq : σz = comparisonZeta₁ := hσz
        subst σz
        norm_num [PrincipalZShift.zLine, comparisonZeta₁, comparisonDelta]
    · rcases hσz with hσz | hσz
      · subst σz
        norm_num [PrincipalZShift.zLine]
      · have heq : σz = comparisonZeta₁ := hσz
        subst σz
        norm_num [comparisonZeta₁, comparisonDelta]

end
end DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs

end

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.PrincipalSpectralResidueEstimate
section










namespace DedekindZetaZeroFree.PrincipalMellinComparison

open Filter Asymptotics

noncomputable section
open scoped Classical
open MeasureTheory

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

@[simp] theorem frequencyNorm_principalFrequency
    (R : PrincipalMellin.ActualRecipe S η) :
    frequencyNorm R (principalFrequency R) = 1 := by
  simp only [frequencyNorm, principalFrequency, FiniteTransform.exteriorNorm,
    FiniteTransform.Residue, Ideal.span_singleton_one]
  haveI : Subsingleton (R.A.R.toSubring ⧸ (⊤ : Ideal R.A.R.toSubring)) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  simp

theorem principalInitialIntegral_eq_J_of_initial_euler
    (R : PrincipalMellin.ActualRecipe S η)
    (H : ℂ → ℂ → ℂ → ℂ)
    (hEuler : ∀ ξ w z : ℂ, ξ.re = 4 → w.re = 4 → z.re = 2 →
      separatedSeries R (principalFrequency R) ξ w z =
        (R.L (6 * z) * R.L w / R.L ξ) * H ξ w z)
    (Z : ℝ) (hZ : 0 < Z) :
    principalInitialIntegral R Z =
      PrincipalWShift.J Z R.W.M R.W.W1Hat R.L R.L H 4 4 2 := by
  unfold principalInitialIntegral initialFrequencyIntegral
    comparisonFrequencyIntegral PrincipalWShift.J comparisonTripleVerticalIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [Finset.sum_singleton]
  rw [comparisonFrequencyKernel, frequencyNorm_principalFrequency,
    hEuler _ _ _ (by simp) (by simp) (by simp)]
  have hpower (ξ w z : ℂ) :
      comparisonRealPower (comparisonX Z) (1 / 2 - z) *
        comparisonRealPower Z (ξ + z - 1) *
        comparisonRealPower (comparisonY Z) (w - 1) =
      comparisonRealPower Z ((comparisonA : ℂ) / 2 + ξ - 1 +
        (comparisonH₀ : ℂ) * z + (comparisonB : ℂ) * (w - 1)) := by
    unfold comparisonRealPower comparisonX comparisonY
    rw [Real.log_rpow hZ, Real.log_rpow hZ]
    simp only [Complex.ofReal_mul]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    norm_num [comparisonA, comparisonB, comparisonH₀]
    ring
  rw [PrincipalWShift.kernel, hpower]
  simp only [comparisonRealPower, Real.log_one, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one]
  ring

def principalRegularization (R : PrincipalMellin.ActualRecipe S η) (s : ℂ) : ℂ :=
  R.continuation.R s * ∏ v ∈ R.A.Sf,
    (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))

@[simp] theorem principalRegularization_at_one
    (R : PrincipalMellin.ActualRecipe S η) :
    principalRegularization R 1 =
      comparisonPrincipalResidue F R.A R.target R.probe.principal R.continuation := rfl

theorem principal_coefficient_field_trace
    (R : PrincipalMellin.ActualRecipe S η) (x : F) :
    R.probe.coefficients.additiveCharacter x = (R.A.fieldTraceCharacter x : ℂ) := by
  rw [R.probe.sameTrace, PrincipalProbeConstruction.Inputs.fieldTrace_phase]
  congr 1
  funext v
  exact R.normalization.sameFiniteTrace v

def principalArithmeticContext (R : PrincipalMellin.ActualRecipe S η) :
    R.A.GeneralArithmeticContext R.σ R.target R.traceBad := by
  let A := R.A
  let D := R.probe.correction
  letI : Subsingleton (ClassGroup A.R) := R.classKilled
  have hl := ArithmeticContext.actual_hilbert_lagrangian_properties
    A R.classKilled D.H D.B D.H_actual D.B_complement
  exact {
    principal := A.principalIdealRing_of_classGroup_subsingleton R.classKilled
    classGroup_trivial := R.classKilled
    fractional_principal := fun I hI => exists_unit_of_isPrincipal I
      (ClassGroup.isPrincipal_coeSubmodule_of_isUnit I hI) hI.ne_zero
    unit_injective := A.unitQuotientClass_injective R.classKilled
    unit_image := A.unitQuotientClass_range
    correction := D
    units_lagrangian := hl.1
    primary_two := hl.2.1
    primary_three := hl.2.2
    reciprocity := ArithmeticContext.actual_hilbert_sextic_reciprocity
      A D.H D.B D.H_actual D.B_complement
    allowed_integral := fun I =>
      A.exists_allowed_integral_generator R.classKilled D.H D.B D.B_complement I
    allowed_unique := fun I a b ha hb =>
      A.allowed_generator_unique_mod_sixth R.classKilled D.H D.B D.B_complement I a b ha hb
    normOne_compact := ArithmeticContext.normOne_sixth_unit_quotient_compact A
    prime_target := fun I v hIv p hp a ha hap x hx =>
      D.prime_theta I v hIv p hp a ha hap x hx }

theorem principal_arithmetic_binding (R : PrincipalMellin.ActualRecipe S η)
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

theorem principal_arithmetic_compatibility (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (hC : R.probe.correction = C.correction) :
    WeightedFiniteCoefficient.ArithmeticCompatibility R.A R.probe.coefficients
      R.σ R.target R.traceBad C.correction := by
  exact PrincipalCorrection.probe_arithmetic_compatibility C R.probe hC
    (principal_arithmetic_binding R C hC)

theorem principal_actual_arithmetic_compatibility
    (R : PrincipalMellin.ActualRecipe S η) :
    WeightedFiniteCoefficient.ArithmeticCompatibility R.A R.probe.coefficients
      R.σ R.target R.traceBad (principalArithmeticContext R).correction := by
  exact principal_arithmetic_compatibility R (principalArithmeticContext R) rfl

def principalEulerFrequency (R : PrincipalMellin.ActualRecipe S η) :
    CorrectionFactors.Frequency (principalArithmeticContext R) where
  u := 1
  ideal := ⟨⊤, top_ne_bot, by simp⟩
  generates := by
    constructor
    · exact one_ne_zero
    · simp [SArithmeticData.extendIdeal, Ideal.map_top]
  allowed := by
    convert (principalArithmeticContext R).correction.B.one_mem using 1
    simp [SArithmeticData.IsAllowed]
  sixthFree := by
    intro p
    simp only [idealPrimeExponent]
    have ht : UniqueFactorizationMonoid.normalizedFactors
        (⊤ : Ideal (NumberField.RingOfIntegers F)) = 0 :=
      by simpa only [Ideal.one_eq_top] using
        (UniqueFactorizationMonoid.normalizedFactors_one
          (α := Ideal (NumberField.RingOfIntegers F)))
    rw [ht]
    simp

def principalContourCorrection (R : PrincipalMellin.ActualRecipe S η) (ξ w z : ℂ) : ℂ :=
  ∏' p : LocalFiniteSums.ExteriorPrime R.A,
    CorrectionFactors.localFactor (principalArithmeticContext R) (principalEulerFrequency R)
      p ξ w z

theorem principalContourCorrection_bound (R : PrincipalMellin.ActualRecipe S η) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ w z : ℂ, (ξ, w, z) ∈ CorrectionFactors.Omega →
      ‖principalContourCorrection R ξ w z‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ :=
    (ThreeVariableProduct.three_variable_product (principalArithmeticContext R)).2.1 1
      (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro ξ w z hx
  have h := hb (principalEulerFrequency R) (ξ, w, z) hx
  simpa [principalContourCorrection, CorrectionFactors.H_u, principalEulerFrequency,
    SArithmeticData.exteriorNorm, idealNorm] using h

theorem principalContourCorrection_error_bound (R : PrincipalMellin.ActualRecipe S η) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ w z : ℂ, ξ.re = comparisonSigma₁ →
      ((w.re = 19 / 20 ∧ z.re = comparisonZeta₁) ∨
        (w = 1 ∧ z.re = PrincipalZShift.zLine)) → ‖principalContourCorrection R ξ w z‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := principalContourCorrection_bound R
  refine ⟨B, hB, ?_⟩
  intro ξ w z hξ hwz
  apply hb
  apply Or.inr
  rcases hwz with ⟨hw, hz⟩ | ⟨rfl, hz⟩ <;>
    norm_num [CorrectionFactors.omegaSecond, hξ, hz, comparisonSigma₁,
      comparisonDelta, comparisonZeta₁, PrincipalZShift.zLine] at *
  linarith

theorem principalContourCorrection_principal_specialization (R : PrincipalMellin.ActualRecipe S η)
    (ξ : ℂ) (hξ : (499 / 500 : ℝ) - 1 / 100000 < ξ.re) :
    principalContourCorrection R ξ 1 (1 / 6) =
      CorrectionFactors.H_eta (principalArithmeticContext R) ξ := by
  obtain ⟨hm, hh⟩ :=
    (PrincipalCorrection.principal_specialization (principalArithmeticContext R)
      (principalEulerFrequency R) rfl).2 ξ hξ
  exact hh

theorem principal_theta_at_euler_generator (R : PrincipalMellin.ActualRecipe S η)
    (p : LocalFiniteSums.ExteriorPrime R.A) :
    R.probe.coefficients.theta (R.probe.coefficients.generator (LocalFiniteSums.primeIdeal p)) =
      LocalFiniteSums.vartheta (principalArithmeticContext R) p := by
  let C := principalArithmeticContext R
  let D := R.probe.coefficients
  have hD := principal_actual_arithmetic_compatibility R
  rw [hD.theta_recipe _ (D.generates _).1]
  change WeightedFiniteCoefficient.Proof.thetaHom R.A
    (R.A.correctionTheta C.correction.Λ C.correction.G C.correction.η_id)
    (WeightedFiniteCoefficient.fieldUnit R.A _ _) = _
  rw [WeightedFiniteCoefficient.Proof.theta_associated R.A _ C.correction.theta_unit
    _ _ (D.generates _).1 (LocalFiniteSums.generator_generates C p).1
    ((D.generates _).2.trans (LocalFiniteSums.generator_generates C p).2.symm)]
  rfl

def principalEulerPrimeEquiv (R : PrincipalMellin.ActualRecipe S η) :
    LocalFiniteSums.ExteriorPrime R.A ≃ ExteriorIdealEuler.PrimeIndex R.A.cS where
  toFun p := ⟨LocalFiniteSums.primeIdeal p, p.val.prime⟩
  invFun p := ⟨⟨p.val.val, (Ideal.prime_iff_isPrime p.val.property.1).mp p.property,
    p.val.property.1⟩, p.val.property.2⟩
  left_inv p := by rfl
  right_inv p := by rfl

theorem principal_localCorrection_eq_h_p (R : PrincipalMellin.ActualRecipe S η)
    (p : LocalFiniteSums.ExteriorPrime R.A) (s : ℂ) :
    R.localCorrection (principalEulerPrimeEquiv R p) s =
      CorrectionFactors.h_p (principalArithmeticContext R) p s := by
  unfold PrincipalMellin.ActualRecipe.localCorrection
  change Audit.Euler.principalCorrection (idealNorm p.val.asIdeal : ℂ)⁻¹
    (R.target p.val.asIdeal * comparisonRealPower (idealNorm p.val.asIdeal) (-s))
    (R.probe.coefficients.theta (R.probe.coefficients.generator
        (LocalFiniteSums.primeIdeal p)) ^ 6 *
      comparisonRealPower (idealNorm p.val.asIdeal) (3 - 6 * s)) = _
  rw [principal_theta_at_euler_generator]
  unfold Audit.Euler.principalCorrection CorrectionFactors.h_p LocalFiniteSums.qPower
    LocalFiniteSums.Q SArithmeticData.exteriorNorm LocalFiniteSums.primeIdeal
  have hn : 0 < idealNorm p.val.asIdeal := by
    unfold idealNorm
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr p.val.ne_bot)
  have hm : comparisonRealPower (idealNorm p.val.asIdeal) (-1) =
      (idealNorm p.val.asIdeal : ℂ)⁻¹ := by
    rw [comparisonRealPower]
    have h := Complex.exp_neg ((Real.log (idealNorm p.val.asIdeal) : ℂ))
    simpa [← Complex.ofReal_exp, Real.exp_log hn] using h
  have h2 : comparisonRealPower (idealNorm p.val.asIdeal) (-2) =
      (idealNorm p.val.asIdeal : ℂ)⁻¹ ^ 2 := by
    rw [← hm, comparisonRealPower, comparisonRealPower, pow_two, ← Complex.exp_add]
    congr 1
    ring
  have he2 : (idealNorm p.val.asIdeal : ℂ)⁻¹ *
      comparisonRealPower (idealNorm p.val.asIdeal) (3 - 6 * s) =
      comparisonRealPower (idealNorm p.val.asIdeal) (2 - 6 * s) := by
    rw [← hm, comparisonRealPower, comparisonRealPower, comparisonRealPower,
      ← Complex.exp_add]
    congr 1
    ring
  change _ = (1 - comparisonRealPower (idealNorm p.val.asIdeal) (-2)) *
    (1 - (1 - comparisonRealPower (idealNorm p.val.asIdeal) (-1)) * R.target p.val.asIdeal *
      comparisonRealPower (idealNorm p.val.asIdeal) (-s) -
      LocalFiniteSums.vartheta (principalArithmeticContext R) p ^ 6 *
        comparisonRealPower (idealNorm p.val.asIdeal) (2 - 6 * s)) /
    ((1 - LocalFiniteSums.vartheta (principalArithmeticContext R) p ^ 6 *
        comparisonRealPower (idealNorm p.val.asIdeal) (3 - 6 * s)) *
      (1 - R.target p.val.asIdeal * comparisonRealPower (idealNorm p.val.asIdeal) (-s)))
  rw [h2, hm, ← he2]
  ring

theorem principal_H_eq_H_eta (R : PrincipalMellin.ActualRecipe S η) (s : ℂ) :
    R.H s = CorrectionFactors.H_eta (principalArithmeticContext R) s := by
  unfold PrincipalMellin.ActualRecipe.H CorrectionFactors.H_eta
  rw [← (principalEulerPrimeEquiv R).tprod_eq]
  apply tprod_congr
  intro p
  exact principal_localCorrection_eq_h_p R p s

theorem principalContourCorrection_at_double_residue
    (R : PrincipalMellin.ActualRecipe S η) (ξ : ℂ)
    (hξ : (499 / 500 : ℝ) - 1 / 100000 < ξ.re) :
    principalContourCorrection R ξ 1 (1 / 6) = R.H ξ := by
  rw [principal_H_eq_H_eta]
  exact principalContourCorrection_principal_specialization R ξ hξ

theorem principal_real_weight_measurable (R : PrincipalMellin.ActualRecipe S η) : Measurable R.W.W1Hat :=
  (ProbeSheet.MellinProof.realWeight_mellin_differentiable R.probe.W1).continuous.measurable

theorem principal_real_weight_rapid_strip_decay (R : PrincipalMellin.ActualRecipe S η) (a b : ℝ) :
    comparisonRapidStripDecay R.W.W1Hat a b := by
  intro N hN
  obtain ⟨C, hC, hb⟩ :=
    ProbeSheet.MellinProof.realWeight_mellin_rapid_on_strip R.probe.W1 a b N hN
  refine ⟨C + 1, by positivity, ?_⟩
  intro s hs
  have h := hb s.re hs s.im
  have heq : (s.re : ℂ) + (s.im : ℂ) * Complex.I = s := Complex.re_add_im s
  rw [heq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _))

private theorem principal_frequency_exponent_zero (R : PrincipalMellin.ActualRecipe S η)
    (p : LocalFiniteSums.ExteriorPrime R.A) :
    ((principalEulerFrequency R).j p).val = 0 := by
  simp only [CorrectionFactors.Frequency.j, principalEulerFrequency, idealPrimeExponent]
  have ht : UniqueFactorizationMonoid.normalizedFactors
      (⊤ : Ideal (NumberField.RingOfIntegers F)) = 0 :=
    by simpa only [Ideal.one_eq_top] using
      (UniqueFactorizationMonoid.normalizedFactors_one
        (α := Ideal (NumberField.RingOfIntegers F)))
  rw [ht]
  simp

theorem principalContourCorrection_measurable (R : PrincipalMellin.ActualRecipe S η) :
    Measurable (fun p : ℂ × ℂ × ℂ => principalContourCorrection R p.1 p.2.1 p.2.2) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (NumberField.RingOfIntegers F) :=
    Function.Injective.countable NumberField.RingOfIntegers.coe_injective
  letI : Countable (Ideal (NumberField.RingOfIntegers F)) := by
    have h : Function.Surjective (fun s : Finset (NumberField.RingOfIntegers F) =>
        Ideal.span (↑s : Set (NumberField.RingOfIntegers F))) := by
      intro I
      exact IsNoetherian.noetherian I
    exact h.countable
  unfold principalContourCorrection
  apply Measurable.tprod
  intro p
  simp only [CorrectionFactors.localFactor, principal_frequency_exponent_zero, ↓reduceIte]
  unfold CorrectionFactors.goodFactor CorrectionFactors.goodRational
    CorrectionFactors.V CorrectionFactors.W CorrectionFactors.D CorrectionFactors.E
    LocalFiniteSums.qPower
  simp only [CorrectionFactors.V, LocalFiniteSums.qPower]
  fun_prop

theorem principal_L_differentiableOn (R : PrincipalMellin.ActualRecipe S η) :
    DifferentiableOn ℂ R.L {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  apply R.continuation.L_holo.mul
  apply DifferentiableOn.fun_finsetProd
  intro v hv
  exact ((((differentiable_id.neg).mul_const
    (Real.log (idealNorm v.asIdeal) : ℂ)).cexp).const_mul
      (R.target v.asIdeal)).differentiableOn.const_sub 1

theorem principal_L_measurable_on_continuation_domain (R : PrincipalMellin.ActualRecipe S η) :
    Measurable (fun s : {s : ℂ | 0 < s.re ∧ s ≠ 1} => R.L s) :=
  (principal_L_differentiableOn R).continuousOn.restrict.measurable

theorem principal_L_measurable_extension (R : PrincipalMellin.ActualRecipe S η) :
    ∃ Lm : ℂ → ℂ, Measurable Lm ∧
      ∀ s : ℂ, 0 < s.re → s ≠ 1 → Lm s = R.L s := by
  let D : Set ℂ := {s : ℂ | 0 < s.re ∧ s ≠ 1}
  have hD : MeasurableSet D :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).measurableSet
  obtain ⟨Lm, hLm, hEq⟩ := (MeasurableEmbedding.subtype_coe hD).exists_measurable_extend
    (principal_L_measurable_on_continuation_domain R) (fun _ => ⟨(0 : ℂ)⟩)
  refine ⟨Lm, hLm, ?_⟩
  intro s hs hs1
  exact congrFun hEq ⟨s, hs, hs1⟩

theorem actual_constant_eq_regularized_c₀
    (R : PrincipalMellin.ActualRecipe S η) :
    R.c = PrincipalZShift.c₀ (principalRegularization R 1) R.W.M R.W.W1Hat := rfl

theorem principal_xi_contour_conditions (R : PrincipalMellin.ActualRecipe S η) (Z : ℝ) (hZ : 1 ≤ Z) :
    Nonempty (PrincipalZShift.XiContourConditions Z R.L R.H) := by
  obtain ⟨_, _, hG, hb, _⟩ := PrincipalMellin.actual_principal_spectral_properties S η R
  obtain ⟨C, hC, hbound⟩ := hb comparisonSigma₁ 2
    (by norm_num [comparisonSigma₁, comparisonDelta])
    (by norm_num [comparisonSigma₁, comparisonDelta])
  let B : ℝ := Real.exp ((2 - 8 / 15) * Real.log Z)
  have hB : 0 < B := Real.exp_pos _
  have heq (s : ℂ) : PrincipalZShift.transformKernel Z R.L R.H s =
      comparisonRealPower Z (comparisonC s) * R.G s := by
    unfold PrincipalZShift.transformKernel PrincipalMellin.ActualRecipe.G
      PrincipalMellin.ActualRecipe.N
    ring
  refine ⟨{s : ℂ | 1 < s.re}, 2 * B * C, by positivity,
    isOpen_lt continuous_const Complex.continuous_re, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : comparisonSigma₁ ≤ s.re := hs.1
    norm_num [comparisonSigma₁, comparisonDelta] at hs'
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10000001 / 10000000) hs'
  · have hp : DifferentiableOn ℂ (fun s => comparisonRealPower Z (comparisonC s))
        {s : ℂ | 1 < s.re} :=
      ((differentiable_id.sub_const (8 / 15)).mul_const
        (Real.log Z : ℂ)).cexp.differentiableOn
    exact (hp.mul hG).congr (fun s _ => heq s)
  · intro s hs
    rw [heq, norm_mul]
    have hp : ‖comparisonRealPower Z (comparisonC s)‖ ≤ B := by
      rw [MellinZeroFree.norm_comparisonRealPower]
      apply Real.exp_le_exp.mpr
      norm_num [comparisonC, Complex.sub_re]
      exact mul_le_mul_of_nonneg_right (by linarith [hs.2]) (Real.log_nonneg hZ)
    have hg : ‖R.G s‖ ≤ C / (1 + s.im ^ 2) := by
      have ht := hbound s.re hs s.im
      simpa only [Complex.re_add_im] using ht
    have ht : 1 / (1 + s.im ^ 2) ≤ 2 * (1 + |s.im|) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
      have hpos : 0 < (1 + |s.im|) ^ 2 := sq_pos_of_pos (by positivity)
      have hpos' : 0 < 1 + s.im ^ 2 := by positivity
      rw [← div_eq_mul_inv, div_le_div_iff₀ hpos' hpos]
      nlinarith [sq_nonneg (|s.im| - 1), sq_abs s.im]
    calc
      _ ≤ B * (C / (1 + s.im ^ 2)) := mul_le_mul hp hg (norm_nonneg _) hB.le
      _ = B * C * (1 / (1 + s.im ^ 2)) := by ring
      _ ≤ B * C * (2 * (1 + |s.im|) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg hB.le hC)
      _ = _ := by ring

theorem principal_incomplete_reciprocal_bound
    (R : PrincipalMellin.ActualRecipe S η) (a : ℝ) (ha : 1 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, a ≤ s.re → ‖(R.L s)⁻¹‖ ≤ B := by
  let coeff : ExteriorIdeal (⊤ : Ideal (NumberField.RingOfIntegers F)) → ℂ :=
    fun I => R.target I.val
  let M : ℝ := Real.exp ((3 / 2 : ℝ) *
    ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-a))
  have hM : 0 < M := Real.exp_pos _
  have hfull : ∀ s : ℂ, a ≤ s.re → ‖(R.continuation.L s)⁻¹‖ ≤ M := by
    intro s hs
    have hexp : Complex.exp (HeckeLogProof.eulerLog coeff s) = R.continuation.L s := by
      rw [HeckeLogProof.exp_eulerLog _
        (HeckeLogProof.ray_isCoefficient R.A.modulus R.A.modulus_ne_zero R.target)
        s (ha.trans_le hs)]
      have hsupport : Function.support (fun I : Ideal (NumberField.RingOfIntegers F) =>
          R.target I * (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
          {I : Ideal (NumberField.RingOfIntegers F) | I ≠ ⊥ ∧ I ⊔ ⊤ = ⊤} := by
        intro I hI
        simp only [Function.mem_support] at hI
        refine ⟨?_, by simp⟩
        intro hzero
        have hη : R.target I = 0 := (R.target.eq_zero_iff' I).mpr (Or.inl hzero)
        exact hI (by simpa only [hη, zero_mul])
      exact ((hasSum_subtype_iff_of_support_subset hsupport).mpr
        (R.continuation.series s (ha.trans_le hs))).tsum_eq
    rw [← hexp, ← Complex.exp_neg, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have h := HeckeLogProof.eulerLog_norm_le coeff
      (HeckeLogProof.ray_isCoefficient R.A.modulus R.A.modulus_ne_zero R.target)
      a ha s hs
    rw [Complex.neg_re]
    exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans h
  let u : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) → ℝ :=
    fun v => (1 - Real.exp (-a * Real.log (idealNorm v.asIdeal)))⁻¹
  have hupos : ∀ v, 0 < u v := by
    intro v
    have hQ : 1 < idealNorm v.asIdeal := by
      dsimp [idealNorm]
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hlog := Real.log_pos hQ
    dsimp [u]
    apply inv_pos.mpr
    apply sub_pos.mpr
    rw [Real.exp_lt_one_iff]
    nlinarith
  refine ⟨M * ∏ v ∈ R.A.Sf, u v,
    mul_pos hM (Finset.prod_pos (fun v hv => hupos v)), ?_⟩
  intro s hs
  have hlocal : ∀ v, ‖(1 - R.target v.asIdeal *
      comparisonRealPower (idealNorm v.asIdeal) (-s))⁻¹‖ ≤ u v := by
    intro v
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
    rw [norm_inv]
    apply inv_anti₀ (inv_pos.mp (hupos v))
    have ht := norm_sub_norm_le (1 : ℂ)
      (R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))
    rw [norm_one] at ht
    dsimp [u] at *
    linarith
  change ‖(R.continuation.L s * ∏ v ∈ R.A.Sf,
    (1 - R.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)))⁻¹‖ ≤ _
  rw [mul_inv_rev, norm_mul]
  calc
    _ ≤ (∏ v ∈ R.A.Sf, u v) * M := by
      apply mul_le_mul
      · rw [← Finset.prod_inv_distrib, norm_prod]
        exact Finset.prod_le_prod₀ (fun v hv => norm_nonneg _) (fun v hv => hlocal v)
      · exact hfull s hs
      · exact norm_nonneg _
      · exact (Finset.prod_pos (fun v hv => hupos v)).le
    _ = _ := mul_comm _ _

theorem principal_error_reciprocal_bound
    (R : PrincipalMellin.ActualRecipe S η) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ : ℂ,
      ξ.re = comparisonSigma₁ → ‖(R.L ξ)⁻¹‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := principal_incomplete_reciprocal_bound R comparisonSigma₁
    (by norm_num [comparisonSigma₁, comparisonDelta])
  exact ⟨B, hB, fun ξ hξ => hb ξ hξ.ge⟩

theorem principal_fixed_weight_errors_of_numerator_bound
    (R : PrincipalMellin.ActualRecipe S η)
    (hM : Measurable R.W.M)
    (hMdecay : comparisonRapidStripDecay R.W.M PrincipalZShift.zLine comparisonZeta₁)
    (hNumerator : ∃ B d : ℝ, 0 < B ∧ 0 ≤ d ∧ ∀ s : ℂ,
      s.re ∈ ({(19 / 20 : ℝ), 6 * comparisonZeta₁,
        6 * PrincipalZShift.zLine} : Set ℝ) →
      ‖R.L s‖ ≤ B * (2 + |s.im|) ^ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 1 ≤ Z →
      ‖PrincipalZShift.Rw Z R.W.M R.W.W1Hat R.L R.L (principalContourCorrection R)‖ +
        ‖PrincipalZShift.Rz Z (principalRegularization R 1) R.W.M R.W.W1Hat R.L R.L
          (principalContourCorrection R)‖ ≤ C * Z ^ ((7 / 15 : ℝ) - 1 / 2000) := by
  obtain ⟨Lm, hLm, hEq⟩ := principal_L_measurable_extension R
  have hnum : ∃ B d : ℝ, 0 < B ∧ 0 ≤ d ∧ ∀ s : ℂ,
      s.re ∈ ({(19 / 20 : ℝ), 6 * comparisonZeta₁,
        6 * PrincipalZShift.zLine} : Set ℝ) →
      ‖Lm s‖ ≤ B * (2 + |s.im|) ^ d := by
    obtain ⟨B, d, hB, hd, hb⟩ := hNumerator
    refine ⟨B, d, hB, hd, ?_⟩
    intro s hs
    have hs' : s.re = 19 / 20 ∨ s.re = 6 * comparisonZeta₁ ∨
        s.re = 6 * PrincipalZShift.zLine := by simpa only [Set.mem_insert_iff,
          Set.mem_singleton_iff] using hs
    have hpos : 0 < s.re := by
      rcases hs' with h | h | h <;> norm_num [h, comparisonZeta₁,
        PrincipalZShift.zLine, comparisonDelta]
    have hne : s ≠ 1 := by
      intro h
      rw [h] at hs'
      norm_num [comparisonZeta₁, PrincipalZShift.zLine, comparisonDelta] at hs'
    rw [hEq s hpos hne]
    exact hb s hs
  have hrec : ∃ B : ℝ, 0 < B ∧ ∀ ξ : ℂ,
      ξ.re = comparisonSigma₁ → ‖(Lm ξ)⁻¹‖ ≤ B := by
    obtain ⟨B, hB, hb⟩ := principal_error_reciprocal_bound R
    refine ⟨B, hB, ?_⟩
    intro ξ hξ
    rw [hEq ξ (by norm_num [hξ, comparisonSigma₁, comparisonDelta]) (by
      intro h; rw [h] at hξ; norm_num [comparisonSigma₁, comparisonDelta] at hξ)]
    exact hb ξ hξ
  obtain ⟨C, hC, hb⟩ := PrincipalErrors.fixed_weight_estimates_analytic
    (principalRegularization R 1) R.W.M R.W.W1Hat Lm Lm (principalContourCorrection R)
    hM (principal_real_weight_measurable R) hLm hLm (principalContourCorrection_measurable R)
    hMdecay (principal_real_weight_rapid_strip_decay R _ _) hnum hrec
    (principalContourCorrection_error_bound R)
  have hline (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (t : ℝ) :
      Lm ((σ : ℂ) + (t : ℂ) * Complex.I) =
        R.L ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    apply hEq
    · simpa using hσ
    · intro h
      have hr := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero,
        Complex.one_re] at hr
      exact hσ1 hr
  have hw (Z : ℝ) : PrincipalZShift.Rw Z R.W.M R.W.W1Hat Lm Lm
        (principalContourCorrection R) =
      PrincipalZShift.Rw Z R.W.M R.W.W1Hat R.L R.L (principalContourCorrection R) := by
    unfold PrincipalZShift.Rw PrincipalWShift.J comparisonTripleVerticalIntegral
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    unfold PrincipalWShift.kernel
    rw [hline comparisonSigma₁ (by norm_num [comparisonSigma₁, comparisonDelta])
      (by norm_num [comparisonSigma₁, comparisonDelta])]
    rw [hline (19 / 20) (by norm_num) (by norm_num)]
    have he : (6 : ℂ) * ((comparisonZeta₁ : ℂ) + (t.2.2 : ℂ) * Complex.I) =
        ((6 * comparisonZeta₁ : ℝ) : ℂ) + ((6 * t.2.2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [he, hline (6 * comparisonZeta₁)
      (by norm_num [comparisonZeta₁, comparisonDelta])
      (by norm_num [comparisonZeta₁, comparisonDelta])]
  have hz (Z : ℝ) : PrincipalZShift.Rz Z (principalRegularization R 1) R.W.M R.W.W1Hat
        Lm Lm (principalContourCorrection R) =
      PrincipalZShift.Rz Z (principalRegularization R 1) R.W.M R.W.W1Hat R.L R.L
        (principalContourCorrection R) := by
    unfold PrincipalZShift.Rz PrincipalWShift.doubleVerticalIntegral
    congr 2
    apply integral_congr_ae
    filter_upwards [] with t
    unfold PrincipalWShift.residueKernel
    rw [hline comparisonSigma₁ (by norm_num [comparisonSigma₁, comparisonDelta])
      (by norm_num [comparisonSigma₁, comparisonDelta])]
    have he : (6 : ℂ) * ((PrincipalZShift.zLine : ℂ) + (t.2 : ℂ) * Complex.I) =
        ((6 * PrincipalZShift.zLine : ℝ) : ℂ) + ((6 * t.2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [he, hline (6 * PrincipalZShift.zLine)
      (by norm_num [PrincipalZShift.zLine]) (by norm_num [PrincipalZShift.zLine])]
  refine ⟨C, hC, ?_⟩
  intro Z hZ
  simpa only [hw, hz] using (hb Z hZ).2.2

theorem principal_initial_residue_estimate
    (R : PrincipalMellin.ActualRecipe S η) :
    (fun x : ℝ => principalInitialIntegral R x - R.c * R.f x) =O[atTop]
      (fun x : ℝ => x ^ ((7 / 15 : ℝ) - 1 / 2000)) := by
  obtain ⟨hM, hMdecay, hNumerator⟩ := PrincipalResidueInputs.error_factor_inputs R
  obtain ⟨C, hC, herrors⟩ :=
    principal_fixed_weight_errors_of_numerator_bound R hM hMdecay hNumerator
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Z hZ
  have hEuler : ∀ ξ w z : ℂ, ξ.re = 4 → w.re = 4 → z.re = 2 →
      separatedSeries R (principalFrequency R) ξ w z =
        (R.L (6 * z) * R.L w / R.L ξ) * principalContourCorrection R ξ w z := by
    intro ξ w z hξ hw hz
    exact PrincipalResidueInputs.initial_line_euler R (principalArithmeticContext R) rfl
      (principalEulerFrequency R) rfl ξ w z hξ hw hz
  obtain ⟨hi⟩ := PrincipalResidueInputs.initial_contour R
    (principalArithmeticContext R) rfl (principalEulerFrequency R) rfl Z hZ
  obtain ⟨hw⟩ := PrincipalResidueInputs.w_contour R
    (principalArithmeticContext R) rfl (principalEulerFrequency R) rfl Z hZ
  obtain ⟨hz⟩ := PrincipalResidueInputs.z_contour R
    (principalArithmeticContext R) rfl (principalEulerFrequency R) rfl Z hZ
  obtain ⟨hx⟩ := principal_xi_contour_conditions R Z hZ
  have hcorrection : ∀ ξ : ℂ, ξ.re = comparisonSigma₁ →
      principalContourCorrection R ξ 1 (1 / 6) = R.H ξ := by
    intro ξ hξ
    apply principalContourCorrection_at_double_residue R ξ
    norm_num [hξ, comparisonSigma₁, comparisonDelta]
  have hdecomp := PrincipalResidueInputs.decomposition_of_local_correction Z hZ
    R.W.M R.W.W1Hat R.L R.L (principalRegularization R) R.H
    (principalContourCorrection R) hcorrection hi hw hz hx
  have hf : R.f Z = PrincipalZShift.f Z R.L R.H :=
    comparisonPrincipalSpectralTransform_eq_f F R.A R.target R.probe.principal
      R.continuation R.H Z
  rw [principalInitialIntegral_eq_J_of_initial_euler R (principalContourCorrection R)
    hEuler Z (by linarith), hdecomp, ← actual_constant_eq_regularized_c₀, ← hf]
  have heq : R.c * R.f Z +
      PrincipalZShift.Rw Z R.W.M R.W.W1Hat R.L R.L (principalContourCorrection R) +
      PrincipalZShift.Rz Z (principalRegularization R 1) R.W.M R.W.W1Hat R.L R.L
        (principalContourCorrection R) - R.c * R.f Z =
      PrincipalZShift.Rw Z R.W.M R.W.W1Hat R.L R.L (principalContourCorrection R) +
      PrincipalZShift.Rz Z (principalRegularization R 1) R.W.M R.W.W1Hat R.L R.L
        (principalContourCorrection R) := by ring
  rw [heq]
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Z) _)] using
      (norm_add_le _ _).trans (herrors Z hZ)

end
end DedekindZetaZeroFree.PrincipalMellinComparison

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.TripleMellinInitialEstimates
section






section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.ContinuationSteps

open MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private lemma integrable_tsum_of_summable_integral_norm
    {ι α E : Type*} [Countable ι] [MeasurableSpace α] [NormedAddCommGroup E] [CompleteSpace E]
    {μ : Measure α} {F : ι → α → E} (hint : ∀ i, Integrable (F i) μ)
    (hsum : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  refine ⟨AEStronglyMeasurable.tsum fun i => (hint i).1, ?_⟩
  refine HasFiniteIntegral.mono'_enorm (g := fun a => ∑' i, ‖F i a‖ₑ) ?_ ?_
  · simp only [hasFiniteIntegral_iff_enorm, enorm_eq_self]
    rw [lintegral_tsum (fun i => (hint i).1.enorm)]
    have hstep : (∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ) =
        ENNReal.ofReal (∑' i, ∫ a, ‖F i a‖ ∂μ) := by
      rw [tsum_congr fun i => (ofReal_integral_norm_eq_lintegral_enorm (hint i)).symm]
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun i => integral_nonneg fun a => norm_nonneg _) hsum]
    rw [hstep]
    exact ENNReal.ofReal_lt_top
  · filter_upwards with a using enorm_tsum_le_tsum_enorm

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

theorem nonprincipal_initial_absolute_of_initial_lines
    (R : PrincipalMellin.ActualRecipe S η)
    (E : Frequency R → ℂ → ℂ → ℂ → ℂ)
    (hinitial : ∀ (u : Frequency R) (ξ w z : ℂ), u ≠ principalFrequency R →
      ξ.re = 4 → w.re = 4 → z.re = 2 →
      separatedSeries R u ξ w z = E u ξ w z) :
    ∀ Z : ℝ, 1 ≤ Z →
        (∀ u : Frequency R, u ≠ principalFrequency R →
          Integrable (fun t : ℝ × ℝ × ℝ =>
            comparisonFrequencyKernel (frequencyNorm R) R.W.M R.W.W1Hat
              E Z u
              ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
              ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
              ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I))) ∧
        Summable (fun u : {u : Frequency R // u ≠ principalFrequency R} =>
          ∫ t : ℝ × ℝ × ℝ,
            ‖comparisonFrequencyKernel (frequencyNorm R) R.W.M R.W.W1Hat
              E Z u.val
              ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
              ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
              ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I)‖) := by
  intro Z hZ
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable R.A.Exterior := exterior_countable R
  letI : Countable (ExteriorSquarefreeIdeal R.A.cS) := by
    change Countable {I : R.A.Exterior // Squarefree I.val}
    infer_instance
  obtain ⟨hmajorant, hint, hsum⟩ :=
    NormalizedProbe.tripleMellin_integrable_majorant R.probe
      (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z
      (Real.rpow_pos_of_pos hZpos _) (Real.rpow_pos_of_pos hZpos _) hZpos

  have hrow : ∀ (u : Frequency R) (t : ℝ × ℝ × ℝ),
      (∑' a : ExteriorSquarefreeIdeal R.A.cS × R.A.Exterior × R.A.Exterior × R.A.Exterior,
        NormalizedProbe.initialTripleMellinSummand R.probe
          (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z (u, a) t) =
      comparisonFrequencyKernel (frequencyNorm R) R.W.M R.W.W1Hat (separatedSeries R) Z u
        ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
        ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
        ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I) := by
    intro u t
    dsimp only [NormalizedProbe.initialTripleMellinSummand, NormalizedProbe.initialMellinPoint]
    simp only [NormalizedProbe.weightedSeparatedSummand, tsum_mul_left]
    rw [weight_eq R Z hZpos]
    simp only [comparisonFrequencyKernel, frequencyNorm, separatedSeries,
      NormalizedProbe.principalSeparatedMellinSeries, NormalizedProbe.separatedMellinSeries,
      comparisonEulerPoissonSeries, tsum_mul_left, mul_assoc]

  have hfibsum (u : Frequency R) : Summable (fun a :
      ExteriorSquarefreeIdeal R.A.cS × R.A.Exterior × R.A.Exterior × R.A.Exterior =>
        ∫ t : ℝ × ℝ × ℝ, ‖NormalizedProbe.initialTripleMellinSummand R.probe
          (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z (u, a) t‖) :=
    hsum.prod_factor u
  have hfibsum' (u : Frequency R) : Summable (fun a :
      ExteriorSquarefreeIdeal R.A.cS × R.A.Exterior × R.A.Exterior × R.A.Exterior =>
        ∫ t : ℝ × ℝ × ℝ, ‖‖NormalizedProbe.initialTripleMellinSummand R.probe
          (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z (u, a) t‖‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hfibsum u
  have hGint (u : Frequency R) : Integrable (fun t : ℝ × ℝ × ℝ =>
      ∑' a : ExteriorSquarefreeIdeal R.A.cS × R.A.Exterior × R.A.Exterior × R.A.Exterior,
        NormalizedProbe.initialTripleMellinSummand R.probe
          (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z (u, a) t) :=
    integrable_tsum_of_summable_integral_norm (fun a => hint (u, a)) (hfibsum u)
  have hGnint (u : Frequency R) : Integrable (fun t : ℝ × ℝ × ℝ =>
      ∑' a : ExteriorSquarefreeIdeal R.A.cS × R.A.Exterior × R.A.Exterior × R.A.Exterior,
        ‖NormalizedProbe.initialTripleMellinSummand R.probe
          (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z (u, a) t‖) :=
    integrable_tsum_of_summable_integral_norm
      (F := fun a (t : ℝ × ℝ × ℝ) => ‖NormalizedProbe.initialTripleMellinSummand R.probe
        (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z (u, a) t‖)
      (fun a => (hint (u, a)).norm) (hfibsum' u)

  have htn : ∀ (u : Frequency R) (t : ℝ × ℝ × ℝ),
      Summable (fun a : ExteriorSquarefreeIdeal R.A.cS × R.A.Exterior × R.A.Exterior × R.A.Exterior =>
        ‖NormalizedProbe.initialTripleMellinSummand R.probe
          (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z (u, a) t‖) := by
    intro u t
    have hd : NormalizedProbe.initialMellinPoint t ∈ NormalizedProbe.separatedSeriesDomain := by
      norm_num [NormalizedProbe.initialMellinPoint, NormalizedProbe.separatedSeriesDomain,
        Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
    have hn := (NormalizedProbe.separatedSeries_absolute_locallyUniform R.probe).1
      (NormalizedProbe.initialMellinPoint t) hd
    simpa only [NormalizedProbe.initialTripleMellinSummand, norm_mul] using
      (hn.prod_factor u).mul_left (‖NormalizedProbe.tripleMellinWeight R.probe
        (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z
        (NormalizedProbe.initialMellinPoint t).1
        (NormalizedProbe.initialMellinPoint t).2.1
        (NormalizedProbe.initialMellinPoint t).2.2‖)

  have hsep_int : ∀ u : Frequency R, Integrable (fun t : ℝ × ℝ × ℝ =>
      comparisonFrequencyKernel (frequencyNorm R) R.W.M R.W.W1Hat (separatedSeries R) Z u
        ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
        ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
        ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I)) := by
    intro u
    refine (hGint u).congr ?_
    filter_upwards with t
    exact hrow u t

  have hbound : ∀ u : Frequency R, u ≠ principalFrequency R →
      ∫ t : ℝ × ℝ × ℝ,
        ‖comparisonFrequencyKernel (frequencyNorm R) R.W.M R.W.W1Hat E Z u
          ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
          ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
          ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ ≤
      ∑' a : ExteriorSquarefreeIdeal R.A.cS × R.A.Exterior × R.A.Exterior × R.A.Exterior,
        ∫ t : ℝ × ℝ × ℝ, ‖NormalizedProbe.initialTripleMellinSummand R.probe
          (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z (u, a) t‖ := by
    intro u hu
    have hEe : (fun t : ℝ × ℝ × ℝ =>
        ‖comparisonFrequencyKernel (frequencyNorm R) R.W.M R.W.W1Hat E Z u
          ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
          ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
          ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I)‖) =ᵐ[volume]
        (fun t : ℝ × ℝ × ℝ =>
        ‖comparisonFrequencyKernel (frequencyNorm R) R.W.M R.W.W1Hat (separatedSeries R) Z u
          ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
          ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
          ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I)‖) := by
      filter_upwards with t
      simp only [comparisonFrequencyKernel]
      rw [hinitial u _ _ _ hu (by simp) (by simp) (by simp)]
    rw [integral_congr_ae hEe]
    refine (integral_mono_ae (hsep_int u).norm (hGnint u) ?_).trans_eq ?_
    · filter_upwards with t
      rw [← hrow u t]
      exact norm_tsum_le_tsum_norm (htn u t)
    · exact (integral_tsum_of_summable_integral_norm
        (fun a => (hint (u, a)).norm) (hfibsum' u)).symm
  constructor
  · intro u hu
    refine (hsep_int u).congr ?_
    filter_upwards with t
    simp only [comparisonFrequencyKernel]
    rw [hinitial u _ _ _ hu (by simp) (by simp) (by simp)]
  · have hH : Summable (fun u : Frequency R =>
        ∑' a : ExteriorSquarefreeIdeal R.A.cS × R.A.Exterior × R.A.Exterior × R.A.Exterior,
          ∫ t : ℝ × ℝ × ℝ, ‖NormalizedProbe.initialTripleMellinSummand R.probe
            (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z (u, a) t‖) :=
      hsum.prod
    have hHs : Summable (fun u : {u : Frequency R // u ≠ principalFrequency R} =>
        ∑' a : ExteriorSquarefreeIdeal R.A.cS × R.A.Exterior × R.A.Exterior × R.A.Exterior,
          ∫ t : ℝ × ℝ × ℝ, ‖NormalizedProbe.initialTripleMellinSummand R.probe
            (Z ^ (9 / 10 : ℝ)) (Z ^ (133 / 1000 : ℝ)) Z (u.val, a) t‖) :=
      hH.subtype (fun u => u ≠ principalFrequency R)
    exact Summable.of_nonneg_of_le (fun u => integral_nonneg fun t => norm_nonneg _)
      (fun u => hbound u.val u.property) hHs

end DedekindZetaZeroFree.PrincipalMellinComparison.ContinuationSteps

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison

open Filter Asymptotics MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem initialFrequencyIntegral_eq_of_initial_lines
    (R : PrincipalMellin.ActualRecipe S η)
    (E : Frequency R → ℂ → ℂ → ℂ → ℂ)
    (hinitial : ∀ (u : Frequency R) (ξ w z : ℂ), u ≠ principalFrequency R →
      ξ.re = 4 → w.re = 4 → z.re = 2 →
      separatedSeries R u ξ w z = E u ξ w z)
    (u : Frequency R) (hu : u ≠ principalFrequency R) (Z : ℝ) :
    initialFrequencyIntegral R u Z =
      comparisonFrequencyIntegral (frequencyNorm R) R.W.M R.W.W1Hat E {u} Z 4 4 2 := by
  classical
  unfold initialFrequencyIntegral comparisonFrequencyIntegral comparisonTripleVerticalIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [Finset.sum_singleton, comparisonFrequencyKernel]
  rw [hinitial u _ _ _ hu (by simp) (by simp) (by simp)]

theorem nonprincipal_initial_estimate_of_contour_inputs
    (R : PrincipalMellin.ActualRecipe S η)
    (E P : Frequency R → ℂ → ℂ → ℂ → ℂ) (L : Frequency R → ℂ → ℂ)
    (good : ℝ → Frequency R → Prop)
    (hinitial : ∀ (u : Frequency R) (ξ w z : ℂ), u ≠ principalFrequency R →
      ξ.re = 4 → w.re = 4 → z.re = 2 →
      separatedSeries R u ξ w z = E u ξ w z)
    (Ω : Set (ℂ × ℂ × ℂ)) (hΩ : IsOpen Ω)
  (hbox : ∀ ξ w z : ℂ,
    ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
    w ∈ comparisonClosedStrip (3 / 1000) 4 →
    z ∈ comparisonClosedStrip (2 / 5) 2 → (ξ, w, z) ∈ Ω)
  (hE : ∀ u : Frequency R, u ≠ principalFrequency R →
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => E u p.1 p.2.1 p.2.2) Ω)
  (hM : DifferentiableOn ℂ R.W.M {z : ℂ | 2 / 5 - 1 / 100000 < z.re})
  (hW : DifferentiableOn ℂ R.W.W1Hat {w : ℂ | 3 / 1000 - 1 / 100000 < w.re})
  (hMdecay : comparisonRapidStripDecay R.W.M (2 / 5) 2)
  (hWdecay : comparisonRapidStripDecay R.W.W1Hat (3 / 1000) 4)
  (hEBound : ∃ d : ℝ, 0 ≤ d ∧ ∀ δ : ℝ, 0 < δ →
    ∃ B : ℝ, 0 < B ∧ ∀ u : Frequency R, u ≠ principalFrequency R → 1 ≤ frequencyNorm R u →
      ∀ ξ w z : ℂ,
        ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
        w ∈ comparisonClosedStrip (3 / 1000) 4 →
        z ∈ comparisonClosedStrip (2 / 5) 2 →
        ‖E u ξ w z‖ ≤ B * (frequencyNorm R u) ^ (1 / 2 + δ) * (2 + |w.im|) ^ d)
  (Ωleft : Set (ℂ × ℂ × ℂ)) (hΩleft : IsOpen Ωleft)
  (hleft : ∀ ξ w z : ℂ,
    ξ ∈ comparisonClosedStrip (499 / 500) comparisonSigma₁ →
    w.re = 3 / 1000 → z.re = 2 / 5 → (ξ, w, z) ∈ Ωleft)
  (hP : ∀ u : Frequency R, u ≠ principalFrequency R →
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => P u p.1 p.2.1 p.2.2) Ωleft)
  (hL : ∀ (U : ℝ) (u : Frequency R), 1 ≤ U → good U u →
    DifferentiableOn ℂ (L u) {ξ : ℂ | 0 < ξ.re})
  (hfactor : ∀ (u : Frequency R) (ξ w z : ℂ), u ≠ principalFrequency R →
    (ξ, w, z) ∈ Ωleft → L u ξ ≠ 0 → E u ξ w z = P u ξ w z / L u ξ)
  (A_F : ℝ) (hAF : 0 ≤ A_F)
  (hPBound : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
    ∀ (u : Frequency R) (ξ w z : ℂ), u ≠ principalFrequency R → 1 ≤ frequencyNorm R u →
      ξ ∈ comparisonClosedStrip (499 / 500) comparisonSigma₁ →
      w.re = 3 / 1000 → z.re = 2 / 5 →
      ‖P u ξ w z‖ ≤ B * (frequencyNorm R u) ^ (1 / 2 + δ) *
        (2 + |ξ.im|) ^ A_F * (2 + |w.im|) ^ A_F * (2 + |z.im|) ^ A_F)
  (ρ : ℝ) (hρ : 0 < ρ)
  (hρsmall : ρ < min (1 / 10) (1 / (A_F + 1)))
  (hdetector : ∀ δ : ℝ, 0 < δ → ∃ B Udet : ℝ, 0 < B ∧ 1 ≤ Udet ∧
    ∀ (U : ℝ) (u : Frequency R), Udet ≤ U → good U u → U ≤ frequencyNorm R u → frequencyNorm R u < 2 * U →
      ∀ ξ : ℂ, 499 / 500 ≤ ξ.re → |ξ.im| ≤ 2 * U ^ ρ →
        L u ξ ≠ 0 ∧ ‖(L u ξ)⁻¹‖ ≤ B * U ^ δ)
  (K : ℝ) (hK : 0 < K)
  (hFar : comparisonFarContourInput (frequencyNorm R) (principalFrequency R) R.W.M R.W.W1Hat E)
  (D : ℕ → Finset (Frequency R))
  (hDyads : ∀ j : ℕ,
    comparisonFrequencyDyad (frequencyNorm R) (principalFrequency R) K ((2 : ℝ) ^ j) (D j))
  (hCover : ∀ u : Frequency R, u ≠ principalFrequency R → ∃ j : ℕ, u ∈ D j)
  (hExceptional : ∃ B Uexc : ℝ, 0 < B ∧ 1 ≤ Uexc ∧
    ∀ j : ℕ, Uexc ≤ (2 : ℝ) ^ j →
      (((D j).filter (fun u => ¬ good ((2 : ℝ) ^ j) u)).card : ℝ) ≤
        B * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ))
  (hInitialAbsolute : ∀ Z : ℝ, 1 ≤ Z →
    (∀ u : Frequency R, u ≠ principalFrequency R →
      Integrable (fun t : ℝ × ℝ × ℝ =>
        comparisonFrequencyKernel (frequencyNorm R) R.W.M R.W.W1Hat E Z u
          ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
          ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
          ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I))) ∧
    Summable (fun u : {u : Frequency R // u ≠ principalFrequency R} =>
      ∫ t : ℝ × ℝ × ℝ,
        ‖comparisonFrequencyKernel (frequencyNorm R) R.W.M R.W.W1Hat E Z u.val
          ((4 : ℂ) + (t.1 : ℂ) * Complex.I)
          ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
          ((2 : ℂ) + (t.2.2 : ℂ) * Complex.I)‖)) :
    nonprincipalInitialIntegral R =O[atTop]
      (fun x : ℝ => x ^ ((7 / 15 : ℝ) - 1 / 2500)) := by
  classical
  obtain ⟨C, Z₀, hC, hZ₀, hbound⟩ :=
    comparison_nonprincipal_sum_analytic (principalFrequency R) (frequencyNorm R)
      R.W.M R.W.W1Hat E P L good Ω hΩ hbox hE
      hM hW hMdecay hWdecay hEBound Ωleft hΩleft hleft hP hL hfactor A_F hAF hPBound
      ρ hρ hρsmall hdetector K hK hFar D hDyads hCover hExceptional hInitialAbsolute
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop Z₀] with Z hZ
  have hsum : nonprincipalInitialIntegral R Z =
      ∑' u : {u : Frequency R // u ≠ principalFrequency R},
        comparisonFrequencyIntegral (frequencyNorm R) R.W.M R.W.W1Hat E {u.val} Z 4 4 2 := by
    apply tsum_congr
    intro u
    exact initialFrequencyIntegral_eq_of_initial_lines R E hinitial u.val u.property Z
  rw [hsum]
  have hZpos : 0 ≤ Z := zero_le_one.trans (hZ₀.trans hZ)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hZpos _)]
    using (hbound Z hZ).2.2.2.2.2

theorem nonprincipal_initial_estimate
    (R : PrincipalMellin.ActualRecipe S η) :
    nonprincipalInitialIntegral R =O[atTop]
      (fun x : ℝ => x ^ ((7 / 15 : ℝ) - 1 / 2500)) := by
  obtain ⟨E, P, L, good, Ω, Ωleft, A_F, ρ, K, D, hinitial, hΩ, hbox, hE,
    hM, hW, hMdecay, hWdecay, hEBound, hΩleft, hleft, hP, hL, hfactor, hAF,
    hPBound, hρ, hρsmall, hdetector, hK, hFar, hDyads, hCover, hExceptional⟩ :=
    ContinuationSteps.nonprincipal_continued_contour_inputs R
  have hInitialAbsolute :=
    ContinuationSteps.nonprincipal_initial_absolute_of_initial_lines R E hinitial
  exact nonprincipal_initial_estimate_of_contour_inputs R E P L good hinitial
    Ω hΩ hbox hE hM hW hMdecay hWdecay hEBound Ωleft hΩleft hleft hP hL hfactor
    A_F hAF hPBound ρ hρ hρsmall hdetector K hK hFar D hDyads hCover hExceptional
    hInitialAbsolute

end DedekindZetaZeroFree.PrincipalMellinComparison

end

section

namespace DedekindZetaZeroFree.PrincipalMellin

open Filter Asymptotics

variable {F : Type} [Field F] [NumberField F]

namespace ActualRecipe

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem mellinWeight_ne_zero (R : ActualRecipe S η) : R.W.M (1 / 6) ≠ 0 :=
  R.probe.nonzeroMellin

theorem realMellinWeight_ne_zero (R : ActualRecipe S η) : R.W.W1Hat 1 ≠ 0 :=
  probeRealWeightMellin_one_ne_zero R.probe.W1

theorem c_ne_zero_iff (R : ActualRecipe S η) : R.c ≠ 0 ↔ R.continuation.R 1 ≠ 0 := by
  have hmask := MellinZeroFree.comparisonPrincipalIncompleteL_eulerFactors_ne_zero
    F R.A R.target (1 : ℂ) (by norm_num)
  have hres : comparisonPrincipalResidue F R.A R.target R.probe.principal
      R.continuation ≠ 0 ↔ R.continuation.R 1 ≠ 0 := by
    unfold comparisonPrincipalResidue
    constructor
    · exact fun h => (mul_ne_zero_iff.mp h).1
    · exact fun h => mul_ne_zero h hmask
  constructor
  · intro hc
    apply hres.mp
    intro hzero
    apply hc
    simp [ActualRecipe.c, comparisonPrincipalConstant, hzero]
  · intro hR
    exact comparisonPrincipalConstant_ne_zero F R.A R.target R.probe.principal
      R.continuation R.W (hres.mpr hR) R.mellinWeight_ne_zero
      R.realMellinWeight_ne_zero

end ActualRecipe

theorem actual_principal_comparison
    (S : SArithmeticData F) (η : RayClassCharacter F S.modulus)
    (R : ActualRecipe S η) :
    R.c ≠ 0 ∧ (fun x : ℝ => R.I x - R.c * R.f x) =O[atTop]
      (fun x : ℝ => x ^ ((7 / 15 : ℝ) - 1 / 2500)) := by
  have hres : R.continuation.R 1 ≠ 0 :=
    PrincipalMellinComparison.principal_regularization_ne_zero F R.A.modulus
      R.A.modulus_ne_zero R.target R.probe.principal R.continuation
  refine ⟨R.c_ne_zero_iff.mpr hres, ?_⟩
  have hprincipal := PrincipalMellinComparison.principal_initial_residue_estimate
      R
  have hnonprincipal := PrincipalMellinComparison.nonprincipal_initial_estimate
       R
  have hpower : (fun x : ℝ => x ^ ((7 / 15 : ℝ) - 1 / 2000)) =O[atTop]
      (fun x : ℝ => x ^ ((7 / 15 : ℝ) - 1 / 2500)) := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  apply ((hprincipal.trans hpower).add hnonprincipal).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hdecomp := (PrincipalMellinComparison.initial_frequency_decomposition R x
    (by linarith)).2
  rw [hdecomp]
  ring

end DedekindZetaZeroFree.PrincipalMellin

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.FixedData
section








namespace DedekindZetaZeroFree.Quantitative

open DedekindZetaZeroFree

noncomputable section

open scoped NumberField Classical

structure FixedData {F : Type} [Field F] [NumberField F]
    (S : SArithmeticData F) (η : RayClassCharacter F S.modulus) where
  recipe : PrincipalMellin.ActualRecipe S η
  rootAligned : MomentSources.RootAligned recipe
  source : MomentSources.SelectedMomentSource recipe

theorem FixedData.exists {F : Type} [Field F] [NumberField F]
    (S : SArithmeticData F) (η : RayClassCharacter F S.modulus)
    (hη : η.IsPrincipal) (P : PrincipalRayHeckeData F S.modulus η) :
    Nonempty (FixedData S η) := by
  obtain ⟨R, hR, ⟨N⟩⟩ := ThetaExpansion.selected_rank_one_expansion S η hη P
  exact ⟨⟨R, hR, N⟩⟩

private theorem recipe_M_estimates {F : Type} [Field F] [NumberField F]
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) :
    DifferentiableOn ℂ R.W.M {z : ℂ | 0 < z.re} ∧
    (∀ (σ0 σ1 B : ℝ), 0 < σ0 → σ0 ≤ σ1 → 0 ≤ B →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc σ0 σ1, ∀ τ : ℝ,
        ‖R.W.M ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-B)) := by
  have hne : ∀ v, R.probe.finiteTrace v ≠ 1 := by
    intro v he
    obtain ⟨x, hx⟩ := R.probe.finiteTrace_ne_one R.A R.σ R.target R.traceBad v
    exact hx (by rw [he]; rfl)
  let w : NumberField.InfinitePlace F := Classical.choice inferInstance
  obtain ⟨dt, hdt, hdis, hsheet⟩ := probe_sheet_mellin_estimates F R.A
    R.probe.finiteTrace R.probe.continuousTrace R.probe.traceCompatible hne
    R.probe.additiveMeasure R.probe.multiplicativeMeasure
    R.probe.additiveHaar R.probe.multiplicativeHaar w
    R.probe.W0 R.probe.W1 R.probe.annular R.probe.compactSupport R.probe.supportUnits
  rcases hsheet with ⟨_, _, _, hM, hMd, _, _, _⟩
  exact ⟨hM, hMd⟩

namespace FixedData

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

abbrev A : SArithmeticData F := D.recipe.A

def context : D.recipe.A.GeneralArithmeticContext D.recipe.σ D.recipe.target
    D.recipe.traceBad :=
  PrincipalMellinGrowth.recipeContext D.recipe

structure Row where

  toFrequency : CorrectionFactors.Frequency D.context

  isRep : ∃ h : toFrequency.u ≠ 0,
    (⟨toFrequency.u, h⟩ : ThetaReflectionData.Row D.recipe.A) ∈ D.recipe.probe.frequencies.reps

namespace Row

variable {D}

abbrev u (r : D.Row) : D.recipe.A.R := r.toFrequency.u

instance : Coe D.Row (CorrectionFactors.Frequency D.context) := ⟨Row.toFrequency⟩

abbrev generates (r : D.Row) := r.toFrequency.generates

abbrev allowed (r : D.Row) := r.toFrequency.allowed

abbrev sixthFree (r : D.Row) := r.toFrequency.sixthFree

abbrev j (r : D.Row) := r.toFrequency.j

abbrev unitPart (r : D.Row) := r.toFrequency.unitPart

abbrev theta (r : D.Row) := r.toFrequency.theta

theorem ext {r r' : D.Row} (h : r.toFrequency = r'.toFrequency) : r = r' := by
  cases r; cases r'; cases h; rfl

theorem toFrequency_injective : Function.Injective (Row.toFrequency (D := D)) :=
  fun _ _ h => ext h

private theorem frequency_ext_of_u_ideal {f g : CorrectionFactors.Frequency D.context}
    (hu : f.u = g.u) (hI : f.ideal = g.ideal) : f = g := by
  obtain ⟨u, I, a, b, c⟩ := f
  obtain ⟨u', I', a', b', c'⟩ := g
  have hu' : u = u' := hu
  have hI' : I = I' := hI
  subst hu'
  subst hI'
  rfl

theorem u_injective : Function.Injective (Row.u (D := D)) := by
  intro r r' h
  have hu : r.toFrequency.u = r'.toFrequency.u := h
  have hI : r.toFrequency.ideal = r'.toFrequency.ideal := by
    apply D.recipe.A.exteriorIdealEquiv.injective
    apply Subtype.ext
    rw [D.recipe.A.exteriorIdealEquiv_apply, D.recipe.A.exteriorIdealEquiv_apply,
      ← r.toFrequency.generates.2, ← r'.toFrequency.generates.2]
    exact congrArg (fun x : D.recipe.A.R => Ideal.span {x}) hu
  exact ext (frequency_ext_of_u_ideal hu hI)

theorem u_mem_reps (r : D.Row) :
    ∃ h : r.u ≠ 0, (⟨r.u, h⟩ : ThetaReflectionData.Row D.recipe.A) ∈
      D.recipe.probe.frequencies.reps := r.isRep

theorem u_ne_zero (r : D.Row) : r.u ≠ 0 := r.isRep.choose

theorem u_unique {r r' : D.Row} (h : r.u = r'.u) : r = r' := u_injective h

end Row

def q (u : D.Row) : ℝ :=
  (FiniteTransform.exteriorNorm D.recipe.A.R.toSubring u.u : ℝ)

def inducers (u : D.Row) : FrequencyCharacterMasks.PrimitiveInducers u.toFrequency :=
  (MaskedHeckeMeromorphic.masked_hecke_meromorphic u.toFrequency).choose

def rowContinuation (u : D.Row) (i : MaskedHeckeMeromorphic.Row) :
    MaskedHeckeMeromorphic.RowContinuation u.toFrequency (D.inducers u) i :=
  ((MaskedHeckeMeromorphic.masked_hecke_meromorphic u.toFrequency).choose_spec i).some

def psi (u : D.Row) : Ideal (𝓞 F) → ℂ :=
  FrequencyCharacterMasks.plusCoefficient u.toFrequency

def lam (u : D.Row) : Ideal (𝓞 F) → ℂ :=
  FrequencyCharacterMasks.minusCoefficient u.toFrequency

def omega (u : D.Row) : Detector.PrimitiveFrequencyCharacter F :=
  (D.inducers u).minus

def LpsiRaw (u : D.Row) (s : ℂ) : ℂ :=
  MaskedHeckeMeromorphic.incompleteL u.toFrequency MaskedHeckeMeromorphic.Row.plus s

def LlamRaw (u : D.Row) (s : ℂ) : ℂ :=
  MaskedHeckeMeromorphic.incompleteL u.toFrequency MaskedHeckeMeromorphic.Row.minus s

def Lpsi (u : D.Row) (s : ℂ) : ℂ :=
  MaskedHeckeMeromorphic.quotientRepresentative u.toFrequency (D.inducers u)
    MaskedHeckeMeromorphic.Row.plus (D.rowContinuation u .plus).J s

def Llam (u : D.Row) (s : ℂ) : ℂ :=
  MaskedHeckeMeromorphic.quotientRepresentative u.toFrequency (D.inducers u)
    MaskedHeckeMeromorphic.Row.minus (D.rowContinuation u .minus).J s

abbrev rowDeletionSet (u : D.Row) (i : MaskedHeckeMeromorphic.Row) :
    Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
  MaskedHeckeMeromorphic.deletionSet u.toFrequency i

theorem Lpsi_eq_raw (u : D.Row) (s : ℂ) (hs : 1 < s.re) : D.Lpsi u s = D.LpsiRaw u s :=
  ((D.rowContinuation u .plus).regular_equality s hs).symm

theorem Llam_eq_raw (u : D.Row) (s : ℂ) (hs : 1 < s.re) : D.Llam u s = D.LlamRaw u s :=
  ((D.rowContinuation u .minus).regular_equality s hs).symm

theorem Lpsi_hasSum (u : D.Row) (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 F) => D.psi u I * (Ideal.absNorm I : ℂ) ^ (-s)) (D.Lpsi u s) :=
  (D.rowContinuation u .plus).series s hs

theorem Llam_hasSum (u : D.Row) (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 F) => D.lam u I * (Ideal.absNorm I : ℂ) ^ (-s)) (D.Llam u s) :=
  (D.rowContinuation u .minus).series s hs

theorem Lpsi_eq_J_mask (u : D.Row) (s : ℂ) :
    D.Lpsi u s = (D.rowContinuation u .plus).J s *
      Detector.finiteEulerDeletionMask F (D.rowDeletionSet u .plus)
        (fun p => (D.inducers u).plus.character p.asIdeal) s /
      (s - 1) ^ MaskedHeckeMeromorphic.poleIndicator (D.inducers u).plus := rfl

theorem Llam_eq_J_mask (u : D.Row) (s : ℂ) :
    D.Llam u s = (D.rowContinuation u .minus).J s *
      Detector.finiteEulerDeletionMask F (D.rowDeletionSet u .minus)
        (fun p => (D.omega u).character p.asIdeal) s /
      (s - 1) ^ MaskedHeckeMeromorphic.poleIndicator (D.omega u) := rfl

theorem Lpsi_meromorphicOn (u : D.Row) : MeromorphicOn (D.Lpsi u) {s : ℂ | 0 < s.re} :=
  (D.rowContinuation u .plus).meromorphic_germs

theorem Llam_meromorphicOn (u : D.Row) : MeromorphicOn (D.Llam u) {s : ℂ | 0 < s.re} :=
  (D.rowContinuation u .minus).meromorphic_germs

theorem Lpsi_mask_ne_zero (u : D.Row) (s : ℂ) (hs : 0 < s.re) :
    Detector.finiteEulerDeletionMask F (D.rowDeletionSet u .plus)
      (fun p => (D.inducers u).plus.character p.asIdeal) s ≠ 0 :=
  (D.rowContinuation u .plus).B_nowhere_zero s hs

theorem Llam_mask_ne_zero (u : D.Row) (s : ℂ) (hs : 0 < s.re) :
    Detector.finiteEulerDeletionMask F (D.rowDeletionSet u .minus)
      (fun p => (D.omega u).character p.asIdeal) s ≠ 0 :=
  (D.rowContinuation u .minus).B_nowhere_zero s hs

theorem Lpsi_analyticOnNhd (u : D.Row) :
    AnalyticOnNhd ℂ (D.Lpsi u) ({s : ℂ | 0 < s.re} \ {1}) := by
  intro s hs
  have hJ := (D.rowContinuation u .plus).J_holomorphic s hs.1
  have hB := (D.rowContinuation u .plus).B_holomorphic s hs.1
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2
  have hp : AnalyticAt ℂ (fun z : ℂ => (z - 1) ^ MaskedHeckeMeromorphic.poleIndicator
      (D.inducers u).plus) s :=
    ((analyticAt_id.sub analyticAt_const).pow _)
  exact (hJ.mul hB).div hp (pow_ne_zero _ hne)

theorem Llam_analyticOnNhd (u : D.Row) :
    AnalyticOnNhd ℂ (D.Llam u) ({s : ℂ | 0 < s.re} \ {1}) := by
  intro s hs
  have hJ := (D.rowContinuation u .minus).J_holomorphic s hs.1
  have hB := (D.rowContinuation u .minus).B_holomorphic s hs.1
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2
  have hp : AnalyticAt ℂ (fun z : ℂ => (z - 1) ^ MaskedHeckeMeromorphic.poleIndicator
      (D.omega u)) s :=
    ((analyticAt_id.sub analyticAt_const).pow _)
  exact (hJ.mul hB).div hp (pow_ne_zero _ hne)

def zetaS (s : ℂ) : ℂ := InitialSeparatedEuler.zetaS D.recipe.A s

def zetaSCont : ℂ → ℂ := D.recipe.L

def I (X Y Z : ℝ) : ℂ :=
  NormalizedProbe.probe D.recipe.A D.recipe.probe.coefficients D.recipe.probe.domain
    D.recipe.probe.W0 D.recipe.probe.W1 X Y Z

def Iscale (Z : ℝ) : ℂ := D.I (Scales.xScale Z) (Scales.yScale Z) Z

def M : ℂ → ℂ := D.recipe.W.M

def W1Hat : ℂ → ℂ := D.recipe.W.W1Hat

theorem M_one_sixth_ne_zero : D.M (1 / 6) ≠ 0 :=
  D.recipe.mellinWeight_ne_zero

theorem W1Hat_one_ne_zero : D.W1Hat 1 ≠ 0 :=
  D.recipe.realMellinWeight_ne_zero

theorem M_differentiableOn : DifferentiableOn ℂ D.M {z : ℂ | 0 < z.re} :=
  (recipe_M_estimates D.recipe).1

theorem M_vertical_decay (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      (1 + |z.im|) ^ k * ‖D.M z‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := (recipe_M_estimates D.recipe).2 a b (k : ℝ) ha hab (Nat.cast_nonneg k)
  refine ⟨C, fun z hza hzb => ?_⟩
  have h := hb z.re ⟨hza, hzb⟩ z.im
  rw [Complex.re_add_im] at h
  have h' : ‖D.M z‖ ≤ C * (1 + |z.im|) ^ (-(k : ℝ)) := h
  have hpos : (0 : ℝ) < 1 + |z.im| := by positivity
  have hk : (1 + |z.im|) ^ k * (1 + |z.im|) ^ (-(k : ℝ)) = 1 := by
    rw [Real.rpow_neg hpos.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hpos.ne')]
  calc (1 + |z.im|) ^ k * ‖D.M z‖ ≤ (1 + |z.im|) ^ k * (C * (1 + |z.im|) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left h' (by positivity)
    _ = C * ((1 + |z.im|) ^ k * (1 + |z.im|) ^ (-(k : ℝ))) := by ring
    _ = C := by rw [hk, mul_one]

theorem W1Hat_vertical_decay (a b : ℝ) (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      (1 + |z.im|) ^ k * ‖D.W1Hat z‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := DedekindZetaZeroFree.PrincipalMellinComparison.principal_real_weight_rapid_strip_decay
    D.recipe a b (k : ℝ) (Nat.cast_nonneg k)
  refine ⟨C, fun z hza hzb => ?_⟩
  have hz : z ∈ DedekindZetaZeroFree.comparisonClosedStrip a b := ⟨hza, hzb⟩
  have h := hb z hz
  have hpos : (0 : ℝ) < 1 + |z.im| := by positivity
  have hk : (1 + |z.im|) ^ k * (1 + |z.im|) ^ (-(k : ℝ)) = 1 := by
    rw [Real.rpow_neg hpos.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hpos.ne')]
  calc (1 + |z.im|) ^ k * ‖D.W1Hat z‖ ≤ (1 + |z.im|) ^ k * (C * (1 + |z.im|) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = C * ((1 + |z.im|) ^ k * (1 + |z.im|) ^ (-(k : ℝ))) := by ring
    _ = C := by rw [hk, mul_one]

end FixedData

def PowerBoundEps (g : ℝ → ℝ → ℂ) (v : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧
    ∀ Z : ℝ, Z₀ ≤ Z → ‖g ε Z‖ ≤ C * Z ^ (v ε)

end

end DedekindZetaZeroFree.Quantitative

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.SpectralFunction
section






namespace DedekindZetaZeroFree.Quantitative.Spectral

noncomputable section

open DedekindZetaZeroFree NumberField Filter Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def H (s : ℂ) : ℂ :=
  D.recipe.H s

theorem H_eq_principalContourCorrection (s : ℂ) (hs : 1 < s.re) :
    H D s = PrincipalMellinComparison.principalContourCorrection D.recipe s 1 (1 / 6) := by
  unfold H
  exact (PrincipalMellinComparison.principalContourCorrection_at_double_residue D.recipe s
    (by linarith)).symm

def G (s : ℂ) : ℂ :=
  Complex.exp ((s - 5 / 6) ^ 2) * H D s / D.zetaSCont s

def f (Z : ℝ) : ℂ :=
  if 0 < Z then
    comparisonVerticalIntegral 2 (fun s => (Z : ℂ) ^ (s - 61 / 100) * G D s)
  else 0

def RS : ℂ :=
  comparisonPrincipalResidue F D.recipe.A D.recipe.target D.recipe.probe.principal
    D.recipe.continuation

theorem RS_spec :
    Tendsto (fun s : ℂ => (s - 1) * D.zetaSCont s) (𝓝[≠] 1) (𝓝 (RS D)) := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hR : ContinuousAt D.recipe.continuation.R 1 :=
    (D.recipe.continuation.R_holo.differentiableAt (hopen.mem_nhds (by simp))).continuousAt
  have hE : ContinuousAt (fun s : ℂ => ∏ v ∈ D.recipe.A.Sf,
      (1 - D.recipe.target v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))) 1 := by
    apply Continuous.continuousAt
    apply continuous_finsetProd
    intro v _
    apply Continuous.sub continuous_const
    apply Continuous.mul continuous_const
    unfold comparisonRealPower
    fun_prop
  have hlim := (hR.mul hE).tendsto
  have hpos : ∀ᶠ s in 𝓝[≠] (1:ℂ), 0 < s.re :=
    eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds (by simp))
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hpos, eventually_mem_nhdsWithin] with s hs hs1
  have hreg := D.recipe.continuation.regularized s hs hs1
  unfold FixedData.zetaSCont
  unfold PrincipalMellin.ActualRecipe.L comparisonPrincipalIncompleteL
  rw [Pi.mul_apply, hreg]
  ring

def c₀ : ℂ := RS D ^ 2 * D.M (1 / 6) * D.W1Hat 1 / 6

end

end DedekindZetaZeroFree.Quantitative.Spectral

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.FiniteEulerCorrections
section






namespace DedekindZetaZeroFree.Quantitative.FixedData.Row

open DedekindZetaZeroFree NumberField in

noncomputable def ideal {F : Type} [Field F] [NumberField F]
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus} {D : FixedData S η}
    (u : D.Row) : D.recipe.A.Exterior :=
  PrincipalProbeConstruction.Inputs.rowIdeal D.recipe.A u.u u.u_ne_zero

end DedekindZetaZeroFree.Quantitative.FixedData.Row

namespace DedekindZetaZeroFree.Quantitative.EulerDeletion

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def rowPrimes (u : D.Row) : Finset (Ideal (NumberField.RingOfIntegers F)) :=
  (UniqueFactorizationMonoid.normalizedFactors
    (Subtype.val (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u) : Ideal (NumberField.RingOfIntegers F))).toFinset

def rowPrimesWithS (u : D.Row) : Finset (Ideal (NumberField.RingOfIntegers F)) :=
  rowPrimes D u ∪ D.recipe.A.Sf.image (fun v => v.asIdeal)

private theorem rowPrimes_eq (u : D.Row) :
    rowPrimes D u = idealPrimeSupport (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u).val := by
  unfold rowPrimes idealPrimeSupport
  congr

private theorem two_le_absNorm_of_ne (p : Ideal (NumberField.RingOfIntegers F))
    (h0 : p ≠ ⊥) (h1 : p ≠ ⊤) : 2 ≤ Ideal.absNorm p := by
  have ha : Ideal.absNorm p ≠ 0 := fun h => h0 (Ideal.absNorm_eq_zero_iff.mp h)
  have hb : Ideal.absNorm p ≠ 1 := fun h => h1 (Ideal.absNorm_eq_one_iff.mp h)
  omega

private theorem idealNorm_nonneg' (p : Ideal (NumberField.RingOfIntegers F)) :
    0 ≤ idealNorm p := by
  unfold idealNorm
  positivity

private theorem inv_facts (σ : ℝ) (hσ : 0 < σ) (n : ℝ) (hn : 2 ≤ n) :
    0 < 1 - n ^ (-σ) ∧ 0 ≤ n ^ (-σ) ∧ 1 ≤ (1 - n ^ (-σ))⁻¹ ∧
      (1 - n ^ (-σ))⁻¹ ≤ 1 + (1 / (1 - (2:ℝ) ^ (-σ))) * n ^ (-σ) := by
  have hr1 : (2:ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hx0 : 0 ≤ n ^ (-σ) := Real.rpow_nonneg (by linarith) _
  have hxr : n ^ (-σ) ≤ (2:ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hn (by linarith)
  have hd : 0 < 1 - (2:ℝ) ^ (-σ) := by linarith
  have hCpos : 0 < 1 / (1 - (2:ℝ) ^ (-σ)) := div_pos one_pos hd
  have hC : 1 / (1 - (2:ℝ) ^ (-σ)) * (1 - (2:ℝ) ^ (-σ)) = 1 := one_div_mul_cancel hd.ne'
  have hpos : 0 < 1 - n ^ (-σ) := by linarith
  have h1 : 1 ≤ 1 / (1 - (2:ℝ) ^ (-σ)) * (1 - n ^ (-σ)) := by
    nlinarith [mul_nonneg hCpos.le (sub_nonneg.mpr hxr)]
  have hi := inv_pos.mpr hpos
  have hinv : (1 - n ^ (-σ)) * (1 - n ^ (-σ))⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  refine ⟨hpos, hx0, ?_, ?_⟩
  · nlinarith [mul_nonneg hi.le hx0]
  · rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr h1)]

private theorem sset_two (p : Ideal (NumberField.RingOfIntegers F))
    (hp : p ∈ D.recipe.A.Sf.image (fun v => v.asIdeal)) : 2 ≤ idealNorm p := by
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
  have h := two_le_absNorm_of_ne v.asIdeal v.ne_bot v.isPrime.ne_top
  unfold idealNorm
  exact_mod_cast h

private theorem prime_norm_two (I : Ideal (NumberField.RingOfIntegers F))
    (p : Ideal (NumberField.RingOfIntegers F)) (hp : p ∈ idealPrimeSupport I) :
    2 ≤ idealNorm p :=
  idealNorm_prime_ge_two p (UniqueFactorizationMonoid.prime_of_normalized_factor p
    (by simpa only [idealPrimeSupport, Multiset.mem_toFinset] using hp))

private theorem q_eq_idealNorm (u : D.Row) :
    D.q u = idealNorm (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u).val := by
  unfold DedekindZetaZeroFree.Quantitative.FixedData.q
  show ((Nat.card (D.recipe.A.R ⧸ Ideal.span {u.u}) : ℕ) : ℝ) = _
  rw [(PrincipalProbeConstruction.Inputs.rowIdeal_generates D.recipe.A u.u u.u_ne_zero).2,
    D.recipe.A.exteriorResidue_card]
  rfl

private theorem prod_union_le_aux {ι : Type} [DecidableEq ι] (A B : Finset ι) (g : ι → ℝ)
    (hA : ∀ p ∈ A, 0 ≤ g p) (hB : ∀ p ∈ B, 1 ≤ g p) :
    ∏ p ∈ A ∪ B, g p ≤ (∏ p ∈ A, g p) * ∏ p ∈ B, g p := by
  have hU : 0 ≤ ∏ p ∈ A ∪ B, g p := Finset.prod_nonneg (fun p hp => by
    rcases Finset.mem_union.mp hp with h | h
    · exact hA p h
    · linarith [hB p h])
  have hI : 1 ≤ ∏ p ∈ A ∩ B, g p :=
    Finset.one_le_prod₀ (fun p hp => hB p (Finset.mem_inter.mp hp).2)
  have key := Finset.prod_union_inter (s₁ := A) (s₂ := B) (f := g)
  nlinarith [mul_le_mul_of_nonneg_left hI hU]

private theorem row_bounds (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ K1 K2 : ℝ, 0 < K1 ∧ 0 < K2 ∧ ∀ u : D.Row,
      (∏ p ∈ idealPrimeSupport (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u).val,
          (1 + idealNorm p ^ (-σ))) ≤ K1 * (D.q u) ^ ε ∧
      (∏ p ∈ idealPrimeSupport (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u).val,
          (1 - idealNorm p ^ (-σ))⁻¹) ≤ K2 * (D.q u) ^ ε := by
  have hr1 : (2:ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨K1, hK1, h1⟩ :=
    fixed_small_prime_subpower F D.recipe.A.cS 1 σ ε zero_le_one hσ hε
  obtain ⟨K2, hK2, h2⟩ :=
    fixed_small_prime_subpower F D.recipe.A.cS (1 / (1 - (2:ℝ) ^ (-σ))) σ ε
      (div_nonneg zero_le_one (sub_nonneg.mpr hr1.le)) hσ hε
  refine ⟨K1, K2, hK1, hK2, fun u => ?_⟩
  have hq := q_eq_idealNorm D u
  rw [hq]
  have hI1 := h1 (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u)
  have hI2 := h2 (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u)
  simp only [one_mul] at hI1
  constructor
  · exact hI1
  · refine le_trans ?_ hI2
    apply Finset.prod_le_prod₀
    · intro p hp
      exact le_trans zero_le_one (inv_facts σ hσ (idealNorm p)
        (prime_norm_two _ p hp)).2.2.1
    · intro p hp
      exact (inv_facts σ hσ (idealNorm p) (prime_norm_two _ p hp)).2.2.2

theorem euler_product_bound (σs : ℝ) (hσs : 0 < σs) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : D.Row, 1 ≤ D.q u →
      (∏ p ∈ rowPrimes D u, (1 + (Ideal.absNorm p : ℝ) ^ (-σs)) ≤ C * D.q u ^ ε) ∧
      (∏ p ∈ rowPrimes D u, (1 - (Ideal.absNorm p : ℝ) ^ (-σs))⁻¹ ≤ C * D.q u ^ ε) := by
  obtain ⟨K1, K2, hK1, hK2, h⟩ := row_bounds D σs ε hσs hε
  refine ⟨K1 + K2, by linarith, fun u hu => ?_⟩
  have hq0 : 0 ≤ D.q u ^ ε := Real.rpow_nonneg (le_trans zero_le_one hu) ε
  obtain ⟨h1, h2⟩ := h u
  rw [rowPrimes_eq]
  exact ⟨le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) hq0),
    le_trans h2 (mul_le_mul_of_nonneg_right (by linarith) hq0)⟩

theorem euler_product_bound_with_S (σs : ℝ) (hσs : 0 < σs) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : D.Row, 1 ≤ D.q u →
      (∏ p ∈ rowPrimesWithS D u, (1 + (Ideal.absNorm p : ℝ) ^ (-σs)) ≤ C * D.q u ^ ε) ∧
      (∏ p ∈ rowPrimesWithS D u, (1 - (Ideal.absNorm p : ℝ) ^ (-σs))⁻¹ ≤ C * D.q u ^ ε) := by
  obtain ⟨K1, K2, hK1, hK2, h⟩ := row_bounds D σs ε hσs hε
  set Sset := D.recipe.A.Sf.image (fun v => v.asIdeal) with hSset
  have hPS1 : 0 < ∏ p ∈ Sset, (1 + idealNorm p ^ (-σs)) :=
    Finset.prod_pos (fun p _ => by
      have := Real.rpow_nonneg (idealNorm_nonneg' p) (-σs)
      linarith)
  have hPS2 : 0 < ∏ p ∈ Sset, (1 - idealNorm p ^ (-σs))⁻¹ :=
    Finset.prod_pos (fun p hp => lt_of_lt_of_le zero_lt_one
      (inv_facts σs hσs (idealNorm p) (sset_two D p hp)).2.2.1)
  refine ⟨(K1 + K2) * ((∏ p ∈ Sset, (1 + idealNorm p ^ (-σs))) +
      ∏ p ∈ Sset, (1 - idealNorm p ^ (-σs))⁻¹), mul_pos (by linarith) (by linarith),
    fun u hu => ?_⟩
  have hq0 : 0 ≤ D.q u ^ ε := Real.rpow_nonneg (le_trans zero_le_one hu) ε
  obtain ⟨h1, h2⟩ := h u
  have hU : rowPrimesWithS D u =
      idealPrimeSupport (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u).val ∪ Sset := by
    unfold rowPrimesWithS
    rw [rowPrimes_eq]
  rw [hU]
  have hA1 : ∀ p ∈ idealPrimeSupport (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u).val,
      0 ≤ 1 + idealNorm p ^ (-σs) := fun p _ => by
    have := Real.rpow_nonneg (idealNorm_nonneg' p) (-σs)
    linarith
  have hA2 : ∀ p ∈ idealPrimeSupport (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u).val,
      0 ≤ (1 - idealNorm p ^ (-σs))⁻¹ := fun p hp =>
    le_trans zero_le_one (inv_facts σs hσs (idealNorm p) (prime_norm_two _ p hp)).2.2.1
  have hB1 : ∀ p ∈ Sset, 1 ≤ 1 + idealNorm p ^ (-σs) := fun p _ => by
    have := Real.rpow_nonneg (idealNorm_nonneg' p) (-σs)
    linarith
  have hB2 : ∀ p ∈ Sset, 1 ≤ (1 - idealNorm p ^ (-σs))⁻¹ := fun p hp =>
    (inv_facts σs hσs (idealNorm p) (sset_two D p hp)).2.2.1
  have m1 := prod_union_le_aux _ Sset (fun p => 1 + idealNorm p ^ (-σs)) hA1 hB1
  have m2 := prod_union_le_aux _ Sset (fun p => (1 - idealNorm p ^ (-σs))⁻¹) hA2 hB2
  have e1 := mul_le_mul_of_nonneg_right h1 hPS1.le
  have e2 := mul_le_mul_of_nonneg_right h2 hPS2.le
  have f1 : 0 ≤ (K1 * D.q u ^ ε) * ∏ p ∈ Sset, (1 - idealNorm p ^ (-σs))⁻¹ :=
    mul_nonneg (mul_nonneg hK1.le hq0) hPS2.le
  have f2 : 0 ≤ (K2 * D.q u ^ ε) * ∏ p ∈ Sset, (1 + idealNorm p ^ (-σs)) :=
    mul_nonneg (mul_nonneg hK2.le hq0) hPS1.le
  have g1 := mul_nonneg (mul_nonneg hK1.le hPS2.le) hq0
  have g2 := mul_nonneg (mul_nonneg hK2.le hPS1.le) hq0
  have g3 := mul_nonneg (mul_nonneg hK2.le hPS2.le) hq0
  have g4 := mul_nonneg (mul_nonneg hK1.le hPS1.le) hq0
  constructor
  · change (∏ p ∈ idealPrimeSupport (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u).val ∪ Sset,
      (1 + idealNorm p ^ (-σs))) ≤ _
    nlinarith
  · change (∏ p ∈ idealPrimeSupport (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u).val ∪ Sset,
      (1 - idealNorm p ^ (-σs))⁻¹) ≤ _
    nlinarith

end

end DedekindZetaZeroFree.Quantitative.EulerDeletion

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.ConductorNormalization
section






namespace DedekindZetaZeroFree.Quantitative

open DedekindZetaZeroFree
open scoped NumberField

theorem convex_normalized (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) :
    ∃ A_F : ℝ, 0 ≤ A_F ∧ ∀ d : ℝ, 0 < d → d ≤ 1 / 10 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (𝔪 : Ideal (𝓞 F)) (_ : 𝔪 ≠ ⊥) (ω : RayClassCharacter F 𝔪),
          ω.IsPrimitive → ¬ ω.IsPrincipal →
          ∀ D : NonprincipalRayHeckeData F 𝔪 ω, ∀ s : ℂ,
            -d ≤ s.re → s.re ≤ 1 + d →
            ‖nonprincipalHeckeEntireContinuation F 𝔪 ω D s‖ ≤
              C * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 + d - s.re) / 2) *
                (2 + |s.im|) ^ A_F := by
  refine ⟨((2 * NumberField.InfinitePlace.nrComplexPlaces F + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro d hd hd1
  obtain ⟨C, hC, hnpB, -⟩ := heckeEntireRegularizations_uniform_boundaries F hF d hd hd1
  have hB : 0 < idealAbsoluteSum F (1 + d) :=
    (idealAbsoluteSum_converges F (1 + d) (by linarith)).2.2.1
  refine ⟨6 ^ (2 * NumberField.InfinitePlace.nrComplexPlaces F + 1) *
    (C + idealAbsoluteSum F (1 + d)), mul_pos (by positivity) (by linarith), ?_⟩
  intro 𝔪 hm ω hprim hnp D s hs1 hs2
  obtain ⟨hedge, hright⟩ := hnpB 𝔪 hm ω hprim hnp D
  obtain ⟨M, Bg, hM, hBg, hgrowth⟩ :=
    nonprincipalHeckeEntireContinuation_quadratic_strip_growth F hF 𝔪 hm ω D (-d) (1 + d)
      (by linarith)
  set Q : ℝ := 1 + (Ideal.absNorm 𝔪 : ℝ) with hQdef
  have hQ1 : 1 ≤ Q := by
    have := Nat.cast_nonneg (α := ℝ) (Ideal.absNorm 𝔪)
    linarith
  have hQpos : 0 < Q := by linarith
  have hQc : ((Q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hQpos.ne'
  set f := nonprincipalHeckeEntireContinuation F 𝔪 ω D with hf
  set w : ℂ → ℂ := fun z => ((Q : ℝ) : ℂ) ^ ((z - (1 + (d : ℂ))) / 2) with hw
  have hwnorm : ∀ z : ℂ, ‖w z‖ = Q ^ ((z.re - (1 + d)) / 2) := by
    intro z
    simp only [hw]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hQpos]
    congr 1
    simp
  have hwd : Differentiable ℂ w := by
    intro z
    apply DifferentiableAt.const_cpow _ (Or.inl hQc)
    fun_prop
  have hfd : Differentiable ℂ f :=
    nonprincipalHeckeEntireContinuation_differentiable F hF 𝔪 hm ω D
  set k : ℕ := 2 * NumberField.InfinitePlace.nrComplexPlaces F + 1 with hk
  set B := idealAbsoluteSum F (1 + d) with hBdef
  have hg_diff : Differentiable ℂ (fun z => w z * f z) := hwd.mul hfd
  have hgrowth' : ∃ M' B' : ℝ, 0 ≤ M' ∧ 0 ≤ B' ∧
      ∀ z : ℂ, -d < z.re ∧ z.re < 1 + d →
        ‖(fun z => w z * f z) z‖ ≤ M' * Real.exp (B' * (1 + |z.im|) ^ 2) := by
    refine ⟨M, Bg, hM, hBg, fun z hz => ?_⟩
    dsimp only
    rw [norm_mul, hwnorm]
    have h1 : Q ^ ((z.re - (1 + d)) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith [hz.2])
    have h2 := hgrowth z (by linarith [hz.1]) (by linarith [hz.2])
    calc Q ^ ((z.re - (1 + d)) / 2) * ‖f z‖ ≤ 1 * ‖f z‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ M * Real.exp (Bg * (1 + |z.im|) ^ 2) := by rw [one_mul]; exact h2
  have hbound : ∀ z : ℂ, (z.re = -d ∨ z.re = 1 + d) →
      ‖(fun z => w z * f z) z‖ ≤ (C + B) * (2 + |z.im|) ^ k := by
    intro z hz
    dsimp only
    rw [norm_mul, hwnorm]
    have hX : (1 : ℝ) ≤ 2 + |z.im| := by linarith [abs_nonneg z.im]
    have hXk : 0 ≤ (2 + |z.im|) ^ k := by positivity
    rcases hz with hz | hz
    · have h1 := hedge z (Or.inl hz)
      have hexp : (z.re - (1 + d)) / 2 + ((1:ℝ) / 2 + d) = 0 := by rw [hz]; ring
      have hmul : Q ^ ((z.re - (1 + d)) / 2) * Q ^ ((1:ℝ) / 2 + d) = 1 := by
        rw [← Real.rpow_add hQpos, hexp, Real.rpow_zero]
      calc Q ^ ((z.re - (1 + d)) / 2) * ‖f z‖
          ≤ Q ^ ((z.re - (1 + d)) / 2) * (C * Q ^ ((1:ℝ) / 2 + d) * (2 + |z.im|) ^ k) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C * (2 + |z.im|) ^ k * (Q ^ ((z.re - (1 + d)) / 2) * Q ^ ((1:ℝ) / 2 + d)) := by ring
        _ = C * (2 + |z.im|) ^ k := by rw [hmul, mul_one]
        _ ≤ (C + B) * (2 + |z.im|) ^ k :=
            mul_le_mul_of_nonneg_right (by linarith) hXk
    · have hr := hright z (by linarith) (by linarith)
      have h0 : (z.re - (1 + d)) / 2 = 0 := by rw [hz]; ring
      rw [h0, Real.rpow_zero, one_mul]
      have hX1 : (1 : ℝ) ≤ (2 + |z.im|) ^ k := one_le_pow₀ hX
      calc ‖f z‖ ≤ B := hr
        _ = B * 1 := (mul_one _).symm
        _ ≤ B * (2 + |z.im|) ^ k := mul_le_mul_of_nonneg_left hX1 hB.le
        _ ≤ (C + B) * (2 + |z.im|) ^ k :=
            mul_le_mul_of_nonneg_right (by linarith) hXk
  have hPL := norm_le_on_closed_strip_of_polynomial_boundary d hd hd1 k (C + B)
    (by linarith) (fun z => w z * f z) hg_diff.diffContOnCl hgrowth' hbound s ⟨hs1, hs2⟩
  have hfs : ‖f s‖ = Q ^ ((1 + d - s.re) / 2) * ‖(fun z => w z * f z) s‖ := by
    dsimp only
    rw [norm_mul, hwnorm, ← mul_assoc, ← Real.rpow_add hQpos]
    have hz0 : (1 + d - s.re) / 2 + (s.re - (1 + d)) / 2 = 0 := by ring
    rw [hz0, Real.rpow_zero, one_mul]
  have hXA : (2 + |s.im|) ^ ((2 * NumberField.InfinitePlace.nrComplexPlaces F + 1 : ℕ) : ℝ)
      = (2 + |s.im|) ^ k := Real.rpow_natCast _ _
  rw [hXA]
  calc ‖f s‖ = Q ^ ((1 + d - s.re) / 2) * ‖(fun z => w z * f z) s‖ := hfs
    _ ≤ Q ^ ((1 + d - s.re) / 2) * (6 ^ k * (C + B) * (2 + |s.im|) ^ k) :=
        mul_le_mul_of_nonneg_left hPL (by positivity)
    _ = 6 ^ k * (C + B) * Q ^ ((1 + d - s.re) / 2) * (2 + |s.im|) ^ k := by ring

end DedekindZetaZeroFree.Quantitative

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.Nonprincipality
section






namespace DedekindZetaZeroFree.Quantitative.RowNonprincipal

noncomputable section

open DedekindZetaZeroFree NumberField
open PrincipalMellinComparison.NonprincipalContinuation

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem inducers_nonprincipal (u : D.Row) (hu : u.u ≠ 1) :
    ¬ (D.inducers u).plus.character.IsPrincipal ∧ ¬ (D.omega u).character.IsPrincipal := by
  classical
  obtain ⟨h0, hmem⟩ := u.isRep
  let f : PrincipalMellinComparison.Frequency D.recipe := ⟨⟨u.u, h0⟩, hmem⟩
  have hf : f ≠ PrincipalMellinComparison.principalFrequency D.recipe := by
    intro h
    apply hu
    have := congrArg (fun x : PrincipalMellinComparison.Frequency D.recipe => x.val.val) h
    simpa [f, PrincipalMellinComparison.principalFrequency] using this
  let U : AllRowEuler.InitialSeparation.RawFrequency D.recipe.A :=
    { u := u.u, ideal := u.toFrequency.ideal, generates := u.toFrequency.generates,
      sixthFree := u.toFrequency.sixthFree }
  have hU : U.u = f.val.val := rfl
  have hP : ∀ I : D.recipe.A.Exterior,
      AllRowEuler.InitialSeparation.plusExteriorCoefficient D.recipe.σ U I =
        Detector.deletedPrimitiveIdealCoefficient F (D.inducers u).plus
          (RawHeckeRows.rawDeletionSet U) I.val := by
    intro I
    have h := (D.inducers u).plus_mask I.val
    unfold FrequencyCharacterMasks.plusCoefficient at h
    rw [dif_pos I.property] at h
    exact h
  have hM : ∀ I : D.recipe.A.Exterior,
      AllRowEuler.InitialSeparation.minusExteriorCoefficient D.recipe.σ D.recipe.target U I =
        Detector.deletedPrimitiveIdealCoefficient F (D.inducers u).minus
          (RawHeckeRows.rawDeletionSet U) I.val := by
    intro I
    have h := (D.inducers u).minus_mask I.val
    unfold FrequencyCharacterMasks.minusCoefficient FrequencyCharacterMasks.plusCoefficient at h
    rw [dif_pos I.property] at h
    exact h
  exact RawHeckeRows.actual_raw_inducers_nonprincipal D.recipe f U hU hf
    (D.inducers u).plus (D.inducers u).minus hP hM

end

end DedekindZetaZeroFree.Quantitative.RowNonprincipal

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.Domain
section






namespace DedekindZetaZeroFree.Quantitative.EulerDomain

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

abbrev Coordinates : Type := CorrectionFactors.Coordinates

def OmegaStar : Set Coordinates :=
  {p | 0 < p.1.re ∧ 0 < p.2.1.re ∧ 0 < p.2.2.re ∧
    1 < 6 * p.2.2.re + p.2.1.re ∧ 1 < p.1.re + 6 * p.2.2.re ∧ 1 < p.1.re + p.2.1.re ∧
    2 < p.1.re + p.2.1.re + 6 * p.2.2.re ∧ 5 < 6 * p.1.re + 6 * p.2.2.re ∧
    1 / 2 < p.1.re ∧ 2 < 3 * p.1.re ∧ 5 / 2 < 3 * p.1.re + p.2.1.re}

def OmegaStarMargin (δ : ℝ) : Set Coordinates :=
  {p | δ ≤ p.1.re ∧ δ ≤ p.2.1.re ∧ δ ≤ p.2.2.re ∧
    1 + δ ≤ 6 * p.2.2.re + p.2.1.re ∧ 1 + δ ≤ p.1.re + 6 * p.2.2.re ∧
    1 + δ ≤ p.1.re + p.2.1.re ∧
    2 + δ ≤ p.1.re + p.2.1.re + 6 * p.2.2.re ∧ 5 + δ ≤ 6 * p.1.re + 6 * p.2.2.re ∧
    1 / 2 + δ ≤ p.1.re ∧ 2 + δ ≤ 3 * p.1.re ∧ 5 / 2 + δ ≤ 3 * p.1.re + p.2.1.re}

theorem OmegaStarMargin_subset (δ : ℝ) (hδ : 0 < δ) : OmegaStarMargin δ ⊆ OmegaStar := by
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

def box (a b c : ℝ) : Set Coordinates :=
  {p | a ≤ p.1.re ∧ b ≤ p.2.1.re ∧ c ≤ p.2.2.re}

def pad : ℝ := 1 / 1000000

def box₁ : Set Coordinates := box Scales.goodLine (3 / 25) (2 / 5)

def box₂ : Set Coordinates := box Scales.rightLine (9 / 10) (1 / 6 + Scales.contourOffset)

def box₃ : Set Coordinates := box Scales.rightLine 1 (1 / 20)

def paddedBox₁ : Set Coordinates := box (Scales.goodLine - pad) (3 / 25 - pad) (2 / 5 - pad)

def paddedBox₂ : Set Coordinates :=
  box (Scales.rightLine - pad) (9 / 10 - pad) (1 / 6 + Scales.contourOffset - pad)

def paddedBox₃ : Set Coordinates := box (Scales.rightLine - pad) (1 - pad) (1 / 20 - pad)

def boxes : Set Coordinates := box₁ ∪ box₂ ∪ box₃

def paddedBoxes : Set Coordinates := paddedBox₁ ∪ paddedBox₂ ∪ paddedBox₃

theorem paddedBoxes_subset_OmegaStarMargin :
    ∃ δ : ℝ, 0 < δ ∧ paddedBoxes ⊆ OmegaStarMargin δ := by
  refine ⟨1 / 100000, by norm_num, ?_⟩
  intro p hp
  simp only [paddedBoxes, paddedBox₁, paddedBox₂, paddedBox₃, box, Set.mem_union,
    Set.mem_setOf_eq] at hp
  simp only [OmegaStarMargin, Set.mem_setOf_eq, pad, Scales.goodLine, Scales.rightLine, Scales.contourOffset] at hp ⊢
  rcases hp with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith

theorem boxes_subset_paddedBoxes : boxes ⊆ paddedBoxes := by
  intro p hp
  simp only [boxes, box₁, box₂, box₃, box, paddedBoxes, paddedBox₁, paddedBox₂, paddedBox₃,
    Set.mem_union, Set.mem_setOf_eq, pad] at hp ⊢
  rcases hp with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
  · exact Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩)
  · exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)
  · exact Or.inr ⟨by linarith, by linarith, by linarith⟩

section Hu

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def HuDomain (u : D.Row) : Set Coordinates :=
  {p | Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
    CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2)}

def Hu (u : D.Row) (ξ w z : ℂ) : ℂ :=
  ∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
    CorrectionFactors.localFactor D.context u.toFrequency pr ξ w z

end Hu

end

end DedekindZetaZeroFree.Quantitative.EulerDomain

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.Definitions
section






namespace DedekindZetaZeroFree.Quantitative.DetectorDef

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

def σ₀ : ℝ := 22 / 25

def qExp : ℝ := 9 / 5

def c : ℝ := 1 / 100

def r : ℝ := 131 / 50

def r' : ℝ := 21 / 8

def α : ℝ := 317 / 500

variable (F : Type) [Field F] [NumberField F]

def a (U : ℝ) (n : Ideal (𝓞 F)) : ℝ :=
  ∑ᶠ d : Ideal (𝓞 F),
    if d ≠ ⊥ ∧ d ∣ n ∧ (Ideal.absNorm d : ℝ) ≤ U ^ qExp then
      (Detector.idealMoebius F d : ℝ) else 0

def D (U : ℝ) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m) (s : ℂ) : ℂ :=
  ∑ᶠ d : Ideal (𝓞 F),
    if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ^ qExp then
      (Detector.idealMoebius F d : ℂ) * ω d * (Ideal.absNorm d : ℂ) ^ (-s) else 0

variable {F}

def IsLZero (ω : Detector.PrimitiveFrequencyCharacter F) (s : ℂ) : Prop :=
  0 < s.re ∧ ∃ g : ℂ → ℂ,
    AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re} ∧
    (∀ z : ℂ, 1 < z.re → g z = Detector.idealLSeries F ω.character z) ∧ g s = 0

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D₀ : FixedData S η)

def exceptionalSet (ρ U : ℝ) : Set D₀.Row :=
  {u | FixedData.Row.u u ≠ 1 ∧ U ≤ D₀.q u ∧ D₀.q u < 2 * U ∧
    ∃ s : ℂ, IsLZero (D₀.omega u) s ∧ σ₀ ≤ s.re ∧ |s.im| ≤ 4 * U ^ ρ}

end

end DedekindZetaZeroFree.Quantitative.DetectorDef

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.Poisson.DenominatorExistence
section






namespace DedekindZetaZeroFree.Quantitative.RawDenominatorExistence

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem rawDeletionSet_finite (R : PrincipalMellin.ActualRecipe S η)
    (U : AllRowEuler.InitialSeparation.RawFrequency R.A) :
    (RawHeckeRows.rawDeletionSet U).Finite := by
  unfold RawHeckeRows.rawDeletionSet
  apply Set.Finite.union R.A.Sf.finite_toSet
  let s : Finset (Ideal (𝓞 F)) :=
    (UniqueFactorizationMonoid.normalizedFactors U.ideal.val).toFinset
  have hinj : Function.Injective
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal) :=
    IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
  have hsub : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | U.ideal.val ≤ v.asIdeal} ⊆
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal) ⁻¹'
        (↑s : Set (Ideal (𝓞 F))) := by
    intro v hv
    simp only [Set.mem_preimage, Finset.mem_coe]
    exact Multiset.mem_toFinset.mpr
      ((Ideal.mem_normalizedFactors_iff U.ideal.property.1).mpr ⟨v.isPrime, hv⟩)
  exact (s.finite_toSet.preimage hinj.injOn).subset hsub

theorem Sf_subset_rawDeletionSet (R : PrincipalMellin.ActualRecipe S η)
    (U : AllRowEuler.InitialSeparation.RawFrequency R.A) :
    (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ⊆
      RawHeckeRows.rawDeletionSet U := by
  unfold RawHeckeRows.rawDeletionSet
  exact Set.subset_union_left

theorem raw_denominator_existence (R : PrincipalMellin.ActualRecipe S η) :
    ∃ ω : Frequency R → Detector.PrimitiveFrequencyCharacter F,
      (∀ (u : Frequency R) (U : AllRowEuler.InitialSeparation.RawFrequency R.A),
        U.u = u.val.val → ∀ I : R.A.Exterior,
          AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target U I =
            Detector.deletedPrimitiveIdealCoefficient F (ω u)
              (RawHeckeRows.rawDeletionSet U) I.val) ∧
      (∀ (u : Frequency R) (U : AllRowEuler.InitialSeparation.RawFrequency R.A),
        U.u = u.val.val → ∀ ν : Detector.PrimitiveFrequencyCharacter F,
          (∀ I : R.A.Exterior,
            AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target U I =
              Detector.deletedPrimitiveIdealCoefficient F ν
                (RawHeckeRows.rawDeletionSet U) I.val) → ν = ω u) ∧
      (∀ u v : Frequency R, Detector.samePrimitiveFrequencyCharacter F (ω u) (ω v) → u = v) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ u : Frequency R,
        (Ideal.absNorm (ω u).conductor : ℝ) ≤ c * frequencyNorm R u) := by
  classical
  letI : IsPrincipalIdealRing R.A.R :=
    R.A.principalIdealRing_of_classGroup_subsingleton R.classKilled
  have hSix : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 →
        v ∈ (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) := by
    intro v hv
    by_contra hout
    exact hv (ArithmeticContext.actual_outside_norm_coprime_six R.A v hout)
  obtain ⟨V, e, he, hnorm⟩ :=
    MinusArithmetic.actual_detector_frequency_representatives R
  obtain ⟨K⟩ := Detector.kummer_frequency_family_exists F R.A.zeta12
    R.A.primitive_zeta12 R.σ (R.A.Sf : Set _) R.A.Sf.finite_toSet hSix V
  obtain ⟨η0, hη0, _, htarget⟩ := MinusArithmetic.target_primitive_inducer R
  obtain ⟨T, hT⟩ :=
    MinusArithmetic.raw_minus_family_identification R V e he K η0 hη0 htarget
  obtain ⟨c, hc, hbound⟩ := Detector.frequency_denominator_conductor_bound F
    R.A.zeta12 R.A.primitive_zeta12 R.σ (R.A.Sf : Set _)
    R.A.Sf.finite_toSet hSix η0 hη0
  refine ⟨fun u => T.denominator (e u), hT, ?_, ?_, c, hc, ?_⟩
  · intro u U hU ν hν
    exact MinusArithmetic.deleted_primitive_inducers_eq R.A
      (RawHeckeRows.rawDeletionSet U) (rawDeletionSet_finite R U)
      (Sf_subset_rawDeletionSet R U)
      ν (T.denominator (e u)) (fun I => (hν I).symm.trans (hT u U hU I))
  · intro u v h
    exact e.injective (Detector.twisted_frequency_character_injective F R.A.zeta12
      R.A.primitive_zeta12 R.σ (R.A.Sf : Set _) R.A.Sf.finite_toSet hSix V K η0 T
      (e u) (e v) h)
  · intro u
    rw [← hnorm u]
    exact hbound V K T (e u)

end

end DedekindZetaZeroFree.Quantitative.RawDenominatorExistence

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.AllIdealTransfer
section






namespace DedekindZetaZeroFree.Quantitative.AllIdealSieveTransfer31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads
open scoped Classical BigOperators

section Copied

open DedekindZetaZeroFree.Detector IsDedekindDomain

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem primitive_sieve_finset_transfer_of_property
    (F : Type) [Field F] [NumberField F]
    (C Ccond N X ε : ℝ)
    (P : PrimitiveFrequencyCharacter F → Prop)
    (hbound : ∀ (n : ℕ) (ω : Fin n → PrimitiveFrequencyCharacter F),
      Pairwise (fun i j => ¬ samePrimitiveFrequencyCharacter F (ω i) (ω j)) →
      (∀ i, (Ideal.absNorm (ω i).conductor : ℝ) ≤ Ccond * X) →
      (∀ i, P (ω i)) →
      ∀ c : NonzeroIdeal F →₀ ℂ,
        (∀ I ∈ c.support, (Ideal.absNorm I.val : ℝ) ≤ N) →
        (∑ i, ‖∑ I ∈ c.support, c I * (ω i).character I.val‖ ^ 2) ≤
          C * (N + X ^ (2 : ℕ)) * (N * X) ^ ε * ∑ I ∈ c.support, ‖c I‖ ^ 2)
    {α : Type} (J : Finset α) (ω : α → PrimitiveFrequencyCharacter F)
    (hdist : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ¬ samePrimitiveFrequencyCharacter F (ω i) (ω j))
    (hcond : ∀ i ∈ J, (Ideal.absNorm (ω i).conductor : ℝ) ≤ Ccond * X)
    (hP : ∀ i ∈ J, P (ω i))
    (B : Finset (Ideal (𝓞 F)))
    (hB : ∀ I ∈ B, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N)
    (b : Ideal (𝓞 F) → ℂ) :
    (∑ i ∈ J, ‖∑ I ∈ B, b I * (ω i).character I‖ ^ 2) ≤
      C * (N + X ^ (2 : ℕ)) * (N * X) ^ ε * ∑ I ∈ B, ‖b I‖ ^ 2 := by
  classical
  let D : Finset (NonzeroIdeal F) := B.attach.image (fun I => (⟨I.val, (hB I.val I.property).1⟩ : NonzeroIdeal F))
  have hD (I : NonzeroIdeal F) : I ∈ D ↔ I.val ∈ B := by
    simp only [D, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨I, rfl⟩
      exact I.property
    · intro hI
      exact ⟨⟨I.val, hI⟩, Subtype.ext rfl⟩
  let c : NonzeroIdeal F →₀ ℂ := Finsupp.onFinset D
    (fun I => if I ∈ D then b I.val else 0) (by
      intro I hI
      by_contra hn
      simp [hn] at hI)
  have hc : c.support ⊆ D := Finsupp.support_onFinset_subset
  have hcval (I : NonzeroIdeal F) (hI : I ∈ D) : c I = b I.val := by
    simp [c, hI]
  have sumD {M : Type} [AddCommMonoid M] (f : Ideal (𝓞 F) → M) :
      (∑ I ∈ D, f I.val) = ∑ I ∈ B, f I := by
    dsimp only [D]
    rw [Finset.sum_image]
    · exact Finset.sum_attach B f
    · intro I hI K hK h
      exact Subtype.ext (congrArg (fun I : NonzeroIdeal F => I.val) h)
  have sumChar (χ : PrimitiveFrequencyCharacter F) :
      (∑ I ∈ c.support, c I * χ.character I.val) =
        ∑ I ∈ B, b I * χ.character I := by
    calc
      _ = ∑ I ∈ D, c I * χ.character I.val := by
        apply Finset.sum_subset hc
        intro I hI hn
        rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
      _ = ∑ I ∈ D, b I.val * χ.character I.val :=
        Finset.sum_congr rfl (fun I hI => by rw [hcval I hI])
      _ = _ := sumD (fun I => b I * χ.character I)
  have sumEnergy : (∑ I ∈ c.support, ‖c I‖ ^ 2) = ∑ I ∈ B, ‖b I‖ ^ 2 := by
    calc
      _ = ∑ I ∈ D, ‖c I‖ ^ 2 := by
        apply Finset.sum_subset hc
        intro I hI hn
        simp [Finsupp.notMem_support_iff.mp hn]
      _ = ∑ I ∈ D, ‖b I.val‖ ^ 2 :=
        Finset.sum_congr rfl (fun I hI => by rw [hcval I hI])
      _ = _ := sumD (fun I => ‖b I‖ ^ 2)
  let e := (Fintype.equivFin J).symm
  have h := hbound (Fintype.card J) (fun i => ω (e i).val)
    (fun i j hij => hdist _ (e i).property _ (e j).property
      (fun hh => hij (e.injective (Subtype.ext hh))))
    (fun i => hcond _ (e i).property) (fun i => hP _ (e i).property) c
    (fun I hI => (hB I.val ((hD I).mp (hc hI))).2)
  simp only [sumChar, sumEnergy] at h
  rw [e.sum_comp (fun i : J => ‖∑ I ∈ B, b I * (ω i.val).character I‖ ^ 2)] at h
  rw [Finset.sum_coe_sort J (fun i => ‖∑ I ∈ B, b I * (ω i).character I‖ ^ 2)] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem unrestricted_balanced_section
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) [IsPrincipalIdealRing A.R] :
    ∃ K_bal : Set A.G, IsCompact K_bal ∧
      Nonempty (A.BalancedIdealSection ⊤ K_bal) := by
  classical
  obtain ⟨K, hK, hcover⟩ := A.exists_compact_balanced_cover
  let K_bal : Set A.G := Subtype.val '' K
  have hcompact : IsCompact K_bal := hK.image continuous_subtype_val
  have hex : ∀ I : A.Exterior, ∃ (r : A.R) (a : Fˣ),
      A.Generates I r ∧ (a : F) = (r : F) ∧
      A.diagonal a / A.radialSection (A.exteriorNorm I) (A.exteriorNorm_pos I) ∈ K_bal := by
    intro I
    let J := A.extendIdeal I
    let r := Submodule.IsPrincipal.generator J
    have hspan : Ideal.span {r} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hr : r ≠ 0 := by
      intro h
      have hJ : J = ⊥ := by rw [← hspan, h]; simp
      have hJ0 : J ≠ ⊥ := A.extendIdeal_ne_zero I
      exact hJ0 hJ
    let a := Units.mk0 (r : F) (by exact_mod_cast hr)
    have ha : (a : F) = (r : F) := rfl
    have hg : A.Generates I r := ⟨hr, hspan⟩
    let y : A.G1 := ⟨A.diagonal a /
      A.radialSection (A.exteriorNorm I) (A.exteriorNorm_pos I),
        A.normalized_generator_mem_G1 I r hg a ha⟩
    obtain ⟨γ, hγ⟩ := hcover y
    have hΓ : (γ.val : A.G) ∈ A.Gamma := γ.property
    obtain ⟨v, hv, hvγ⟩ := hΓ
    obtain ⟨u, hu, huv⟩ := hv
    let ε : A.U := ⟨u, hu⟩
    let r' : A.R := r * (A.unitEquiv ε ^ 6 : A.Rˣ)
    let a' : Fˣ := a * u ^ 6
    have ha' : (a' : F) = (r' : F) := by
      simp [a', r', ha, SArithmeticData.unitEquiv, ε]
    have hr' : A.Generates I r' := by
      refine ⟨mul_ne_zero hr (Units.ne_zero _), ?_⟩
      rw [Ideal.span_singleton_mul_right_unit (Units.isUnit _) r]
      exact hspan
    refine ⟨r', a', hr', ha', ?_⟩
    refine ⟨γ.val * y, hγ, ?_⟩
    change (γ.val : A.G) * (y : A.G) = _
    rw [← hvγ, ← huv]
    simp only [y, a', map_mul, map_pow, powMonoidHom_apply, div_eq_mul_inv]
    ac_rfl
  choose r a hr ha hb using hex
  refine ⟨K_bal, hcompact, ⟨{
    generator := r
    fieldUnit := a
    generates := hr
    fieldUnit_coe := ha
    allowed := ?_
    balanced := hb}⟩⟩
  intro I
  trivial

end Copied

variable {F : Type} [Field F] [NumberField F]

theorem all_ideal_sieve_transfer_of_dyadic
    (A : SArithmeticData F) (c0 : ℝ) (hc0 : 0 < c0)
    (L : Set (Detector.FixedSResidue.FullLocalCharacters A)) (hL : L.Finite)
    (hDyadic : ∀ σ ∈ L, Detector.HasExteriorDyadicConductorSieve F A σ c0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U N : ℝ), 2 ≤ U → 2 ≤ N →
        ∀ {α : Type} (J : Finset α) (ω : α → Detector.PrimitiveFrequencyCharacter F),
          (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
            ¬ Detector.samePrimitiveFrequencyCharacter F (ω i) (ω j)) →
          (∀ i ∈ J, (Ideal.absNorm (ω i).conductor : ℝ) ≤ c0 * U) →
          (∀ i ∈ J, ∃ σ ∈ L, Detector.HasFixedFullSLocalTuple F A (ω i) σ) →
          ∀ (B : Finset (Ideal (𝓞 F))),
            (∀ I ∈ B, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N) →
            ∀ b : Ideal (𝓞 F) → ℂ,
              (∑ i ∈ J, ‖∑ I ∈ B, b I * (ω i).character I‖ ^ 2) ≤
                C * (N + U ^ 2) * (N * U) ^ ε * ∑ I ∈ B, ‖b I‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ :=
    Detector.detector_logarithmic_sieve_gluing_epsilon F A c0 hc0 L hL hDyadic ε hε
  refine ⟨C, hC, ?_⟩
  intro U N hU hN α J ω hdist hcond hP B hB b
  exact primitive_sieve_finset_transfer_of_property F C c0 N U ε
    (fun ω => ∃ σ ∈ L, Detector.HasFixedFullSLocalTuple F A ω σ)
    (fun n ω hω' hcondω htype c hc => hbound N U hN hU n ω hω' htype hcondω c hc)
    J ω hdist hcond hP B hB b

theorem all_ideal_sieve_transfer
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) (c0 : ℝ) (hc0 : 0 < c0)
    (L : Set (Detector.FixedSResidue.FullLocalCharacters R.A)) (hL : L.Finite)
    (hOrder : ∀ σ ∈ L, Detector.FixedSResidue.HasFiniteOrder R.A σ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U N : ℝ), 2 ≤ U → 2 ≤ N →
        ∀ {α : Type} (J : Finset α) (ω : α → Detector.PrimitiveFrequencyCharacter F),
          (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
            ¬ Detector.samePrimitiveFrequencyCharacter F (ω i) (ω j)) →
          (∀ i ∈ J, (Ideal.absNorm (ω i).conductor : ℝ) ≤ c0 * U) →
          (∀ i ∈ J, ∃ σ ∈ L, Detector.HasFixedFullSLocalTuple F R.A (ω i) σ) →
          ∀ (B : Finset (Ideal (𝓞 F))),
            (∀ I ∈ B, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N) →
            ∀ b : Ideal (𝓞 F) → ℂ,
              (∑ i ∈ J, ‖∑ I ∈ B, b I * (ω i).character I‖ ^ 2) ≤
                C * (N + U ^ 2) * (N * U) ^ ε * ∑ I ∈ B, ‖b I‖ ^ 2 := by
  classical
  letI : IsPrincipalIdealRing R.A.R :=
    R.A.principalIdealRing_of_classGroup_subsingleton R.classKilled
  obtain ⟨K_bal, hK, ⟨s⟩⟩ := unrestricted_balanced_section F R.A
  exact all_ideal_sieve_transfer_of_dyadic R.A c0 hc0 L hL
    (fun σ hσ => Detector.hasExteriorDyadicConductorSieve_of_balancedSection F R.A ⊤ K_bal hK s σ
      (hOrder σ hσ) c0 hc0) ε hε

theorem all_ideal_sieve_transfer_frequency
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : PrincipalMellin.ActualRecipe S η) (c : ℝ) (hc : 0 < c)
    (L : Set (Detector.FixedSResidue.FullLocalCharacters R.A)) (hL : L.Finite)
    (hOrder : ∀ σ ∈ L, Detector.FixedSResidue.HasFiniteOrder R.A σ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U N : ℝ), 2 ≤ U → 2 ≤ N →
        ∀ (ω : Frequency R → Detector.PrimitiveFrequencyCharacter F),
          (∀ u v : Frequency R,
            Detector.samePrimitiveFrequencyCharacter F (ω u) (ω v) → u = v) →
          (∀ u : Frequency R, (Ideal.absNorm (ω u).conductor : ℝ) ≤ c * frequencyNorm R u) →
          (∀ u : Frequency R, ∃ σ ∈ L, Detector.HasFixedFullSLocalTuple F R.A (ω u) σ) →
          ∀ (J : Finset (Frequency R)), (∀ u ∈ J, frequencyNorm R u < 2 * U) →
          ∀ (B : Finset (Ideal (𝓞 F))),
            (∀ I ∈ B, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N) →
            ∀ b : Ideal (𝓞 F) → ℂ,
              (∑ u ∈ J, ‖∑ I ∈ B, b I * (ω u).character I‖ ^ 2) ≤
                C * (N + U ^ 2) * (N * U) ^ ε * ∑ I ∈ B, ‖b I‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := all_ideal_sieve_transfer R (2 * c) (by positivity) L hL hOrder ε hε
  refine ⟨C, hC, ?_⟩
  intro U N hU hN ω hinj hcond hP J hJ B hB b
  refine h U N hU hN J ω ?_ ?_ (fun u _ => hP u) B hB b
  · intro i _ j _ hij hsame
    exact hij (hinj i j hsame)
  · intro u hu
    calc (Ideal.absNorm (ω u).conductor : ℝ) ≤ c * frequencyNorm R u := hcond u
      _ ≤ c * (2 * U) := mul_le_mul_of_nonneg_left (hJ u hu).le hc.le
      _ = 2 * c * U := by ring

end

end DedekindZetaZeroFree.Quantitative.AllIdealSieveTransfer31

end
